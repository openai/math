module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Build.Code.Code
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Build.Bridge
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset

/-! Sharpness for triangles and stationary selection. The lattice. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Flat BSD.H _root_.Filter Filter Topology

namespace BSD.Ad.Build

variable {E : Type} [NormedAddCommGroup E]

namespace Lattice

open Code

abbrev Three := Fin 3

def Cells (n : ℕ) := {a : Three → ℕ // ∑ i, a i = n}

def equiv (n) : Sym Three n ≃ Cells n := Sym.equivNatSumOfFintype Three n

instance (n) : Fintype (Cells n) := Fintype.ofEquiv _ (equiv n)

lemma card_cells (n) : (Fintype.card (Cells n) : ℝ) = (n+1:ℝ) * (n+2)/2 := by
  rw [← Fintype.card_congr (equiv n),Sym.card_sym_eq_choose,Fintype.card_fin,
    show 3+n-1 = n+2 by omega,Nat.choose_symm_add,Nat.cast_choose_two]
  push_cast; ring

variable {n : ℕ}

/-- Three families of n+1 interior lines; length p+1. -/
abbrev Lines (n) := Three × Fin (n+1)

abbrev Tiles (n) := Cells (n+1) ⊕ Cells n

def lab (l : Lines n → B) (i : Three) (q : ℕ) := l (i, ⟨n-q, by omega⟩)

def ink (a : Three → ℕ) (l : Lines n → B) : B :=
  ∑ i, ∑ q ∈ Finset.range (a i), lab l i q

/-- Encode each tile with sum of three prefix sums. -/
def msg : Tiles n → (Lines n → B) → B :=
  Sum.elim (fun a => ink a.val) (fun a => ink a.val)

variable (x : Three → E)

def pos (a : Three → ℕ) : E := ∑ i, a i • x i

/-- Vertices of each tile. -/
def cellPts : Tiles n → Three → E :=
  Sum.elim (fun a i => x i + pos x a.val)
    (fun a i => -x i + ((∑ j, x j) + pos x a.val))

def Wire (u : Lines n) :=
  Touch (cellPts x) msg (fun l => l u)

lemma sum_three {M : Type} [AddCommMonoid M] (f : Three → M) (i : Three) :
    ∑ j, f j = f i + f (i+1) + f (i+2) := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · exact (add_assoc ..).trans (add_comm ..)
  · exact (add_comm ..).trans (add_assoc ..).symm

lemma unit (i : Three) (p : Fin (n+1)) (a : Cells n) (ha : a.val i = n-p.val) :
    Wire x (i,p)
      (x (i+1) + (pos x a.val + x i))
      (x (i+2) + (pos x a.val + x i)) := by
  let b : Cells (n+1) :=
    ⟨fun j => a.val j + if j = i then 1 else 0,
      by simp [Finset.sum_add_distrib,a.property]⟩
  have diff :
      msg (.inl b) - msg (.inr a) = (fun l => l (i,p)) := by
    funext l
    change ink b.val l - ink a.val l = _
    rw [ink,ink, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [b, Finset.sum_range_succ, lab,ha,
        Nat.sub_sub_self (show p.val ≤ n by omega)]
    · intro j _ e; simp [b,e]
    · simp
  have posb : pos x b.val = pos x a.val + x i := by
    simp [pos,b,add_smul, Finset.sum_add_distrib, ite_smul]
  unfold Wire Touch
  rw [← diff]
  apply Link.sub
  · rw [← posb]
    exact touch (cellPts x) msg (.inl b) (i+1) (i+2)
  · convert touch (cellPts x) msg (.inr a) (i+2) (i+1) using 1 <;>
      simp only [cellPts, Sum.elim_inr, sum_three x i] <;> abel

def vertex (u : Lines n) (k : ℕ) :=
  (n - u.2.val + 1) • x u.1 +
    ((u.2.val+1-k) • x (u.1+1) + k • x (u.1+2))

lemma step (i : Three) (p : Fin (n+1)) (k : ℕ) (hk : k ≤ p.val) :
    Wire x (i,p) (vertex x (i,p) k) (vertex x (i,p) (k+1)) := by
  let a (j) := if j = i then n-p.val else if j = i+1 then p.val-k else k
  have e0 : a i = n-p.val := _root_.ite_eq_left rfl
  have e1 : a (i+1) = p.val-k := by simp [a]
  have e2 : a (i+2) = k := by simp [a]
  have ha : ∑ j, a j = n := by rw [sum_three a i,e0,e1,e2]; omega
  have := unit x i p ⟨a,ha⟩ e0
  simp only [pos] at this
  rw [sum_three _ i,e0,e1,e2] at this
  dsimp only [vertex]
  rw [show p.val+1-k = p.val-k+1 by omega, Nat.add_sub_add_right]
  simp only [add_smul,one_smul]
  convert this using 1 <;> abel

lemma path (u : Lines n) (k : ℕ) (hk : k ≤ u.2.val) :
    Wire x u (vertex x u 0) (vertex x u (k+1)) := by
  induction k with
  | zero => exact step x u.1 u.2 _ hk
  | succ k ih => exact Link.trans (ih (by omega)) (step x u.1 u.2 _ hk)

def ltEnd (u : Lines n) := vertex x u 0
def rtEnd (u : Lines n) := vertex x u (u.2.val+1)

lemma rule [DecidableEq E] {lam} (P : Price E lam) (n : ℕ) :
    ∑ u : Lines n, (P.width {ltEnd x u, rtEnd x u} - lam/2) ≤
    ∑ t : Tiles n, (P.width (Finset.univ.image (cellPts x t)) - lam/2) :=
  lines P _ _ _ msg (fun u => path x u _ le_rfl)

lemma sum_inc (n : ℕ) : ∑ p : Fin (n+1), ((p.val:ℝ)+1) = (n+1:ℝ)*(n+2)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last, ih,Nat.cast_add,Nat.cast_one]
    ring

lemma total [NormedSpace ℝ E] (n : ℕ) :
    ∑ u : Lines n, dist (ltEnd x u) (rtEnd x u) =
    (n+1:ℝ)*(n+2) * semi (x 0) (x 1) (x 2) := by
  have e (u : Lines n) : dist (ltEnd x u) (rtEnd x u) =
      ((u.2.val:ℝ)+1)*dist (x (u.1+1)) (x (u.1+2)) := by
    simp only [ltEnd, rtEnd, vertex, Nat.sub_zero,zero_smul,add_zero,Nat.sub_self,zero_add,
      dist_add_left]
    rw [dist_eq_norm,← smul_sub,← Nat.cast_smul_eq_nsmul ℝ, norm_smul,Real.norm_natCast, dist_eq_norm,Nat.cast_add,Nat.cast_one]
  rw [Fintype.sum_prod_type]
  simp only [e, ← Finset.sum_mul,sum_inc,Fin.sum_univ_three]
  unfold semi
  rw [zero_add,zero_add,show (1+1:Three) = 2 from rfl,show (1+2:Three)=0 from rfl,
    show (2+1:Three) = 0 from rfl,show (2+2:Three)=1 from rfl]
  ring

end Lattice

variable [NormedSpace ℝ E] {K : Type} [Field K] [NumberField K] [Places K]

namespace Docket
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Build.Lattice
open scoped BigOperators
variable (p : Docket E K)

lemma wire_lower {x y : E} (hne : x ≠ y) :
    (dist x y + p.lam/2)*Real.log 2 ≤ p.A (Ten.wire K x y Bool) := by
  refine le_of_forall_pos_le_add (fun ε he => ?_)
  obtain ⟨d,hd,h⟩ : ∃ d : ℝ, 0 < d ∧ p.lam^2/(2*d)*Real.log 2 ≤ ε := by
    have := log_two_pos; have := p.pos
    use p.lam^2 * Real.log 2 / (2*ε), by positivity
    apply le_of_eq
    field_simp
  let a := d / dist x y
  let g := a • (x-y)
  have D := dist_pos.mpr hne
  have ha : 0 < a := div_pos hd D
  have ae : a * dist x y = d := div_mul_cancel₀ _ D.ne'
  have ng : ‖g‖ = d := by rw [norm_smul, Real.norm_of_nonneg ha.le, ← dist_eq_norm, ae]
  have hg : g ≠ 0 := norm_pos_iff.mp (ng.symm ▸ hd)
  have dg : dist (x + (g+g)) y = dist x y + (d+d) := by
    rw [dist_eq_norm, show _ - y = (1+(a+a)) • (x-y) by
      rw [add_smul,one_smul,add_smul]; dsimp only [g]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm,add_mul,add_mul,one_mul,ae]
  have t : Envelope.Test (Ten.wire K x y Bool) := by
    exact ⟨Ten.wire_nz _ _ _, fun v i => by rw [Ten.wire_val]; split <;> simp⟩
  have m := p.motion (.hub x g hg (Box.leg y Bool) Bool le_rfl) t.nz (clears_zero t)
  change 2 * p.H.real (Ten.wire K (x + (g+g)) y Bool) ≤
    p.H.real (Ten.wire K x y Bool) + p.A (Ten.wire K x y Bool) +
      fare ‖g‖ p.lam * Real.log (Nat.card Bool) + _ at m
  rw [TF.real_wire,TF.real_wire,p.real,p.real,dg,ng,Nat.card_eq_fintype_card,
    Fintype.card_bool,Nat.cast_ofNat,fare] at m
  linarith only [m,h]

variable (σ : K →+* ℂ)

/-- Mean normalized width. -/
def note (s : Finset E) : C(p.X,ℝ) where
  toFun z := (z.1 σ).val.width s - p.lam/2
  continuous_toFun := ((Price.continuous_width s).comp
    (continuous_subtype_val.comp ((continuous_apply σ).comp continuous_fst))).sub continuous_const

def W (s : Finset E) := p.mean (p.note σ s)

variable [DecidableEq E]

lemma W_shift {s : Finset E} (h : s.Nonempty) (y : E) :
    p.W σ (s.image (·+y)) = p.W σ s := by
  unfold W
  rw [← p.invariant y (p.note σ s)]
  congr 1
  ext z
  change _ = (z.1 σ).val.real ((Ten.diag ℂ s Bool).push (·+y)) / Real.log 2 - p.lam/2
  rw [Price.real_push_diag _ _ _ _ h,Nat.card_eq_fintype_card,Fintype.card_bool,
    Nat.cast_ofNat,mul_div_cancel_right₀ _ log_two_pos.ne']
  rfl

lemma W_pair (x y : E) : dist x y ≤ p.W σ {x,y} := by
  by_cases h : x = y
  · subst y
    rw [dist_self,Finset.insert_eq_of_mem (Finset.mem_singleton_self x),W,
      ← p.state.const 0]
    exact p.state.mono (fun z => by simp [note])
  let u := (dist x y + p.lam/2)*Real.log 2
  have l : u ≤ p.atMean σ (Ten.wire ℂ x y Bool) := by
    by_contra! low
    apply not_lt_of_ge (p.wire_lower h)
    rw [p.A_exp]
    simp only [Ten.mapCoeff_wire]
    change _ < u
    rw [← Finset.expect_const (Finset.univ_nonempty (α := K →+* ℂ)) u]
    refine Finset.expect_lt_expect (fun v _ => p.state.le_const (fun z => ?_))
      ⟨σ, Finset.mem_univ _, low⟩
    change (z.1 v).val.real _ ≤ _
    rw [Price.real_wire,Nat.card_eq_fintype_card,Fintype.card_bool,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (Price.width_pair_le ..) log_two_pos.le
  have e : p.infEval σ (Ten.wire ℂ x y Bool) =
      Real.log 2 • (p.note σ {x,y} + ContinuousMap.const _ (p.lam/2)) := by
    ext; simp [infEval,note,Price.real_wire,Nat.card_eq_fintype_card]
    ring
  rw [atMean,e,p.state.smul,p.state.add,p.state.const,mul_comm] at l
  exact le_of_add_le_add_right ((mul_le_mul_iff_left₀ log_two_pos).mp l)

omit [DecidableEq E] in
lemma note_le {s : Finset E} (hs : s.Nonempty) (z : p.X) :
    p.note σ s z ≤ p.H.width s := by
  have l := (z.1 σ).property.real_le (Ten.diag K s Bool)
  rw [Ten.mapCoeff_diag, Ten.frob_diag hs, Price.real_diag,TF.real_diag,
    Nat.card_eq_fintype_card,Fintype.card_bool,Nat.cast_ofNat,Real.log_sqrt (by norm_num)] at l
  change (z.1 σ).val.width s - _ ≤ _
  rw [← mul_le_mul_iff_left₀ log_two_pos]
  linarith only [l]

def W3 (x : Three → E) := p.W σ (Finset.univ.image x)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma points (x : Three → E) : Finset.univ.image x = {x 0,x 1,x 2} := by
  simp [Fin.univ_succ]

lemma W3_le (x : Three → E) : p.W3 σ x ≤ semi (x 0) (x 1) (x 2) := by
  rw [W3,points]
  refine (p.state.le_const (p.note_le σ (by simp))).trans (p.tri _ _ _ _ ?_)
  rw [Finset.coe_insert,Finset.coe_insert,Finset.coe_singleton]
  exact subset_convexHull ..

lemma W3_shift (x : Three → E) (y : E) :
    p.W3 σ (fun i => x i + y) = p.W3 σ x := by
  unfold W3
  simpa only [Finset.image_image, Function.comp_def] using
    p.W_shift σ (Finset.univ_nonempty.image x) y

lemma W3_eq (x : Three → E) : p.W3 σ x = semi (x 0) (x 1) (x 2) := by
  apply le_antisymm (p.W3_le ..)
  let h := semi (x 0) (x 1) (x 2)
  change h ≤ _
  by_contra! low
  obtain ⟨n, hn⟩ := exists_nat_gt ((3*p.W3 σ x - h) / (h - p.W3 σ x))
  have bound : (n+1:ℝ)*(n+2)*h ≤ ∑ t : Tiles n, p.W3 σ (cellPts x t) := by
    unfold h; rw [← total x]
    apply (Finset.sum_le_sum (fun _ _ => p.W_pair σ _ _)).trans
    unfold W3 W
    rw [← p.state.sum, ← p.state.sum]
    refine p.state.mono (fun z => ?_)
    rw [ContinuousMap.sum_apply, ContinuousMap.sum_apply]
    exact rule x (z.1 σ).val n
  have hi : p.W3 σ (fun i => -x i) ≤ h := by
    simpa [semi,h] using p.W3_le σ (fun i => -x i)
  rw [Fintype.sum_sum_type] at bound
  have nege (a : Cells n) : p.W3 σ (cellPts x (.inr a)) = p.W3 σ (fun i => -x i) :=
    p.W3_shift σ (fun i => -x i) _
  have pose (a : Cells (n+1)) : p.W3 σ (cellPts x (.inl a)) = p.W3 σ x := p.W3_shift σ x _
  simp only [pose, nege, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_cells,
    Nat.cast_add,Nat.cast_one] at bound
  have k : 0 < (n:ℝ) + 2 := by positivity
  linarith only [bound,
    mul_lt_mul_of_pos_left ((div_lt_iff₀ (sub_pos.mpr low)).mp hn) k,
    mul_le_mul_of_nonneg_left hi (show 0 ≤ (n+1:ℝ)*(n+2) by positivity)]

lemma W_tri {s : Finset E} {x y z} (a : x ∈ s) (b : y ∈ s) (c : z ∈ s)
    (sub : (s : Set E) ⊆ convexHull ℝ {x,y,z}) :
    p.W σ s = semi x y z := by
  apply le_antisymm ((p.state.le_const (p.note_le σ ⟨x,a⟩)).trans (p.tri _ _ _ _ sub))
  have eq := p.W3_eq σ ![x,y,z]
  rw [W3,points] at eq
  rw [← show p.W σ {x,y,z} = semi x y z from eq]
  exact p.state.mono (fun v => sub_le_sub_right ((v.1 σ).val.width_mono
    (show {x,y,z} ⊆ s by simp [Finset.insert_subset_iff, a,b,c])) _)

omit [DecidableEq E] in
theorem select (t : Ten E K) :
    ∃ P : (K →+* ℂ) → Price E p.lam, (∀ σ, (P σ).Fits p.H σ) ∧
      p.A t ≤ 𝔼 σ, (P σ).real (t.mapCoeff σ) := by
  classical
  obtain ⟨v,high,sharp⟩ := p.state.select (p.archEval t)
  refine ⟨fun σ => (v.1 σ).val, fun σ => ⟨?_,(v.1 σ).property⟩,high⟩
  intro s x y z a b c sub
  have eq := p.W_tri σ a b c sub
  have h := sharp (p.note σ s) (fun w => (p.note_le σ ⟨x,a⟩ w).trans
    ((p.tri _ _ _ _ sub).trans_eq eq.symm))
  exact sub_eq_iff_eq_add.mp (h.trans eq)

end Docket

namespace Anchor

open scoped BigOperators

theorem solve (p : Anchor E K) {lam} (hl : 0 < lam)
    {I : Type} [Finite I] {f f' : Format E I} {cost}
    (m : Motion lam f f' cost) {x : I → K} {B}
    (hx : x ≠ 0) (cl : Clears (Ten.of f x) B) :
    ∃ P : (K →+* ℂ) → Price E lam, (∀ σ, (P σ).Fits p.H σ) ∧
    2*p.H.real (Ten.of f' x) ≤
      p.H.real (Ten.of f x) + (𝔼 σ, (P σ).real ((Ten.of f x).mapCoeff σ))
        + cost + lam*B := by
  let d : Docket E K := ⟨p, lam, hl, Classical.ofNonempty⟩
  obtain ⟨P, fit, high⟩ := d.select (Ten.of f x)
  exact ⟨P,fit,(d.motion m hx cl).trans
    (add_le_add (add_le_add (add_le_add le_rfl high) le_rfl) le_rfl)⟩

theorem exists_fit (p : Anchor E K) {lam} (hl : 0 < lam) (σ : K →+* ℂ) :
    ∃ P : Price E lam, P.Fits p.H σ := by
  let d : Docket E K := ⟨p, lam, hl, Classical.ofNonempty⟩
  obtain ⟨_,fit,_⟩ := d.select 1
  exact ⟨_,fit σ⟩

end Anchor
end BSD.Ad.Build

end OAI.NumberTheory.BirchSwinnertonDyer
