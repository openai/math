module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Build.Docket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Sign parity prices

Two-point sign price bound (dyadic discount), parity append, and
parity projector for the bridge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.H BSD.Flat BSD.Flat.Envelope
open scoped _root_.Matrix

namespace BSD.Ad.Build

variable {E K : Type} [Field K] {b c : Box E}

/-- Submultiplicativity for pointwise multiplication on any box. -/
theorem had (F : TF E K) (b : Box E) (x y : b.I → K) :
    F (b.tensor fun i => x i * y i) ≤ F (b.tensor x) + F (b.tensor y) :=
  read_mul_le F (f := id) (g := id) (fun _ _ _ h => h) (fun _ _ _ h => h) x y

theorem cheap (F : TF E K) {x : b.I → K}
    (sep : b.fmt.Sep x) (low : ∀ i, F.logVal (x i) ≤ 0) :
    F (b.tensor x) ≤ 0 := by
  have := F.act_le (Ker.create (t := b.tensor x) sep) (fun _ _ => low _) (fun _ => 1)
  rw [Ker.act_create] at this
  exact this.trans_eq F.apply_one

abbrev bit (x : E) := Box.leg x Bool

lemma bit_on {s : Finset E} {x : E} (hx : x ∈ s) : (bit x).On s :=
  fun _ h _ _ e => (h (e ▸ hx)).elim

lemma to_bit {x : E} {u : b.I → Bool} (hu : b.fmt.Local x u) :
    b.fmt.Morph (bit x).fmt u := by
  rintro p i j h rfl; exact hu h

def sign (K : Type) [Field K] (i j : Bool) : K := if i && j then -1 else 1

def discount (d lam : ℝ) : ℝ := (d/2 - lam/2 + lam^2/(4*d)) * Real.log 2

open Real in
private lemma discount_lse {d} (hd : 0 < d) (lam) :
    lse (d/2) (fun i => bif i then 0 else ↑(-lam * log 2)) ≤ ↑(discount d lam) := by
  let x := lam * log 2 / d
  have l : log 2 ≤ 1 := (log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
  rw [← credit_le (half_pos hd),credit_lse (half_pos hd),Fintype.sum_bool]
  change credit _ 0 + credit _ ↑(-lam * log 2) ≤ _
  rw [credit_zero,credit_coe,credit_coe,show -lam * log 2 / (d/2) = -x-x by unfold x; ring]
  rw [← mul_le_mul_iff_right₀ (exp_pos x),mul_add,mul_one,← exp_add,← exp_add,
    ← add_sub_assoc,add_neg_cancel,zero_sub]
  calc
    _ = 2 * cosh x := by rw [Real.cosh_eq]; ring
    _ ≤ 2 * exp (x^2/2) := mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) (by norm_num)
    _ = exp (log 2 + x^2/2) := by rw [exp_add,exp_log (by norm_num)]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have e : x + discount d lam / (d/2) =
          log 2 + ((lam/d)^2 * log 2) /2 := by unfold discount x; field_simp; ring
      rw [e,show x = lam/d * log 2 by unfold x; ring,mul_pow]
      gcongr
      rw [sq]; exact mul_le_of_le_one_right log_two_pos.le l

theorem sign_le (F : TF E K) {d lam : ℝ} (hd : 0 < d)
    (low : F.logVal (-2) = ↑(-lam * Real.log 2))
    {x y : E} (w : F.dist x y ≤ d/2) {u v : b.I → Bool}
    (hu : b.fmt.Local x u) (hv : b.fmt.Local y v) :
    F (b.tensor fun i => sign K (u i) (v i)) ≤ ↑(discount d lam) := by
  classical
  let c := (bit x).prod (bit y)
  let S (i : Bool × Bool) := sign K i.1 i.2
  apply (F.read_le (c := c) S (fun i => (u i,v i))
    (fun _ _ _ h => ⟨to_bit hu h,to_bit hv h⟩)).trans
  let atom (i : Bool) : K := bif i then 1 else 0
  let z (i : c.I) := atom i.1 * atom i.2
  have e : S = (fun _ => 1) + (-2 : K) • z := by
    funext ⟨i,j⟩; cases i <;> cases j <;> simp [S,sign,z,atom]
    ring
  have hz : F (c.tensor z) ≤ 0 := by
    apply cheap
    · exact (Format.Local.sep (F := c.fmt) (u := fun i => atom i.1)
        (p := x) fun _ _ h => congrArg atom (h.1 rfl)).mul
        (Format.Local.sep (F := c.fmt) (u := fun i => atom i.2)
          (p := y) fun _ _ h => congrArg atom (h.2 rfl))
    · rintro ⟨i,j⟩; cases i <;> cases j <;> simp [z,atom]
  have on : c.On {x,y} := Box.On.prod (bit_on (by simp)) (bit_on (by simp))
  rw [e]
  apply (F.add_le_lse on ..).trans
  rw [F.width_pair]
  apply (lse_mono_left w _).trans
  apply le_trans _ (discount_lse hd lam)
  refine lse_mono _ ?_
  rintro (_|_)
  · change F ((-2 : K) • (c.tensor z)) ≤ ↑(-lam * Real.log 2)
    rw [F.apply_smul,low]; exact add_le_of_nonpos_right hz
  · exact cheap F (Format.Sep.const _) (by simp)

def edge (K : Type) [Zero K] [One K] (i j : Bool) : K := if i = j then 1 else 0

theorem edge_le (F : TF E K) {x y : E} {u v : b.I → Bool}
    (hu : b.fmt.Local x u) (hv : b.fmt.Local y v) :
    F (b.tensor fun i => edge K (u i) (v i)) ≤ ↑(F.dist x y * Real.log 2) := by
  have h := F.read_le (Ten.wire K x y Bool).val (fun i => (u i,v i))
    (fun _ _ _ h => ⟨to_bit hu h,to_bit hv h⟩)
  change _ ≤ F (Ten.wire K x y Bool) at h
  simpa [Ten.wire_val,edge,F.wire, Nat.card_eq_fintype_card] using h

/-- Parity projector with XOR inputs at left/right and phase bit at midpoint. -/
def join (K : Type) [Field K] (u v c : Bool) :=
  ∑ i, edge K u i * edge K v i * (sign K i c /2)

/-- Fourier handshake; a↔r and b↔s, oppositely directed. -/
lemma sew [CharZero K] (a b r s : Bool) :
    ∑ c, join K (xor a s) (xor b r) c * (sign K a c * sign K b c) =
      edge K a r * edge K b s := by
  have j (u v c) : join K u v c =
      if u = v then sign K u c /2 else 0 := by
    simp only [join,edge,ite_mul,one_mul,zero_mul]
    simp
    split <;> simp_all [eq_comm]
  rw [Fintype.sum_bool, j, j]
  cases a <;> cases b <;> cases r <;> cases s <;> norm_num [sign,edge]

lemma last_bit (b : Box E) (x : E) :
    (b.prod (bit x)).fmt.Local x Prod.snd := fun _ _ h => h.2 rfl

lemma join_le {F : TF E K} (triv : F.Triv)
    {x y m : E} {u v w : b.I → Bool}
    (hu : b.fmt.Local x u) (hv : b.fmt.Local y v) (hw : b.fmt.Local m w) :
    F (b.tensor fun i => join K (u i) (v i) (w i)) ≤
      ↑((F.dist x m + F.dist y m) * Real.log 2) := by
  let c := b.prod (bit m)
  let : Fintype (bit m).I := inferInstanceAs (Fintype Bool)
  apply (sum_snd_le F (b := bit m)
    (fun i => edge K (u i.1) i.2 * edge K (v i.1) i.2 * (sign K i.2 (w i.1) /2))).trans
  rw [add_mul,WithBot.coe_add]
  apply (had F c _ (fun i => sign K i.2 (w i.1)/2)).trans
  have sep : c.fmt.Local m (fun i => sign K i.2 (w i.1)/2) :=
    fun _ _ h => by dsimp only; rw [h.2 rfl,hw h.1]
  apply (add_le_of_nonpos_right (triv.sep_nonpos sep.sep)).trans
  exact (had F c _ _).trans (add_le_add
    (edge_le F (fun _ _ h => hu h.1) (last_bit b m))
    (edge_le F (fun _ _ h => hv h.1) (last_bit b m)))

def phase (K : Type) [Field K] (a b c : Bool) := sign K a c * sign K b c

theorem phase_le (F : TF E K) {d lam : ℝ} (hd : 0 < d)
    (low : F.logVal (-2) = ↑(-lam * Real.log 2))
    {x y m : E} (hx : F.dist x m ≤ d/2) (hy : F.dist y m ≤ d/2)
    {u v w : b.I → Bool}
    (hu : b.fmt.Local x u) (hv : b.fmt.Local y v) (hw : b.fmt.Local m w) :
    F (b.tensor fun i => phase K (u i) (v i) (w i)) ≤ ↑(2 * discount d lam) := by
  rw [two_mul,WithBot.coe_add]
  exact (had F b (fun i => sign K (u i) (w i)) _).trans (add_le_add
    (sign_le F hd low hx hu hw) (sign_le F hd low hy hv hw))

/-- Append midpoint bit with parity phase. -/
def fan (m : E) (t : Ten E K) (u v : t.I → Bool) : Ten E K :=
  (t.toBox.prod (bit m)).tensor (fun i => t.val i.1 * phase K (u i.1) (v i.1) i.2)

lemma test_fan [NumberField K] [Places K] {t} (h : Test t) (m : E) (u v) :
    Test (fan (K := K) m t u v) where
  nz := by
    obtain ⟨i,hi⟩ := t.nz_iff.mp h.nz
    refine (Ten.nz_iff _).mpr ⟨(i,false), ?_⟩
    simpa [fan,phase,sign] using hi
  basic w i := by
    have s (a c) : w.abs (sign K a c) = 1 := by unfold sign; split <;> simp
    simpa [fan,phase,s] using h.basic w i.1

private def mat {I : Type} [DecidableEq I] (K : Type) [Field K] (u v : I → Bool) :
    Matrix (I × Bool) I K :=
  Matrix.of fun i j => (if i.1 = j then 1 else 0) * phase K (u i.1) (v i.1) i.2

private lemma mat_vec {I : Type} [Fintype I] [DecidableEq I]
    (σ : K →+* ℂ) (u v : I → Bool) (a : I → ℂ) (i : I × Bool) :
    ((mat K u v).map σ *ᵥ a) i = a i.1 * σ (phase K (u i.1) (v i.1) i.2) := by
  simp [Matrix.mulVec,dotProduct,mat,ite_mul,apply_ite σ]
  exact mul_comm ..

private lemma mat_norm {I : Type} [Fintype I] [DecidableEq I]
    (σ : K →+* ℂ) (u v : I → Bool) :
    ((mat K u v).map σ).opNorm ≤ Real.sqrt 2 := by
  rw [Matrix.opNorm_le_iff _ (Real.sqrt_nonneg _)]
  intro a
  rw [← sq_le_sq₀ (l2_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (l2_nonneg _)),
    mul_pow,Real.sq_sqrt (by norm_num),l2_sq,l2_sq]
  have s (i j) : ‖σ (sign K i j)‖ = 1 := by unfold sign; split <;> simp
  simp [mat_vec,Fintype.sum_prod_type,phase,s,Finset.sum_add_distrib,two_mul]

namespace Docket
variable [NumberField K] [Places K] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (p : Docket E K) {d : ℝ} (hd : 0 < d) {x y m : E}
  (hx : dist x m ≤ d/2) (hy : dist y m ≤ d/2)

include hd hx hy

private lemma mat_price [DecidableEq b.I] {u v : b.I → Bool}
    (hu : b.fmt.Local x u) (hv : b.fmt.Local y v) :
    p.H (Ten.choi (b.prod (bit m)) b (mat K u v)) ≤ ↑(d * Real.log 2) := by
  apply (had p.H ((b.prod (bit m)).prod b)
    (fun i => if i.1.1 = i.2 then 1 else 0)
    (fun i => phase K (u i.1.1) (v i.1.1) i.1.2)).trans
  refine add_le_of_nonpos_of_le ?_ ?_
  · have h := p.triv.choi_one b
    have := p.H.read_le (b := (b.prod (bit m)).prod b)
      (Ten.choi b b (1 : Matrix b.I b.I K)).val (fun i => (i.1.1,i.2))
      (fun _ _ _ h => ⟨h.1.1,h.2⟩)
    simpa only [Ten.choi,Matrix.one_apply] using this.trans h
  · rw [show d * Real.log 2 = 2 * discount d 0 by unfold discount; ring]
    exact phase_le p.H hd (by rw [p.triv,LogVal.trivial_of_ne (by norm_num)]; simp)
      ((p.real ..).trans_le hx) ((p.real ..).trans_le hy)
      (fun _ _ h => hu h.1.1) (fun _ _ h => hv h.1.1) (fun _ _ h => h.1.2 rfl)

variable {t : Ten E K} (ht : Test t) {u v : t.I → Bool}
    (hu : t.fmt.Local x u) (hv : t.fmt.Local y v)
include ht hu hv

theorem A_fan :
    p.A (fan m t u v) ≤ p.A t + (d+p.lam/2)*Real.log 2 := by
  classical
  let := Fintype.ofFinite t.I
  refine p.A_le_add fun σ P => ?_
  let c := t.toBox.prod (bit m)
  have e : (fan m t u v).mapCoeff σ =
      c.tensor ((mat K u v).map σ *ᵥ (σ ∘ t.val)) :=
    congrArg c.tensor (funext fun i => (map_mul σ _ _).trans (mat_vec σ u v (σ ∘ t.val) i).symm)
  rw [← WithBot.coe_le_coe,WithBot.coe_add,
    Price.coe_real _ ((Ten.mapCoeff_nz ..).mpr (test_fan ht ..).nz),
    Price.coe_real _ ((Ten.mapCoeff_nz ..).mpr ht.nz),
    e,add_mul,WithBot.coe_add,← add_assoc]
  apply (P.property ..).trans
  refine add_le_add (add_le_add le_rfl (mat_price p hd hx hy hu hv)) ?_
  apply (fee_mono p.pos.le (mat_norm ..)).trans_eq
  rw [fee_of_pos _ (by positivity),Real.log_sqrt zero_lt_two.le]
  congr 1; ring

theorem D_fan :
    p.D (fan m t u v) ≤ p.D t + 2*discount d p.lam := by
  refine p.D_le_add fun G => ?_
  obtain ⟨w,hw,l⟩ := G.property
  have low : G.val.logVal (-2) = ↑(-p.lam * Real.log 2) := by
    rw [l.logVal,absScaled_of_ne _ _ _ (by norm_num)]
    simp [p.pool.norm _ hw]
  rw [← WithBot.coe_le_coe,WithBot.coe_add,TF.coe_real _ (test_fan ht ..).nz,TF.coe_real _ ht.nz]
  apply (had G.val (t.toBox.prod (bit m)) (fun i => t.val i.1)
    (fun i => phase K (u i.1) (v i.1) i.2)).trans
  exact add_le_add (G.val.read_le (b := t.toBox.prod (bit m)) t.val Prod.fst Format.morph_fst)
    (phase_le _ hd low ((l.dist ..).trans ((p.real ..).trans_le hx))
      ((l.dist ..).trans ((p.real ..).trans_le hy))
      (fun _ _ h => hu h.1) (fun _ _ h => hv h.1) (last_bit _ _))

end Docket

/-- Cancellation principle for matching ports up to translation. -/
structure Postage {E : Type} [AddCommGroup E]
    (W : Multiset E → Multiset E → ℝ → Prop) (c : ℝ) : Prop where
  base {r} : W 0 0 r → 0 ≤ r
  add {a b r a' b' r'} : W a b r → W a' b' r' → W (a+a') (b+b') (r+r')
  move {a b r} : W a b r → ∀ z, W (a.map (· + z)) (b.map (· + z)) r
  pad {a b r} : W a b r → ∀ x y, W (x ::ₘ a) (y ::ₘ b) (r+c)
  cancel {x a b r} : W (x ::ₘ a) (x ::ₘ b) r → W a b r

namespace Postage

variable [AddCommGroup E]
variable {W : Multiset E → Multiset E → ℝ → Prop} {c : ℝ}
variable (p : Postage W c)

private structure Safe (W : Multiset E → Multiset E → ℝ → Prop)
    (P : Multiset E → Multiset E → Prop) : Prop where
  add {a b a' b'} : P a b → P a' b' → P (a+a') (b+b')
  move {a b} : P a b → ∀ z, P (a.map (·+z)) (b.map (·+z))
  nn {a b r} : P a b → W a b r → 0 ≤ r

include p

private lemma cancelAll (u : Multiset E) {a b r} (w : W (u+a) (u+b) r) : W a b r := by
  induction u using Multiset.induction with
  | empty => simpa using w
  | cons _ _ ih => rw [Multiset.cons_add,Multiset.cons_add] at w; exact ih (p.cancel w)

private lemma drop (z : E) (u : Multiset E) {a b r}
    (w : W (u+a) (u.map (·+z)+b) r) : W a b (r+u.card*c) := by
  induction u using Multiset.induction generalizing r with
  | empty => simpa using w
  | cons x u ih =>
    rw [Multiset.cons_add,Multiset.map_cons,Multiset.cons_add] at w
    have h := p.pad w (x+z) x
    rw [Multiset.cons_swap] at h
    have := ih (p.cancel (p.cancel h))
    rwa [Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm (_*c),← add_assoc]

variable {P : Multiset E → Multiset E → Prop}

private lemma amplify (s : Safe W P) (u : Multiset E) (n : ℕ)
    {a b z r} (h : P a b) (w : W (u+a) (u.map (·+z)+b) r) :
    0 ≤ 2^n * r + u.card*c := by
  induction n generalizing a b z r with
  | zero => simpa using s.nn h (drop p z u w)
  | succ n ih =>
    rw [pow_succ,mul_assoc,two_mul r]
    refine ih (z := z+z) (s.add h (s.move h z)) (cancelAll p (u.map (·+z)) ?_)
    have := p.add w (p.move w z)
    simp only [Multiset.map_add,Multiset.map_map,Function.comp_def,add_assoc] at this
    convert this using 1 <;> ac_rfl

private lemma enlarge (s : Safe W P) (z : E) :
    Safe W (fun v w => ∃ u a b, P a b ∧ v = u+a ∧ w = u.map (·+z)+b) where
  add := by
    rintro _ _ _ _ ⟨u,a,b,h,rfl,rfl⟩ ⟨v,a',b',h',rfl,rfl⟩
    exact ⟨u+v,_,_,s.add h h',add_add_add_comm ..,by rw [Multiset.map_add]; ac_rfl⟩
  move := by
    rintro _ _ ⟨u,a,b,h,rfl,rfl⟩ x
    exact ⟨u.map (·+x),_,_,s.move h x,Multiset.map_add ..,by
      simp only [Multiset.map_add,Multiset.map_map,Function.comp_def,add_right_comm _ z x]⟩
  nn := by
    rintro _ _ r ⟨u,a,b,h,rfl,rfl⟩ w
    by_contra! hr
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((u.card*c)/(-r)) one_lt_two
    linarith only [amplify p s u n h w,(div_lt_iff₀ (neg_pos.mpr hr)).mp hn]

private lemma cover (a b : Multiset E) (eq : a.card = b.card) :
    ∃ P, Safe W P ∧ P a b := by
  induction a using Multiset.induction generalizing b with
  | empty =>
    have : b = 0 := by simpa using eq.symm
    subst b
    exact ⟨fun a b => a = 0 ∧ b = 0, ⟨by simp +contextual,
      by simp +contextual,by rintro _ _ _ ⟨rfl,rfl⟩; exact p.base⟩,rfl,rfl⟩
  | cons x a ih =>
    induction b using Multiset.induction with
    | empty => simp at eq
    | cons y b _ =>
      obtain ⟨P,s,h⟩ := ih b (by simpa using eq)
      exact ⟨_,enlarge p s (-x+y),{x},_,_,h,by simp,by simp [← add_assoc]⟩

theorem nonneg {a b : Multiset E} (eq : a.card = b.card) {r} (w : W a b r) : 0 ≤ r := by
  obtain ⟨_,s,h⟩ := cover p a b eq
  exact s.nn h w

end Postage
end BSD.Ad.Build

end OAI.NumberTheory.BirchSwinnertonDyer
