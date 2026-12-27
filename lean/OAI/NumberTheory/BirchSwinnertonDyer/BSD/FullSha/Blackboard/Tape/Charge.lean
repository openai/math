module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch.Pins.Estimates

/-!
# Local estimates from balanced coordinates
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard

open P2 Geo Tape Real Filter Common

variable {O : Type} [CommRing O] {n g : ℕ} {M : Sketch O n}

namespace Tape

open Sketch

variable {K : Level} {i : O →+* K} {v : Place K}
    {L B : Fin n → K} {a : Fin n → Tape g K} {x : M.G.pt (tapeBase g i)}
    {p q r m : ℝ}


def Frugal (M : Sketch O n) (v : Place K) (B : Fin n → K) (x : M.G.pt i) (q : ℝ) : Prop :=
  ∀ a, M.Coords x a → Normal v a →
    B ⬝ᵥ a ≠ 0 ∧ v.abs ((B ⬝ᵥ a)⁻¹) ≤ exp q

lemma Frugal.mono {z : M.G.pt i} (h : Frugal M v B z q) (le : q ≤ r) :
    Frugal M v B z r :=
  fun a ha hn => ⟨(h a ha hn).1, (h a ha hn).2.trans (exp_le_exp.mpr le)⟩


lemma gauge_dot (ha : ∀ j, Gauge v r (a j) p) (h : ∀ j, v.abs (L j) ≤ exp q) :
    Gauge v r ((ink ∘ L) ⬝ᵥ a) (q+p+n*cap v) := by
  conv_rhs => rw [← Fintype.card_fin n]
  exact Gauge.sum' fun j => (Gauge.const (h j)).mul (ha j)

lemma tip_dot (L : Fin n → K) (a : Fin n → Tape g K) :
    tip ((ink ∘ L) ⬝ᵥ a) = L ⬝ᵥ (tip ∘ a) := by simp [dotProduct]


lemma start_coords (ha : M.Coords x a) : M.Coords (start M x) (tip ∘ a) :=
  ha.map _ (tip_base g i)


lemma cap_le (n : ℕ) (hm : (n+10)*cap v ≤ m) : cap v ≤ m := by
  linarith [cap_nonneg v,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (cap_nonneg v)]


lemma safe_inverse (ha : M.Coords x a) (bal : Balanced v (2*m) a)
    (fr : Frugal M v B (start M x) m)
    (hb : ∀ j, v.abs (B j) ≤ exp m) (hm : (n+10)*cap v ≤ m) :
    IsUnit ((ink ∘ B) ⬝ᵥ a) ∧
      Gauge v (6*m) (Ring.inverse ((ink ∘ B) ⬝ᵥ a)) (2*m) := by
  have := cap_le n hm
  have := cap_nonneg v
  obtain ⟨hne,hi⟩ := fr _ (start_coords ha) bal.normal
  rw [← tip_dot] at hne hi
  refine ⟨(isUnit_map_iff tip _).mp (isUnit_iff_ne_zero.mpr hne),?_⟩
  exact ((gauge_dot bal.gauge hb).inverse hne hi (by linarith) (by linarith)).mono (by linarith)


lemma ratio_eq (ha : M.Coords x a) (u : IsUnit ((ink ∘ B) ⬝ᵥ a)) (L : Fin n → K) :
    M.ratio (ink ∘ L) (ink ∘ B) x =
    ((ink ∘ L) ⬝ᵥ a) * Ring.inverse ((ink ∘ B) ⬝ᵥ a) := by
  rw [← ratio_mul (ha.frame_iff.mpr u) ha,mul_assoc,Ring.mul_inverse_cancel _ u,mul_one]


lemma ratio_cost (hx : Holds M v m x)
    (fr : Frugal M v B (start M x) m)
    (hl : ∀ j, v.abs (L j) ≤ exp m) (hb : ∀ j, v.abs (B j) ≤ exp m)
    (hm : (n+10)*cap v ≤ m) :
    Gauge v (6*m) (M.ratio (ink ∘ L) (ink ∘ B) x) (6*m) := by
  obtain ⟨a,ha,bal⟩ := hx
  have := cap_le n hm
  have := cap_nonneg v
  obtain ⟨u,g⟩ := safe_inverse ha (bal.shrink (by linarith)) fr hb hm
  rw [ratio_eq ha u]
  exact (((gauge_dot bal.gauge hl).shrink (by linarith)).mul g).mono (by linarith)


lemma sharp_cost {v : IPlace K} (hx : Holds M (.infinite v) m x)
    (hl : ∀ j, v.abs (L j) ≤ 3) (hb : ∀ j, v.abs (B j) ≤ 3)
    {δ : ℝ} (hδ : 0 < δ) (hm : (n:ℝ)+10 ≤ m) (hd : -Real.log δ ≤ m)
    (sharp : Sharp v δ (M.ps (start M x)) L B) :
    Gauge (.infinite v) (6*m) (M.ratio (ink ∘ L) (ink ∘ B) x) (-1) := by
  obtain ⟨a,ha,bal⟩ := hx
  obtain ⟨sep,big⟩ := sharp (tip ∘ a) (start_coords ha).ps
  rw [← tip_dot, ← tip_dot] at sep
  obtain ⟨j,hj⟩ := bal.normal.max
  change v.abs _ = 1 at hj
  have hn := big j
  rw [hj,mul_one, ← tip_dot] at hn
  let d := (ink ∘ B) ⬝ᵥ a
  let q := Real.log (v.abs (tip d))
  have eq : exp q = v.abs (tip d) := exp_log (hδ.trans_le hn)
  have hq : -q ≤ m := (neg_le_neg (log_le_log hδ hn)).trans hd
  have hne : tip d ≠ 0 := v.abs.pos_iff.mp (hδ.trans_le hn)
  have u : IsUnit d := (isUnit_map_iff tip _).mp (isUnit_iff_ne_zero.mpr hne)
  have G {b : Fin n → K} (h : ∀ j, v.abs (b j) ≤ 3) :
      Gauge (.infinite v) m ((ink ∘ b) ⬝ᵥ a) m :=
    (gauge_dot bal.gauge (fun j => (h j).trans (show 3 ≤ exp 2 by
      linarith [add_one_le_exp 2]))).mono (by rw [cap]; linarith)
  have small : (Place.infinite v).abs (tip ((ink ∘ L) ⬝ᵥ a)) ≤ exp (q-3) := by
    have e : exp 3 ≤ 100 := by
      have h : exp (1/2) ≤ 2 := by
        have := add_one_le_exp (-(1/2))
        rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)] at this
        exact this.trans (by norm_num)
      have t : exp 1 ≤ 4 := by
        rw [show (1:ℝ) = 1/2+1/2 by norm_num, exp_add]
        nlinarith [exp_pos (1/2)]
      rw [show (3:ℝ) = (3:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
      exact (pow_le_pow_left₀ (exp_pos _).le t _).trans (by norm_num)
    rw [exp_sub,eq,le_div_iff₀ (exp_pos _), mul_comm]
    exact (mul_le_mul_of_nonneg_right e (v.abs.nonneg _)).trans sep
  have ij : (Place.infinite v).abs ((tip d)⁻¹) ≤ exp (-q) := by
    rw [exp_neg,eq,map_inv₀]
  have hr : m ≤ 6*m := by linarith
  have N := (G hl).tighten small hr (by linarith)
  have D := (G hb).inverse hne ij hr (by rw [cap]; linarith)
  rw [ratio_eq ha u]
  exact (N.mul D).mono (by rw [cap]; linarith)


variable {s k j : ℕ}


lemma column_rep (ha : M.Coords x a) (t : K)
    (c : Fin n → Tape g K) (hc : c = ink (g := g) t • M.jump s (tapeBase g i) a)
    (u : IsUnit ((ink ∘ B) ⬝ᵥ c))
    (w : Word n s k j) :
    M.column (ink ∘ B) w x =
      ((∏ r, a (w.1 r)) * (∏ r, c (w.2 r))) *
      ink t ^ k * Ring.inverse ((ink ∘ B) ⬝ᵥ c) ^ (j+k) := by
  have f : M.Frame (ink ∘ B) (stride s • x) := by
    rw [hc,dotProduct_smul,smul_eq_mul,IsUnit.mul_iff] at u
    exact (ha.jump s).frame_iff.mpr u.2
  apply (u.pow (j+k)).mul_right_cancel
  rw [mul_assoc, ← mul_pow,Ring.inverse_mul_cancel _ u,one_pow,mul_one,
    hc,dotProduct_smul,smul_eq_mul,mul_pow,mul_left_comm,
    column_mul f ha, eval₂_num]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,pow_add]
  ring


def ready (s k j : ℕ) : Prop :=
  stride s ^ 2 * k ≤ j ∧ k ≤ j ∧ k * swell s ≤ j

lemma eventually_ready (s k : ℕ) : ∀ᶠ j in atTop, ready s k j :=
  (eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _))


lemma column_cost (hx : Holds M v m x) {d : ℝ}
    (prem : Premium M g i v d) (hd : d ≤ m) (ds : s*d ≤ m)
    (fr : Frugal M v B (stride s • start M x) m)
    (hb : ∀ j, v.abs (B j) ≤ exp m) (hm : (n+10)*cap v ≤ m)
    (hj : ready s k j) (w : Word n s k j) :
    Gauge v (6*m) (M.column (ink ∘ B) w x) (7*(j*m)) := by
  obtain ⟨a,ha,bal⟩ := hx
  obtain ⟨t,ht,hc,hbal⟩ := prem.iter ha bal s
  have hb' := hbal.shrink (s := 2*m) (by linarith)
  rw [← map_nsmul] at fr
  have ha' := (ha.jump s).smul ((isUnit_iff_ne_zero.mpr ht).map (ink (g := g)))
  obtain ⟨u,g⟩ := safe_inverse ha' hb' fr hb hm
  rw [column_rep ha t _ rfl u]
  have capm := cap_le n hm
  have m0 := (cap_nonneg _).trans capm
  have lo := Gauge.prod' (fun r => (bal.gauge (w.1 r)).shrink (s := 6*m) (by linarith))
  have hi := Gauge.prod' (fun r => (hb'.gauge (w.2 r)).shrink (s := 6*m) (by linarith))
  refine (((lo.mul hi).mul ((Gauge.const hc).pow _)).mul (g.pow _)).mono ?_
  rw [Fintype.card_fin,Fintype.card_fin,Nat.cast_add,← mul_assoc (k:ℝ)]
  have h₁ : (↑(stride s ^ 2 * k):ℝ) * cap v ≤ j*m :=
    mul_le_mul (by exact_mod_cast hj.1) capm (cap_nonneg _) (by positivity)
  have h₂ : k * (swell s : ℝ) * d ≤ j*m :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.2.2) m0)
  have h₃ : k*m ≤ j*m :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj.2.1) m0
  linarith [mul_le_mul_of_nonneg_left capm (Nat.cast_nonneg (α:=ℝ) j)]


lemma word_bound (n : ℕ) (hj : ready s k j) :
    (Fintype.card (Word n s k j) : ℝ) ≤ exp (2*j*n) := by
  let m := stride s ^ 2 * k
  have hm : (m:ℝ) ≤ j := by exact_mod_cast hj.1
  have hn : (n:ℝ) ≤ exp n := by linarith [add_one_le_exp (n:ℝ)]
  simp only [Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow, ← pow_add]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hn (m+j)).trans ?_
  rw [← exp_nat_mul,exp_le_exp,Nat.cast_add]
  gcongr
  linarith


lemma mark_ink_mul (i : Key g) (a : K) (x : Tape g K) :
    mark i (ink a * x) = a * mark i x := by
  rcases i with ⟨i,j⟩
  simp [ink,mark_pair]


lemma sum_cost {f : Word n s k j → Tape g K} {w : Word n s k j → K}
    (hf : ∀ t, Gauge v (6*m) (f t) (7*(j*m))) (hw : ∀ t, v.abs (w t) ≤ exp (j*m))
    (hj : ready s k j) (hm : (n+10)*cap v ≤ m) (a : Idx g j) (b : ℕ) :
    v.abs (∑ t, w t * mark (a.val,b) (f t)) ≤ exp (((j:ℝ)+b)*(16*m)) := by
  simp only [← mark_ink_mul, ← map_sum]
  have g := Gauge.sum (t := Finset.univ)
    (fun t _ => (Gauge.const (hw t)).mul (hf t)) (by rw [Finset.card_univ]; exact word_bound n hj)
  refine (g.bound_mark _).trans (exp_le_exp.mpr ?_)
  simp only [wt,Nat.cast_add]
  have da : (a.val.degree : ℝ) ≤ j := by exact_mod_cast a.property.le
  have m0 := (cap_nonneg _).trans (cap_le n hm)
  have : (n:ℝ) * cap v ≤ m := by linarith [cap_nonneg v]
  linarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α:=ℝ) j),
    mul_le_mul_of_nonneg_left da m0, mul_nonneg (Nat.cast_nonneg b) m0]


lemma coords_frame {z : M.G.pt i} (hb : M.Frame B z) :
    ∃ a, M.Coords z a ∧ B ⬝ᵥ a = 1 := by
  obtain ⟨a,ha,u⟩ := hb
  refine ⟨_, ha.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero u.ne_zero)), ?_⟩
  rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ u.ne_zero]


lemma frugal_of_coords {z : M.G.pt i} {a : Fin n → K}
    (ha : M.Coords z a) (hb : B ⬝ᵥ a = 1) (h : ∀ j, v.abs (a j) ≤ exp q) :
    Frugal M v B z q := by
  intro a' ha' norm
  obtain ⟨j,hj⟩ := norm.max
  obtain ⟨c,_,rfl⟩ := ha'.assoc ha
  rw [dotProduct_smul, smul_eq_mul] at hb
  rw [← isUnit_iff_ne_zero]
  refine ⟨IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hb), ?_⟩
  rw [inv_eq_of_mul_eq_one_left hb]
  have := h j
  rwa [Pi.smul_apply,smul_eq_mul,map_mul,hj,mul_one] at this


lemma finite_cost (F : Set K) (hF : F.Finite) :
    ∃ h : Tariff K, 0 ≤ h ∧ ∀ x ∈ F, ∀ v, v.abs x ≤ exp (h v) := by
  let h := ∑ x ∈ hF.toFinset, Tariff.logabs x ⊔ 0
  refine ⟨h,Finset.sum_nonneg fun _ _ => le_sup_right,?_⟩
  intro x hx v
  have le : Tariff.logabs x ≤ h :=
    le_sup_left.trans (Finset.single_le_sum (fun _ _ => le_sup_right)
      (hF.mem_toFinset.mpr hx))
  exact (Tariff.le_exp_logabs x v).trans (exp_le_exp.mpr (le v))


lemma amortize (F : Set K) (hF : F.Finite) :
    ∃ h : Tariff K, 0 ≤ h ∧ h.total ≤ 1 ∧
      ∀ᶠ j : ℕ in atTop, ∀ x ∈ F, ∀ v, v.abs x ≤ exp (j*h v) := by
  obtain ⟨a,ha,e⟩ := finite_cost F hF
  let t := a.total + 1
  have ht : 0 < t := add_pos_of_nonneg_of_pos (Tariff.total_nonneg ha) zero_lt_one
  refine ⟨t⁻¹ • a, ?_, ?_, ?_⟩
  · intro v
    exact mul_nonneg (inv_nonneg.mpr ht.le) (ha v)
  · rw [Tariff.total_smul, inv_mul_le_iff₀ ht,mul_one]
    exact le_add_of_nonneg_right zero_le_one
  · filter_upwards [eventually_ge_atTop ⌈t⌉₊] with j hj x hx v
    refine (e x hx v).trans (exp_le_exp.mpr ?_)
    rw [Finsupp.smul_apply,smul_eq_mul, ← mul_assoc]
    apply le_mul_of_one_le_left (ha v)
    rwa [← div_eq_mul_inv, le_div_iff₀ ht,one_mul, ← Nat.ceil_le]


lemma moderate_family {I : Type} [Finite I] (x : I → M.G.pt (tapeBase g i))
    (r : Tariff K) (hr : ∀ v, (n+10)*cap v ≤ r v)
    (hx : ∀ z v, Holds M v (r v) (x z))
    (L B : Fin n → K) (hb : ∀ z, SafeForm B (M.ps (start M (x z)))) :
    ∃ h : Tariff K, 0 ≤ h ∧ ∀ z v,
      Gauge v (h v) (M.ratio (ink ∘ L) (ink ∘ B) (x z)) (h v) := by
  have f (z) : M.Frame B (start M (x z)) := by
    obtain ⟨a,ha⟩ := M.exists_coords (start M (x z))
    exact ⟨a,ha,isUnit_iff_ne_zero.mpr (hb z a ha.ps)⟩
  choose a ha e using fun z => coords_frame (f z)
  obtain ⟨c,hc,g⟩ := finite_cost _ (((Set.finite_range L).union
    (Set.finite_range B)).union (Set.finite_range (Function.uncurry a)))
  have rn v := (cap_nonneg _).trans (cap_le n (hr v))
  refine ⟨(6:ℝ) • (r+c), fun v => mul_nonneg (by norm_num) (add_nonneg (rn v) (hc v)),?_⟩
  intro z v
  have h₁ : r v ≤ r v + c v := le_add_of_nonneg_right (hc v)
  have h₂ := exp_le_exp.mpr (le_add_of_nonneg_left (a := c v) (rn v))
  refine ratio_cost ((hx z v).shrink h₁) (frugal_of_coords (ha z) (e z) ?_)
    ?_ ?_ ((hr v).trans h₁)
  · exact fun j => (g _ (.inr ⟨(z,j),rfl⟩) v).trans h₂
  · exact fun j => (g _ (.inl (.inl ⟨j,rfl⟩)) v).trans h₂
  · exact fun j => (g _ (.inl (.inr ⟨j,rfl⟩)) v).trans h₂


variable {P : M.Pins g} {I menu : Type}
    {H : Grid M i s I menu} {u : Visit M i} {δ : ℝ}


structure Receipt (P : M.Pins g) (H : Grid M i s I menu) (u : Visit M i) (δ : ℝ)
    (r : Tariff K) : Prop where
  large (v : _) : (n+10)*cap v ≤ r v
  arch (v : _) : -Real.log δ ≤ r (.infinite v)
  holds (t : _) (v : _) : Holds M v (r v) (run P u (H.site t))
  frugal (t : _) (v : _) : Frugal M v H.b (stride s • (H.site t + u.center)) (r v)
  prem (v : _) : ∃ d, Premium M g i v d ∧ d ≤ r v ∧ s*d ≤ r v

variable {r₁ r₂ : Tariff K}


lemma Receipt.nn (h : Receipt P H u δ r₁) : 0 ≤ r₁ :=
  fun v => (cap_nonneg v).trans (cap_le n (h.large v))


lemma Receipt.mono (h : Receipt P H u δ r₁) (le : r₁ ≤ r₂) : Receipt P H u δ r₂ where
  large v := (h.large v).trans (le v)
  arch v := (h.arch v).trans (le _)
  holds t v := (h.holds t v).shrink (le v)
  frugal t v := (h.frugal t v).mono (le v)
  prem v := by obtain ⟨d,p,a,b⟩ := h.prem v; exact ⟨d,p,a.trans (le v),b.trans (le v)⟩


lemma Receipt.prices [Finite I] (h : Receipt P H u δ r₁) (hδ : 0 < δ) (F : Set K)
    (small : ∀ᶠ j : ℕ in atTop, ∀ x ∈ F, ∀ v, v.abs x ≤ exp (j*r₁ v)) :
    P.Prices H u δ k F ((16:ℝ) • r₁) where
  ink := by
    filter_upwards [small,eventually_ready s k] with j hs hj d hd t a b v
    obtain ⟨_,p,c,c'⟩ := h.prem v
    have fr := h.frugal t v
    rw [← start_run P] at fr
    exact sum_cost
      (column_cost (h.holds t v) p c c' fr
        (fun _ => (H.norm v _).trans (one_le_exp (h.nn v))) (h.large v) hj)
      (fun w => hs _ (hd w) v) hj (h.large v) a b
  sharp t v L B hL hB hS m a b := by
    rw [← start_run P] at hS
    have g := sharp_cost (h.holds t (.infinite v)) hL hB hδ
      (by simpa [cap] using h.large (.infinite v)) (h.arch v) hS
    refine ((g.pow m).bound_mark (a,b)).trans (exp_le_exp.mpr ?_)
    simp only [wt,Nat.cast_add,Finsupp.smul_apply,smul_eq_mul]
    have : 0 ≤ r₁ (.infinite v) := h.nn _
    linarith [mul_nonneg (add_nonneg (Nat.cast_nonneg a.degree) (Nat.cast_nonneg b)) this]
  moderate L B safe := by
    obtain ⟨r,r0,g⟩ := moderate_family _ _ h.large h.holds L B (by
      intro t
      rw [start_run]
      exact safe t)
    refine ⟨r,r0,fun t m a b v => ?_⟩
    refine (((g t v).pow m).bound_mark (a,b)).trans ?_
    simp only [wt,Nat.cast_add]; exact le_of_eq (by ring_nf)


lemma Receipt.charge [Finite I] (h : Receipt P H u δ r₁) (hδ : 0 < δ)
    (k : ℕ) (F : Set K) (hF : F.Finite) :
    ∃ r : Tariff K, 0 ≤ r ∧ r.total ≤ 16*(r₁.total + 1) ∧ P.Prices H u δ k F r := by
  obtain ⟨a,ha,c,e⟩ := amortize F hF
  have h' := h.mono (le_add_of_nonneg_right ha)
  refine ⟨_,fun v => ?_,?_,h'.prices hδ F ?_⟩
  · exact mul_nonneg (by norm_num) (h'.nn v)
  · rw [Tariff.total_smul,Tariff.total_add]; linarith
  · have le : a ≤ r₁+a := le_add_of_nonneg_left h.nn
    exact e.mono fun _ he x hx v => (he x hx v).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le v) (by positivity)))

end Tape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
