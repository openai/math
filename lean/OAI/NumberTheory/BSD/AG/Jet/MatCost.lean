module

public import OAI.NumberTheory.BSD.AG.Jet.MatDefs
public import OAI.NumberTheory.BSD.C07.Horiz.LogBall

import OAI.NumberTheory.BSD.AG.Jet.Patch
import OAI.NumberTheory.BSD.AG.Metric.Unary

/-!
# Building the jet matrix: the arithmetic step

We reduce the matrix to leading-coefficient bounds on actual
sections. The basis bounds and height average then pay for the
adelic charges. Use `Patch` to finish.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.AG.Jet

open RankCircuits RankCircuits.EC ShaFiniteness Real
open Filter Topology

/-- Input from geometry for the patching step, for a single site. -/
public structure Leading (E : Geo) (F : Amb) (P : Pt)
    (n : ℕ) [NeZero n] (C : ℝ) where
  term (d : ℕ) : Sects E 1 n →ₗ[ℂ] ℂ
  mem (d : ℕ) (i : Fin n) : term d (unaryBasis E n i) ∈ F
  flag (k : ℕ) (s : Sects E 1 n) :
    k ≤ unaryOrder E n P s ↔ ∀ d < k, term d s = 0
  bound (w : World) (d : ℕ) (hd : d ≤ n) (s : Sects E 1 n)
      (hs : d ≤ unaryOrder E n P s) :
    w.v (term d s) * green E w P ^ n ≤
      w.loss (exp (C * logBall n d)) * supS E n w s
  attain (j : ℕ) (hj : j < n) :
    ∃ s : Sects E 1 n,
      unaryOrder E n P s = j ∨ (j+1 = n ∧ unaryOrder E n P s = n)

namespace Leading
variable {E : Geo} {F : Amb} {P : Pt} {n : ℕ} [NeZero n] {C : ℝ}
variable (L : Leading E F P n C)

private theorem depth (j : Fin n) :
    ∃ d, (d = j.val ∨ (j.val + 1 = n ∧ d = n)) ∧
      (∀ s : Sects E 1 n, d ≤ unaryOrder E n P s ↔ j.val ≤ unaryOrder E n P s) ∧
      ∃ s : Sects E 1 n, d ≤ unaryOrder E n P s ∧ L.term d s ≠ 0 := by
  have witness (d : ℕ) (s : Sects E 1 n) (hs : unaryOrder E n P s = d) :
      ∃ s : Sects E 1 n, d ≤ unaryOrder E n P s ∧ L.term d s ≠ 0 := by
    refine ⟨s, hs.ge, fun hz => ?_⟩
    have hd := (L.flag (d+1) s).mpr (fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
      · exact (L.flag d s).mp hs.ge i h
      · exact hz)
    rw [hs] at hd
    norm_cast at hd
    omega
  by_cases h : ∃ s : Sects E 1 n, unaryOrder E n P s = j.val
  · obtain ⟨s,hs⟩ := h
    exact ⟨_, .inl rfl, fun _ => Iff.rfl, witness _ s hs⟩
  push Not at h
  obtain ⟨s,hs⟩ := L.attain j j.2
  obtain ⟨hn,hs⟩ := hs.resolve_left (h s)
  refine ⟨n, .inr ⟨hn, rfl⟩, fun t => ?_, witness n s hs⟩
  have he : (n : ℕ∞) = ↑j.val + 1 := by exact_mod_cast hn.symm
  rw [he, ENat.add_one_le_iff (by simp), lt_iff_le_and_ne, and_iff_left (h t).symm]

private def d (j : Fin n) : ℕ := (L.depth j).choose

private theorem d_small (j : Fin n) : L.d j ≤ n := by
  unfold d
  rcases (L.depth j).choose_spec.1 with h|⟨_,h⟩ <;> rw [h]
  exact j.isLt.le

private theorem cost (j : Fin n) :
    logBall n (L.d j) ≤ logBall n j.val + 1 := by
  rcases (L.depth j).choose_spec.1 with h|⟨hn,h⟩
  · rw [d,h]; exact le_add_of_nonneg_right zero_le_one
  · rw [d,h,logBall_self]
    have he : (n:ℝ) = (j.val:ℝ) + 1 := by exact_mod_cast hn.symm
    exact he.le.trans (add_le_add (le_logBall (by positivity) (by linarith)) le_rfl)

private theorem short (k : ℕ) (hk : k < n) (s : Sects E 1 n) :
    k ≤ unaryOrder E n P s ↔ ∀ j : Fin n, j.val < k → L.term (L.d j) s = 0 := by
  have he (j : Fin n) (hj : j.val < k) : L.d j = j.val :=
    (L.depth j).choose_spec.1.resolve_right (by omega)
  rw [L.flag]
  constructor
  · exact fun h j hj => (he j hj).symm ▸ h _ hj
  · intro h i hi
    let j : Fin n := ⟨i, by omega⟩
    simpa only [he j hi] using h j hi

/-! ## Row restrictions and projection descent -/

-- Avoid expensive search paths trying ℂ-actions on every F-module.
attribute [-instance]
  IntermediateField.instSMulSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem

private def l (j : Fin n) : (Fin n → F) →ₗ[F] F :=
  ∑ i, (⟨_, L.mem (L.d j) i⟩ : F) • LinearMap.proj i

private theorem l_apply (j : Fin n) (x : Fin n → F) :
    ↑(L.l j x) = L.term (L.d j) (∑ i, (x i : ℂ) • unaryBasis E n i) := by
  simp [l, LinearMap.sum_apply, mul_comm]

private theorem map_term (j : Fin n) (x : Fin n → ℂ) (φ : Module.Dual F ℂ) :
    φ (L.term (L.d j) (∑ i, x i • unaryBasis E n i)) = L.l j (fun i => φ (x i)) := by
  rw [map_sum, map_sum, l, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  exact φ.map_smul (⟨_, L.mem (L.d j) i⟩ : F) _

private def W (k : ℕ) : Submodule F (Fin n → F) :=
  ⨅ j : Fin n, ⨅ _ : j.val < k, (L.l j).ker

private theorem mem_W {k : ℕ} {x : Fin n → F} :
    x ∈ L.W k ↔ ∀ j : Fin n, j.val < k → L.l j x = 0 := by
  simp [W]

private theorem W_zero : L.W 0 = ⊤ := by simp [W]

private theorem W_succ (j : Fin n) :
    L.W (j.val + 1) = L.W j.val ⊓ (L.l j).ker := by
  ext
  rw [mem_W, Submodule.mem_inf, mem_W, LinearMap.mem_ker]
  simp only [Nat.lt_succ_iff_lt_or_eq, Fin.val_inj, or_imp, forall_and, forall_eq]

private theorem dual_test (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (x : V) : (∀ φ : Module.Dual K V, φ x = 0) ↔ x = 0 :=
  Module.forall_dual_apply_eq_zero_iff K x

private theorem descent (k : ℕ) (hk : k < n) (x : Fin n → ℂ) :
    k ≤ unaryOrder E n P (∑ i, x i • unaryBasis E n i : Sects E 1 n) ↔
      ∀ φ : Module.Dual F ℂ, (fun i => φ (x i)) ∈ L.W k := by
  rw [L.short k hk]
  simp only [mem_W, ← L.map_term]
  constructor
  · intro h φ j hj
    rw [h j hj, map_zero]
  · intro h j hj
    exact (dual_test F _).mp fun φ => h φ j hj

private theorem nonzero (j : Fin n) : ∃ x ∈ L.W j.val, L.l j x ≠ 0 := by
  obtain ⟨s, hs, h⟩ := (L.depth j).choose_spec.2.2
  change L.term (L.d j) s ≠ 0 at h
  rw [ne_eq, ← dual_test F] at h
  push Not at h
  obtain ⟨φ,h⟩ := h
  have hjs := ((L.depth j).choose_spec.2.1 s).mp hs
  let x : Fin n → ℂ := (unaryBasis E n).repr s
  rw [← (unaryBasis E n).sum_repr s] at hjs h
  exact ⟨_, (L.descent _ j.2 x).mp hjs φ, (L.map_term j x φ) ▸ h⟩

private theorem order_l (j : Fin n) {x : Fin n → F} (hx : x ∈ L.W j.val) :
    L.d j ≤ unaryOrder E n P
      (∑ i, (x i : ℂ) • unaryBasis E n i : Sects E 1 n) := by
  apply ((L.depth j).choose_spec.2.1 _).mpr
  rw [L.short _ j.2]
  intro i hi
  rw [← L.l_apply, (L.mem_W.mp hx) i hi]
  rfl

private theorem transfer (M : Matrix (Fin n) (Fin n) F)
    (k : ℕ) (hk : k < n)
    (hM : ∀ x, x ∈ L.W k ↔ ∀ j : Fin n, j.val < k → M.mulVec x j = 0)
    (x : Fin n → ℂ) :
    (∀ j : Fin n, j.val < k → (M.map F.val).mulVec x j = 0) ↔
      k ≤ unaryOrder E n P (∑ i, x i • unaryBasis E n i : Sects E 1 n) := by
  have he (φ : Module.Dual F ℂ) (j) :
      φ ((M.map F.val).mulVec x j) = M.mulVec (fun i => φ (x i)) j := by
    rw [Matrix.mulVec, dotProduct, map_sum]
    exact Finset.sum_congr rfl fun i _ => φ.map_smul (M j i) _
  rw [L.descent k hk]
  simp only [hM, ← he]
  constructor
  · intro h φ j hj
    rw [h j hj, map_zero]
  · intro h j hj
    exact (dual_test F _).mp fun φ => h φ j hj

/-! ## Bounds -/

variable [UnaryBasisAPI]

private theorem basis_bound (w : World) (x : Fin n → ℂ) (hx : ∀ i, w.v (x i) ≤ 1) :
    supS E n w (∑ i, x i • unaryBasis E n i : Sects E 1 n) ≤
      w.loss n * w.loss (exp (unaryErr E n)) := by
  have h0 : 0 ≤ w.loss (exp (unaryErr E n)) := by cases w <;> simp [(exp_pos _).le]
  have hb (i : Fin n) : supS E n w (unaryBasis E n i) ≤ w.loss (exp (unaryErr E n)) := by
    cases w
    · exact UnaryBasisAPI.arch ..
    · exact UnaryBasisAPI.fin ..
  apply le_trans (supS_comb_le_loss w Finset.univ (unaryBasis E n) x h0 (fun i _ =>
    (mul_le_of_le_one_left (supS_nonneg ..) (hx i)).trans (hb i)))
  simp

private def limitLog (j : Fin n) : ℝ :=
  C * logBall n (L.d j) + (log n + unaryErr E n)

private theorem bound_world (w : World) (j : Fin n) {x : Fin n → F}
    (hx : x ∈ L.W j.val) (hb : ∀ i, w.v (x i) ≤ 1) :
    w.v (L.l j x) * green E w P ^ n ≤ exp (winf (L.limitLog j) w) := by
  rw [L.l_apply]
  apply (L.bound w (L.d j) (L.d_small j) _ (L.order_l j hx)).trans
  apply (mul_le_mul_of_nonneg_left (basis_bound w _ hb)
    (by cases w <;> simp [(exp_pos _).le])).trans
  cases w
  · change _ ≤ exp (L.limitLog j)
    rw [limitLog, exp_add, exp_add, exp_log (by exact_mod_cast Nat.pos_of_neZero n)]
    exact le_rfl
  · change _ ≤ exp 0
    simp

variable [NumberField F]

private theorem charge (hP : P ∈ Defined E F) (j : Fin n) :
    Patch.Charge (L.W j.val) (L.l j) (n * height E P + L.limitLog j) := by
  refine ⟨L.nonzero j, ?_⟩
  intro b hb
  let f (w) := b (place F w)
  let g (w) := winf (L.limitLog j) w - n * log (green E w P)
  have hf : WFinite f := WFinite.place b.cofinite
  have hg : WFinite g :=
    (.sub (.winf _) ((WFinite.log_green (Defined.algebraic F hP)).const_mul _))
  rw [Divisor.deg_def, ← asum_spec F _ b.cofinite]
  change asum f ≤ _
  have he : asum g = n * height E P + L.limitLog j := by
    unfold g
    rw [asum_sub, asum_winf, asum_const_mul, height]
    ring
  rw [← he]
  apply asum_mono hf hg
  intro w
  obtain ⟨x,hx,hb,he⟩ := hb (place F w)
  simp only [place_abs] at hb he
  unfold f g
  rw [le_sub_iff_add_le, ← exp_le_exp, exp_add, exp_nat_mul, exp_log (green_pos ..), ← he]
  exact L.bound_world w j hx hb

end Leading

/-! ## Error and matrix construction -/

open scoped Classical in
private def fixed (F : Amb) (p : Nat.Primes) : ℝ :=
  if _h : NumberField F then |adelicCost F + log p.val| else 0

private def error (C : ℝ) (E : Geo) (F : Amb) (p : Nat.Primes) (n : ℕ) : ℝ :=
  (fixed F p + C) + ((log n + log n) + unaryErr E n)

variable [UnaryBasisAPI]

private theorem error_nonneg (C : ℝ) (hC : 0 ≤ C) (E : Geo) (F : Amb) (p : Nat.Primes)
    (n : ℕ) :
    0 ≤ error C E F p n := by
  have hf : 0 ≤ fixed F p := by unfold fixed; split; exact abs_nonneg _; exact le_rfl
  have hl : 0 ≤ log n := by
    cases n with
    | zero => simp
    | succ n => exact log_nonneg (by exact_mod_cast Nat.succ_pos n)
  exact add_nonneg (add_nonneg hf hC)
    (add_nonneg (add_nonneg hl hl) (UnaryBasisAPI.err_nonneg _ _))

private theorem error_lim (C : ℝ) (E : Geo) (F : Amb) (p : Nat.Primes) :
    Tendsto (fun n : ℕ => error C E F p n / n) atTop (𝓝 0) := by
  have hc : Tendsto (fun n : ℕ => (fixed F p + C) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  simpa only [error, add_div, add_zero] using hc.add ((hl.add hl).add (UnaryBasisAPI.err_lim E))

private theorem Leading.make {E : Geo} {F : Amb} [NumberField F] {P : Pt}
    {n : ℕ} [NeZero n] {C : ℝ} (L : Leading E F P n C)
    (hC : 0 ≤ C) (hP : P ∈ Defined E F) (p : Nat.Primes) :
    ∃ J, JetMatSpec E n F P p J C (error C E F p n) := by
  let B (j : Fin n) := n * height E P + C * logBall n j.val + error C E F p n
  let A (j : Fin n) := B j - log n
  have hf : adelicCost F + log p.val ≤ fixed F p := by
    rw [fixed, dite_eq_left ‹NumberField F›]
    exact le_abs_self _
  have hA (j : Fin n) (i) (hij : i ≤ j) :
      adelicCost F + log p.val + (n * height E P + L.limitLog i) ≤ A j := by
    have hmono : logBall n i.val ≤ logBall n j.val :=
      logBall_mono (by positivity) (by exact_mod_cast Fin.le_iff_val_le_val.mp hij)
        (by exact_mod_cast j.isLt.le)
    have hc := mul_le_mul_of_nonneg_left
      ((L.cost i).trans (add_le_add hmono le_rfl)) hC
    dsimp only [A,B,error,Leading.limitLog]
    linarith
  obtain ⟨M,hfin,harch,hdet,hflag⟩ :=
    Patch.matrix p L.W L.l _ A L.W_succ L.W_zero (L.charge hP) hA
  refine ⟨M.map F.val, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i
    exact (M j i).property
  · intro q e j i
    exact hfin q (e.toRingHom.comp F.val.toRingHom) j i
  · intro e
    rw [show (M.map F.val).det = F.val M.det from (F.val.toRingHom.map_det M).symm]
    exact hdet (e.toRingHom.comp F.val.toRingHom)
  · intro g j i
    refine (harch (g.toRingHom.comp F.val.toRingHom) j i).trans ?_
    rw [mul_assoc C]
    change _ ≤ exp (B j)
    rw [show B j = log n + A j by dsimp [A]; ring,
      exp_add, exp_log (by exact_mod_cast Nat.pos_of_neZero n)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt) (exp_pos _).le
  · intro k hk x
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      L.transfer M k hk (hflag k hk.le) x

public theorem jetMatAPI_of_leading
    (h : ∀ E : Geo, ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Amb) [NumberField F] (P : Pt),
      P ∈ Defined E F → ∀ (n : ℕ) [NeZero n], Nonempty (Leading E F P n C)) :
    JetMatAPI := by
  choose C hC h using h
  let err E := error (C E) E
  let prop E n F P p J :=
    ∀ [NeZero n], JetMatSpec E n F P p J (C E) (err E F p n)
  let mat E n F P p := Classical.epsilon (prop E n F P p)
  apply JetMatAPI.of_exists
  refine ⟨⟨mat, C, err⟩, hC, fun E => error_nonneg _ (hC E) E,
    fun E F _ p => error_lim _ E F p, ?_⟩
  intro E F _ P hP n _ p
  obtain ⟨L⟩ := h E F P hP n
  obtain ⟨J,hJ⟩ := L.make (hC E) hP p
  exact Classical.epsilon_spec (p := prop E n F P p) ⟨J, hJ⟩

end OAI.NumberTheory.BSD.AG.Jet
