module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Steady
public import Mathlib.Tactic.ScopedNS

/-!
# Temporal frames

Construction of a regular family of tetrads. We use ordinary
Gram-Schmidt on covectors, starting with time. A key point is that
all normalizations are also legitimate along analytic arcs: healthy
metrics ensure the divisors stay at price exactly zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

variable [Zoom]

/-- Inverse metric pairing on covectors. -/
def pair (g : KMat 4 4) (p q : KV 4) : K := p ⬝ᵥ (g⁻¹ *ᵥ q)

/-- Time readout. -/
def energy (g : KMat 4 4) (p : KV 4) : K := -pair g p (temp g)

section
variable (g : KMat 4 4) (p q r : KV 4) (a : K)

theorem pair_self : pair g p p = quadForm g p := rfl

theorem pair_add_left : pair g (p+q) r = pair g p r + pair g q r := add_dotProduct ..

theorem pair_add_right : pair g p (q+r) = pair g p q + pair g p r := by
  rw [pair, Matrix.mulVec_add, dotProduct_add]; rfl

theorem pair_sub_left : pair g (p-q) r = pair g p r - pair g q r := sub_dotProduct ..

theorem pair_sub_right : pair g p (q-r) = pair g p q - pair g p r := by
  rw [pair, Matrix.mulVec_sub, dotProduct_sub]; rfl

theorem pair_smul_left : pair g (a • p) q = a * pair g p q := smul_dotProduct ..

theorem pair_smul_right : pair g p (a • q) = a * pair g p q := by
  rw [pair, Matrix.mulVec_smul, dotProduct_smul]; rfl

theorem pair_sum_left {ι : Type} (s : Finset ι) (f : ι → KV 4) :
    pair g (∑ i ∈ s, f i) p = ∑ i ∈ s, pair g (f i) p := sum_dotProduct ..

theorem pair_single (i j : Fin 4) :
    pair g (Pi.single i 1) (Pi.single j 1) = g⁻¹ i j := by
  simp [pair]

end

section
variable {g : KMat 4 4} {p : KV 4}

theorem pair_symm (hg : Healthy g) (p q : KV 4) : pair g p q = pair g q p := by
  conv_lhs => rw [pair, Matrix.dotProduct_mulVec, ← hg.symm.inv.eq,
    Matrix.vecMul_transpose, dotProduct_comm]
  rfl

/-- Square root of the absolute temporal coefficient. -/
def rootTime (g : KMat 4 4) : K := K.sqrt (-g⁻¹ 0 0)

theorem rootTime_pos (hg : Healthy g) : 0 < rootTime g := K.sqrt_pos.mpr (neg_pos.mpr hg.time_neg)

theorem rootTime_exact (hg : Healthy g) : ExactPrice 0 (rootTime g) := by
  simpa only [rootTime, zero_div] using
    (ExactPrice.mk (hg.inv_price.entry 0 0) hg.time_low).neg.sqrt (neg_nonneg.mpr hg.time_neg.le)

theorem rootTime_sq (hg : Healthy g) : rootTime g ^ 2 = -g⁻¹ 0 0 :=
  K.sq_sqrt (neg_nonneg.mpr hg.time_neg.le)

theorem temp_zero : temp g 0 = -(rootTime g)⁻¹ := rfl
theorem temp_sp : ksp (temp g) = 0 := ksp_ktx ..

theorem ktx_basis : (ktx 1 0 : KV 4) = Pi.single 0 1 := by
  funext i
  cases i using Fin.cases <;> simp

theorem temp_basis : temp g = (-(rootTime g)⁻¹) • Pi.single 0 1 := by
  rw [← ktx_basis, ← ktx_smul, smul_zero, mul_one]
  rfl

theorem pair_temp_self (hg : Healthy g) : pair g (temp g) (temp g) = -1 := by
  rw [temp_basis, pair_smul_left, pair_smul_right, pair_single]
  rw [← neg_neg (g⁻¹ 0 0), ← rootTime_sq hg]
  have h := (rootTime_pos hg).ne'
  field_simp

theorem pair_spatial_low (hg : Healthy g) (h0 : pair g p (temp g) = 0)
    (hl : Low 0 (ksp p)) : 0 < pair g p p ∧ Low 0 (pair g p p) := by
  let a := p 0 * rootTime g
  have e : ktx 0 (ksp p) = p + a • temp g := by
    apply ktx_ext
    · simp only [a, ktx_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, temp_zero,
        mul_neg, mul_assoc, mul_inv_cancel₀ (rootTime_pos hg).ne', mul_one, add_neg_cancel]
    rw [ksp_ktx, ksp_add, ksp_smul, temp_sp, smul_zero, add_zero]
  have hsp : 0 < quadForm g (ktx 0 (ksp p)) := hg.spatial_pos _ hl.ne_zero
  have hle : quadForm g (ktx 0 (ksp p)) ≤ pair g p p := by
    rw [e, ← pair_self, pair_add_left, pair_smul_left, pair_add_right, pair_add_right,
      pair_smul_right, pair_smul_right, h0, pair_symm hg (temp g) p, h0, pair_temp_self hg]
    simpa [sq] using sq_nonneg a
  refine ⟨hsp.trans_le hle, (hg.spatial_low _ hl).of_abs_le ?_⟩
  exact (abs_of_pos hsp).le.trans (hle.trans (le_abs_self _))

end

/-! ## Gram-Schmidt -/

/-- Test family used for the construction. -/
def frames : Trials (KMat 4 4) := Trials.all {m | Healthy m}

section Regularity

theorem steady_metric : Steady frames 0 (fun m => m) :=
  ⟨fun h => Healthy.price h, fun h => h.1, .id⟩

variable [ArcTheory]

theorem steady_inverse : Steady frames 0 (fun m => m⁻¹) :=
  steady_metric.invMat0 fun _ h => Healthy.det_low h

theorem steady_pair {p q : KMat 4 4 → KV 4} (hp : Steady frames 0 p) (hq : Steady frames 0 q) :
    Steady frames 0 (fun m => pair m (p m) (q m)) :=
  hp.dot0 (steady_inverse.mulVec0 hq)

variable [ElemTheory]

theorem steady_rootTime : Steady frames 0 rootTime :=
  (steady_inverse.entry 0 0).neg.sqrt0 fun _ h => (Healthy.time_low h).neg

theorem steady_temp : Steady frames 0 temp :=
  (steady_rootTime.inv0 fun _ h => (rootTime_exact h).low).neg.ktx .zero

end Regularity

end
end

noncomputable section
section
open ZoomCalc
open scoped Matrix
variable [Zoom]

private abbrev Col := KMat 4 4 → KV 4
private abbrev Cols := Fin 3 → Col

section Ortho

private structure Spatial (s : Finset (Fin 3)) (p : Col) : Prop where
  steady : Steady frames 0 p
  time {g} : Healthy g → pair g (p g) (temp g) = 0
  supp {g : KMat 4 4} {k : Fin 3} : Healthy g → k ∉ s → p g k.succ = 0

private structure Ortho (s : Finset (Fin 3)) (v : Cols) : Prop where
  spatial {i} : i ∈ s → Spatial s (v i)
  pairwise {i j : Fin 3} {g : KMat 4 4} : i ∈ s → j ∈ s → Healthy g →
    pair g (v i g) (v j g) = if i = j then 1 else 0

variable {s : Finset (Fin 3)} {v : Cols} [ArcTheory] [ElemTheory]

private theorem make_spatial (hv : Ortho s v) (i : Fin 3) (hi : i ∉ s) :
    ∃ p, Spatial (insert i s) p ∧
      (∀ g, Healthy g → p g i.succ = 1) ∧
      ∀ j ∈ s, ∀ g, Healthy g → pair g (p g) (v j g) = 0 := by
  let e : KV 4 := Pi.single i.succ 1
  let p g := e + pair g e (temp g) • temp g -
    ∑ j ∈ s, pair g e (v j g) • v j g
  have p_succ {k g} (hk : k ∉ s) (hg : Healthy g) : p g k.succ = e k.succ := by
    simp only [p, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, temp,
      ktx_succ, Pi.zero_apply, smul_zero, add_zero]
    rw [Finset.sum_eq_zero, sub_zero]
    intro j hj
    rw [(hv.spatial hj).supp hg hk, smul_zero]
  refine ⟨p, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have he : Steady frames 0 (fun _ => e) := by
      refine .const (price_pi_iff.mpr fun k => ?_)
      rw [show e k = _ from Pi.single_apply ..]
      split
      · exact .one
      · exact .zero
    exact (he.add ((steady_pair he steady_temp).smul0 steady_temp)).sub
      (.sum fun j hj =>
        (steady_pair he (hv.spatial hj).steady).smul0 (hv.spatial hj).steady)
  · intro g hg
    dsimp only [p]
    rw [pair_sub_left, pair_add_left, pair_smul_left, pair_temp_self hg, pair_sum_left,
      Finset.sum_eq_zero, mul_neg_one, add_neg_cancel, sub_zero]
    intro j hj
    rw [pair_smul_left, (hv.spatial hj).time hg, mul_zero]
  · intro g k hg hk
    simp only [Finset.mem_insert, not_or] at hk
    rw [p_succ hk.2 hg]
    simp [e, hk.1]
  · intro g hg
    rw [p_succ hi hg]
    exact Pi.single_eq_same ..
  intro j hj g hg
  dsimp only [p]
  rw [pair_sub_left, pair_add_left, pair_smul_left, pair_sum_left, pair_symm hg (temp g),
    (hv.spatial hj).time hg, mul_zero, add_zero, Finset.sum_eq_single_of_mem j hj]
  · rw [pair_smul_left, hv.pairwise hj hj hg, ite_eq_left rfl, mul_one, sub_self]
  intro k hk hkj
  rw [pair_smul_left, hv.pairwise hk hj hg, ite_eq_right hkj, mul_zero]

private theorem make_unit (hv : Ortho s v) (i : Fin 3) (hi : i ∉ s) :
    ∃ p, Spatial (insert i s) p ∧
      (∀ g, Healthy g → pair g (p g) (p g) = 1) ∧
      ∀ j ∈ s, ∀ g, Healthy g → pair g (p g) (v j g) = 0 := by
  obtain ⟨p, hp, hpi, hpv⟩ := make_spatial hv i hi
  let q g := pair g (p g) (p g)
  have hq : Steady frames 0 q := steady_pair hp.steady hp.steady
  have hq₀ {g} (hg : Healthy g) : 0 < q g ∧ Low 0 (q g) := by
    apply pair_spatial_low hg (hp.time hg)
    intro h
    have : High 0 (p g i.succ) := h.apply i
    rw [hpi _ hg] at this
    exact ExactPrice.one.low this
  have ht := hq.sqrt0 (fun _ hg => (hq₀ hg).2)
  have hinv := ht.inv0 (fun _ hg => by
    simpa only [zero_div] using (hq₀ hg).2.sqrt (hq₀ hg).1.le)
  refine ⟨_, ⟨hinv.smul0 hp.steady, ?_, ?_⟩, ?_, ?_⟩
  · intro g hg
    rw [pair_smul_left, hp.time hg, mul_zero]
  · intro g k hg hk
    rw [Pi.smul_apply, hp.supp hg hk, smul_zero]
  · intro g hg
    rw [pair_smul_left, pair_smul_right, ← mul_assoc, ← sq, inv_pow, K.sq_sqrt (hq₀ hg).1.le]
    exact inv_mul_cancel₀ (hq₀ hg).1.ne'
  intro j hj g hg
  rw [pair_smul_left, hpv _ hj _ hg, mul_zero]

private theorem make_ortho (s : Finset (Fin 3)) : ∃ v, Ortho s v := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ⟨?_, ?_⟩⟩ <;> simp
  | insert i s hi ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨p, hp, hp1, hpv⟩ := make_unit hv i hi
    refine ⟨fun j => if j = i then p else v j, ⟨?_, ?_⟩⟩
    · intro j hj
      split
      · exact hp
      · rename_i hji
        have hj₀ := hv.spatial ((Finset.mem_insert.mp hj).resolve_left hji)
        exact ⟨hj₀.steady, hj₀.time, fun hg hk =>
          hj₀.supp hg (fun h => hk (Finset.mem_insert_of_mem h))⟩
    intro j k g hj hk hg
    by_cases hji : j = i
    · subst j
      by_cases hki : k = i
      · simpa [hki] using hp1 g hg
      simpa [hki, Ne.symm hki] using
        hpv k ((Finset.mem_insert.mp hk).resolve_left hki) _ hg
    have hj₀ := (Finset.mem_insert.mp hj).resolve_left hji
    by_cases hki : k = i
    · subst k
      rw [pair_symm hg]
      simpa [hji] using hpv _ hj₀ _ hg
    simpa [hji, hki] using
      hv.pairwise hj₀ ((Finset.mem_insert.mp hk).resolve_left hki) hg

end Ortho

private theorem make_tetrad {g F : KMat 4 4} (hg : Healthy g)
    (e : Fᵀ * g⁻¹ * F = keta 4)
    (htime : F *ᵥ ktx 1 0 = temp g)
    (hp : Price 0 F) : Tetrad g F := by
  let L := keta 4 * (Fᵀ * g⁻¹)
  have hL : L * F = 1 := by rw [show L = _ from rfl, Matrix.mul_assoc, e, keta_mul_self]
  have hL₀ : Price 0 L := by
    have hft : Price 0 Fᵀ := price_matrix_iff.mpr fun i j => hp.entry j i
    have hk : Price 0 (keta 4) := by
      refine price_matrix_iff.mpr fun i j => ?_
      rw [keta, Matrix.diagonal_apply]
      split
      · split
        · exact Price.one.neg
        · exact .one
      · exact .zero
    simpa only [add_zero] using hk.matMul (hft.matMul hg.inv_price)
  refine ⟨hg, e, htime, hp, (Matrix.inv_eq_left_inv hL).symm ▸ hL₀, ?_⟩
  intro h
  have hdet := h.mul_price (detPrice0 hL₀)
  rw [mul_comm, ← Matrix.det_mul, hL, Matrix.det_one, add_zero] at hdet
  exact ExactPrice.one.low hdet

omit [Zoom] in
public theorem provideFrame [ArcTheory] [ElemTheory] : FrameTheory := by
  constructor
  intro
  obtain ⟨v, hv⟩ := make_ortho Finset.univ
  let w : Fin 4 → Col := Fin.cons temp v
  have hw₀ : w 0 = temp := rfl
  have hwₛ (i : Fin 3) : w i.succ = v i := Fin.cons_succ ..

  have hw (i : Fin 4) : Steady frames 0 (w i) := by
    cases i using Fin.cases with
    | zero => rw [hw₀]; exact steady_temp
    | succ i => rw [hwₛ]; exact (hv.spatial (Finset.mem_univ i)).steady
  let F (g : KMat 4 4) := Matrix.of fun i j => w j g i
  have hF : Steady frames 0 F := .matrix fun i j => (hw j).apply i
  refine ⟨F, ?_, hF.hol, hF.lifts⟩
  intro g hg
  refine make_tetrad hg ?_ ?_ (hF.price hg)
  · rw [Matrix.mul_assoc]
    ext i j
    change pair g (w i g) (w j g) = keta 4 i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simpa [hw₀, keta] using pair_temp_self hg
    · rename_i j
      rw [pair_symm hg]
      simpa [hw₀, hwₛ, keta, Ne.symm j.succ_ne_zero] using (hv.spatial (Finset.mem_univ j)).time hg
    · rename_i i
      simpa [hw₀, hwₛ, keta] using (hv.spatial (Finset.mem_univ i)).time hg
    · rename_i i j
      simpa [hwₛ, keta, Matrix.diagonal_apply] using
        hv.pairwise (Finset.mem_univ i) (Finset.mem_univ j) hg
  rw [ktx_basis, Matrix.mulVec_single_one]
  exact congrFun hw₀ g

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Tone.provideFrame

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone
