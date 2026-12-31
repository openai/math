module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Unit normals

Projection onto any nondegenerate column space. For a spacelike hyperplane,
projecting a future timelike onto its orthogonal line preserves that property;
normalization gives a unit future normal. Linear algebra yields the full
decomposition, hence uniqueness. Smoothness via explicit formula,
naturality via uniqueness.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

variable {d n : ℕ}

namespace Mat

variable {g : Mat d} {A : Mat d n}

lemma proj_mm (h : (g.pull A).det ≠ 0) : (g.proj A).mm A = Mat.one n := by
  rw [proj, mm_assoc, mm_assoc]
  exact inv_mm_self h

lemma bil_proj (h : (g.pull A).det ≠ 0) (v : X n) (w : X d) :
    (g.pull A).bil v ((g.proj A).mv w) = g.bil (A.mv v) w := by
  rw [bil_eq_dot, proj, mm_mv, mv_inv_mv h, mm_mv, dot_tp_mv, bil_eq_dot, dotProduct_comm]

lemma proj_zero_iff (h : (g.pull A).det ≠ 0) (v : X d) :
    (g.proj A).mv v = 0 ↔ ∀ w, g.bil (A.mv w) v = 0 := by
  simp only [← bil_proj h]
  constructor
  · intro e w
    rw [e, bil_zero_right]
  intro e
  apply mv_injective h
  rw [mv_zero]
  funext i
  rw [← bil_axis_left, e]; rfl

lemma orth_proj (h : (g.pull A).det ≠ 0) (v : X d) (w : X n) :
    g.bil (A.mv w) (v - A.mv ((g.proj A).mv v)) = 0 := by
  rw [bil_sub_right, ← pull_bil, bil_proj h, sub_self]

lemma proj_reg (h : (g.pull A).det ≠ 0) :
    CAt ⊤ (fun p => Mat.proj p.1 p.2) (g, A) := by
  have hg : CAt ⊤ Prod.fst (g, A) := contDiffAt_fst
  have ha : CAt ⊤ Prod.snd (g, A) := contDiffAt_snd
  exact ((hg.pull ha).matInv h).mm (ha.tp.mm hg)

end Mat

open Mat

namespace Oriented

variable {g : Mat (n+1)} {τ : X (n+1)} {A : Mat (n+1) n}

private def raw (g : Mat (n+1)) (τ : X (n+1)) (A : Mat (n+1) n) : X (n+1) :=
  let u := -g.inv.mv τ
  u - A.mv ((g.proj A).mv u)

private lemma unit_eq :
    g.unitNormal τ A =
      (Real.sqrt (-g.bil (raw g τ A) (raw g τ A)))⁻¹ • raw g τ A := rfl

private lemma raw_time (h : Oriented g τ) (hp : (g.pull A).PosDef) :
    Timelike g τ (raw g τ A) := by
  let u := -g.inv.mv τ
  have neg : g.bil u (raw g τ A) < 0 := by
    change g.bil u (u - _) < 0
    rw [bil_sub_right, h.isMetric.symm.bil u (A.mv _), ← bil_proj hp.det]
    exact sub_neg.mpr (h.timelike_dual.1.trans_le (hp.nonneg _))
  constructor
  · change g.bil (u - _) (u - _) < 0
    rwa [bil_sub_left, orth_proj hp.det, sub_zero]
  simpa only [u, bil_neg_left, h.isMetric.bil_inv_mv_left, neg_lt_zero] using neg

lemma unitNormal_timelike (h : Oriented g τ) (hp : (g.pull A).PosDef) :
    Timelike g τ (g.unitNormal τ A) := by
  have t := raw_time h hp
  rw [unit_eq]
  exact t.smul (inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr t.1)))

lemma unitNormal_unit (h : Oriented g τ) (hp : (g.pull A).PosDef) :
    g.bil (g.unitNormal τ A) (g.unitNormal τ A) = -1 := by
  have e := (raw_time h hp).1
  rw [unit_eq, bil_smul_left, bil_smul_right, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, inv_pow, Real.sq_sqrt (neg_nonneg.mpr e.le), inv_neg, neg_mul,
    inv_mul_cancel₀ e.ne]

lemma unitNormal_ortho (h : Oriented g τ) (hp : (g.pull A).PosDef) (w : X n) :
    g.bil (g.unitNormal τ A) (A.mv w) = 0 := by
  rw [unit_eq, bil_smul_left, h.isMetric.symm.bil _ (A.mv w)]
  simp only [raw]
  rw [orth_proj hp.det, smul_zero]

lemma unitNormal_decomp (h : Oriented g τ) (hp : (g.pull A).PosDef) (v : X (n+1)) :
    A.mv ((g.proj A).mv v) - g.bil (g.unitNormal τ A) v • g.unitNormal τ A = v := by
  let u := g.unitNormal τ A
  let L (p : ℝ × X n) := A.mv p.2 - p.1 • u
  let R : X (n+1) →ₗ[ℝ] ℝ × X n :=
    { toFun := fun x => (g.bil u x, (g.proj A).mv x)
      map_add' := fun _ _ => Prod.ext (bil_add_right ..) (mv_add ..)
      map_smul' := fun _ _ => Prod.ext (bil_smul_right ..) (mv_smul ..) }
  have pu : (g.proj A).mv u = 0 :=
    (proj_zero_iff hp.det u).mpr fun w =>
      (h.isMetric.symm.bil _ _).trans (h.unitNormal_ortho hp w)
  have RL : Function.RightInverse L R := by
    intro p
    apply Prod.ext
    · change g.bil u (_ - _) = _
      rw [bil_sub_right, h.unitNormal_ortho hp, bil_smul_right, h.unitNormal_unit hp,
        smul_eq_mul, mul_neg_one, zero_sub, neg_neg]
    · change (g.proj A).mv (_ - _) = _
      rw [mv_sub, ← mm_mv, proj_mm hp.det, one_mv, mv_smul, pu, smul_zero, sub_zero]
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (X.consEquiv n).symm.toLinearEquiv.finrank_eq).mpr RL.surjective
  exact inj (RL (R v))

lemma unitNormal_unique (h : Oriented g τ) (hp : (g.pull A).PosDef)
    {u : X (n+1)} (hu : Future g τ u) (hn : g.bil u u = -1)
    (ho : ∀ w, g.bil u (A.mv w) = 0) : g.unitNormal τ A = u := by
  have pu := (proj_zero_iff hp.det u).mpr fun w => (h.isMetric.symm.bil _ _).trans (ho w)
  let a := -g.bil (g.unitNormal τ A) u
  have nn : 0 ≤ a := neg_nonneg.mpr (h.bil_nonpos (h.unitNormal_timelike hp).future hu)
  have e : a • g.unitNormal τ A = u := by
    have d := h.unitNormal_decomp hp u
    rwa [pu, mv_zero, zero_sub, ← neg_smul] at d
  rw [← e, bil_smul_left, bil_smul_right, h.unitNormal_unit hp, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, mul_neg_one, neg_inj, ← sq] at hn
  rwa [(sq_eq_sq₀ nn zero_le_one).mp (by rwa [one_pow]), one_smul] at e

open Filter Topology

private lemma raw_reg (p : Mat (n+1) × X (n+1) × Mat (n+1) n)
    (hg : p.1.det ≠ 0) (ha : (p.1.pull p.2.2).det ≠ 0) :
    CAt ⊤ (fun z => raw z.1 z.2.1 z.2.2) p := by
  have g' : CAt ⊤ Prod.fst p := contDiffAt_fst
  have A' : CAt ⊤ (fun z => z.2.2) p := contDiffAt_snd.snd
  have u' := ((g'.matInv hg).mv contDiffAt_snd.fst).neg
  have pr : CAt ⊤ (fun z => z.1.proj z.2.2) p :=
    (proj_reg ha).comp (f := fun z => (z.1, z.2.2)) p (g'.prodMk A')
  exact u'.sub (A'.mv (pr.mv u'))

lemma eventually_unitNormal_reg (h : Oriented g τ) (hp : (g.pull A).PosDef) :
    ∀ᶠ z in 𝓝 (g, τ, A), CAt ⊤ (fun p => Mat.unitNormal p.1 p.2.1 p.2.2) z := by
  have g' : CAt ⊤ Prod.fst (g, τ, A) := contDiffAt_fst
  have r := raw_reg (g, τ, A) h.lorentz.det hp.det
  filter_upwards [g'.det.continuousAt.eventually_ne h.lorentz.det,
    (g'.pull contDiffAt_snd.snd).det.continuousAt.eventually_ne hp.det,
    (g'.bil r r).continuousAt.eventually (gt_mem_nhds (raw_time h hp).1)]
    with z hg ha lt
  have r' := raw_reg z hg ha
  have pos := neg_pos.mpr (show z.1.bil _ _ < 0 from lt)
  exact (((CAt.bil contDiffAt_fst r' r').neg.sqrt pos.ne').inv
    (Real.sqrt_pos.mpr pos).ne').smul r'

lemma unitNormal_reg (h : Oriented g τ) (hp : (g.pull A).PosDef) :
    CAt ⊤ (fun p => Mat.unitNormal p.1 p.2.1 p.2.2) (g, τ, A) :=
  (h.eventually_unitNormal_reg hp).self_of_nhds

lemma unitNormal_time (h : Oriented g τ) (hp : (g.pull A).PosDef)
    {σ : X (n+1)} (ht : IsTime g τ σ) : g.unitNormal σ A = g.unitNormal τ A := by
  exact (h.oriented ht).unitNormal_unique hp
    ((h.future_iff ht).mp (h.unitNormal_timelike hp).future)
    (h.unitNormal_unit hp) (h.unitNormal_ortho hp)

lemma unitNormal_neg (h : Oriented g τ) (hp : (g.pull A).PosDef) :
    g.unitNormal (-τ) A = -g.unitNormal τ A := by
  apply h.rev.unitNormal_unique hp (h.unitNormal_timelike hp).future.neg
  · rw [bil_neg_left, bil_neg_right, neg_neg, h.unitNormal_unit hp]
  intro w
  rw [bil_neg_left, h.unitNormal_ortho hp, neg_zero]

lemma unitNormal_smul (h : Oriented g τ) (hp : (g.pull A).PosDef)
    {c : ℝ} (hc : 0 < c) :
    (c • g).unitNormal τ A = (Real.sqrt c)⁻¹ • g.unitNormal τ A := by
  apply (h.smul hc).unitNormal_unique (by rw [smul_pull]; exact hp.smul hc)
  · exact (future_smul hc).mpr ((h.unitNormal_timelike hp).future.smul (by positivity))
  · rw [smul_bil, bil_smul_left, bil_smul_right, h.unitNormal_unit hp]
    simp only [smul_eq_mul]
    rw [← mul_assoc (Real.sqrt c)⁻¹, ← sq, inv_pow, Real.sq_sqrt hc.le,
      ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  intro w
  rw [smul_bil, bil_smul_left, h.unitNormal_ortho hp, smul_zero, smul_zero]

lemma map_unitNormal (h : Oriented g τ) (hp : (g.pull A).PosDef)
    {b B : Mat (n+1)} {σ : X (n+1)} (hb : Oriented b σ)
    (he : b.pull B = g) (hf : ∀ v, Future g τ v → Future b σ (B.mv v)) :
    B.mv (g.unitNormal τ A) = b.unitNormal σ (B.mm A) := by
  symm
  apply hb.unitNormal_unique (by rwa [pull_mm, he]) (hf _ (h.unitNormal_timelike hp).future)
  · rw [← pull_bil, he, h.unitNormal_unit hp]
  intro w
  rw [mm_mv, ← pull_bil, he, h.unitNormal_ortho hp]

lemma unitNormal_pull (h : Oriented g τ) {B : Mat (n+1)}
    (hB : B.det ≠ 0) (hp : (g.pull (B.mm A)).PosDef) :
    B.mv ((g.pull B).unitNormal (B.tp.mv τ) A) = g.unitNormal τ (B.mm A) := by
  rw [pull_mm] at hp
  exact (h.pull hB).map_unitNormal hp h rfl fun _ => future_pull.mp

lemma unitNormal_mm (h : Oriented g τ) (hp : (g.pull A).PosDef)
    {B : Mat n} (hB : B.det ≠ 0) :
    g.unitNormal τ (A.mm B) = g.unitNormal τ A := by
  apply h.unitNormal_unique (by rw [pull_mm]; exact hp.pull hB)
    (h.unitNormal_timelike hp).future (h.unitNormal_unit hp)
  intro w
  rw [mm_mv, h.unitNormal_ortho hp]

lemma ext_iso (h : Oriented g τ) (hp : (g.pull A).PosDef)
    {b B C : Mat (n+1)} {σ : X (n+1)} (hb : Oriented b σ)
    (hB : b.pull B = g) (hfB : ∀ v, Future g τ v → Future b σ (B.mv v))
    (hC : b.pull C = g) (hfC : ∀ v, Future g τ v → Future b σ (C.mv v))
    (he : B.mm A = C.mm A) : B = C := by
  apply ext_mv
  intro v
  rw [← h.unitNormal_decomp hp v]
  rw [mv_sub, mv_sub, mv_smul, mv_smul, h.map_unitNormal hp hb hB hfB,
    h.map_unitNormal hp hb hC hfC, ← mm_mv B A, ← mm_mv C A, he]

end Oriented

lemma Temporal.unitNormal_slice {g : Mat (n+1)} (h : Temporal g)
    {A : Mat (n+1) n} (hp : (g.pull A).PosDef) (ha : ∀ w, A.mv w 0 = 0) :
    g.unitNormal dtCov A = g.normal := by
  apply Oriented.unitNormal_unique h hp h.normal_timelike.future h.normal_unit
  intro w
  rw [h.bil_normal, ha, mul_zero]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
