module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Probe
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis
import OAI.NumberTheory.BSD.RADCOM.C05.EI.IntProbe

/-!
# Coherent phase families

Values of a plane degree are functions from phase-tuples to
symmetric forms. `Plane.Coherent` asks that evaluations against
coordinates come from **one** quaternion Hermitian form (columns
modulated by the respective phases).

* This is a closed condition.
* For convergent coherent values and convergent phases, evaluations
  converge.
* On coordinates supported in a single letter, evaluations are
  phase-independent. Consequently, so is the trace.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open C11 Energy Filter Topology
open scoped Quaternion

namespace Energy.Form

variable {I : Type} [Fintype I] [DecidableEq I] {β : Beta}
  {α : Type*} {l : Filter α} {g : α → β.Form I} {G : β.Form I}

theorem tendsto_iff_quad :
    Tendsto g l (𝓝 G) ↔ ∀ x, Tendsto (fun i => (g i).quad x) l (𝓝 (G.quad x)) := by
  let f : β.Form I →ₗ[ℝ] ((I → ℝ) → ℝ) := {
    toFun h := h.quad
    map_add' a b := by ext x; simp [quad, -bilin_self]
    map_smul' c a := by ext x; simp [quad, -bilin_self] }
  have hf := f.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr
    (fun _ _ h => ext_quad (congrFun h)))
  rw [hf.isEmbedding.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

end Energy.Form

private theorem lift_tendsto
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [T2Space Y]
    {α : Type*} {l : Filter α} [l.NeBot]
    (f : E →ₗ[ℝ] Y) {y : α → Y} {b : Y}
    (h : Tendsto y l (𝓝 b)) (hy : ∀ᶠ i in l, y i ∈ f.range) :
    ∃ x : α → E, ∃ a, (∀ᶠ i in l, f (x i) = y i) ∧ f a = b ∧ Tendsto x l (𝓝 a) := by
  classical
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr f.surjective_rangeRestrict)
  have eq (z : f.range) : f (g z) = z := congrArg Subtype.val (DFunLike.congr_fun hg z)
  let z (i) : f.range := if hi : y i ∈ f.range then ⟨y i, hi⟩ else 0
  let c : f.range := ⟨_, f.range.closed_of_finiteDimensional.mem_of_tendsto h hy⟩
  have he : ∀ᶠ i in l, (z i).val = y i := hy.mono fun i hi => by simp only [z, dite_eq_left hi]
  have hz : Tendsto z l (𝓝 c) := tendsto_subtype_rng.mpr (h.congr' (he.mono fun _ hi => hi.symm))
  exact ⟨fun i => g (z i), g c, he.mono fun _ hi => (eq _).trans hi,
    eq _, (g.continuous_of_finiteDimensional.tendsto _).comp hz⟩

private theorem apply_two {X Y Z α : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : X → Y → Z)
    (c : Continuous (fun p : X × Y => f p.1 p.2)) {l : Filter α}
    {x : α → X} {a} {y : α → Y} {b}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun i => f (x i) (y i)) l (𝓝 (f a b)) :=
  (c.tendsto (a, b)).comp (hx.prodMk_nhds hy)

theorem HMat.tendsto_quad {J : Type} {α : Type*} {l : Filter α}
    {t : α → HMat J} {T} {x : α → QCol J} {y}
    (ht : Tendsto t l (𝓝 T)) (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => (t i).quad (x i)) l (𝓝 (T.quad y)) :=
  apply_two HMat.quad HMat.continuous_quad ht hx

namespace C11

variable {I : Type}

theorem PProbe.continuous_col [Finite I] (x : I × Fin 2 → ℝ) :
    Continuous (fun q => PProbe.col q x) := by
  let f : (I → ℍ) →ₗ[ℝ] QCol (I × Fin 2) := {
    toFun a := QMat.ofMatrix (Matrix.of fun i _ => x i • a i.1)
    map_add' a b := QMat.ext fun i j => smul_add (x i) (a i.1) (b i.1)
    map_smul' c a := QMat.ext fun i j => smul_comm (x i) c (a i.1) }
  have h : Continuous (fun q : I → UQuat => fun i => (q i : ℍ)) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  exact f.continuous_of_finiteDimensional.comp h

namespace Plane.Coherent

variable [Fintype I] [DecidableEq I] {β : Beta}
  {α : Type*} {l : Filter α} [l.NeBot]
  {g : α → (I → UQuat) → β.Form (I × Fin 2)}
  {G H : (I → UQuat) → β.Form (I × Fin 2)}

/-- Choose converging presentations (not necessarily unique). -/
theorem exists_lift (h : Tendsto g l (𝓝 G)) (hc : ∀ᶠ i in l, Coherent (g i)) :
    ∃ t : α → HMat (I × Fin 2), ∃ T,
      (∀ᶠ i in l, ∀ q x, (g i q).quad x = (t i).quad (PProbe.col q x)) ∧
      (∀ q x, (G q).quad x = T.quad (PProbe.col q x)) ∧ Tendsto t l (𝓝 T) := by
  let f : HMat (I × Fin 2) →ₗ[ℝ] ((I → UQuat) → (I × Fin 2 → ℝ) → ℝ) := {
    toFun t q x := t.quad (PProbe.col q x)
    map_add' _ _ := funext fun q => funext fun x => HMat.add_quad ..
    map_smul' _ _ := funext fun q => funext fun x => HMat.smul_quad .. }
  have ht : Tendsto (fun i q => (g i q).quad) l (𝓝 fun q => (G q).quad) :=
    tendsto_pi_nhds.mpr fun q => tendsto_pi_nhds.mpr
      (Form.tendsto_iff_quad.mp (tendsto_pi_nhds.mp h q))
  obtain ⟨t, T, a, b, c⟩ := lift_tendsto f ht (hc.mono fun _ ⟨m, hm⟩ =>
    ⟨m, funext fun q => funext fun x => (hm q x).symm⟩)
  exact ⟨t, T, a.mono fun _ e q x => congrFun (congrFun e.symm q) x,
    fun q x => congrFun (congrFun b.symm q) x, c⟩

theorem of_tendsto (h : Tendsto g l (𝓝 G)) (hc : ∀ᶠ i in l, Coherent (g i)) :
    Coherent G := by
  obtain ⟨_, T, _, hT, _⟩ := exists_lift h hc
  exact ⟨T, hT⟩

theorem tendsto_apply (h : Tendsto g l (𝓝 G)) (hc : ∀ᶠ i in l, Coherent (g i))
    {q : α → I → UQuat} {s} (hq : Tendsto q l (𝓝 s)) :
    Tendsto (fun i => g i (q i)) l (𝓝 (G s)) := by
  obtain ⟨t, T, ht, hT, lim⟩ := exists_lift h hc
  apply Form.tendsto_iff_quad.mpr
  intro x
  rw [hT]
  have col := ((PProbe.continuous_col x).tendsto _).comp hq
  have eval : Tendsto (fun i => (t i).quad (PProbe.col (q i) x)) l
      (𝓝 (T.quad (PProbe.col s x))) :=
    HMat.tendsto_quad lim col
  exact eval.congr' (ht.mono fun _ hi => (hi _ x).symm)

theorem zero : Coherent (β := β) (I := I) 0 :=
  ⟨0, fun q x => by simp [Form.quad, -Form.bilin_self]⟩

theorem add (h : Coherent G) (k : Coherent H) : Coherent (G+H) := by
  obtain ⟨g, hg⟩ := h; obtain ⟨b, hb⟩ := k
  exact ⟨g+b, fun q x => by simp only [HMat.add_quad, ← hg, ← hb]; simp [Form.quad, -Form.bilin_self]⟩

theorem smul (h : Coherent G) (c : ℝ) : Coherent (c • G) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨c • g, fun q x => ?_⟩
  rw [HMat.smul_quad, ← hg]
  simp [Form.quad, -Form.bilin_self]

theorem neg (h : Coherent G) : Coherent (-G) := by simpa using h.smul (-1)
theorem sub (h : Coherent G) (k : Coherent H) : Coherent (G-H) :=
  sub_eq_add_neg G H ▸ h.add k.neg

theorem sum {s : Finset α} (h : ∀ i ∈ s, Coherent (g i)) :
    Coherent (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (I := I) (β := β)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h _ (by simp)).add (ih fun i hi => h _ (by simp [hi]))

end Plane.Coherent
end C11

-- Compare `quad_scalar` in C10.Qry.Zone.
theorem HMat.quad_unit_scalar {J : Type} (H : HMat J) (x : QCol J)
    (s : UQuat) : H.quad (x * QMat.scalar (s : ℍ)) = H.quad x := by
  have h : QMat.scalar (s : ℍ) * (QMat.scalar (s : ℍ)).adj = 1 := by
    rw [QMat.adj_scalar, ← QMat.scalar_mul, Quaternion.self_mul_star]
    simp
  rw [HMat.quad, HMat.quad, QMat.adj_mul, QMat.mul_assoc,
    QMat.mul_assoc]
  rw [QMat.tr_mul_comm]
  simp only [QMat.mul_assoc, h, QMat.mul_one]

namespace C11.Plane.Coherent
variable {I : Type} [Fintype I] [DecidableEq I] {β : Beta}
  {G : (I → UQuat) → β.Form (I × Fin 2)}

theorem rotate (h : Coherent G) (q r : I → UQuat) (s : UQuat)
    (x : I × Fin 2 → ℝ) (hx : ∀ i, x i ≠ 0 → q i.1 = r i.1 * s) :
    (G q).quad x = (G r).quad x := by
  have e : PProbe.col q x = PProbe.col r x * QMat.scalar (s : ℍ) := by
    refine QMat.ext fun i j => ?_
    by_cases hi : x i = 0
    · simp [QMat.mul_scalar_apply, hi]
    · simp [QMat.mul_scalar_apply, hx i hi]
  obtain ⟨H, hH⟩ := h
  rw [hH, hH, e, H.quad_unit_scalar]

theorem single_phase (h : Coherent G) (q r : I → UQuat) (i : I)
    (x : I × Fin 2 → ℝ) (hx : ∀ j, x j ≠ 0 → j.1 = i) :
    (G q).quad x = (G r).quad x :=
  h.rotate q r ((r i)⁻¹ * q i) x (fun j hj => by rw [hx j hj]; group)

theorem unique [Subsingleton I] (h : Coherent G) (q r : I → UQuat) :
    G q = G r := by
  cases isEmpty_or_nonempty I
  · exact congrArg G (Subsingleton.elim ..)
  exact Form.ext_quad fun x => h.single_phase q r (Classical.ofNonempty) x (by subsingleton)

theorem trace (h : Coherent G) (q r : I → UQuat) :
    Form.dot 1 (G q) = Form.dot 1 (G r) := by
  rw [Form.dot_comm _ (G q), Form.dot_comm _ (G r), ← β.sum_sq_single,
    map_sum, map_sum]
  simp only [β.dot_sq]
  exact Finset.sum_congr rfl fun i _ =>
    h.single_phase q r i.1 _ (fun j hj => by
      by_cases h : j = i
      · rw [h]
      · simp [h] at hj)

end C11.Plane.Coherent
end OAI.NumberTheory.BSD.RADCOM
