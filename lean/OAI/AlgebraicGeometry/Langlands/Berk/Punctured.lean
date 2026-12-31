module

import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import OAI.AlgebraicGeometry.Langlands.Berk.BoxModel
public import OAI.AlgebraicGeometry.Langlands.Berk.Curves

/-!
# Charts analytic off the center

Use morphisms from reduced strict affinoids to express that a chart
is an analytic isomorphism on an open set. `PuncturedCurves`
strengthens `Curves`, choosing charts that are analytic isomorphisms
locally away from the center. In particular for arcs in such charts,
one can read path lengths right from line coordinates.
-/

@[expose] public section

noncomputable section
open Set Topology Filter

namespace OAI.AlgebraicGeometry.Langlands.Berk

open NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid K A]

/-- On some neighborhood, this chart identifies the analytic maps. -/
def Chart.RigidAt (c : Chart K A) (y : BLine K) : Prop :=
  ∃ U ∈ 𝓝 y, U ⊆ c.e.source ∧
    ∀ {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
      [CompleteSpace B] [Affinoid K B] [IsReduced B]
      (p : Berk B → BLine K), (∀ z, p z ∈ U) →
        ((∃ t : B, line K t = p) ↔ (∃ f : A →ₐ[K] B, map f = c.e ∘ p))

variable (K) in
/-- The chart theorem with analyticity control off-center. -/
def PuncturedCurves [IsAlgClosed K] : Prop :=
  ∀ {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A] {x : Berk A}, IsCurve A → x ∈ inner K A →
    ∃ c : Chart K A, x ∈ c.e.target ∧ c.study.Admissible ∧
      ∀ y ∈ c.e.source, c.e y ≠ x → c.RigidAt y

variable {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
  [CompleteSpace B] [Affinoid K B]

namespace PuncturedCurves

variable (K) in
/-- Identification of analytic maps for a transition. -/
def Hinge (e : OpenPartialHomeomorph (Berk A) (Berk B)) : Prop :=
  ∀ {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C] (p : Berk C → Berk A), (∀ z, p z ∈ e.source) →
      ((∃ f : A →ₐ[K] C, map f = p) ↔ ∃ g : B →ₐ[K] C, map g = e ∘ p)

variable {e : OpenPartialHomeomorph (Berk A) (Berk B)}

lemma Hinge.symm (h : Hinge K e) : Hinge K e.symm := by
  intro C _ _ _ _ _ p hp
  rw [h (e.symm ∘ p) (fun z => e.map_target (hp z))]
  rw [show (e ∘ (e.symm ∘ p)) = p from funext fun z => e.right_inv (hp z)]

lemma Hinge.dom {U : Set (Berk B)} {f : B →ₐ[K] A} (h : Affinoid.IsDom U f)
    (he : ⇑e = map f) : Hinge K e := by
  intro C _ _ _ _ _ p _
  rw [he]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g.comp f, rfl⟩
  · rintro ⟨g,hg⟩
    obtain ⟨g',rfl⟩ := h.exists_lift g (fun z => by rw [hg]; exact h.mem _)
    exact ⟨g', funext fun z => h.injective (congrFun hg z)⟩

lemma Hinge.rigid (h : Hinge K e) {c : Chart K A} {d : Chart K B} {x : Berk A}
    (hr : ∀ y ∈ c.e.source, c.e y ≠ x → c.RigidAt y)
    (hd : d.e = c.e.trans e) :
    ∀ y ∈ d.e.source, d.e y ≠ e x → d.RigidAt y := by
  intro y hy hy'
  rw [hd] at hy hy'
  obtain ⟨U,hu,_,hU⟩ := hr y hy.1 (fun eq => hy' (congrArg e eq))
  refine ⟨_, inter_mem hu ((c.e.trans e).open_source.mem_nhds hy), ?_, ?_⟩
  · rw [hd]
    exact inter_subset_right
  intro C _ _ _ _ _ _ p hp
  rw [hU p (fun z => (hp z).1)]
  rw [hd]
  exact h _ (fun z => (hp z).2.2)

lemma line_map (f : A →ₐ[K] B) (t : A) (x : Berk B) :
    line K t (map f x) = line K (f t) x := by
  ext c
  change x (f (t - algebraMap K _ c)) = _
  rw [map_sub, f.commutes]
  rfl

lemma disk [IsAlgClosed K] {b : BLine.Box K}
    (h : BoxModel K (TateAlg.X (A := K) ()) b) (y) (hy : y ∈ h.chart.e.source) :
    h.chart.RigidAt y := by
  refine ⟨_, h.chart.e.open_source.mem_nhds hy, Subset.rfl, ?_⟩
  intro C _ _ _ _ _ _ p hp
  have he (z) : line K (TateAlg.X ()) (h.chart.e (p z)) = p z :=
    h.line_back (interior_subset (hp z))
  constructor
  · rintro ⟨t,rfl⟩
    have ht : PowerBounded t := (Affinoid.isTest K C).power fun z => by
      have hx := congrArg (fun w : BLine K => w 0) (he z)
      change _ = z (t - algebraMap K _ 0) at hx
      simp only [line, map_zero, sub_zero] at hx
      rw [← hx]
      exact (le_norm _ _).trans (by simp)
    refine ⟨TateAlg.eval K (fun _ => t) (fun _ => ht), ?_⟩
    funext z
    apply h.injective
    rw [line_map, TateAlg.eval_X]
    exact (he z).symm
  · rintro ⟨f,hf⟩
    exact ⟨_, funext fun z => (line_map f _ z).symm.trans (by rw [hf]; exact he z)⟩

variable [IsAlgClosed K]

lemma inv_realized (a : A) (ha : ∀ z : A →ₐ[K] K, z a ≠ 0) :
    ∃ b : A, ∀ z : A →ₐ[K] K, z b = (z a)⁻¹ := by
  obtain ⟨a,rfl⟩ := (Affinoid.isUnit_iff K a).mpr ha
  exact ⟨↑(a⁻¹), fun z =>
    eq_inv_of_mul_eq_one_left (by rw [← map_mul]; simp)⟩

/-- At points admitting an explicit parametrization, with coordinate a ratio
and forward map able to be evaluated on functions in any reduced affinoid,
we get rigidity. One only needs to work on classical points. -/
lemma rigid_of_patch (c : Chart K A) {y : BLine K} {D : Set K}
    (hy : y ∈ c.e.source) (hD : D ∈ y.cn)
    (hr : ∃ a b : A, ∀ t ∈ D, t * c.point t b = c.point t a ∧ c.point t b ≠ 0)
    (he : ∀ {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
      [CompleteSpace C] [Affinoid K C] [IsReduced C] (t : C),
      (∀ z : C →ₐ[K] K, z t ∈ D) →
      ∃ f : A →ₐ[K] C, ∀ z : C →ₐ[K] K, z.comp f = c.point (z t)) : c.RigidAt y := by
  obtain ⟨U,hU,hD⟩ := hD
  refine ⟨_, inter_mem (c.e.open_source.mem_nhds hy) hU, inter_subset_left, ?_⟩
  intro C _ _ _ _ _ _ p hp
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨f,hf⟩ := he t (fun z => hD (show BLine.pt (z t) ∈ U by
      rw [← line_pt]; exact (hp _).2))
    refine ⟨f, funext fun x => (denseRange_pt (K := K)).induction_on x
      (isClosed_eq (continuous_map f)
        (c.e.continuousOn.comp_continuous (continuous_line _ _) (fun z => (hp z).1))) ?_⟩
    intro z
    have hm := (hp (pt z)).1
    rw [line_pt] at hm
    rw [map_pt, Function.comp_apply, line_pt, c.map_pt hm, hf]
  · rintro ⟨f,hf⟩
    let v (z : C →ₐ[K] K) := c.coord (z.comp f)
    have hv (z) : BLine.pt (v z) = p (pt z) ∧ c.point (v z) = z.comp f := by
      have he : pt (z.comp f) = c.e (p (pt z)) := congrFun hf (pt z)
      have hm := he.symm ▸ c.e.map_source (hp (pt z)).1
      refine ⟨?_, c.point_coord hm⟩
      unfold v
      rw [← c.symm_pt hm, he, c.e.left_inv (hp _).1]
    obtain ⟨a,b,r⟩ := hr
    have hh (z) : v z * z (f b) = z (f a) ∧ z (f b) ≠ 0 := by
      have := r (v z) (hD (show BLine.pt (v z) ∈ U by rw [(hv z).1]; exact (hp _).2))
      rwa [(hv z).2] at this
    obtain ⟨b',hb⟩ := inv_realized (f b) (fun z => (hh z).2)
    have ht : Continuous (c.e ∘ p) := hf ▸ continuous_map f
    have hc : Continuous p := (c.e.symm.continuousOn.comp_continuous ht
      (fun z => c.e.map_source (hp z).1)).congr (fun z => c.e.left_inv (hp z).1)
    refine ⟨f a * b', funext fun x => (denseRange_pt (K := K)).induction_on x
      (isClosed_eq (continuous_line _ _) hc) ?_⟩
    intro z
    rw [line_pt, map_mul, hb, ← (hh z).1, mul_inv_cancel_right₀ (hh z).2, (hv z).1]

end PuncturedCurves

end OAI.AlgebraicGeometry.Langlands.Berk
