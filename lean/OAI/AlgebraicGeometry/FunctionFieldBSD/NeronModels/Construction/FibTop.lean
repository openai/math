module
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import Mathlib.AlgebraicGeometry.Fiber

/-! Generic points of scheme fibers. -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

variable {X Y Z S : Scheme.{0}}

/-- Generic in its fiber. -/
def FibTop (f : X ⟶ Y) (x : X) : Prop :=
  ∀ ⦃z : X⦄, x ≤ z → f z = f x → z = x

variable {f : X ⟶ Y} {x : X}

lemma fmap_le (f : X ⟶ Y) {x z : X} (e : x ≤ z) : f x ≤ f z :=
  (show z ⤳ x from e).map f.continuous

lemma le_iff_of_emb (f : X ⟶ Y) (hf : Topology.IsEmbedding f)
    {x z : X} : f x ≤ f z ↔ x ≤ z := hf.specializes_iff

lemma fiber_apply (f : X ⟶ Y) (y : Y) (x : f.fiber y) : f (f.fiberι y x) = y :=
  (f.fiberHomeo y x).property

lemma fibTop_iff (f : X ⟶ Y) (y : Y) (x : f.fiber y) :
    FibTop f (f.fiberι y x) ↔ IsMax x := by
  constructor
  · intro h z e
    exact ((f.fiberι y).isEmbedding.injective
      (h (fmap_le _ e) (by rw [fiber_apply,fiber_apply]))).le
  · intro h z e hz
    have : z ∈ Set.range (f.fiberι y) := by
      rw [f.range_fiberι]; exact hz.trans (fiber_apply ..)
    obtain ⟨z,rfl⟩ := this
    have := h ((le_iff_of_emb _ (f.fiberι y).isEmbedding).mp e)
    exact (Specializes.antisymm e (fmap_le _ this)).eq

lemma sch_exists_max_ge (x : X) : ∃ z : X, x ≤ z ∧ IsMax z := by
  obtain ⟨z,m,e⟩ := Scheme.component_iff.mp (irreducibleComponent_mem_irreducibleComponents x)
  exact ⟨z, specializes_iff_mem_closure.mpr (e.symm ▸ mem_irreducibleComponent), m⟩

lemma exists_fibTop (f : X ⟶ Y) (x : X) :
    ∃ z, x ≤ z ∧ f z = f x ∧ FibTop f z := by
  obtain ⟨z,h,m⟩ := sch_exists_max_ge (f.asFiber x)
  exact ⟨_, (f.fiberι_asFiber x).ge.trans (fmap_le _ h), fiber_apply ..,
    (fibTop_iff ..).mpr m⟩

open TopologicalSpace in
lemma finite_fibTop (f : X ⟶ Y) [NoetherianSpace X] (y : Y) :
    {x | f x = y ∧ FibTop f x}.Finite := by
  have := (f.fiberι y).isEmbedding.noetherianSpace
  apply ((genericPoints.finite NoetherianSpace.finite_irreducibleComponents).image
    (f.fiberι y)).subset
  rintro x ⟨rfl,h⟩
  exact ⟨f.asFiber x, Scheme.isMax_iff_generic.mp ((fibTop_iff ..).mp
    ((f.fiberι_asFiber x).symm ▸ h)), f.fiberι_asFiber x⟩

lemma FibTop.map (hx : FibTop f x) (p : X ⟶ Z) {g : Z ⟶ Y}
    (hp : p ≫ g = f) [Flat p] : FibTop g (p x) := by
  intro z e h
  obtain ⟨z',e',rfl⟩ := Flat.generalizingMap p e
  rw [hx e' (by rw [← hp]; exact h)]

lemma map_isMax (p : X ⟶ Y) [Flat p] (h : IsMax x) : IsMax (p x) := by
  intro y e
  obtain ⟨z,e',rfl⟩ := Flat.generalizingMap p e
  exact fmap_le _ (h e')

lemma FibTop.of_isPullback (hx : FibTop f x) {p : X ⟶ Z} {g : Z ⟶ S} {q : Y ⟶ S}
    (h : IsPullback p f g q) : FibTop g (p x) := by
  suffices ∀ y (z : f.fiber y), IsMax z → FibTop g (p (f.fiberι _ z)) by
    simpa using this _ (f.asFiber x) ((fibTop_iff ..).mp (by simpa))
  intro y z hz
  suffices ∃ (u : f.fiber y ⟶ g.fiber (q y)), Flat u ∧
      u ≫ g.fiberι _ = f.fiberι y ≫ p by
    obtain ⟨u,hu,e⟩ := this
    rw [← Scheme.Hom.comp_apply, ← e, Scheme.Hom.comp_apply]
    exact (fibTop_iff ..).mpr (map_isMax u hz)
  have pb := isPullback_fiberToSpecResidueField_of_isPullback h y
  refine ⟨_, MorphismProperty.of_isPullback pb.flip inferInstance, ?_⟩
  exact pullback.lift_fst ..

lemma fibTop_of_image (i : X ⟶ Z) {g : Z ⟶ Y} (e : i ≫ g = f)
    (hi : Function.Injective i) (hx : FibTop g (i x)) : FibTop f x := by
  subst f
  exact fun _ le eq => hi (hx (fmap_le _ le) eq)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
