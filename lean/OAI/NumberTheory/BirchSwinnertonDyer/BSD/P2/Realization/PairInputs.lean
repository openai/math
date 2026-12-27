module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.FrameRect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectSensors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SharpLink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Bridge

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Sharp pair input via the actual label charts

On a two-axis window, subobjects in the normalized test identify
with subobjects below the corresponding cyclic-coefficient label
group. Apply sharpness transfer, then the rectangle bridge.
-/

namespace BSD.P2.Realization
open P3.CoeffMod Subobject SharedCat

attribute [local instance 2000] Preorder.smallCategory

variable (R : Realization) (m : ℕ) [NeZero m] {D E : R.Rect}

def labelChart (D : R.Rect) (x : Subobject ((R.labelTest m).obj D)) :=
  (R.ambient x).push (R.embed D (cyc m))

lemma labelChart_le (x y : Subobject ((R.labelTest m).obj D)) :
    R.labelChart m D x ≤ R.labelChart m D y ↔ x ≤ y := by
  rw [labelChart,labelChart,push_le_push_iff,R.ambient.le_iff_le]

lemma labelChart_inf (x y : Subobject ((R.labelTest m).obj D)) :
    R.labelChart m D (x ⊓ y) = R.labelChart m D x ⊓ R.labelChart m D y := by
  rw [labelChart,map_inf,push_inf]; rfl

lemma labelChart_image (f : D ⟶ E) :
    R.labelChart m E (imageSubobject ((R.labelTest m).map f)) = R.labels D (cyc m) := by
  rw [labelChart, R.ambient_image, ← Subobject.image_comp, R.labelTest_map,
    R.labelDiagram_embed,imageSubobject_mono]
  exact mk_arrow _

lemma labelChart_inj (D : R.Rect) : Function.Injective (R.labelChart m D) :=
  (push_injective _).comp R.ambient.injective

lemma labelChart_surj {y} (h : y ≤ R.labelChart m D ⊤) :
    y ∈ Set.range (R.labelChart m D) := by
  rw [labelChart,TopHomClass.map_top,push_top] at h
  refine ⟨R.ambient.symm (y.pull (R.embed D (cyc m))), ?_⟩
  rw [labelChart, R.ambient.apply_symm_apply, push_pull_of_le h]

lemma esize_labelChart (x : Subobject ((R.labelTest m).obj D)) :
    esize (R.labelChart m D x) = ENNReal.ofReal (testLog m * size x) := by
  rw [labelChart, esize_push_of_mono, R.esize_ambient, mul_comm]

def labelSheet : Sheet R.Rect (R.TestCat m) where
  toFunctor := R.labelTest m
  mono f := (TestCat.mono_hom _).mp
    (inferInstanceAs (Mono ((R.labelDiagram (cyc m)).map f)))
  inf_cut {D E F} _ _ := by
    apply R.labelChart_inj m F
    rw [labelChart_inf,labelChart_image,labelChart_image,labelChart_image,
      labels,labels,labels,R.field_inf,
      Probe.Stone.Privacy.group_inf (R.q_le_field E)]

end BSD.P2.Realization

namespace BSD.P2.Realization
open P3.CoeffMod SharedCat Box Rect

attribute [local instance 2000] Preorder.smallCategory

variable (R : Realization)
variable (k : Bool ↪ ℝ)

def pairWindow (D : Pole × Pole) : R.Rect :=
  Box.window R.ref k (pairBox D)

lemma pairWindow_inf (D E : Pole × Pole) :
    R.pairWindow k (D ⊓ E) = R.pairWindow k D ⊓ R.pairWindow k E := by
  unfold pairWindow
  ext1 i
  by_cases h : i ∈ Set.range k
  · obtain ⟨j,rfl⟩ := h
    cases j <;> simp
  · simp [window_miss k _ h]

lemma pairWindow_as (D : Pole × Pole) :
    R.pairWindow k D = (single (k false) D.1).update (k true) D.2 := by
  have e : k false ≠ k true := k.injective.ne (by decide)
  ext1 i
  unfold pairWindow
  by_cases h : i ∈ Set.range k
  · obtain ⟨j,rfl⟩ := h
    cases j <;> simp [e]
  · have a (j) : i ≠ k j := fun u => h ⟨j,u.symm⟩
    simp [a]

lemma volume_pairWindow (D : Pole × Pole) :
    (R.pairWindow k D).volume =
      factor Bool (mass R.ref) * (D.1.width⁺ * D.2.width⁺) := by
  have e : k true ≠ k false := k.injective.ne (by decide)
  have eq : ((single (r := R.ref) (k false) D.1).update (k true) R.ref) = single (k false) D.1 := by
    ext1 i; by_cases h : i = k true <;> simp [h,e]
  rw [pairWindow_as,volume_update,
    eq, volume_single,factor_bool]
  unfold ratio
  change (D.2.width⁺ / _) * (D.1.width⁺ / _) = _
  ring

variable (m : ℕ) [NeZero m]

def pairSheet : PairSheet (R.TestCat m) :=
  (R.labelSheet m).reindex (R.pairWindow k) (R.pairWindow_inf k)

lemma pairSheet_sharp [R.World] (hm : 1 < m) :
    (R.pairSheet k m).IsSharp (factor Bool (mass R.ref)) := by
  have e : k false ≠ k true := k.injective.ne (by decide)
  refine R.sharp base e (cyc m) _ ?_ (testLog_pos m) ?_
  · exact fun D => (R.len_labelTest m hm _).trans (R.volume_pairWindow k D)
  · intro D
    refine ⟨R.labelChart m (R.pairWindow k D), R.labelChart_le m,
      fun _ => R.labelChart_surj m, R.esize_labelChart m, ?_⟩
    intro E h
    have e' := Monotone.of_map_inf (R.pairWindow_inf k) h
    refine (R.labelChart_image m (homOfLE e')).trans ?_
    rw [R.pairWindow_as]; rfl

variable [R.World]

def pairIso :
    pairNet (rectTest R.frameRect (R.test m) k) ≅ (R.pairSheet k m).toFunctor :=
  Functor.isoWhiskerLeft (Monotone.of_map_inf (R.pairWindow_inf k)).functor (R.testIso m)

theorem sharpInputs (n : TestIndex) :
    SharpInputs R.frameRect (R.tests.eval n) := fun k =>
  Rect.sharp (R.pairSheet_sharp k _ n.property) (R.pairIso k _)

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
