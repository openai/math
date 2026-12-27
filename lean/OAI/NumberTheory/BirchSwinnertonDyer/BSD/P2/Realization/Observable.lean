module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Presentation
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
## Observable subgroups on sensors

The observable subgroup condition is useful to ensure that operators
defined by possibly complicated systems have support, e.g. splitting
along a marker jet. It says that linear readings of the subgroup back
along any tuple of route rows are supported relations.

The condition in particular applies to the row presentation of any box
with these axes, so it implies support of column presentations once loop
support is known. Conversely, even observability of just the zero subgroup
implies loop support.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Realization

open Box P3.CoeffMod P3.Support

variable (R : Realization)

/-- One route row with specified support. -/
structure Reading (S : Set ℝ) where
  target : R.Rect
  path : Route ℝ Pole
  valid : path.Valid base target
  targetLive : target.live ⊆ S
  pathLive : path.live ⊆ S

variable {S : Set ℝ}

/-- Reading from Wmod into ambient labels. -/
def readAmbient (m : ℕ) (w : R.Reading S) : R.Wmod m ⟶ R.q.up.W (cyc m) :=
  w.valid.eval (R.labelDiagram (cyc m)) ≫ R.embed w.target _

/-- Unrestricted row reading of a subgroup gives a supported relation. -/
def Observable (m : ℕ) [NeZero m] (S : Set ℝ) (H : Subobject (R.q.up.W (cyc m))) : Prop :=
  ∀ {I : Type} [Finite I] (w : I → R.Reading S),
    (R.relations m S).Good (H.pull (biproduct.desc (fun i => R.readAmbient m (w i))))


variable {m : ℕ} [NeZero m]

variable {R} in
theorem Observable.iInf {α : Sort*} {H : α → Subobject (R.q.up.W (cyc m))}
    (h : ∀ i, R.Observable m S (H i)) :
    R.Observable m S (⨅ i, H i) := by
  intro I _ w
  rw [Subobject.pull_iInf]
  exact PPSystem.good_iInf (fun i => h i w)

variable {R} in
theorem Observable.inf {H H' : Subobject (R.q.up.W (cyc m))}
    (h : R.Observable m S H) (h' : R.Observable m S H') :
    R.Observable m S (H ⊓ H') := by
  intro I _ w
  rw [Subobject.pull_inf]
  exact (h w).inf (h' w)

private theorem graph_kernel {X Z : R.sat.RAb} (f : X ⟶ X) (k : X ⟶ Z) [Mono k] :
    kernelSubobject ((biproduct.π (fun _ : Bool => X) false ≫ f +
      biproduct.π _ true) ≫ k) = graphRel (-f) := by
  -- compare by maps-in
  have H (Y : R.sat.RAb) (g : Y ⟶ Power X Bool) :
      imageSubobject g ≤ kernelSubobject
        ((biproduct.π (fun _ : Bool => X) false ≫ f + biproduct.π _ true) ≫ k)
        ↔ imageSubobject g ≤ graphRel (-f) := by
    rw [Subobject.image_le_kernel_iff, image_le_graphRel, ← Category.assoc, ← show (0 : Y ⟶ X) ≫ k = 0 by simp, cancel_mono]
    simp [neg_eq_iff_add_eq_zero]
  apply eq_of_forall_le_iff
  intro A
  have e : imageSubobject A.arrow = A := by rw [← Subobject.push_top, Subobject.push_arrow_top]
  simpa only [e] using H _ A.arrow

/-- Observability of the zero subgroup recovers support of loop operators. -/
theorem admit_loop_of_observable_bot (h : R.Observable m S ⊥)
    {u : Route ℝ Pole} (hu : IsLoop R.ref u) (hs : u.live ⊆ S) :
    (R.relations m S).Admits (hu.eval (R.labelDiagram (cyc m))) := by
  let f : R.Wmod m ⟶ R.Wmod m := hu.eval (R.labelDiagram (cyc m))
  let w : Bool → R.Reading S
    | false => ⟨base, u, hu, by simp, hs⟩
    | true => ⟨base, base, valid_base.mpr le_rfl, by simp, by simp⟩
  have e : biproduct.desc (fun i => R.readAmbient m (w i)) =
      (biproduct.π (fun _ : Bool => R.Wmod m) false ≫ f +
        biproduct.π _ true) ≫ R.embed base _ := by
    apply biproduct.hom_ext'
    rintro (_|_) <;> simp [w,readAmbient,f,Valid.eval_base]
    exact Category.id_comp _
  have a := h w
  rw [Subobject.pull_bot, e, graph_kernel] at a
  have a' : (R.relations m S).Admits (-f) := a
  simpa only [neg_neg] using a'.neg

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
