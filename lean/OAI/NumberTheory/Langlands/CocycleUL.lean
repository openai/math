module

public import OAI.NumberTheory.Langlands.CocycleBasic
public import OAI.NumberTheory.Langlands.WireSys.UL.ULLabel
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import OAI.NumberTheory.Langlands.CocycleCalculus
import Mathlib.MeasureTheory.Measure.Support

/-!
# Ultraproduct transfer for cocycle equations

Ternary multiplication passes to representatives for labels in a Polish
group. Use measurable rectangles avoiding the multiplication graph.
-/

public section
namespace OAI.NumberTheory.Langlands

open Filter MeasureTheory Set Topology
open scoped Ac

variable {G : Type*} [Group G] [MeasurableSpace G]

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α] {x y z : Meter α G}

theorem Meter.HasMul.forbid [MeasurableMul₂ G] (h : x.HasMul y z)
    {s t u : Set G} (hs : MeasurableSet s) (ht : MeasurableSet t) (hu : MeasurableSet u)
    (hf : ∀ a ∈ s, ∀ b ∈ t, a * b ∉ u) :
    x.cell s ⊓ y.cell t ⊓ z.cell u = ⊥ := by
  rw [← h.joint.cell_prod hs ht, (h.read h.joint.left h.joint.right).cell_eq hu,
    ← (x.prod y).cell_inter (hs.prod ht) (measurable_mul hu)]
  convert (x.prod y).cell_empty using 2
  exact eq_empty_iff_forall_notMem.mpr fun _ e ↦ hf _ e.1.1 _ e.1.2 e.2

private theorem of_boxes [RankCC α]
    [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [BorelSpace G]
    (xy : x.Commute y) (xz : x.Commute z) (yz : y.Commute z)
    (h : ∀ s t u : Set G, MeasurableSet s → MeasurableSet t → MeasurableSet u →
      (∀ a ∈ s, ∀ b ∈ t, a * b ∉ u) → x.cell s ⊓ y.cell t ⊓ z.cell u = ⊥) :
    x.HasMul y z := by
  have hj := (xz.prod_left yz xy.joint).joint
  let m := (x.prod y).prod z
  refine (hj.left.left xy.joint).hasMul (hj.left.right xy.joint) hj.right ?_
  filter_upwards [Measure.support_mem_ae (μ := m.measure)]
  rintro ⟨⟨a,b⟩,c⟩ hmem
  by_contra hn
  have ho : IsOpen {p : (G × G) × G | p.1.1 * p.1.2 ≠ p.2} :=
    isOpen_ne_fun (by fun_prop) (by fun_prop)
  obtain ⟨w,u,hw,hu,hab,hc,hwu⟩ := isOpen_prod_iff.mp ho (a,b) c hn
  obtain ⟨s,t,hs,ht,ha,hb,hst⟩ := isOpen_prod_iff.mp hw a b hab
  have hp := (Measure.mem_support_iff_forall _).mp hmem _
    (((hs.prod ht).prod hu).mem_nhds ⟨⟨ha,hb⟩,hc⟩)
  apply hp.ne'
  rw [← m.cell_eq_bot_iff (((hs.prod ht).prod hu).measurableSet),
    hj.cell_prod (hs.prod ht).measurableSet hu.measurableSet,
    xy.joint.cell_prod hs.measurableSet ht.measurableSet]
  exact h _ _ _ hs.measurableSet ht.measurableSet hu.measurableSet
    fun a ha b hb hc ↦ @hwu ((a,b),a*b) ⟨hst ⟨ha,hb⟩,hc⟩ rfl

end

namespace WireSys.UL.RepLabel

variable {C : Ac} [Tensor C] {I : Type*} {U : UFrame I} {S : I → WireSys C} {T : WireSys C}
  {Q : UL U S T} {X Y Z : C}

theorem commute {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {x : ∀ i, (S i).Label X A} {y : ∀ i, (S i).Label X B} {x' y'}
    (hx : Q.RepLabel x x') (hy : Q.RepLabel y y')
    (h : ∀ᶠ i in U.f, (x i).Commute (y i)) : x'.Commute y' := by
  intro t ht s hs
  rw [← hy t, ← hx s, ← hx sᶜ, ← Q.cls_inf, ← Q.cls_inf, ← Q.cls_sup]
  exact Q.cls_congr (h.mono fun _ hi ↦ hi t ht s hs)

variable [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [BorelSpace G] [T.Complete]

theorem hasMul {x y z : ∀ i, (S i).Label X G} {x' y' z'}
    (hx : Q.RepLabel x x') (hy : Q.RepLabel y y') (hz : Q.RepLabel z z')
    (h : ∀ᶠ i in U.f, (x i).HasMul (y i) (z i)) : x'.HasMul y' z' := by
  refine of_boxes (hx.commute hy (h.mono fun _ hi ↦ hi.joint.commute))
    (hx.commute hz (h.mono fun _ hi ↦ hi.left.commute))
    (hy.commute hz (h.mono fun _ hi ↦ hi.right.commute)) (fun s t u hs ht hu hf ↦ ?_)
  rw [← hx s, ← hy t, ← hz u, ← Q.cls_inf, ← Q.cls_inf, ← Q.cls_bot]
  exact Q.cls_congr (h.mono fun _ hi ↦ hi.forbid hs ht hu hf)

theorem triangle {x : ∀ i, (S i).Label (X ⊗ₒ Y) G} {y : ∀ i, (S i).Label (Y ⊗ₒ Z) G}
    {z : ∀ i, (S i).Label (X ⊗ₒ Z) G} {x' y' z'}
    (hx : Q.RepLabel x x') (hy : Q.RepLabel y y') (hz : Q.RepLabel z z')
    (h : ∀ᶠ i in U.f, (S i).Triangle X Y Z (x i) (y i) (z i)) :
    T.Triangle X Y Z x' y' z' :=
  (hx.cyl12 Z).hasMul (hy.lcyl X) (hz.cyl13 Y) h

theorem isCocycle {p : ∀ i, (S i).Label (X ⊗ₒ X) G} {p'}
    (hp : Q.RepLabel p p') (hX : 0 < T.mass X)
    (h : ∀ᶠ i in U.f, (S i).IsCocycle X (p i)) : T.IsCocycle X p' :=
  ⟨hX, hp.triangle hp hp (h.mono fun _ hi ↦ hi.triangle)⟩

theorem connects {p : ∀ i, (S i).Label (X ⊗ₒ X) G} {q : ∀ i, (S i).Label (Y ⊗ₒ Y) G}
    {r : ∀ i, (S i).Label (X ⊗ₒ Y) G} {p' q' r'}
    (hp : Q.RepLabel p p') (hq : Q.RepLabel q q') (hr : Q.RepLabel r r')
    (h : ∀ᶠ i in U.f, (S i).Connects X Y (p i) (q i) (r i)) :
    T.Connects X Y p' q' r' :=
  ⟨hp.triangle hr hr (h.mono fun _ hi ↦ hi.left),
   hr.triangle hq hr (h.mono fun _ hi ↦ hi.right)⟩

variable [∀ i, (S i).Complete] [∀ i, (S i).Independent]

theorem eq_cross {x : ∀ i, (S i).Label X G} {y : ∀ i, (S i).Label Y G} {x' y' z'}
    (hx : Q.RepLabel x x') (hy : Q.RepLabel y y')
    (hz : Q.RepLabel (fun i ↦ (x i).cross (y i)) z') :
    z' = x'.cross y' :=
  ((hx.cyl _).hasMul ((hy.lcyl _).map _ measurable_inv) hz
    (.of_forall fun _ ↦ Meter.hasMul_cross ..)).eq.symm

theorem splits {p : ∀ i, (S i).Label (X ⊗ₒ X) G} {u : ∀ i, (S i).Label X G} {p' u'}
    (hp : Q.RepLabel p p') (hu : Q.RepLabel u u')
    (h : ∀ᶠ i in U.f, (S i).Splits X (p i) (u i)) : T.Splits X p' u' :=
  hu.eq_cross hu (hp.congr h)

end OAI.NumberTheory.Langlands.WireSys.UL.RepLabel
