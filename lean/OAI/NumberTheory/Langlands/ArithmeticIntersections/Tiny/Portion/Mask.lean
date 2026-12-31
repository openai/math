module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.Portion.Keep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.Aisle.Paste

/-! # Pasting on nodes -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
open MeasureTheory Filter LMS Node Raw
open scoped Topology

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

variable {D : Console R i} {H : D.Playback} {p : Recipe P i}

namespace Portion

variable (v : Portion H p) (hp : ∀ r, Plump (p.dish r))
variable {a : P.Table} {A : Row L.cat}

open scoped Classical
include hp

lemma seen_paste {s : ∀ r, Set (P.Ω' i r)}
    (hs : ∀ r, MeasurableSet[(p.dish r).σ] (s r))
    {u w : H.receiver.Points A} (hu : p.Seen H.receiver u) (hw : p.Seen H.receiver w) :
    p.Seen H.receiver (fun e => if e ∈ P.V.internalSet s then u e else w e) := by
  obtain ⟨a,ha,x,hxc,hx⟩ := hu
  obtain ⟨y,hyc,hy⟩ := hw.reseat ha
  let z : P.Data i a := fun j => if j.ω ∈ s (j.m,j.n) then x j else y j
  refine ⟨a,ha,z,?_,?_⟩
  · filter_upwards [hxc,hyc] with r hx hy
    exact (hp r).ite hx hy (hs r)
  · intro e
    have he : e ∈ P.V.internalSet s ↔ ∀ᶠ r in P.V.f, e.rep r ∈ s r := by
      conv_lhs => rw [e.eq_cls_rep]
      exact P.V.cls_mem_internalSet ..
    dsimp only
    split
    · refine (hx e).congr ?_
      filter_upwards [he.mp ‹_›] with r hr
      simp only [Receiver.signals,z]
      rw [ite_eq_left hr]
    · refine (hy e).congr ?_
      filter_upwards [Ultrafilter.eventually_not.mpr (he.not.mp ‹_›)] with r hr
      simp only [Receiver.signals,z]
      rw [ite_eq_right hr]

/-- With plump dishes, also arbitrary pasting by measurable sets. -/
theorem paste {f g : ∀ e : p.Sample, v.slice.site e A}
    (hf : Aisle v.d f) (hg : Aisle v.d g)
    {s : Set p.Sample} (hs : NullMeasurableSet s p.law) :
    Aisle v.d (fun i => if i ∈ s then f i else g i) := by
  refine Aisle.pastes_null ?_ hs hf hg
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨t, ht, rfl⟩
  refine Aisle.scalar ?_
  intro B x y
  refine Aisle.of_rep (v.represents ?_)
  have scalar (x) := (p.family H.receiver).shift ((p.family H.receiver).zero B) x
  simp only [Embedding.map_shift,Embedding.map_zero]
  simp only [apply_ite (shift _)]
  exact seen_paste hp ht (scalar x) (scalar y)

end Portion
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
