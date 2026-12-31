module

public import OAI.NumberTheory.Langlands.BlochKato.Link
import OAI.NumberTheory.Langlands.Mark.Register
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Thermal bars in lofts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato


open Section ArithmeticIntersections.Packet Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]


namespace Cart.Loft

variable {C : Cart F} {R : Scope F.Generic F.Model} {P : R.Pool}
  (h : C.Loft R P)
include h

variable {s t : Set Wire}

theorem bar_dist (a b) :
    dist (C.bar R s a) (C.bar R s b) = dist (C.amb.line s a) (C.amb.line s b) := by
  let x := C.heat.line s a
  let y := C.heat.line s b
  refine (h.beam.sun_ext.dist_eq x.val y.val).trans ?_
  change dist x y = dist (C.hom.mapCentered x) (C.hom.mapCentered y)
  simp [RankHom.dist_mapCentered]

variable [Fam.SweepAPI]

theorem line_on (hs : IsReg s) (a) : On s (C.amb.line s a).val :=
  let i := h.cart.amb.line_on a hs
  ⟨hs, fun g e => congrArg Centered.val (i.2.1 g e),
   fun c e => congrArg Centered.val (i.2.2 c e)⟩

theorem bar_on (hs : IsReg s) (a) : On s (C.bar R s a) :=
  let i := h.line_on hs a
  ⟨hs, fun g e => by rw [Cart.bar, ← h.beam.ren.sun, i.2.1 g e],
    fun c e => by rw [Cart.bar, ← h.beam.gate.sun, i.2.2 c e]⟩

variable [StabilizeAPI]

theorem fuel_line (hs : IsReg s) (a) : Fueled P (C.amb.line s a).val := by
  have := h.cart.cone
  obtain ⟨A,p,rfl⟩ := hs.exists_place
  intro b hb
  change R.sun (dilate b (C.core.line _ a).val) ∈ _
  rw [← h.cart.draw_anchor, ← h.cart.draw_dilate, dilate_anchor _ _ _ hb, h.cart.draw_anchor]
  exact h.bar hs _

variable [Scope.SunAPI]

omit [StabilizeAPI] in
theorem bar_zero (hs : IsReg s) : C.bar R s 0 = 0 := by
  rw [Cart.bar,h.cart.amb.line_zero hs]
  exact h.valid.sf.sun_zero

omit [StabilizeAPI] in
theorem dist_bar (hs : IsReg s) (a b) :
    dist (C.bar R s a) (C.bar R s b) = |a-b| * dist (C.bar R s 1) 0 := by
  rw [h.bar_dist, h.cart.amb.dist_line _ _ hs]
  congr 1
  symm
  exact h.valid.sf.sun_norm _

variable [Scope.RoomAPI]

theorem sun_lines (hs : IsReg s) (ht : IsReg t) (d : Disjoint s t) (a b) :
    R.sun (C.amb.tensor (C.amb.line s a) (C.amb.line t b)).val =
      P.tensor (C.bar R s a) (C.bar R t b) :=
  h.sun_add (h.fuel_line hs a) (h.fuel_line ht b)
    (apart_of_on (h.line_on hs a) (h.line_on ht b) d)

theorem bar_tensor (hs : IsReg s) (ht : IsReg t) (d : Disjoint s t) (a) :
    C.bar R (s ∪ t) a = P.tensor (C.bar R s a) (C.bar R t a) := by
  rw [Cart.bar, h.cart.amb.line_tensor _ hs ht d, h.sun_lines hs ht d]

theorem control (hs : IsReg s) (ht : IsReg t) (d : Disjoint s t)
    (c : Circuit) (m : Moves (s ∪ t) c) (e : ∀ q, Agree s (c q) q) {a b} (g : b ≤ a) :
    c • P.tensor (C.bar R s a) (C.bar R t b) = P.tensor (C.bar R s a) (C.bar R t b) := by
  rw [← h.sun_lines hs ht d, ← h.beam.gate.sun]
  rw [← Centered.val_smul, h.cart.amb.control c hs ht d m e g]

end Cart.Loft

end OAI.NumberTheory.Langlands.BlochKato
