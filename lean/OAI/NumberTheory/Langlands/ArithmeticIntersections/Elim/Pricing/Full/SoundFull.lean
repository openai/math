module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Sound
public import OAI.NumberTheory.Langlands.WireSys.RankHom
import OAI.NumberTheory.Langlands.ReverseCongr
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Rational
import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange

/-!
# Reverse degree estimates from fullness
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Full

open WireSys

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {W : WireSys C}
  [W.Complete] {P : Pricing S W} (h : P.Full)

theorem pair_reverse {A B : C} (x : S.sym A) (y : S.sym B) :
    letI := h.independent
    (W.pair A B).Reverse (P.degree x) (P.degree y) (P.degree (S.tensor x y)) :=
  letI := h.independent
  ⟨P.le_cyl x y, P.le_lcyl x y, fun J K hj hk =>
    h.upper x y J K (hj.mono (fun _ => (P.rational_iff x _).mpr))
      (hk.mono (fun _ => (P.rational_iff y _).mpr))⟩

variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D]
  {F : TFun C D} (e : W.EmbOver F (ofCategory D)) (he : e.FrameOnto)
  {X Y : D} (x : S.Framed F X) (y : S.Framed F Y)

include h

theorem dense_framed : Dense {p : Sb X | P.framedDegree e he x p ≠ ⊥} := by
  intro p
  obtain ⟨q,rfl⟩ := e.frame_surjective x.frame he p
  have c : Isometry (e.frame x.frame) := .of_dist_eq (e.dist_frame _)
  refine Set.MapsTo.closure ?_ c.continuous (h.denseRat x.wire q)
  intro p hp
  change P.framedDegree e he x (e.frame x.frame p) ≠ ⊥
  rw [framedDegree_frame]
  exact (P.rational_iff _ _).mp hp

variable [LengthComplete D]

theorem reverse_framed :
    (Sb.pair X Y).Reverse (P.framedDegree e he x) (P.framedDegree e he y)
      (P.framedDegree e he (x.tensor y)) := by
  have c {A : D} (z : S.Framed F A) :
      (P.degree z.sym).Correspond (L := _) (M := Sb A)
        (P.framedDegree e he z) (e.frameIso z.frame he) :=
    ⟨e.rk_frame _, P.framedDegree_frame e he z⟩
  let := h.independent
  refine (h.pair_reverse x.sym y.sym).congr (c x) (c y) (c (x.tensor y)) ?_ ?_
  · exact e.frame_cyl x.frame y.frame
  · intro b
    rw [Sb.pair_right, ← TensorPP.ofCategory_lcyl]
    exact e.frame_lcyl x.frame y.frame b
