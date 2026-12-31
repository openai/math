module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Cornice
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PaintAPI
import OAI.NumberTheory.Langlands.BlochKato.Crossover.Capture
import OAI.NumberTheory.Langlands.BlochKato.Warp.Gesture
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.ArithmeticGeometry.Langlands.BareProduct.BareScore

/-!
# Product rules: regular and first-moment
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Crossover

open ArithmeticGeometry.Langlands Combinatorics.Langlands

open Section ArithmeticIntersections.Packet

section

variable {L : Type} [CompleteLattice L] [Ranked L]
variable [MulAction Sym L] [RankAction Sym L]

variable [CutOK L]

private lemma independent (h : BareProduct L) {x y : Score L} (ha : Apart x y) :
    (x+y).law = (x.law.prod y.law).map (fun p => p.1+p.2) := by
  obtain ⟨s,t,hs,ht,hx,hy,hd⟩ := ha
  obtain ⟨p,hp,hq⟩ := h.fork hs ht hd
  have m : p.leftHom.mapScore x = x := by
    ext a
    exact hp (x.ge a) fun g hg => congrArg (·.ge a) (hx g hg)
  have n : p.rightHom.mapScore y = y := by
    ext a
    exact hq (y.ge a) fun g hg => congrArg (·.ge a) (hy g hg)
  simpa only [IndepPair.tensor,m,n] using p.law_tensor x y

end

open Fam

public theorem roll {D : DivSys} (F : Fam D) [Scene F] [F.Sound]
    [AxisAPI] [BasicAPI] [RRAPI] [OrdinaryAPI] [PaintAPI] [Scope.SunAPI]
    [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]
    (hs : F.Swept) (hl : F.Localized) :
    Sheet F ∧ F.Eaves := by
  have p := Warp.bare hs hl
  refine ⟨⟨p, fun x y => x.gt_add y, independent p, p.centered_dist_sq, ?_⟩, ?_⟩
  · intro _ _ A B a b h
    obtain ⟨_,w⟩ := Warp.arrange hs p (fun k => F.rr.regular_good (a k))
      (fun k => F.rr.regular_good (b k)) h
    exact capture w (fun i => ⟨(w i).zero, fun k => a k i⟩) (fun i => ⟨(w i).zero, fun k => b k i⟩)
  · intro i _ _ A B a b h
    obtain ⟨_,w⟩ := Warp.arrange hs p a b h
    exact crop (w i)

end OAI.NumberTheory.Langlands.BlochKato.Crossover
