module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Step

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
open Heat _root_.OAI.NumberTheory.RankCircuits.Normal

namespace Deck

variable {d : Deck (room Ω pos)}
variable {f : Fuel} {g : Gain} {v : Weights} {n : ℕˢ} {sd a : ℝˢ}

/-- Compare hot energies along walk; total change tiny through accuracy.
Thus can compute final energy even removing residual blur
(tiny distance, now know energy moderate). Gives squared-tail law. -/
theorem Late.clt (l : d.Late f) (free : d.Free) (w : Walk f g v n sd)
    (m : accuracy.Mod a) (b : Bit) :
    ((d.line g v b N).tail2 0 (G.res a)).val =ₐ[accuracy.v] htail sd a ^2 := by
  let H (i) := hot G a (blur f g v i) m (w.soft i)
  let F (i) := (d.line g v b i).bend (H i)
  have soft (i) : (H i).Gentle (aim G) 1 := hotSoft _ _ _ _ _ (by rtrop)
  have bridge : (F n).energy =ₐ[aim G] (F 0).energy :=
    tiny_span w.le w.size (fun j => (F j).energy)
      (by unfold F H; legal) (l.step free w m b)
  let O := (0 : (room Ω pos).Ray).bend (H 0)
  have oz : O ≈ᵣ[aim G] F 0 :=
    ((l.plays.line g v b).zero.symm.mono (by rtrop)).bend (soft 0)
  have op : O.energy = G.res (htail (blur f g v 0) a ^2) :=
    hot_zero a _ m (w.soft _)
  have mo : O.Mild (aim G) := Ray.Mild.zero.bend (soft 0)
  have energy : (F n).energy =ₐ[aim G] O.energy := by trop only [bridge,oz.energy mo]
  have mn : (F n).Mild (aim G) := by trop only [energy,mo]
  have close : F n ≈ᵣ[aim G] (d.line g v b N).bend (hot G a 0 m (by trop)) :=
    (((l.plays.finish _ _ _ w.le w.short).symm.mono (by rtrop)).bend (soft n)).trans
      (fade a _ m (w.soft n) (by rw [w.last]; trop) _)
  have close_sq := close.energy mn
  rw [off] at close_sq
  xrtrop only [energy,op,close_sq,m,w.bound,w.first,w.soft 0,
    htail_lip (blur f g v 0) a sd a]

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
