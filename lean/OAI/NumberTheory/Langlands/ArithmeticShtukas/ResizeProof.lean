module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.ResizeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Horizontal
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Flexible.Frames
import OAI.NumberTheory.Langlands.ArithmeticShtukas.WideService.CoastResize.StretchFee
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Hired.Post
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.WideFilm.TallReceipt

/-!
# Resizing bonuses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Emission Vice

lemma resizeLawProof [PairYears.HorizontalLaw] [Lab.BookLaw] [Price.InitialAPI] :
    ResizeLaw where
  frames law f o := f.frames law o
  resizes := by
    intro F _ _ g L _ _ G s Ang x y Ω P Q v R m a law f h k I U p A i hp hi d e r q ν
    have t := timing P x U Ω d ν
    have u := timing P x U Ω e ν
    have sq := f.frames law h.toOpen t u q hp hi
    have fee := k.timed t u q y hp (hi.pal.1.trans hi.pal.2)
    have eq := sq.charge (e := v.coupon d) (f := a)
      law (h.receipt t hp hi) (h.receipt u hp hi) q.pos fee
    exact eq

end OAI.NumberTheory.Langlands.ArithmeticShtukas
