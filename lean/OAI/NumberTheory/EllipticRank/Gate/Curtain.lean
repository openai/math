module
public import OAI.NumberTheory.EllipticRank.Gate.House
public import OAI.NumberTheory.EllipticRank.Inv.Bank
public import OAI.NumberTheory.RankCircuits.Prism

import OAI.NumberTheory.EllipticRank.Gate.RunInitial
import OAI.NumberTheory.EllipticRank.Gate.Encore.End
import OAI.NumberTheory.EllipticRank.Gate.Trip.Ready
import OAI.NumberTheory.EllipticRank.IPC.Bank

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open _root_.OAI.NumberTheory.EllipticRank.Inv OAI.NumberTheory.RankCircuits Spectrum

private theorem relax {P : Palette} {E E' : P.Extra} (k : P.Contract E)
    (s : ∀ m, E m ⊆ E' m) : P.Contract E' := by
  intro t d
  obtain ⟨p,h,l,c,f⟩ := k t d
  refine ⟨p,h,l,c,fun a mem => ?_⟩
  have u := f a mem
  cases a with
  | menu m =>
    change P.Prices _ _ _ at u
    exact ⟨u.supports,u.cap,u.abs_self,convexHull_mono (s m) u.extra⟩
  | _ => exact u

/-- Given Inventory, GATE offers a show to every theater supporting activation.
The construction uses symbolic masks, absorption ops, transaction quotes,
ordinary-packet agreements and lyric commitments to gate geometry. -/
public theorem audience [WAPI] [PrismAPI]
    (inventory : ∀ {P : Palette} {E : P.Extra}, P.Bank E → P.Contract E) :
    Audience := by
  intro t house
  obtain ⟨r,⟨q⟩⟩ := Script.play house
  have m := q.meets house.rolling
  obtain ⟨b⟩ := (q.ready house m).bank
  refine ⟨⟨r,q.cast,q.quality house.rolling,m,
    relax (inventory b) (fun _ _ quote => ?_)⟩⟩
  obtain ⟨_,song⟩ := q.chorus m quote
  exact ⟨q.price_readout m quote,song.voice house⟩
