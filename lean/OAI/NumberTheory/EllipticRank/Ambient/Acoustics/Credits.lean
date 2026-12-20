module

public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Cutout
public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Reservations

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

namespace Playhouse

variable (z : Playhouse) [z.OffBook]

lemma curtain : ℙᵖ(P.Curtained) := by
  have a : z.high.overhead ≤ z.fader := by trop only [z.upper.2.2,z.fader_eq]
  have b := z.fold_covers
  have c := z.trim_covers.le
  pstd with a b c
  exact ⟨a,b,c⟩

lemma master_mem : z.master ≤ z.fader := by trop only [z.facts.1,z.fader_eq]

end Playhouse

variable [PrismAPI] [Spectrum.WAPI]

namespace Advert
variable {z : Playhouse} [z.OffBook] {v : View}
  {f : Advert z} {k : z.Ticket} {e h : ℝˢ}

theorem Keeps.sharp (s : f.Keeps v k e h) (fit : f.Fit)
    (y : f.y ≤ f.s.mu) (l : f.total ≤ e) :
    (z.showing v).Sharp k := by
  refine ⟨f.total + hcard z.Pod * (2/(z.n : ℝˢ)) + 1/z.n, ?_, ?_⟩
  · have t := fit.span.2.2.1.trans z.master_mem
    have nn j := (fit.range j).1
    have c := z.curtain
    have d := z.score
    have p := s.stamp
    pstd with t nn c d p y
    let := d.laws
    rw [Nat.card_fin]
    exact fun _ a => (Flyer.release c p a).peak c t y nn
  · trop only [s.rate,l,z.facts.2.1,z.pods,v.range]

end Advert

namespace Playhouse

variable (z : Playhouse) [z.OffBook] (v : View)

omit [PrismAPI] [Spectrum.WAPI] [z.OffBook] in
lemma size_mu {s} (h : z.Spot s) : z.Size s.mu :=
  ⟨s.mu_pos.le,(mul_le_of_le_one_right s.t_pos.le s.ell_lt.le).trans h.1⟩

theorem cube_sharp {x} (hx : z.Size x) :
    (z.showing v).Sharp (z.cubeKey x) := by
  refine (z.cube_keeps v hx).sharp (z.cube_fit hx) ?_ ?_
  · rw [cube,card_y]; exact Slot.mu_pos _ |>.le
  · rw [cube,card_total]

theorem card_sharp {s x A} (hs : z.Spot s) (hx : z.Size x) (hA : z.Handy A) :
    (z.showing v).Sharp (z.cardKey s x s.mu A) := by
  refine (z.card_keeps v hs hx (z.size_mu hs) hA).sharp
    (z.card_fit hs hx (z.size_mu hs) hA) ?_ ?_
  · rw [card_y,card_s]
  · rw [card_total,add_sub_cancel_right]

end Playhouse

end OAI.NumberTheory.EllipticRank.Casting
