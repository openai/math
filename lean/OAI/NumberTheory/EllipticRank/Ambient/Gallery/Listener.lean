module

public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Feed
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Readout
public import OAI.NumberTheory.EllipticRank.FQ.Bounded

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable (z : Run) {R T : z.Reg}

@[internal] def heard (x : z.Pool R) (f : z.Via R T) : ℝˢ := ℙᵖ(P.heardEnt x f)

variable {x : z.Pool R}

lemma Feed.plain {z : Run} {R : z.Reg} {x : z.Pool R} (h : z.Feed x) :
    ℙᵖ(P.Plain x) := by
  have s : z.feed.countOre x ≤ z.feed.M ^ 5 := by trop [h.fine]
  have q := h.cue
  pstd with q s; exact ⟨q,by exact_mod_cast s⟩

lemma listen (ω : Oracle.Eye) {F : Oracle.Read} {v} (b : Oracle.Bounded F)
    (e : ∀ w, z.feed.Good w → F w = v) :
    ω.eval F =ₐ[z.G.v] v := by
  obtain ⟨w,d,l⟩ := z.feed.optimistic ω b
  obtain ⟨w',d',l'⟩ := z.feed.pessimistic ω b
  rw [e w d] at l
  rw [e w' d'] at l'
  trop only [l,l']

/-- Wiring read on a feed: image dimension matches physical entropy
(after normalization, in residue), since Gate's plain commitment
forces the oracle value. -/
lemma size_image (h : z.Feed x) (f : z.Via R T) :
    ((z.rc x).image f).dim.val =ₐ[z.G.v] z.heard x f := by
  refine (z.press.fee_ingot h.fine f).symm.trans ?_
  refine z.listen _ (z.feed.feeMap_bounded x f) ?_
  have b := h.plain
  pstd with b
  intro w hw; exact P.cold_heard b hw f

end Run

end OAI.NumberTheory.EllipticRank.Casting
