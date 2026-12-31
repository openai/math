module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Amplification
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutSquare

/-!
# Replay in magnification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter
open scoped Pointwise

/-- A bare interval amplified by an independent foil. -/
structure Side (S : Space) (k : ℕ) where
  r : Set Wire
  B : ZIdx → Ivl S
  foil : Foil k r B
  I : Ivl S
  bare : I.Bare
  apart : Apart r I

namespace Side

variable [Zoom] {S : Space} {k : ℕ}

abbrev coeff (i : Side S k) := zIvl k i.B
abbrev up (i : Side S k) := i.I.amp i.coeff
abbrev payload (i : Side S k) (x : Cut S) := i.I.ampSub i.coeff x

/-- Amplify an arrow between the base intervals. Use with same foil. -/
abbrev carry (i j : Side S k) (a : Cut S) := i.I.ampRel j.I i.coeff a

end Side

/-- Playback downstairs of relations in magnification.
Each individual playback provides a *partial* map (written as a relation).
It respects equalities exactly, composition, etc. Each amplified
relation gets played back eventually (any play filter); each fixed arrow
with same foil gets played back as itself eventually.

Example: `p.ReRel i j a b` for `p : Playback S` means `a` from `i.up` to
`j.up` replays to `b` from `i.I` to `j.I`.
-/
class Replay [Zoom] (S : Space) (k : ℕ) where
  ReSub (p : Playback S) (i : Side S k) (x : Cut (zoom S k)) (x' : Cut S) : Prop
  ReRel (p : Playback S) (i j : Side S k) (a : Cut (zoom S k)) (a' : Cut S) : Prop
  le_iff {p i x x' y y'} : ReSub p i x x' → ReSub p i y y' → (x ≤ y ↔ x' ≤ y')
  rel {p i j a b} : ReRel p i j a b → a.Rel i.up j.up
  rel' {p i j a b} : ReRel p i j a b → b.Rel i.I j.I
  eq_iff {p i j a a' b b'} : ReRel p i j a a' → ReRel p i j b b' → (a = b ↔ a' = b')
  lo {p i j a a'} : ReRel p i j a a' → ReSub p i i.up.lo i.I.lo
  hi {p i j a a'} : ReRel p i j a a' → ReSub p i i.up.hi i.I.hi
  image {p i j a a' x x'} :
    ReRel p i j a a' → ReSub p i x x' → ReSub p j (a.image x) (a'.image x')
  rev {p i j a a'} : ReRel p i j a a' → ReRel p j i a.rev a'.rev
  seq {p i j m a a' b b'} :
    ReRel p i j a a' → ReRel p j m b b' → ReRel p i m (a ≫ₖ b) (a' ≫ₖ b')
  ev_replay (F : PlayFilter S) (i j : Side S k) {a : Cut (zoom S k)} (ha : a.Rel i.up j.up) :
    ∀ᶠ p in F.f, ∃ b, ReRel p i j a b
  ev_payload (F : PlayFilter S) (i : Side S k) {x} (hx : i.I.Has x) (hd : Apart i.r x) :
    ∀ᶠ p in F.f, ReSub p i (i.payload x) x
  ev_carry (F : PlayFilter S) (i j : Side S k) (er : i.r = j.r) (eB : i.B = j.B)
    {a : Cut S} (ha : a.Rel i.I j.I) (hd : Apart i.r a) :
    ∀ᶠ p in F.f, ReRel p i j (i.carry j a) a
  ev_replay_supported (F : PlayFilter S) (i j : Side S k)
    {a : Cut (zoom S k)} (ha : a.Rel i.up j.up) {s} (hs : Local s)
    (hi : i.r ⊆ s) (hj : j.r ⊆ s) (hi' : Supports s i.I) (hj' : Supports s j.I)
    (hsa : Supports s a) :
    ∀ᶠ p in F.f, ∃ b, ReRel p i j a b ∧ Supports s b

namespace Replay.ReSub
export Replay (le_iff)
end Replay.ReSub

namespace Replay.ReRel
export Replay (rel rel' eq_iff lo hi image rev seq)
end Replay.ReRel

namespace Playback
export Replay (ReSub ReRel)
end Playback

namespace PlayFilter
export Replay (ev_replay ev_payload ev_carry ev_replay_supported)
end PlayFilter

variable [Zoom] {S : Space} {k : ℕ} [Replay S k]
variable {p : Playback S} {i j : Side S k}

lemma Replay.ReSub.eq_iff {x x' y y'} (hx : p.ReSub i x x') (hy : p.ReSub i y y') :
    x = y ↔ x' = y' := by
  rw [le_antisymm_iff, hx.le_iff hy, hy.le_iff hx, ← le_antisymm_iff]

namespace Replay.ReRel

variable {a a'} (ha : p.ReRel i j a a')
include ha

lemma mulVal : p.ReSub j a.mulVal a'.mulVal := by
  rw [← ha.rel.image_lo, ← ha.rel'.image_lo]
  exact ha.image ha.lo

lemma ran : p.ReSub j a.ran a'.ran := by
  rw [← ha.rel.image_hi, ← ha.rel'.image_hi]
  exact ha.image ha.hi

lemma ker : p.ReSub i a.ker a'.ker := by simpa using ha.rev.mulVal

lemma dom : p.ReSub i a.dom a'.dom := by simpa using ha.rev.ran

lemma hom (h : a.Hom i.up j.up) : a'.Hom i.I j.I :=
  ⟨ha.rel',(ha.dom.eq_iff ha.hi).mp h.dom,(ha.mulVal.eq_iff ha.rev.lo).mp h.mulVal⟩

lemma epic (h : a.Epic i.up j.up) : a'.Epic i.I j.I :=
  ⟨ha.hom h.hom,(ha.ran.eq_iff ha.rev.hi).mp h.ran⟩

lemma iso (h : a.Iso i.up j.up) : a'.Iso i.I j.I :=
  ⟨ha.hom h.hom,ha.rev.hom h.rev_hom⟩

end Replay.ReRel

section
omit [Replay S k] in
lemma Replay.amplification (r : ∀ S k, Replay S k) : Amplification where
  replay_iso {S} hs {k _ _ _ _} hb hc {_ _} hi hj hbi hcj {a} ha {t} ht hr hst hti htj hta {T} hT := by
    let := r S k
    let i : Side S k := ⟨_,_,hb,_,hi,hbi⟩
    let j : Side S k := ⟨_,_,hc,_,hj,hcj⟩
    have ev (l : Side S k) (f : T → Cut S) :
        ∀ᶠ p in hs.play.f, ∀ z, l.I.Has (f z) → Apart l.r (f z) →
          p.ReSub l (l.payload (f z)) (f z) := by
      have := hT.to_subtype
      exact eventually_countable_forall.mpr fun z => eventually_all.mpr fun hx =>
        eventually_all.mpr (hs.play.ev_payload l hx)
    obtain ⟨p, ⟨b,hb',htb⟩,hx,hy⟩ :=
      ((hs.play.ev_replay_supported i j ha.hom.rel ht hr hst hti htj hta).and
        ((ev i (fun z => z.1.1)).and (ev j (fun z => z.1.2)))).exists
    refine ⟨b,hb'.iso ha,htb,?_⟩
    intro x y hxy hx' hy' hd hd'
    exact ((hb'.image (hx ⟨_,hxy⟩ hx' hd)).eq_iff (hy ⟨_,hxy⟩ hy' hd')).symm

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
