module
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Backing
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Slide

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Track

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

/-- Diagonal session. -/
@[internal] def peal (L : Line) (H : Shape) : Keys E :=
  plane (timing L) H

theorem peal_ok (L : Line) {H : Shape} (h : Briefly H) :
    Cheap (peal (E:=E) L H) :=
  plane_ok (by brief) h

/-- All of a diagonal session except the chosen lead. -/
@[internal] def bed (j : Marker) (L : Line) (H : Shape) : Keys E :=
  backing j L ⋈ rear (uni H)

variable {H : Shape}

theorem bed_ok (j : Marker) (L : Line) (h : Briefly H) : Bed j (bed (E:=E) j L H) :=
  ⟨(backing_ok ..).joint (rear_ok (by brief)),
    (backing_zone j L).joint (rear_zone (stays_aux _) _)⟩

variable (j : Marker)

theorem bed_same {L K : Line} (e : ∀ i, i ≠ j → L i = K i) :
    bed (E:=E) j L H = bed j K H := by rw [bed,bed,backing_same _ e]

variable [Oven V] {c : Console E V}

theorem peel (L : Line) (h : Briefly H) :
    (c.rise (peal L H)).Near snipS (c.rise (voice (lead j) (L j) ⋈ bed j L H)) := by
  refine c.match_word (by trop) (by trop) (peal_ok L h).fit
    ((voice_ok ..).joint (bed_ok j L h).cost).fit ?_
  intro n _
  rw [peal,plane,jointKeys_val,jointKeys_val,bed,jointKeys_val]
  have r := backing_relates (E:=E) j L n
  rw [jointKeys_val] at r
  exact (r.prod (.refl _)).trans (assoc ..)

namespace Book

variable (b : Book c)
include b

/-- A one-signal move echoes that on the single voice. -/
theorem peal_echo (h : Briefly H) {L K : Line} (e : ∀ i, i ≠ j → L i = K i) :
    Echo snipS (c.rise (peal L H)) (c.rise (peal K H))
      (c.rise (voice (lead j) (L j))) (c.rise (voice (lead j) (K j))) := by
  refine (Echo.near (Track.peel j L h) (Track.peel j K h)
    (play_mod c (peal_ok L h).fit (peal_ok K h).fit)).trans ?_
  rw [bed_same _ e]
  exact b.left (left_voice ..) (left_voice ..) (bed_ok j K h).right

/-- For two lines, cost decomposes between one coordinate and everything else. -/
theorem peal_cost (h : Briefly H) (L K : Line) :
    (sqd c (peal L H) (peal K H)).val =ₐ[acc.v]
      (sqd c (voice (lead j) (L j)) (voice (lead j) (K j))).val +
      (sqd c (bed j L H) (bed j K H)).val := by
  have n := sqd_echo c (Echo.near (Track.peel j L h) (Track.peel j K h)
    (play_mod c (peal_ok L h).fit (peal_ok K h).fit))
  trop [b.decouple (L j) (K j) (bed_ok j L h) (bed_ok j K h)]

/-- Increment for the peal path. -/
theorem peal_increment (h : Briefly H) {L K Z : Line}
    (e : ∀ i, i ≠ j → L i = K i) (a : Z j = L j) :
    (sqd c (peal Z H) (peal K H)).val - (sqd c (peal Z H) (peal L H)).val =ₐ[acc.v]
      (sqd c (voice (lead j) (L j)) (voice (lead j) (K j))).val := by
  have t := b.peal_cost j h Z K
  have s := b.peal_cost j h Z L
  rw [a] at t s
  rw [sqd_self,bed_same j e] at s
  rtrop
