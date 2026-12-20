module
public import OAI.NumberTheory.RankCircuits.Crystal.Skywalk
public import OAI.NumberTheory.RankCircuits.Lantern.Consortium
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
set_option synthInstance.maxSize 4096

open Tunnel Playbill Ramp Leaf
set_option linter.unusedSectionVars false

variable [PlaceAPI] [Rails] (z : Archive) [z.Ukulele] [z.Printer] [z.Weld]
  {s : Slot} {l : Low s}

/-- Pool a vertical permutation matching payloads locally in RMS. -/
lemma onto_perm (f : HPerm (Actor z.E)) (x y : z.Cast)
    (ex : z.Exposed l (z.enact x)) (ey : z.Exposed l (z.enact y))
    (h : ∀ t r d, z.Hum (fun w => y (f (satActor t r d w))) (fun w => x (satActor t r d w))) :
    z.poolPerm s f (z.onto l (z.enact x)) = z.onto l (z.enact y) := by
  have n : (z.driveActor (z.k.pm f) (z.enact x)).Near pressS (z.enact y) :=
    z.near_perm f x y h
  have u := ((z.driveActor (z.k.pm f)).embeds.fits_iff _).mpr ex.fits
  have e := (z.forward.eq_iff u ey.fits).mpr (by rtrop only [n])
  have k := varnish_pm z.E f
  rw [z.forward_actor k ex.fits] at e
  rw [onto_eq,onto_eq,← e]
  exact ((z.express l).map_ship (z.express_varnish l k) _).symm

variable [z.PrinterOK]

abbrev LaneFilm := Tile ⟶ᵢ Ear z.E ⟶ᵢ z.Ink

def Records (x : z.Cast) (u : z.LaneFilm) := ∀ a, x a = u (ifst a) (seen a)

def Coincides (u v : z.LaneFilm) (p : HPerm (Packet z.E)) :=
  ∀ t, z.Hum (fun w => v t (hitEar p w)) (u t)

variable {z} {I : NSA.Obj.{0}}

/-- Suitability and uniform silence, recorded for `screen_eq`. -/
structure Filmed (l : Low s) (X : Packet z.E ⟶ᵢ I) (strong : Hy Bool)
    (x : z.Cast) (u : z.LaneFilm) : Prop where
  thin : ThinArrow X
  records : z.Records x u
  exposed : z.Exposed l (z.enact x)
  silent : ∀ p, Preserves X strong p → Brief z.songbook.budget p → z.Coincides u u p

variable {X : Packet z.E ⟶ᵢ I} {strong : Hy Bool} {x : z.Cast} {u : z.LaneFilm}

def Admit (X : Packet z.E ⟶ᵢ I) (strong : Hy Bool) (p : Chart z.E) :=
  ∀ t r, p t r ∈ z.songbook.catalog ∧ Preserves X strong (p t r)

-- same predicate with explicit catalogue, for internal choices
@[internal] def AdmitFilm (cat : IPred (HPerm (Packet z.E)))
    (X : Packet z.E ⟶ᵢ I) (strong : Hy Bool) (p : Chart z.E) :=
  ∀ t r, p t r ∈ cat ∧ Preserves X strong (p t r)

private theorem frame_eq (b : Filmed (z:=z) l X strong x u) (g : Program z.E)
    (mega : Megaphone z.songbook.budget X strong z.songbook.catalog g)
    {p : z.k.Iris → Chart z.E} (ok : ∀ i, z.Stop s i.p → Admit (z:=z) X strong (p i))
    {a} (h : z.Sticker a (fun i => showtime (frame g (p i)))) :
    a (z.onto l (z.enact x)) = z.onto l (z.enact x) := by
  have e := b.records; unfold Records at e
  rcases mega with h₁ | ⟨q,bq,h₂⟩
  · refine h.cast b.exposed b.exposed fun i hp j => ?_
    obtain ⟨t,r,d,w,rfl⟩ := as_sat j
    rw [showtime_sat,frame_row,h₁ _ (ok i hp t r).1 d w]
    simp [e]
  · let f : Theatre z.E := opack fun _ => opack fun _ => control q
    have f₁ t r : f t r = control q := by unfold f; standardize; rfl
    have eq : a = z.poolPerm s (showtime f) := by
      refine h.eq (z.sticker_poolPerm l _) fun i hp => ?_
      apply congrArg showtime
      exact arr_ext fun t => arr_ext fun r => by rw [frame_row,f₁,h₂ _ (ok i hp t r).1]
    rw [eq]
    apply z.onto_perm _ _ _ b.exposed b.exposed
    intro t r d
    have fx w : isnd (control q (ipair d w)) = hitEar (q d) w := by standardize; rfl
    simpa [showtime_sat,f₁,e,fx] using b.silent _ (bq d).1 (bq d).2 t

/-- Lift uniform silence to fixation for an adaptive screen sticker. -/
theorem screen_eq (b : Filmed (z:=z) l X strong x u)
    {p : Irises z.E ⟶ᵢ Chart z.E} (ok : ∀ i : z.k.Iris, z.Stop s i.p → Admit (z:=z) X strong (p i))
    {a} (h : z.Sticker a (fun i => Playbill.screen (p i))) :
    a (z.onto l (z.enact x)) = z.onto l (z.enact x) := by
  obtain ⟨g,script,mega⟩ := negotiate _ z.songbook.includes z.songbook.scale
    X b.thin.cod b.thin.plain strong _ z.songbook.brief z.songbook.size
  let Y := z.onto l (z.enact x)
  let loop (n : ℕˢ) := opack fun i => playhead g (p i) n
  have ll : Legal loop := (show IsInternal loop by unfold loop; is_internal).legal
  let tape (n : ℕˢ) := z.rally s (loop n)
  have tag n : z.Sticker (tape n) (fun i => playhead g (p i) n) := by
    convert z.sticker_rally l _
    standardize; rfl
  have t : Legal (fun n => Y.d (tape n Y)) := by unfold tape; legal
  have asc : Y.d (tape 0 Y) ≤ Y.d (tape duration Y) := by
    refine t.ascend (by trop [duration_small]) ?_
    intro n hn
    obtain ⟨i,rfl⟩ : ∃ i : HFin duration, n = hval i := by
      standardize with hn; exact ⟨⟨n,hn⟩,rfl⟩
    let c := z.rally s (opack fun k => showtime (frame (g i) (p k)))
    have st : z.Sticker c (fun k => showtime (frame (g i) (p k))) := by
      convert z.sticker_rally l _
      standardize; rfl
    have n : c Y = Y := frame_eq b _ (mega i) ok st
    rw [(tag _).eq (st.mul (tag (hval i+1))) (fun _ _ => playhead_step ..),
      Arena.Obj.Iso.mul_apply]
    conv_lhs => lhs; rw [← n]
    rw [c.d]
  rw [(tag 0).eq h (fun i hp => playhead_screen _ _ script (ok i hp)),
    (tag duration).eq (z.sticker_one l) (fun _ _ => playhead_end ..)] at asc
  symm
  have e : Y.d (a Y) = 0 := le_antisymm (by simpa using asc) (by rtrop)
  simpa using e

end OAI.NumberTheory.RankCircuits.Archive
