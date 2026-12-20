module
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.Concertino
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Listener
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.BoxOffice
public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Credits
public import OAI.NumberTheory.EllipticRank.HX.ZoneImage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
set_option synthInstance.maxSize 4096

open NSA Growth HX ScaleSeq
open Gate Gems FQ
open scoped Performance
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot

namespace Run
variable (z : Run)

abbrev Double := Knobs.prod (K := z.feed.knobs) z.Sock z.Sock

/-- Tickets together (cf. `Production.Panel.duo`). -/
abbrev duet (k l : z.Ticket) : z.Pool z.Double := z.combine (z.lot k) (z.lot l)

lemma feed_duet (k l : z.Ticket) : z.Feed (z.duet k l) :=
  (z.feed_lot k).combine (z.feed_lot l)

/-- Add first (here spool) plus mixed second (chosen spool). -/
@[internal] def smash (a : z.Path) (M : z.cfg.intGrid) :
    z.Via z.Double z.String := ℙᶠ(F.zip (.inl 0) a M)

lemma smash_eq (a M) :
    z.smash a M = (Knobs.add (K := z.feed.knobs) z.String).comp
      (z.pull.prod ((z.motor.strut M).comp (z.spool a))) := by
  rw [z.panel_strut]
  gstd
  rfl

/-- Log-radius budget (before dividing by n). -/
@[internal] def Scored (M : z.cfg.intGrid) (u : ℝˢ) : Prop :=
  ℙᶠ(F.Budgeted M u)

variable [PrismAPI] [z.toPlayhouse.OffBook]

/-- Thus axis joined with mixed spool zone is itself image from two-ticket input. -/
lemma smash_rc (x k a M) :
    (z.rc (z.duet (z.cubeKey x) k)).image (z.smash a M) =
      z.axis x ⊔ ((z.cable k).image (z.spool a)).image (z.motor.strut M) := by
  rw [smash_eq,duet,z.rc_combine (z.feed_lot _) (z.feed_lot _),
    Zone.image_comp,Zone.image_prod,Zone.image_comp]
  rfl

lemma cube_print {x} (hx : z.Size x) : (z.cube x).Print (z.cubeKey x) :=
  (z.cube_keeps z.v hx).stamp

omit [PrismAPI] [z.toPlayhouse.OffBook] in
lemma cube_width (x) : (z.cube x).width z.here = x := by
  rw [Advert.width_here, Playhouse.cube,Playhouse.card_x]

/-- If second width plus normalized mix budget fits (to precision), the joint image
dimension obeys first-width ceiling. Apply ordinary zip entropy cap and size-image law. -/
lemma crash_limit {x} (hx : z.Size x)
    {g : Advert z.toPlayhouse} {k} (t : g.Print k) {a M u} (b : z.Scored M u)
    (cover : g.width a + u/z.n ≤ₐ[z.G.v] x) :
    (z.axis x ⊔ ((z.cable k).image (z.spool a)).image (z.motor.strut M)).dim ≤
      z.base.unit * z.G.res x := by
  have h : z.heard (z.duet (z.cubeKey x) k) (z.smash a M) ≤
      z.strings * (max x (g.width a + u/z.n) + 3/(z.n : ℝˢ)) := by
    have c := z.curtain
    have r := z.score
    have p := z.cube_print hx
    have w := z.cube_width x
    have n := hx.1
    gstd with p t b c r w n
    let := r.laws
    have nn := n.trans w.symm.le
    simpa only [w] using! F.hear_cap p t c _ a b nn
  have q := z.mul_strings (show max x (g.width a + u/z.n) + 3/(z.n : ℝˢ) ≤ₐ[z.G.v] x by
    trop only [cover,z.v.range,z.facts.2.1])
  have d := z.size_image (z.feed_duet (z.cubeKey x) k) (z.smash a M)
  rw [← z.smash_rc,z.unit,← Scale.res_mul z.strings_spec.2.2 (z.size_mod hx)]
  rtrop only [d,h,q,z.strings_spec,z.size_mod hx]

omit [PrismAPI] [z.toPlayhouse.OffBook] in
lemma score_guard {M u} (b : z.cfg.Scoped u (z.cfg.gloss M)) : z.Scored M u := by
  gstd with b
  exact F.budgeted_guard b

omit [PrismAPI] [z.toPlayhouse.OffBook] in
lemma scored_one : z.Scored 1 0 := by
  apply z.score_guard
  gstd
  classical
  simpa [Glaze.pushZ] using
    (Glaze.Guard.one (I := P.Rows) (K := ℝ))

lemma dim_ceiling {x} (hx : z.Size x) :
    (z.axis x).dim ≤ z.base.unit * z.G.res x :=
  (Zone.dim_mono le_sup_left).trans
    (z.crash_limit hx (z.cube_print hx) (a := z.here) z.scored_one
      (by rw [cube_width]; trop))

lemma dim_zero : z.axis 0 = ⊥ := by
  have h := z.dim_ceiling z.size_zero
  rw [Scale.res_zero,mul_zero] at h
  exact Zone.dim_eq_zero.mp (le_antisymm h (Zone.dim_nonneg _))
