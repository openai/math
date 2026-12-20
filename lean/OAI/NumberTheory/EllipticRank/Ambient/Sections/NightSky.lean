module
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.ThroughSlot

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
  Program.script Scenery.theater

namespace Run
variable (z : Run)

variable [PrismAPI] [z.toPlayhouse.OffBook]

/-- Tight dimension. Lower bound via degenerate radix pair. -/
lemma axis_dim {x} (h : z.Size x) :
    (z.axis x).dim = z.base.unit * z.G.res x := by
  have e : z.cfg.logSize 1 = 0 := by
    standardize; simp
  have h' := z.pair_through z.size_zero h (m := 1) (by standardize; norm_num) e.ge (by
    rw [e]; trop only [h,z.masterFits])
  rw [z.dim_zero,Scale.res_zero,mul_zero,zero_add,bot_sup_eq] at h'
  exact le_antisymm (z.dim_ceiling h) (h'.trans (Zone.dim_image_le ..))

/-- Hence containment whenever second width plus normalized mix budget fits. -/
lemma into_axis {y} (hy : z.Size y)
    {g : Advert z.toPlayhouse} {k} (t : g.Print k) {a M u} (b : z.Scored M u)
    (c : g.width a + u/z.n ≤ₐ[z.G.v] y) :
    ((z.cable k).image (z.spool a)).image (z.motor.strut M) ≤ z.axis y := by
  rw [← sup_eq_left]
  refine (Zone.eq_of_le_of_dim_ge le_sup_left ?_).symm
  rw [z.axis_dim hy]
  exact z.crash_limit hy t b c

lemma axis_strut {x y} (hx : z.Size x) (hy : z.Size y)
    {M u} (b : z.Scored M u) (c : x + u/z.n ≤ₐ[z.G.v] y) :
    (z.axis x).image (z.motor.strut M) ≤ z.axis y :=
  z.into_axis hy (z.cube_print hx) b (by rw [cube_width]; exact c)

lemma axis_widen {x y} (hx : z.Size x) (hy : z.Size y)
    (c : x ≤ₐ[z.G.v] y) : z.axis x ≤ z.axis y := by
  have h := z.axis_strut hx hy z.scored_one (by rw [zero_div,add_zero]; exact c)
  rwa [z.motor.strut_one,Zone.image_id] at h

/-- Dimensions, widening and spool containment. -/
lemma star_on : z.Starry where
  dims := z.axis_dim
  widen := z.axis_widen
  sheath fit t a := by
    have h := z.into_axis (fit.nominal a) t (a := a) z.scored_one (by rw [zero_div,add_zero]; exact .refl _)
    rwa [z.motor.strut_one,Zone.image_id] at h

omit [PrismAPI] [z.toPlayhouse.OffBook] in
lemma strip_fits {x} (h : 0 ≤ x ∧ x ≤ z.cfg.bar) : z.Size x := by
  change 0 ≤ x ∧ x ≤ z.bar at h
  trop only [h,z.facts.1]

lemma scope_sheet : ScopeLaw (t := z.sheets) z.motor where
  image_strut b hx hy c := by
    rw [z.axis_width hx,z.axis_width hy]
    exact z.axis_strut (z.strip_fits hx.strip) (z.strip_fits hy.strip)
      (z.score_guard b) c

/-- Tracks respect axis filtration with height shift. -/
lemma axis_track {x y} (hx : z.Size x) (hy : z.Size y)
    {A} (ok : z.cfg.OK A) (c : x + z.cfg.ht A ≤ₐ[z.cfg.sharp.v] y) :
    (z.axis x).image (z.base.track A) ≤ z.axis y := by
  rw [← z.motor.strut_table ok]
  have b : z.Scored (z.cfg.table A) (NF.ht A + 2*z.cfg.overhead) := by
    gstd with ok
    exact F.budgeted_track ok
  apply z.axis_strut hx hy b
  rw [add_div]
  change x + (z.cfg.ht A + 2 * z.cfg.overhead / z.cfg.n) ≤ₐ[z.cfg.sharp.v] y
  trop

/-- No-loss lower bound even with radix placement specified up to precision.
Trim first width for exact separation (same zone); tape bounds give end room. -/
lemma axis_pair {x y} (hx : z.Size x) (hy : z.Size y) {m : ℕˢ}
    (p : 0 < m) (e : z.cfg.logSize m =ₐ[z.G.v] x) :
    (z.axis x).dim + (z.axis y).dim ≤
      (z.axis x ⊔ (z.axis y).image (z.base.track (z.cfg.natMat m))).dim := by
  let w := min x (z.cfg.logSize m)
  have he : w =ₐ[z.G.v] x := by unfold w; trop
  have hw : z.Size w := by
    have l := (z.cfg.ht_nonneg _).trans (z.cfg.ht_natMat m)
    unfold w; trop
  have ex : z.axis w = z.axis x :=
    le_antisymm (z.axis_widen hw hx he.le) (z.axis_widen hx hw he.symm.le)

  rw [← ex,z.axis_dim hw,z.axis_dim hy, ← z.motor.slide_track]
  exact z.pair_through hw hy p (min_le_right ..) (by
    trop only [z.facts,z.tape,hx,hy,e])
