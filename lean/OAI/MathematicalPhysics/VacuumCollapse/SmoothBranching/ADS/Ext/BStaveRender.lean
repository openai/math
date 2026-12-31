module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin

/-!
# Renderers for working with a stave

If we're given real representatives of the stave (`Stave.Renders`),
we can do many calculations directly on those representatives. Here's
a small kit including the poses. This needs **no** finiteness of the region
of interest.

Key result: `Wing.Rich.showing`, for a wing equipped with the snapshot
relief API. It uses a step size which has exact positive price at least
the geometry fee (for the general derivative renderer).

* Use nonzero floor for clip operations to get renderings at all points.
  A sufficiently small floor will be ineffectual where using posed facts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ZoomCalc.ZRead
open DSL Ultra ZoomCalc

section
variable [Zoom] {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n K} {N : Hy (Matrix n n ℝ)} {δ : K} {d : Hy ℝ}

theorem reads_clipInv {t : K} {x : Hy ℝ}
    (hδ : Reads δ d) (hne : δ ≠ 0) (h : Reads t x) :
    Reads (clipInv δ t) (clipInv d x) := by
  unfold clipInv
  zread [hδ, h]
  exact (lt_of_lt_of_le (sq_pos_of_ne_zero hne) (le_max_right ..)).ne'

theorem reads_clipMat (hδ : Reads δ d) (hne : δ ≠ 0) (h : Reads M N) :
    Reads (clipMat δ M) (clipMat d N) :=
  (reads_clipInv hδ hne (Reads.det h)).smul (Reads.adjugate h)

end

namespace Wing

/-! ## Real formulas -/

def rawUnit (i : Fin 4) : Coord ℝ :=
  (fun j => if j.castSucc = i then 1 else 0, if 3 = i then 1 else 0)

abbrev M4R := Matrix (Fin 4) (Fin 4) ℝ
abbrev M2R := Matrix (Fin 2) (Fin 2) ℝ

section
variable (step : ℝ) (g : (Fin 4 → ℝ) → M4R) (f : Wing ℝ) (δ z : ℝ) (a : Coord ℝ)

def rawDirection (i : Fin 4) : ℝ × Coord ℝ :=
  (Render.difZ step f.theta a.1 (rawUnit i).1, rawUnit i)

def rawJac : M4R :=
  Matrix.of fun i j =>
    Render.difZ step (fun b : ℝ × Coord ℝ => f.hit b.1 b.2) (z, a) (f.rawDirection step a j) i

def rawOpt : Fin 4 → ℝ :=
  fun j =>
    Render.difZ step (fun b : ℝ × Coord ℝ => f.u b.1 b.2.1) (z, a) (f.rawDirection step a j)

def rawAdapt : M4R :=
  Matrix.of fun i j =>
    if i = 0 then f.rawOpt step z a j else if i = j then 1 else 0

def rawFrame : M4R :=
  f.rawJac step z a * clipMat δ (f.rawAdapt step z a)

def rawMetric : M4R :=
  let F := f.rawFrame step δ z a
  F.transpose * g (f.hit z a) * F

def rawScreen : M2R :=
  (f.rawMetric step g δ z a).submatrix ys ys

def rawArea : ℝ :=
  Real.sqrt (Real.sqrt (f.rawScreen step g δ z a).det)

def rawMesh (l : Launch ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => Render.difZ step f.knit l (Pi.single j 1) i

end

variable [Zoom]

/-! ## Placements -/

theorem reads_sign (e : Bool) : Reads (sign e : K) (sign e) := by
  cases e
  · exact .one
  · exact .neg .one

namespace Renders

variable {f : Wing K} {F : Hy (Wing ℝ)}

theorem enter (h : f.Renders F) :
    Models (fun z : K × Coord K => f.enter z.1 z.2) (fun z => F.enter z.1 z.2) :=
  fun _ ha _ hx => hx.snd.add (h.skew ha hx)

theorem leave (h : f.Renders F) :
    Models (fun z : K × Coord K => f.leave z.1 z.2) (fun z => F.leave z.1 z.2) :=
  fun _ ha _ hx => hx.snd.add (h.unskew ha hx)

theorem hit (h : f.Renders F) :
    Models (fun z : K × Coord K => f.hit z.1 z.2) (fun z => F.hit z.1 z.2) := by
  unfold Wing.hit
  zread [h.enter, h.chart.pos]

theorem send (h : f.Renders F) :
    Models (fun z : K × Coord K => f.send z.1 z.2) (fun z => F.send z.1 z.2) :=
  fun _ ha _ hx => hx.fst.add (h.drift ha hx)

theorem recv (h : f.Renders F) :
    Models (fun z : K × Coord K => f.recv z.1 z.2) (fun z => F.recv z.1 z.2) :=
  fun _ ha _ hx => hx.fst.add (h.undrift ha hx)

theorem read (h : f.Renders F) (e : Bool) :
    Models (fun z : K × Coord K => f.read e z.1 z.2) (fun z => F.read e z.1 z.2) := by
  intro a _ x hx
  exact h.recv.reads_univ (Reads.pair
    ((h.theta.reads_univ hx.snd.fst).add ((reads_sign e).mul hx.fst)) hx.snd)

theorem pick (h : f.Renders F) (e : Bool) (j : Branch) :
    Models (fun z : K × K4 => f.pick e z.1 j z.2) (fun z => F.pick e z.1 j z.2) := by
  intro z _ y hy
  have ha := (h.chart.back j).reads_univ hy.snd
  have hl := (h.read e).reads_univ (hy.fst.pair ha)
  exact hl.pair (h.leave.reads_univ (hl.pair ha))

end Renders

/-! ## Pose matrices -/

/-- Renderability kit for step and floor supplied. -/
structure Showing (g : K4 → M4) (f : Wing K) (δ : K)
    (step : Hy ℝ) (G : Hy ((Fin 4 → ℝ) → M4R)) (F : Hy (Wing ℝ)) (floor : Hy ℝ) :
    Prop where
  direction (i) : Models (fun a => f.direction a i) (fun a => F.rawDirection step a i)
  jac : Models (fun p : K × Coord K => f.jac p.1 p.2) (fun p => F.rawJac step p.1 p.2)
  opt : Models (fun p : K × Coord K => f.opt p.1 p.2) (fun p => F.rawOpt step p.1 p.2)
  adapt : Models (fun p : K × Coord K => f.adapt p.1 p.2) (fun p => F.rawAdapt step p.1 p.2)
  frame : Models (fun p : K × Coord K => f.frame δ p.1 p.2)
    (fun p => F.rawFrame step floor p.1 p.2)
  metric : Models (fun p : K × Coord K => f.metric g δ p.1 p.2)
    (fun p => F.rawMetric step G floor p.1 p.2)
  screen : Models (fun p : K × Coord K => f.screen g δ p.1 p.2)
    (fun p => F.rawScreen step G floor p.1 p.2)
  area : Models (fun p : K × Coord K => f.area g δ p.1 p.2)
    (fun p => F.rawArea step G floor p.1 p.2)
  mesh : Models f.mesh (F.rawMesh step)

private theorem unit_reads (i) : Reads (unit i) (rawUnit i) := by
  unfold unit rawUnit
  zread

theorem Rich.showing [TransferTheory] [FilterTheory]
    {r : Stave.Gear} {g : K4 → M4} {f : Wing K} {σ δ : K}
    {step : Hy ℝ} {G : Hy ((Fin 4 → ℝ) → M4R)} {F : Hy (Wing ℝ)} {floor : Hy ℝ}
    {d : ℝ} (h : f.Rich r g) (hg : Models g G) (hf : f.Renders F)
    (hs : Reads σ step) (he : ExactPrice d σ) (hd : 0 < d) (hb : r.b ≤ d)
    (hδ : Reads δ floor) (hne : δ ≠ 0) :
    f.Showing g δ step G F floor := by
  have direction (i) : Models (fun a => f.direction a i)
      (fun a => F.rawDirection step a i) := by
    intro a _ x hx
    exact .pair ((hf.theta.restrict _).render_difZ (h.smooth.theta.hol a.1)
      hs he hd hb hx.fst (unit_reads i).fst) (unit_reads i)
  have jac : Models (fun p : K × Coord K => f.jac p.1 p.2)
      (fun p => F.rawJac step p.1 p.2) := by
    intro p _ x hx i j
    have hol : Hol (fun p : K × Coord K => f.hit p.1 p.2) (disc r.b p) := by
      refine (h.smooth.hit.hol p.1 p.2).mono ?_
      intro u hu
      change High r.b (u - p) at hu
      exact ⟨hu.fst.mono h.valid.offset_le, hu.snd⟩
    exact ((hf.hit.restrict _).render_difZ hol hs he hd hb hx
      ((direction j).reads_univ hx.snd)).apply i
  have opt : Models (fun p : K × Coord K => f.opt p.1 p.2)
      (fun p => F.rawOpt step p.1 p.2) := by
    have models : Models (fun p : K × Coord K => f.u p.1 p.2.1)
        (fun p => F.u p.1 p.2.1) := fun _ _ _ hx =>
      hf.u.reads_univ (.pair hx.fst hx.snd.fst)
    intro p _ x hx j
    have hol : Hol (fun p : K × Coord K => f.u p.1 p.2.1) (disc r.b p) := by
      intro u ha hu
      apply h.smooth.u.hol p.1 p.2.1 (ha.fst.pair ha.snd.fst)
      intro t ht
      have hi : High r.b (u t - p) := hu ht
      exact ⟨hi.fst.mono h.valid.offset_le, hi.snd.fst⟩
    exact (models.restrict _).render_difZ hol hs he hd hb hx
      ((direction j).reads_univ hx.snd)
  have adapt : Models (fun p : K × Coord K => f.adapt p.1 p.2)
      (fun p => F.rawAdapt step p.1 p.2) := by
    unfold Wing.adapt rawAdapt
    zread [opt]
  have mesh : Models f.mesh (F.rawMesh step) := by
    intro l _ x hx i j
    have basis : Reads (Pi.single j 1 : Fin 3 → K) (Pi.single j 1) := by
      intro k
      simp only [Pi.single_apply]
      zread
    exact ((hf.knit.restrict _).render_difZ (h.smooth.knit.hol l)
      hs he hd hb hx basis).apply i
  have frame : Models (fun p : K × Coord K => f.frame δ p.1 p.2)
      (fun p => F.rawFrame step floor p.1 p.2) := fun _ hp _ hx =>
    (jac hp hx).matMul (reads_clipMat hδ hne (adapt hp hx))
  have metric : Models (fun p : K × Coord K => f.metric g δ p.1 p.2)
      (fun p => F.rawMetric step G floor p.1 p.2) := by
    unfold Wing.metric rawMetric
    zread [frame, hg, hf.hit]
  have screen : Models (fun p : K × Coord K => f.screen g δ p.1 p.2)
      (fun p => F.rawScreen step G floor p.1 p.2) :=
    fun _ hp _ hx i j => metric hp hx (ys i) (ys j)
  exact { direction, jac, opt, adapt, frame, metric, screen, mesh
          area := fun _ hp _ hx => (Reads.det (screen hp hx)).sqrt.sqrt }

end Wing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
