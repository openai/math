module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.ProofInk
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Splice

/-!
# Reading the reel: strip equations

With the method of markings (`Ink`), we will interpret page
equations in spot coordinates.

* `Lens` handles both local and probe/wide-label readings. We read
  transport of density and thread; for the wide label with a smooth
  frame, we also read position and motion (`Lens.Focus.acts`).
* Trace conditions (cell-to-cell `Pic.Auth.stitch_adj`, and at
  inner/outer faces `Reader.Tells.boundary`).
* Local label application: density in the virtual cells
  (`Pic.Stamp.sustain`).

Later during unrolling, we use wide-label readings (at pins) for
the physical layer itself.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ChamberSolution

open Analysis.AsymptoticField Filter Set FiberEquations
open scoped Matrix Topology FastCol

variable [Scale]

open PhysicalLayer (ax dt)

/-!
## Interpreting a reader on spots

We are projecting the chart of a page onto the spots. The scale `zoom`
is the ratio (spot vertical coordinate length)/(page q length).
-/

/-- Focus on a single strip. `label` maps spot coordinate to local q.
`zoom` measures the inverse change; vector components must be scaled
accordingly. For the physical strip chart this zoom will include
the grid spacing **and orientation**. -/
structure Lens where
  s : Spot
  b : Block
  i : Strip
  zoom : 𝓡
  y : 𝓡
  label : 𝓡 → 𝓡
  reel : Reel

namespace Lens

variable (l : Lens)

def look (z : Spot) : Site := ((node z, l.y), l.label (z.2 2))
def patch (z : Spot) := (l.reel z.1.2).cell l.b l.i (l.look z)

-- Flow velocity and thread, primed before scaling.
def v' (z : Spot) := (l.patch z).drift
def w' (z : Spot) := (l.patch z).tie
def v (z : Spot) := InteriorSeam.stretch l.zoom (l.v' z)
def w (z : Spot) := InteriorSeam.stretch l.zoom (l.w' z)

def m (z : Spot) := (l.patch z).film.m
def H (z : Spot) := (l.patch z).h
def pr (z : Spot) := (l.patch z).film.p
def k (z : Spot) := (l.patch z).thread.k

def drift (z : Spot) : Spot := ((1, 0), l.v z)
def tie (z : Spot) : Spot := (0, l.w z)

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

-- Material and thread derivatives.
def D (f : Spot → Y) (z : Spot) := dirDerivWithin univ (l.drift z) f z
def along (f : Spot → Y) (z : Spot) := dirDerivWithin univ (l.tie z) f z

end

/-- Differentiate in local q by moving in this direction. -/
def vertical := l.zoom • ax 2

/-- Proper coordinates and space near the point; regularity. -/
structure Focus (I : Set 𝓡) : Prop where
  zoom : l.zoom ≠ 0
  location (z d) : HasRegularDerivAlongAt z d l.look (siteD l.zoom d)
  nb : sites I ∈ 𝓝 (l.look l.s)
  reg : RegularAt l.patch l.s

theorem stretch_sum (k : 𝓡) (y : AsymptoticVector3) :
    ((0, InteriorSeam.stretch k y) : Spot) =
      y 0 • ax 0 + y 1 • ax 1 + y 2 • (k • ax 2) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [ax]
  · fin_cases i <;> simp [InteriorSeam.stretch, ax, asymptoticUnitVec, mul_comm]

theorem drift_sum (z) :
    l.drift z = dt + l.v' z 0 • ax 0 + l.v' z 1 • ax 1 + l.v' z 2 • l.vertical := by
  rw [add_assoc, add_assoc, ← add_assoc (_ • _), vertical, ← stretch_sum]
  exact Prod.ext (add_zero _).symm (zero_add _).symm

theorem Focus.reg_v' {l : Lens} {I} (g : l.Focus I) : RegularAt l.v' l.s :=
  (regular_patch_drift.regAt univ_mem).comp g.reg

theorem Focus.reg_w' {l : Lens} {I} (g : l.Focus I) : RegularAt l.w' l.s :=
  let r := g.reg.fst.snd
  (RegularAt.vec3 r.fst.fst) r.fst.snd r.snd.fst

/-- Basic equations, even without verifying geometry or nondegeneracy. -/
structure Core (l : Lens) : Prop where
  k_ne : l.k l.s ≠ 0
  transport : l.D l.w l.s = l.along l.v l.s
  continuity : l.D l.m l.s + (∑ i, dirDerivWithin univ (ax i) l.v l.s i) * l.m l.s = 0

section
variable (F : Frame)

-- Position in physical space; tangent along the thread and
-- the would-be unit direction.
def Y := F.place' l.H
def tangent := l.along (l.Y F)
def direction (s) := l.k s • l.tangent F s

/-- Equations in the wide chart, with given real scalar weight at the point. -/
structure Acts (a : 𝓡) : Prop extends l.Core where
  velocity : pol (l.D (l.Y F)) l.s = (l.patch l.s).vel
  height : F.jac (node l.s) (l.H l.s) * dirDerivWithin univ (ax 2) l.H l.s = l.m l.s
  norm : (l.tangent F l.s ⬝ᵥ l.tangent F l.s) * l.k l.s ^ 2 = 1
  momentum (i) :
    dirDerivWithin univ (ax i) (l.Y F) l.s ⬝ᵥ
        (l.D (l.D (l.Y F)) l.s - a • l.along (l.direction F) l.s) +
      dirDerivWithin univ (ax i) l.pr l.s = 0

end

variable {X B L E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E] [NormedAlgebra 𝓒 E]
  {p : Page X B L E}

/-! ### Interpreting the page

Given a witness of the equations on a page as in `Pic.Auth` (thus,
at the specific **stress** of interest), we can mark many ambient
fields around this spot. We can also lift all page derivatives, as
we need no stress derivatives.
-/

def ink (r : Reader p) : Ink L where
  s := l.s
  ink z := r.layer l.b l.i (l.look z)
  slice := {z | z.1.2 = l.s.1.2}
  mem := rfl

structure View (r : Reader p) (F : Frame) (I : Set 𝓡) (a : Block → Strip → Site → 𝓡)
    (U : Set X) (W : Wall B) (A : L) (S : Story B L) (φ : Side → B)
    (V : Side → Trip B) : Prop extends l.Focus I where
  tells : r.Tells (l.reel l.s.1.2) F I a U W A S φ V

variable {l}
variable {I : Set 𝓡}
variable {F : Frame} {a : Block → Strip → Site → 𝓡} {r : Reader p}
  {U : Set X} {W : Wall B} {A : L} {S : Story B L} {φ : Side → B} {V : Side → Trip B}
  (h : l.View r F I a U W A S φ V)

namespace View

include h

theorem here : l.look l.s ∈ sites I := mem_of_mem_nhds h.nb

theorem map : ∀ᶠ z in (l.ink r).near, l.look z ∈ sites I :=
  ((h.location _ 0).reg.diff.continuousAt.eventually h.nb).filter_mono nhdsWithin_le_nhds

theorem test {a₁ a₂ : L} {f g} (m : (l.ink r).Mark a₁ f) (n : (l.ink r).Mark a₂ g)
    (eqn : p.Layer U a₁ a₂) : f l.s = g l.s := by
  apply m.test n
  obtain ⟨hx, hy, hq⟩ := h.here
  exact congrArg (r.read (l.look l.s).node) (eqn _ (h.tells.maps hx) _ _ _ hy _ hq)

theorem cell :
    ∀ᶠ z in (l.ink r).near, r.patch W S l.b l.i (l.look z) =
      (l.patch z).via (algebraMap 𝓡 𝓒) := by
  filter_upwards [h.map, self_mem_nhdsWithin] with z hm hz
  rw [h.tells.cell _ _ hm, patch, show z.1.2 = l.s.1.2 from hz]

theorem mark_m : (l.ink r).Mark S.film.m l.m :=
  ⟨h.reg.fst.fst.snd.fst, h.cell.mono fun _ e => congrArg (fun p => p.film.m) e⟩

theorem mark_h : (l.ink r).Mark S.film.h l.H :=
  ⟨h.reg.fst.fst.snd.snd.fst, h.cell.mono fun _ e => congrArg (fun p => p.film.h) e⟩

theorem mark_p : (l.ink r).Mark S.film.p l.pr :=
  ⟨h.reg.fst.fst.snd.snd.snd, h.cell.mono fun _ e => congrArg (fun p => p.film.p) e⟩

theorem mark_u : (l.ink r).Mark S.film.u (fun z => l.v' z 0) :=
  ⟨h.reg_v'.apply 0, h.cell.mono fun _ e => congrArg (fun p => p.film.u) e⟩

theorem mark_v : (l.ink r).Mark S.film.v (fun z => l.v' z 1) :=
  ⟨h.reg_v'.apply 1, h.cell.mono fun _ e => congrArg (fun p => p.film.v) e⟩

theorem mark_w : (l.ink r).Mark S.film.w (fun z => l.v' z 2) :=
  ⟨h.reg_v'.apply 2, h.cell.mono fun _ e => congrArg (fun p => p.film.w) e⟩

theorem mark_k : (l.ink r).Mark S.thread.k l.k :=
  ⟨h.reg.fst.snd.snd.snd, h.cell.mono fun _ e => congrArg (fun p => p.thread.k) e⟩

theorem mark_wx : (l.ink r).Mark S.thread.wx (fun z => l.w' z 0) :=
  ⟨h.reg_w'.apply 0, h.cell.mono fun _ e => congrArg (fun p => p.thread.wx) e⟩

theorem mark_wa : (l.ink r).Mark S.thread.wa (fun z => l.w' z 1) :=
  ⟨h.reg_w'.apply 1, h.cell.mono fun _ e => congrArg (fun p => p.thread.wa) e⟩

theorem mark_wq : (l.ink r).Mark S.thread.wq (fun z => l.w' z 2) :=
  ⟨h.reg_w'.apply 2, h.cell.mono fun _ e => congrArg (fun p => p.thread.wq) e⟩

theorem lift_h (i : Axis) : (l.ink r).Lift (p.dhL i) (fun _ => horizontal i) := by
  refine Ink.lift (fun z hz t => (horizontal_σ z i t).trans hz) (map_zero _) fun x =>
    h.map.mono fun z hz =>
      (h.tells.valid.dhL _ _ i x hz).comp (f := l.look) ((h.location z _).of_eq ?_)
  rw [siteD, node_ax, horizontal_q, mul_zero]; rfl

theorem lift_q : (l.ink r).Lift p.dq (fun _ => l.vertical) := by
  refine Ink.lift ?_ (map_zero _) fun x =>
    h.map.mono fun z hz =>
      (h.tells.valid.dq _ _ x hz).comp (f := l.look) ((h.location z _).of_eq ?_)
  · intro z hz t
    change z.1.2 + t * (l.zoom * 0) = l.s.1.2
    rw [mul_zero, mul_zero, add_zero]
    exact hz
  · simp [siteD, vertical, node, Node.ofVec, Site.vertical, ax, asymptoticUnitVec, h.zoom]

theorem lift_D : (l.ink r).Lift (p.D S.film) l.drift := by
  rw [funext (drift_sum l)]
  exact (((h.lift_h .time).add (h.mark_u.scale (h.lift_h .space))).add
    (h.mark_v.scale (h.lift_h .angle))).add (h.mark_w.scale h.lift_q)

theorem lift_along : (l.ink r).Lift (p.along S.thread) l.tie := by
  unfold tie w
  simp only [stretch_sum]
  exact ((h.mark_wx.scale (h.lift_h .space)).add (h.mark_wa.scale (h.lift_h .angle))).add
    (h.mark_wq.scale h.lift_q)

/-! ### Reading the core equations -/

theorem k_ne : l.k l.s ≠ 0 := by
  intro he
  obtain ⟨hx, hy, hq⟩ := h.here
  have hn := congrArg (r.read (l.look l.s).node)
    (h.tells.laws.strung.norm _ (h.tells.maps hx) l.b l.i _ hy _ hq)
  let χ := (l.ink r).ink l.s
  change χ (_ * S.thread.k ^ 2) = χ 1 at hn
  have hk : χ S.thread.k = 0 :=
    h.mark_k.value.trans (by simp [show (l.ink r).s = l.s from rfl, he])
  rw [map_one, map_mul, map_pow, hk, sq, mul_zero, mul_zero] at hn
  exact zero_ne_one hn

theorem transport' : l.D l.w' l.s = l.along l.v' l.s := by
  ext i
  unfold D along
  rw [← h.reg_w'.cdr.dirDerivWithin_apply, ← h.reg_v'.cdr.dirDerivWithin_apply]
  change l.D (fun z => l.w' z i) l.s = l.along (fun z => l.v' z i) l.s
  have hm := h.tells.laws.strung
  fin_cases i
  · exact h.test (h.lift_D.step h.mark_wx) (h.lift_along.step h.mark_u) hm.wx
  · exact h.test (h.lift_D.step h.mark_wa) (h.lift_along.step h.mark_v) hm.wa
  · exact h.test (h.lift_D.step h.mark_wq) (h.lift_along.step h.mark_w) hm.wq

theorem transport : l.D l.w l.s = l.along l.v l.s := by
  let T := InteriorSeam.stretchL l.zoom
  change l.D (fun z => T (l.w' z)) _ = l.along (fun z => T (l.v' z)) _
  rw [D, along, h.reg_w'.cdr.dirDerivWithin_clm, h.reg_v'.cdr.dirDerivWithin_clm]
  exact congrArg T h.transport'

theorem continuity :
    l.D l.m l.s + (∑ i, dirDerivWithin univ (ax i) l.v l.s i) * l.m l.s = 0 := by
  have hm : RegularAt l.m l.s := h.mark_m.reg
  have hv := h.reg_v'
  have e := h.test
    (((((h.lift_h .time).step h.mark_m).add
      ((h.lift_h .space).step (h.mark_m.mul h.mark_u))).add
      ((h.lift_h .angle).step (h.mark_m.mul h.mark_v))).add
      (h.lift_q.step (h.mark_m.mul h.mark_w)))
    Ink.zero h.tells.laws.mech.mass
  rw [hm.cdr.dirDerivWithin_mul (hv.apply 0).cdr, hm.cdr.dirDerivWithin_mul (hv.apply 1).cdr,
      hm.cdr.dirDerivWithin_mul (hv.apply 2).cdr] at e
  simp only [hv.cdr.dirDerivWithin_apply, horizontal] at e
  rw [D, drift_sum, Fin.sum_univ_three]
  simp only [dirDerivWithin_add_dir, dirDerivWithin_smul_dir, smul_eq_mul]
  have a (i) : dirDerivWithin univ (ax i) l.v l.s =
    InteriorSeam.stretch l.zoom (dirDerivWithin univ (ax i) l.v' l.s) :=
    hv.cdr.dirDerivWithin_clm (InteriorSeam.stretchL _) _
  rw [a, a, a]
  have b : dirDerivWithin univ l.vertical l.v' l.s = l.zoom • dirDerivWithin univ (ax 2) l.v' l.s :=
    map_smul _ _ _
  rw [b, Pi.smul_apply, smul_eq_mul] at e
  simp [InteriorSeam.stretch]
  linear_combination e

theorem core : l.Core := ⟨h.k_ne, h.transport, h.continuity⟩

/-! ### The momentum equation -/

variable [TopologicalSpace X] [p.Sound]

omit h in
theorem mark_pitch :
    (l.ink r).Mark p.pitch (fun _ => InteriorSeam.pitch l.i) := by
  refine ⟨.const _, .of_forall fun z => ?_⟩
  change r.read _ (p.lev _ _ _ _ _ _) = _
  rw [Page.lev_pitch, AlgHom.commutes]
  rfl

variable (m : F.Smooth)
include m

theorem profile : (l.ink r).Profile F (p.wall W) S.film.h l.H where
  smooth := m
  height := h.mark_h
  wall := h.map.mono fun z hz => by
    rw [show node z = (l.look z).node from rfl, Frame.base, ← h.tells.wall hz.1]
    have lim (x : B) : (l.ink r).ink z (p.lift x) = r.base (l.look z).node x :=
      congrArg (r.read _) (Page.lev_lift x _ _ (h.tells.valid.mem hz.1) hz.2.1 hz.2.2)
    exact Prod.ext (Prod.ext (lim _) (lim _)) (Prod.ext (lim _) (lim _))

theorem height (zoom : l.zoom = InteriorSeam.pitch l.i) :
    F.jac (node l.s) (l.H l.s) * dirDerivWithin univ (ax 2) l.H l.s = l.m l.s := by
  have eq := h.test (((h.profile m).jac (h.lift_h .space)).mul (h.lift_q.step h.mark_h))
    (mark_pitch.mul h.mark_m) h.tells.laws.mech.vol
  unfold Lens.vertical dirDerivWithin at eq
  rw [map_smul, zoom, smul_eq_mul, mul_left_comm] at eq
  exact mul_left_cancel₀ (InteriorSeam.pitch_ne_zero _) eq

theorem velocity :
    (l.ink r).Spin (p.velocity W S.film) (l.D (l.Y F)) :=
  (h.profile m).step h.lift_D h.mark_v

theorem tangent :
    (l.ink r).Spin (p.tangent W S.film.h S.thread) (l.tangent F) :=
  (h.profile m).step h.lift_along h.mark_wa

theorem norm :
    (l.tangent F l.s ⬝ᵥ l.tangent F l.s) * l.k l.s ^ 2 = 1 := by
  have := h.test ((h.tangent m).square.mul (h.mark_k.pow 2)) Ink.one
    h.tells.laws.strung.norm
  exact this

theorem vel : pol (l.D (l.Y F)) l.s = (l.patch l.s).vel := by
  have k := h.velocity m
  have t : (p.velocity W S.film).via ((l.ink r).ink l.s) =
      (l.patch l.s).vel.via (algebraMap 𝓡 𝓒) :=
    congrArg Patch.vel (h.cell.self_of_nhdsWithin (l.ink r).mem)
  have inj := (algebraMap 𝓡 𝓒).injective
  refine Prod.ext (inj ?_) (Prod.ext (inj ?_) (inj ?_))
  · exact k.r.value.symm.trans (congrArg Trip.r t)
  · exact k.z.value.symm.trans (congrArg Trip.z t)
  · exact k.a.value.symm.trans (congrArg Trip.a t)

omit m [TopologicalSpace X] in
theorem mark_A : (l.ink r).Mark A (fun z => a l.b l.i (l.look z)) where
  reg := by
    have reg := (h.tells.valid.dq l.b l.i A h.here).reg
    have ra : RegularAt (a l.b l.i) (l.look l.s) := by
      apply reg.cre.congr
      filter_upwards [h.nb] with z hz
      rw [h.tells.weight _ _ hz]
      simp
    exact ra.comp (h.location _ 0).reg
  reads := h.map.mono fun _ hz => h.tells.weight _ _ hz

theorem force :
    (l.ink r).Spin (p.accel W S.film - p.tension W A S.film.h S.thread)
      (fun z => l.D (l.D (l.Y F)) z - a l.b l.i (l.look z) • l.along (l.direction F) z) :=
  ((h.velocity m).spin h.lift_D h.mark_v).sub
    ((((h.tangent m).smul h.mark_k).spin h.lift_along h.mark_wa).smul h.mark_A)

/-- Momentum in a direction with zero angular component, given
its formulation in cylindrical components. -/
theorem axial {D : L → L} {d : Spot} (lift : (l.ink r).Lift D (fun _ => d)) (hd : d.2 1 = 0)
    (law : let a := p.accel W S.film - p.tension W A S.film.h S.thread
      p.Layer U (D S.film.p + D (p.r W S.film.h) * a.r + D (p.z W S.film.h) * a.z) 0) :
    dirDerivWithin univ d l.pr l.s +
      dirDerivWithin univ d (l.Y F) l.s ⬝ᵥ
        (l.D (l.D (l.Y F)) l.s - a l.b l.i (l.look l.s) • l.along (l.direction F) l.s) = 0 := by
  have pde := (lift.step h.mark_p).add
    (((h.profile m).still lift hd).dot (h.force m))
  simp only [Trip.r, Trip.z, Trip.a, zero_mul, add_zero, ← add_assoc] at pde
  have := h.test pde Ink.zero law
  exact this

theorem acts (zoom : l.zoom = InteriorSeam.pitch l.i) : l.Acts F (a l.b l.i (l.look l.s)) where
  toCore := h.core
  velocity := h.vel m
  height := h.height m zoom
  norm := h.norm m
  momentum i := by
    rw [add_comm]
    have law := h.tells.laws.mech.momentum
    fin_cases i
    · exact h.axial m (h.lift_h .space) rfl law.axial
    · have st := (h.profile m).step (h.lift_h .angle) Ink.one
      have pde := ((h.lift_h .angle).step h.mark_p).add (st.dot (h.force m))
      simp only [mul_one, Trip.r, Trip.z, Trip.a, ← add_assoc] at pde
      have := h.test pde Ink.zero law.angular
      exact this
    · have hd : l.vertical.2 1 = 0 := by change l.zoom * 0 = 0; rw [mul_zero]
      have e := h.axial m h.lift_q hd law.strip
      unfold Lens.vertical dirDerivWithin at e
      rw [map_smul, map_smul, smul_dotProduct, ← smul_add, smul_eq_mul, zoom] at e
      exact (mul_eq_zero.mp e).resolve_left (InteriorSeam.pitch_ne_zero _)

end View

variable (g : l.Focus I) (hp : (l.reel l.s.1.2).Auth F I a)
include g hp

/-- Reading from a picture with an equation witness. -/
theorem Focus.core : l.Core := by
  obtain ⟨ht⟩ := hp
  exact (View.mk g ht).core

/-- Reading with physical zoom and frame. -/
theorem Focus.acts (m : F.Smooth) (zoom : l.zoom = InteriorSeam.pitch l.i) :
    l.Acts F (a l.b l.i (l.look l.s)) := by
  obtain ⟨ht⟩ := hp
  exact (View.mk g ht).acts m zoom

end Lens

/-! ## Joining the cell traces -/

section

def stitch (f : Patch 𝓡) : Rim 𝓡 := (f.h, f.film.p)

variable {P : Pic} {I : Set 𝓡}
variable {X B L E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E] [NormedAlgebra 𝓒 E]
  {p : Page X B L E}
variable {F : Frame} {a : Block → Strip → Site → 𝓡} {r : Reader p}
  {U : Set X} {W : Wall B} {A : L} {S : Story B L} {φ : Side → B} {V : Side → Trip B}
  (h : r.Tells P F I a U W A S φ V)

namespace Reader.Tells
include h

variable {n : Node} (hn : n ∈ nodes I)

theorem cell_h (b i) {s} (hs : s ∈ sites I) :
    r.layer b i s S.film.h = algebraMap 𝓡 𝓒 (P.cell b i s).h :=
  congrArg Patch.h (h.cell b i hs)

theorem cell_p (b i) {s} (hs : s ∈ sites I) :
    r.layer b i s S.film.p = algebraMap 𝓡 𝓒 (P.cell b i s).film.p :=
  congrArg (fun p => p.film.p) (h.cell b i hs)

include hn

theorem rim_h (i) :
    r.base n (S.rim i).h = algebraMap 𝓡 𝓒 (P.rim i n).h := by
  have j := h.laws.mech.height _ (h.maps hn)
  cases i with
  | inner => exact (congrArg (r.read n) j.inner.symm).trans (h.cell_h _ _ (inner_mem hn))
  | outer => exact (congrArg (r.read n) j.outer.symm).trans (h.cell_h _ _ (outer_mem hn))

theorem rim_p (i) :
    r.base n (S.rim i).p = algebraMap 𝓡 𝓒 (P.rim i n).film.p := by
  have j := h.laws.mech.pressure _ (h.maps hn)
  cases i with
  | inner => exact (congrArg (r.read n) j.inner.symm).trans (h.cell_p _ _ (inner_mem hn))
  | outer => exact (congrArg (r.read n) j.outer.symm).trans (h.cell_p _ _ (outer_mem hn))

end Reader.Tells

/-- Height and pressure match at strip seams. -/
theorem Pic.Auth.stitch_adj (hp : P.Auth F I a) {n} (hn : n ∈ nodes I) {l b : StripGridPoint}
    (adj : l.Adj b) :
    stitch (P.cell l.block l.strip ((n, l.y), l.strip.stop)) =
    stitch (P.cell b.block b.strip ((n, b.y), b.strip.start)) := by
  cases hp with
  | @of_tells _ _ _ _ _ _ _ _ _ _ _ _ _ r _ _ _ _ _ _ ht =>
    have lm : ((n, l.y), l.strip.stop) ∈ sites I := ⟨hn, l.y_mem, l.strip.stop_mem⟩
    have bm : ((n, b.y), b.strip.start) ∈ sites I := ⟨hn, b.y_mem, b.strip.start_mem⟩
    have inj := (algebraMap 𝓡 𝓒).injective
    dsimp only [stitch]
    congr 1
    · apply inj
      rw [← ht.cell_h _ _ lm, ← ht.cell_h _ _ bm]
      exact congrArg (r.read n) ((ht.laws.mech.height _ (ht.maps hn)).kiss adj.kiss)
    · apply inj
      rw [← ht.cell_p _ _ lm, ← ht.cell_p _ _ bm]
      exact congrArg (r.read n) ((ht.laws.mech.pressure _ (ht.maps hn)).kiss adj.kiss)

/-! ## Pressure and kinematic conditions on the rims -/

/-- Pressure by Bernoulli; vacuum velocity relative to motion of
the interface is tangential. -/
structure Boundary (Y : Spot → AsymptoticVector3)
    (f : Spot → 𝓡 × AsymptoticVector3) (s : Spot) (p : 𝓡) : Prop where
  bern : -p = dirDerivWithin univ dt (fun z => (f z).1) s - (f s).2 ⬝ᵥ dirDerivWithin univ dt Y s +
    ((f s).2 ⬝ᵥ (f s).2) / 2
  kin : ∃ d : AsymptoticVector3, d 2 = 0 ∧ (f s).2 -
    dirDerivWithin univ dt Y s = dirDerivWithin univ (0, d) Y s

def edge (s : Spot) : Set Spot := {z | z.1.2 = s.1.2 ∧ z.2 2 = s.2 2}

include h

/-- Rim reading with regular extensions of the height and total
traces, in nondegenerate coordinates. `edge` freezes both stress and
vertical label, so we can mark the extensions. -/
theorem Reader.Tells.boundary {i : Side} {s : Spot} {H : Spot → 𝓡} {f : Spot → 𝓡 × AsymptoticVector3}
    (hs : ∀ᶠ z in 𝓝 s, node z ∈ nodes I)
    (m : F.Smooth) (hr : RegularAt H s) (nz : F.jac (node s) (H s) ≠ 0)
    (hf : RegularAt f s)
    (e : ∀ᶠ z in 𝓝[edge s] s, (P.rim i (node z)).h = H z ∧ P.total F i (node z) = f z) :
    Boundary (F.place' H) f s (P.rim i (node s)).film.p := by
  let n : Ink B := ⟨s, fun z => r.base (node z), edge s, rfl, rfl⟩
  have here := hs.self_of_nhds
  have base {x y} (k : p.Base U x y) : n.ink s x = n.ink s y :=
    congrArg (r.read _) (k _ (h.maps here))
  replace hs : ∀ᶠ z in n.near, node z ∈ nodes I := hs.filter_mono nhdsWithin_le_nhds
  have lift (j : Axis) : n.Lift (p.dh j) (fun _ => horizontal j) := by
    refine Ink.lift ?_ (map_zero _) fun x => hs.mono fun z hz =>
      (h.valid.dh _ x hz).comp (f := node) ((cd_node z _).of_eq (node_ax j))
    exact fun z hz t => ⟨(horizontal_σ z j t).trans hz.1, by simp [horizontal_q, hz.2]⟩
  have agree := hs.and e
  have profile : n.Profile F W (S.rim i).h H :=
    ⟨m, ⟨hr, agree.mono fun _ k => (h.rim_h k.1 i).trans (congrArg _ k.2.1)⟩,
      hs.mono fun _ => h.wall⟩
  have ph : n.Mark (φ i) (fun z => (f z).1) :=
    ⟨hf.fst, agree.mono fun _ k => (h.traceφ _ k.1).trans
      (congrArg _ (congrArg Prod.fst k.2.2))⟩
  have v : n.Spin (V i) (fun z => (f z).2) := by
    have t : ∀ᶠ z in n.near, (V i).via (r.base (node z)) =
        (Trip.cyl (node z).a (f z).2).via (algebraMap 𝓡 𝓒) :=
      agree.mono fun _ k => by rw [h.traceV _ k.1, k.2.2]
    have g := pol_reg hf.snd
    exact ⟨⟨g.fst, t.mono fun _ => congrArg Trip.r⟩,
      ⟨g.snd.fst, t.mono fun _ => congrArg Trip.z⟩,
      ⟨g.snd.snd, t.mono fun _ => congrArg Trip.a⟩⟩
  have y := profile.still (lift .time) rfl
  constructor
  · have k := (((lift .time).step ph).neg.add (v.dot y)).sub v.square.half
    simp only [Trip.r, Trip.z, Trip.a, mul_zero, add_zero, ← add_assoc] at k
    have eq := (algebraMap 𝓡 𝓒).injective
      ((h.rim_p here i).symm.trans ((base (h.meets i).pressure).trans k.value))
    rw [eq]
    simp only [horizontal, n]
    ring
  · have x := lift .space
    have b := lift .angle
    have k := (profile.flux x b v).sub (profile.flux x b y)
    exact Flux.tangential m hr nz (sub_eq_zero.mp (k.test Ink.zero (base (h.meets i).kin)))

end

/-!
## Reading with local q coordinates
-/

/-- A fixed cell and repeat parameter, read at the local width. -/
structure Close where
  P : Pic
  b : Block
  i : Strip
  y : 𝓡

namespace Close

abbrev Event := 𝓡 × AsymptoticVector3
def region (I : Set 𝓡) : Set Event := I ×ˢ qBand.space

variable (c : Close)

def site (e : Event) : Site := .ofVec e.1 c.y e.2

def patch (e : Event) := c.P.cell c.b c.i (c.site e)

def v (e : Event) := (c.patch e).drift
def m (e : Event) := (c.patch e).film.m
def k (e : Event) := (c.patch e).thread.k

def forget (z : Spot) : Event := (z.1.1, z.2)

/-- Local lens: same label, no stress dependence. -/
def lens (e : Event) : Lens where
  s := ((e.1, 0), e.2)
  b := c.b
  i := c.i
  zoom := 1
  y := c.y
  label := id
  reel _ := c.P

theorem lv (e) : (c.lens e).v = c.v ∘ forget := funext fun _ => InteriorSeam.stretch_one _

variable {I : Set 𝓡}

theorem open_region (hi : Run I) : IsOpen (region I) := hi.isOpen.prod qBand.open_space

theorem mem_site (hy : c.y ∈ yBand.dom) {e} (he : e ∈ region I) :
    c.site e ∈ sites I := ⟨he.1, hy, he.2⟩

theorem dirDerivWithin_forget {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] {f : Event → Y} {e} (hf : RegularAt f e) (d : Spot) :
    dirDerivWithin univ d (f ∘ forget) (c.lens e).s = dirDerivWithin univ (forget d) f e := by
  have r : HasRegularDerivAlongAt (c.lens e).s d forget (forget d) :=
    HasRegularDerivAlongAt.id.fst.fst.prod HasRegularDerivAlongAt.id.snd
  exact (r.after f hf).eqn

/-- A regular solution within a single strip and repeat parameter,
independently of the full stamp (e.g., before ensuring trajectory bounds). -/
structure Slice (I : Set 𝓡) : Prop where
  run : Run I
  y : c.y ∈ yBand.dom
  auth : ∃ F a, ∀ t ∈ I, ∃ J, IsOpen J ∧ t ∈ J ∧ c.P.Auth F J a
  cell : RegularOn (c.P.cell c.b c.i) (sites I)

open Function

namespace Slice
variable {c} (h : c.Slice I)
include h

theorem reg : RegularOn c.patch (region I) :=
  h.cell.comp (reg_ofVec _ _) (fun _ => c.mem_site h.y)

theorem reg_v : RegularOn c.v (region I) :=
  reg_drift h.cell h.y

theorem reg_m : RegularOn c.m (region I) := h.reg.fst.fst.snd.fst
theorem reg_k : RegularOn c.k (region I) := h.reg.fst.snd.snd.snd

variable {e : Event} (he : e ∈ region I)
include he

theorem nb : region I ∈ 𝓝 e := (open_region h.run).mem_nhds he

theorem core : (c.lens e).Core := by
  obtain ⟨_, _, g⟩ := h.auth
  obtain ⟨J, hj, ej, ha⟩ := g _ he.1
  refine Lens.Focus.core ?_ ha
  have r : RegularAt forget (c.lens e).s := RegularAt.id.fst.fst.prod RegularAt.id.snd
  refine {
    zoom := one_ne_zero
    location z d := ?_
    nb := (sites_open hj).mem_nhds ⟨ej, h.y, he.2⟩
    reg := (h.reg.regAt (h.nb he)).comp (f := forget) r
  }
  change HasRegularDerivAlongAt z d _ (siteD 1 d)
  rw [siteD, inv_one, one_mul]
  exact ((cd_node z d).prod (.const _)).prod (HasRegularDerivAlongAt.id.snd.apply 2)

theorem k_ne : c.k e ≠ 0 := (h.core he).k_ne

/-- Reading local continuity, dropping dummy stress coordinate. -/
theorem mass_eq :
    dirDerivWithin univ (1, c.v e) c.m e = -c.m e * cdiv univ (curry c.v e.1) e.2 := by
  have co := (h.core he).continuity
  have v := h.reg_v.regAt (h.nb he)
  rw [Lens.D, Lens.drift, c.lv, show (c.lens e).m = c.m ∘ forget from rfl,
    c.dirDerivWithin_forget (h.reg_m.regAt (h.nb he))] at co
  have div : cdiv univ (curry c.v e.1) e.2 =
      ∑ i, dirDerivWithin univ (ax i) (c.v ∘ forget) (c.lens e).s i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [c.dirDerivWithin_forget v]
    exact congrFun ((v.cdat _).comp
      ((HasRegularDerivAlongAt.const e.1).prod HasRegularDerivAlongAt.id)).eqn i
  rw [div, neg_mul, mul_comm (c.m e)]
  exact eq_neg_of_add_eq_zero_left co

omit he

theorem mass : Ferry.Mass (region I) (curry c.v) c.m :=
  ⟨h.reg_m, fun _ => h.mass_eq⟩

/-! ## Propagating density in a picture -/

variable {t : 𝓡} {C D : ℝ}

theorem duct [p : Params] [Skyline] {F R a} (g : c.P.Stamp F R I a C) : qBand.Duct I c.v := by
  refine ⟨h.run.ord, h.reg_v.ni, ⟨Real.exp (p.B 2000), ?_⟩,
    fun _ he => g.quiet c.b c.i (c.mem_site h.y he)⟩
  intro e he
  have j := (g.heavy c.b c.i (c.mem_site h.y he)).fst.fst.fst
  exact (JetBound.vec3 j.fst j.snd.fst j.snd.snd).norm

variable (ht : t ∈ I) (hd : c.P.Dense {t} D)
include ht hd

/-- Thread orientation remains positive by continuity (in the
near-internal sense; intermediate values). -/
theorem sign {e} (he : e ∈ region I) : 0 < c.k e := by
  have sub := h.run.ord.uIcc_subset he.1 ht
  have one : 0 < c.k (t, e.2) := hd.sign c.b c.i (c.mem_site h.y ⟨rfl, he.2⟩)
  have nf : NearlyInternalOn (fun r => c.k (r, e.2)) (uIcc e.1 t) :=
    h.reg_k.ni.comp (NearlyInternalOn.id.prod (.const _)) (fun _ hr => ⟨sub hr, he.2⟩)
  by_contra! le
  obtain ⟨r, hr, eq, _⟩ := nf.hit le one.le
  exact h.k_ne (e := (r, e.2)) ⟨sub hr, he.2⟩ eq

end Slice
end Close

variable [Params] [Skyline] {I : Set 𝓡} {t} {C D : ℝ}

/-- Propagation in a single picture. In particular this works before even
attempting to unroll a physical movie, and may be used preparatory to
another stage's construction. -/
theorem Pic.Stamp.sustain {P : Pic} {F R k} (h : P.Stamp F R I k C) (hi : Run I) (hc : 1 ≤ C)
    (ht : t ∈ I) (hd : P.Dense {t} D) : P.Dense I (D * C ^ 3) := by
  suffices ∀ b i, ∀ s ∈ sites I,
      0 < (P.cell b i s).thread.k ∧ 0 < (P.cell b i s).film.m ∧
      ‖(P.cell b i s).film.m‖⁻¹ ≤ D * C ^ 3 from
    ⟨fun b i s hs => (this b i s hs).2.1,
     fun b i s hs => (this b i s hs).2.2,
     fun b i s hs => (this b i s hs).1⟩
  intro b i s hs
  let c : Close := ⟨P, b, i, s.y⟩
  have cur : c.Slice I := ⟨hi, hs.2.1, ⟨_, _, h.auth⟩, h.reg b i⟩
  let e : Close.Event := (s.t, s.node.atHeight s.q)
  have he : e ∈ Close.region I := ⟨hs.1, hs.2.2⟩
  have f : qBand.Ferries I (Function.curry c.v) C := h.ferries b i cur.y
  refine ⟨cur.sign ht hd he, f.mass hc (cur.duct h) hi.isOpen cur.mass ht ?_ he⟩
  intro x hx
  have mem : c.site (t, x) ∈ sites {t} := c.mem_site cur.y ⟨rfl, hx⟩
  exact ⟨hd.positive c.b c.i mem, hd.lower c.b c.i mem⟩

end HarmonicTransfer.ChamberSolution

end

end OAI.MathematicalPhysics.NavierStokes
