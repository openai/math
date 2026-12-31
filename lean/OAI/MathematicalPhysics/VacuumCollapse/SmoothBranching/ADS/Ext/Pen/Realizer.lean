module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerEquations
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkRender

/-!
# Implementation of the pen renderer

This is for actually instantiating a WKB recipe from its real input
data; we verify that its interpretation in the zoom field is the
intended one.

* The small clip dial doubles as derivative step scale and as
  FFT cutoff scale.
* We follow formulas for each of the axis pieces. In particular,
  denominators on lattice frequencies can use *exact* integer
  representatives.
* We only need to reproduce what a wave **writes**, not the
  placement/glyph choices off its support.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Realizer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Ultra ZoomCalc DSL Axis
open scoped Matrix

variable {s : Staff}

/-! ## Snapshot setup -/

structure Checks [Zoom] (k : Key) (p : Snap s K) (r : Hy (Snap s ℝ)) : Prop
    extends p.Renders r where
  ready : p.Ready k
  scale : RenderCost.Scale r.mill.clip (k.w 101000)
  track : p.stave.Trackable r.mill.clip
  showWing (e) : (p.stave.wing e).Showing p.nom p.mill.clip
    r.mill.clip r.nom (r.stave.wing e) r.mill.clip
  det (x) : (p.nom x).det < 0

section
variable [Zoom] {k : Key} {p : Snap s K} {r : Hy (Snap s ℝ)}

theorem checks [Stave.Theory] [TransferTheory] [FilterTheory]
    (hp : p.Ready k) (hr : p.Renders r) : Checks k p r := by
  have he := hp.fine.dials.clip.toExactPrice
  have hs : RenderCost.Scale r.mill.clip (k.w 600000) :=
    ⟨_, k.pos _, le_rfl, _, he, hr.mill.dials.clip⟩
  obtain ⟨ρ, _, g, m, P, mast, v, h, rfl⟩ := hp
  have rich := h.good.stave.rich v
  have hb : g.b ≤ k.w 600000 := h.aligned.entry.trans (k.mono (by decide))
  exact {
    hr with
    ready := h.ready v
    scale := hs.mono (k.mono (by decide))
    track := rich.trackable (hs.mono hb)
    showWing e := (rich.pen e).showing hr.nom (hr.stave.wing e)
      hr.mill.dials.clip he (k.pos _) hb hr.mill.dials.clip he.ne_zero
    det := rich.nominal.det_neg
  }

theorem Checks.fine (c : Checks k p r) : p.mill.Fine k := c.ready.fine

theorem Checks.clip_ne (c : Checks k p r) : p.mill.clip ≠ 0 := c.fine.dials.clip.pos.ne'

end

/-! ## Tile -/

def volR (g : Wing.M4R) : ℝ := Real.sqrt (-g.det)

section
variable [Zoom]

theorem volume {g : Wing.M4} {G : Hy Wing.M4R} (h : Reads g G) :
    Reads (Stave.volume g) (volR G) :=
  h.det.neg.sqrt

theorem latticeInv {i : Type} {k : Clock i} {n : Hy (i → ℤ)}
    (h : Clock.LatticeReads k n) (j : i) :
    Reads (k j : KC)⁻¹ (Clock.freqR n j : ℂ)⁻¹ := by
  have hk : Reads (k j) (↑(n j)) := h.reads.apply j
  by_cases e : k j = 0
  · have he := (hk.eq_int_iff (Reads.intCast 0)).mp (by simpa using e)
    rw [e, KC.ofK_zero, inv_zero]
    exact Reads.zero.congr (he.mono fun hz => by simp [Clock.freqR, hz])
  · exact hk.ofK.inv (by simpa using e)

end

section
variable (r : Snap s ℝ)

def tilePixel (x : K4R) : Pixel ℂ :=
  let g := r.nom x
  let mom := r.mill.τ • r.stave.sail.freq x
  let raised := g⁻¹ *ᵥ mom
  let iq := clipInv r.mill.clip (dotProduct mom raised)
  { jac := 1
    ijac := 1
    scale := 1
    iscale := 1
    m := g.map Complex.ofReal
    u := (g⁻¹).map Complex.ofReal
    p i := mom i
    v i := (iq • raised) i
    iq := iq
    h := 0
    amp := 0
    iamp := 0
    b := 0
    factor := ((volR g)⁻¹ : ℝ)
    n1 := 0
    n2 := ((r.mill.τ / (2 * Real.pi)) ^ 2 : ℝ) }

def tileHorn : HornR (Fin 1) where
  C _ f x := (tilePixel r x).slice (f x)
  T k f x := ((k 0 : ℂ)⁻¹ ^ 2) • (tilePixel r x).invert (f x)

def tileMu (e : Bool) (k : ClockR (Fin 1)) : ℂ :=
  if e then 0 else (-Complex.I / (4 * (Real.pi : ℂ))) * (k 0 : ℂ)⁻¹

end

namespace Checks
variable [Zoom] {k : Key} {p : Snap s K} {r : Hy (Snap s ℝ)}

theorem tilePixel_ok (c : Checks k p r) {x : K4} {X : Hy K4R} (hx : Reads x X) :
    (Kiln.pixel p x).Renders (tilePixel r X) := by
  have g := c.nom trivial hx
  have gi := g.inv_mat (c.det x).ne
  have hm := c.mill.dials.τ.smul (c.stave.sail.freq trivial hx)
  have hr := gi.mulVec hm
  have hq := reads_clipInv c.mill.dials.clip c.clip_ne
    (Reads.sum (s := Finset.univ) (fun i _ => (hm.apply i).mul (hr.apply i)))
  have hv := hq.smul hr
  have hdet : 0 < Stave.volume (p.nom x) := K.sqrt_pos.mpr (neg_pos.mpr (c.det x))
  exact {
    jac := Reads.one
    ijac := Reads.one
    scale := Reads.one
    iscale := Reads.one
    m := fun i j => (g.entry i j).ofK
    u := fun i j => (gi.entry i j).ofK
    p := fun i => (hm.apply i).ofK
    v := fun i => (hv.apply i).ofK
    iq := hq.ofK
    h := Reads.zero
    amp := Reads.zero
    iamp := Reads.zero
    b := Reads.zero
    factor := ((volume g).inv hdet.ne').ofK
    n1 := Reads.zero
    n2 := ((c.mill.dials.τ.div ((Reads.ofNat 2).mul .pi_const)
      (mul_ne_zero (by norm_num) K.pi_ne_zero)).pow 2).ofK }

theorem tileHorn_ok (c : Checks k p r) :
    (Kiln.horn p).Renders (tileHorn r) where
  C _ _ _ _ _ h _ hx _ hu := (c.tilePixel_ok hu).slice (h hx hu)
  T _ _ hk _ _ h _ hx _ hu := ((latticeInv hk 0).pow 2).smul ((c.tilePixel_ok hu).invert (h hx hu))

end Checks

theorem tileMu_ok [Zoom] (e : Bool) {k : Clock (Fin 1)} {n : Hy (Fin 1 → ℤ)}
    (h : Clock.LatticeReads k n) :
    Reads (Kiln.mu e k) (tileMu e (Clock.freqR n)) := by
  cases e
  · exact (Reads.I.neg.div ((Reads.ofNat 4).mul Reads.pi_const.ofK)
      (mul_ne_zero (by norm_num) (by simpa using K.pi_ne_zero))).mul (latticeInv h 0)
  · exact Reads.zero

/-! ## Badge and phase data

In particular the tapered fraction reading renders at all points.
We also use the mesh derivative recipe here.
-/

open SlotAperture

abbrev SpotR := ℝ × Coord ℝ × ℝ

def SpotR.z (q : SpotR) := q.1
def SpotR.a (q : SpotR) := q.2.1
def SpotR.l (q : SpotR) := q.a.1
def SpotR.t (q : SpotR) := q.2.2

structure BadgeR where
  trust : ℝ
  v : ℝ
  r : Fin 4 → ℝ
  v0 : ℝ
  l0 : Launch ℝ
  z0 : ℝ
  psi : ℝ

def BadgeR.taper (b : BadgeR) :=
  b.trust * capR 2.1 2.5 b.v * ∏ j, capR 0.35 0.40 (b.r j)

def BadgeR.glow (b : BadgeR) :=
  b.trust * capR 1.5 1.9 b.v * ∏ j, capR 0.10 0.20 (b.r j)

section
variable (r : Snap s ℝ) (e : Bool) (i : s.Lane)

def badge (q : SpotR) : BadgeR :=
  let w := r.stave.wing e
  let m := r.mill
  let center := ((i.val : ℝ) + 1) / (s.lanes + 1)
  let step : ℝ := 1 / (32 * (s.lanes + 1))
  let v := trimR (q.t - center) / step
  let rv := trimR (m.slot * v)
  let v0 := v - rv / m.slot
  let y := fun j => w.knit q.l j + m.off j * v0
  let ry := fun j => trimR (y j)
  let l0 := q.l - (clipMat m.clip (w.rawMesh m.clip q.l)).mulVec ry
  {
    v
    r := Fin.cons rv ry
    v0
    l0
    z0 := q.z + (w.theta l0 - w.theta q.l)
    psi := m.ψ * v0
    trust := trustR (q.t - center) * trustR (m.slot * v) * ∏ j, trustR (y j)
  }

def mix (q : SpotR) : Mat ℝ :=
  let b := badge r e i q
  let w := r.stave.wing e
  r.mill.B • (w.p b.l0 - b.v0 • w.q b.l0) + (r.mill.paint i).D

def weights (q : SpotR) : Weights ℝ :=
  let m := r.mill.paint i
  fun j => m.wt j + repair m.solve (mix r e i q) j / r.mill.n

def travel (v : Fin 2 → ℝ) (q : SpotR) : ℝ :=
  let w := r.stave.wing e
  let b := badge r e i q
  (w.u q.z q.l - w.u b.z0 b.l0) / r.mill.α ^ 2 +
    dotProduct v (fun j => q.l j.succ - b.l0 j.succ) / r.mill.α +
    contract (w.w q.z q.a) (Matrix.of fun j k => v j * v k)

def phases (q : SpotR) : Fin 24 → ℝ :=
  fun j => r.mill.n * weights r e i q j * travel r e i ((r.mill.paint i).t j) q

end

section
variable [Zoom]

structure BadgeReads (b : Badge) (B : Hy BadgeR) : Prop where
  trust : Reads b.trust B.trust
  v : Reads b.v B.v
  r : Reads b.r B.r
  v0 : Reads b.v0 B.v0
  l0 : Reads b.l0 B.l0
  z0 : Reads b.z0 B.z0
  psi : Reads b.psi B.psi

namespace BadgeReads
variable {b : Badge} {B : Hy BadgeR}

theorem taper (h : BadgeReads b B) : Reads b.taper B.taper := by
  unfold Badge.taper BadgeR.taper
  exact (h.trust.mul (reads_cap reads_decimal reads_decimal h.v (by norm_num))).mul
    (Reads.finsetProd fun j _ => reads_cap reads_decimal reads_decimal (h.r.apply j) (by norm_num))

theorem glow (h : BadgeReads b B) : Reads b.glow B.glow := by
  unfold Badge.glow BadgeR.glow
  exact (h.trust.mul (reads_cap reads_decimal reads_decimal h.v (by norm_num))).mul
    (Reads.finsetProd fun j _ => reads_cap reads_decimal reads_decimal (h.r.apply j) (by norm_num))

end BadgeReads

namespace Checks
variable {k : Key} {p : Snap s K} {r : Hy (Snap s ℝ)} (c : Checks k p r)
variable (e : Bool) (i : s.Lane) {q : Spot} {Q : Hy SpotR}
include c

theorem badge_ok (hq : Reads q Q) : BadgeReads (p.badge e i q) (badge r e i Q) := by
  have w := c.stave.wing e
  have d := c.mill.dials
  have hl : Reads q.l Q.l := hq.snd.fst.fst
  have hn := (Reads.natCast (A := K) s.lanes).add .one
  have hc := hq.snd.snd.sub (((Reads.natCast i.val).add .one).div hn (by positivity))
  have hv := (reads_trim hc).div (Reads.one.div ((Reads.ofNat 32).mul hn) (by positivity))
    (by positivity)
  have hrv := reads_trim (d.slot.mul hv)
  have hv0 := hv.sub (hrv.div d.slot c.fine.dials.slot.pos.ne')
  have hy j := ((w.knit trivial hl).apply j).add ((d.off.apply j).mul hv0)
  have hr j := reads_trim (hy j)
  have hl0 := hl.sub ((reads_clipMat d.clip c.clip_ne ((c.showWing e).mesh trivial hl)).mulVec
    (reads_pi_iff.mpr hr))
  refine {
    trust := ((reads_trust hc).mul (reads_trust (d.slot.mul hv))).mul
      (Reads.finsetProd fun j _ => reads_trust (hy j))
    v := hv
    r := ?_
    v0 := hv0
    l0 := hl0
    z0 := hq.fst.add ((w.theta trivial hl0).sub (w.theta trivial hl))
    psi := d.ψ.mul hv0
  }
  intro j
  cases j using Fin.cases with
  | zero => exact hrv
  | succ j => exact hr j

omit c in
theorem contract_ok {a b : Mat K} {A B : Hy (Mat ℝ)}
    (ha : Reads a A) (hb : Reads b B) :
    Reads (contract a b) (contract A B) :=
  Reads.sum fun l _ => Reads.sum fun j _ => (ha.entry l j).mul (hb.entry l j)

theorem mix_ok (hq : Reads q Q) : Reads (p.mix e i q) (mix r e i Q) :=
  let b := c.badge_ok e i hq
  let w := c.stave.wing e
  (c.mill.dials.B.smul ((w.p trivial b.l0).sub (b.v0.smul (w.q trivial b.l0)))).add
    (c.mill.paint i).D

theorem weights_ok (hq : Reads q Q) : Reads (p.weights e i q) (weights r e i Q) :=
  let a := c.mill.paint i
  fun j => (a.wt.apply j).add
    ((contract_ok (a.solve.apply j) (c.mix_ok e i hq)).div c.mill.dials.n
      c.fine.dials.n.pos.ne')

theorem travel_ok (hq : Reads q Q) {v : Fin 2 → K} {V : Hy (Fin 2 → ℝ)} (hv : Reads v V) :
    Reads (p.travel e i v q) (travel r e i V Q) := by
  have b := c.badge_ok e i hq
  have w := c.stave.wing e
  have hα := c.mill.dials.α
  have hα' := c.fine.dials.α.pos.ne'
  have hl : Reads q.l Q.l := hq.snd.fst.fst
  unfold Snap.travel travel
  refine Reads.add (Reads.add ?_ ?_) ?_
  · exact ((w.u trivial (hq.fst.pair hl)).sub (w.u trivial (b.z0.pair b.l0))).div (hα.pow 2)
      (pow_ne_zero _ hα')
  · exact (Reads.sum fun j _ =>
      (hv.apply j).mul ((hl.apply _).sub (b.l0.apply _))).div hα hα'
  · exact contract_ok (w.w trivial (hq.fst.pair hq.snd.fst))
      (fun j k => (hv.apply j).mul (hv.apply k))

theorem phases_ok (hq : Reads q Q) : Reads (p.phases e i q) (phases r e i Q) :=
  fun j => (c.mill.dials.n.mul ((c.weights_ok e i hq).apply j)).mul
    (c.travel_ok e i hq ((c.mill.paint i).t.apply j))

end Checks
end

theorem reads_branch {A B : Type} [Reps A B] {x y : A} {X Y : Hy B}
    {p : Prop} [Decidable p] (hx : Reads x X) (hy : Reads y Y) :
    Reads (if p then x else y) (if p then X else Y) := by
  by_cases h : p
  · simpa only [ite_eq_left h]
  · simpa only [ite_eq_right h]

/-! ## Glyphs (for undecorated ink) -/

def cisR (x : ℝ) := Complex.exp (x * Complex.I)

def turnsR (x : ℝ) := cisR (2 * Real.pi * x)

structure GlyphR where
  base : KMR
  take : ℝ × K4R
  leg : ℝ
  flare : ℝ
  psi : ℝ

namespace GlyphR
variable (g : GlyphR) (n : Nib s)

def dial (d : Drum ℂ) : ℂ :=
  d n.lane n.wing n.i n.neg *
    if !n.solo && n.i == 0 then turnsR (sign n.neg * g.psi) else 1

def spot (u : Ink ℝ ℂ) (t : Bool) : ℂ :=
  let v := u n.lane n.wing t g.take
  if n.solo then g.flare * v
  else (sign n.neg : ℂ) *
    ((sign t : ℂ) * cisR (sign t * g.leg) * turnsR (-(sign t : ℝ) * g.psi) * g.flare * v)

def extra (u : Ink ℝ ℂ) (j : Bool → ℕ) : ℂ :=
  ∏ t, g.spot n u t ^ j t / (j t).factorial

def write (d : Drum ℂ) (u : Ink ℝ ℂ) (j : Bool → ℕ) : KMR :=
  (g.dial n d * g.extra n u j) • g.base

end GlyphR

section
variable (r : Snap s ℝ) (e : Bool) (i : s.Lane)

def sample (q : SpotR) : ℝ × Coord ℝ :=
  let b := badge r e i q
  if s.solo i then (q.z, q.a) else (b.z0, (r.stave.wing e).warp.unbend (b.l0, b.v0))

def record (q : SpotR) : GlyphR :=
  let a := sample r e i q
  let b := badge r e i q
  let w := r.stave.wing e
  { base := 0
    take := (a.1, w.chart.pos a.2)
    leg := r.mill.B * w.leg (b.l0, b.v0)
    flare := (Stave.flareR 1 (w.chart.light a.2)).re
    psi := b.psi }

end

section
variable [Zoom]

structure GlyphReads (g : Glyph) (G : Hy GlyphR) : Prop where
  base : Reads g.base G.base
  take : Reads g.take G.take
  leg : Reads g.leg G.leg
  flare : Reads g.flare G.flare
  psi : Reads g.psi G.psi

theorem angle_zero (i : s.Lane) (z : K) : (0 : Fog s).angle i z = z :=
  add_zero z

theorem twist_zero (g : Glyph) (i : s.Lane) (e : Bool) (h : Label) :
    g.twist 0 i e h = 1 := by
  have hm (t) : g.mark 0 i e (0 : Fog s).trial t = 0 := mul_zero _
  have ht : g.trial 0 i e = 1 := by simp [Glyph.trial, hm]
  have hc : (0 : Fog s).char i h = 1 := by
    simp [Fog.char, show (0 : Fog s).γ = 0 from rfl]
  simp [Glyph.twist, ht, hc]

namespace GlyphReads
variable {g : Glyph} {G : Hy GlyphR} (h : GlyphReads g G) (n : Nib s)
variable {d : Drum KC} {D : Hy (Drum ℂ)} {u : Ink K KC} {U : Hy (Ink ℝ ℂ)}
include h

theorem dial (hd : d.Renders D) : Reads (g.dial 0 n d) (G.dial n D) := by
  rw [Glyph.dial, twist_zero, mul_one, angle_zero]
  unfold GlyphR.dial
  refine (hd _ _ _ _).mul ?_
  exact reads_branch ((Reads.intCast _).mul h.psi).wave .one

theorem spot (hu : u.Renders U) (t : Bool) :
    Reads (g.spot 0 n u t) (G.spot n U t) := by
  have hm := hu n.lane n.wing t trivial h.take
  rw [Glyph.spot, Glyph.mark, angle_zero]
  unfold GlyphR.spot
  have h1 := ((Reads.intCast (sign t)).mul h.leg).phase
  have h2 := ((Reads.intCast (sign t)).neg.mul h.psi).wave
  refine reads_branch (h.flare.ofK.mul hm) ((Reads.intCast _).mul ?_)
  exact ((((Reads.intCast _).mul h1).mul h2).mul h.flare.ofK).mul hm

theorem extra (hu : u.Renders U) (j) : Reads (g.extra 0 n u j) (G.extra n U j) :=
  Reads.finsetProd fun t _ =>
    ((h.spot n hu t).pow _).div (.natCast _) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem write (hd : d.Renders D) (hu : u.Renders U) (j) :
    Reads (g.write 0 n d u j) (G.write n D U j) :=
  ((h.dial n hd).mul (h.extra n hu j)).smul h.base

end GlyphReads

namespace Checks
variable {k : Key} {p : Snap s K} {r : Hy (Snap s ℝ)} (c : Checks k p r)
variable (e : Bool) (i : s.Lane) {q : Spot} {Q : Hy SpotR}
include c

theorem sample_ok (hq : Reads q Q) : Reads (p.sample e i q) (sample r e i Q) := by
  have b := c.badge_ok e i hq
  unfold Snap.sample sample
  refine reads_branch (hq.fst.pair hq.snd.fst) ?_
  exact b.z0.pair (b.l0.pair ((c.stave.wing e).warp.aff trivial (b.l0.pair b.v0)))

theorem record_ok (hq : Reads q Q) : GlyphReads (p.record e i q) (record r e i Q) :=
  let b := c.badge_ok e i hq
  let w := c.stave.wing e
  let a := c.sample_ok e i hq
  { base := Reads.zero
    take := a.fst.pair (w.chart.pos trivial a.snd)
    leg := c.mill.dials.B.mul (w.leg trivial (b.l0.pair b.v0))
    flare := (Stave.reads_flareR 1 (w.chart.light trivial a.snd)).re
    psi := b.psi }

end Checks
end

/-! ## Hard and mask pixels

* Geometric data via rendered sheet (uses clipping).
* Moments, secularity flag, boost and nominal frequency, shadow flag.
  Here discrete choices use the shared labels, with the paint's
  optics flag also faithfully represented.
* Rosen response pixels are then algebraic.
* For the associated optical lamps, the longitudinal denominator
  in particular needs to be nonzero. For transactions this is one
  of the fine paint conditions.
-/

open SW.Rosen

section
variable [Zoom]

theorem reads_vec {x z : K} {y : Vec2 K} {X Z : Hy ℝ} {Y : Hy (Vec2 ℝ)}
    (hx : Reads x X) (hy : Reads y Y) (hz : Reads z Z) :
    Reads (vec x y z) (vec X Y Z) := by
  intro i
  fin_cases i
  · exact hx
  · exact hy.apply 0
  · exact hy.apply 1
  · exact hz

theorem reads_metric {m : Mat K} {M : Hy (Mat ℝ)} (hm : Reads m M) :
    Reads (metric m) (metric M) := by
  intro i
  fin_cases i
  · exact reads_vec .zero .zero (.neg .one)
  · exact reads_vec .zero (hm 0) .zero
  · exact reads_vec .zero (hm 1) .zero
  · exact reads_vec (.neg .one) .zero .zero

theorem reads_co {m n : Mat K} {v : Vec2 K} {M N : Hy (Mat ℝ)} {V : Hy (Vec2 ℝ)}
    (hm : Reads m M) (hn : Reads n N) (hv : Reads v V) :
    Reads (co m n v) (co M N V) :=
  fun i => reads_vec .zero (hm.mulVec fun j => hn j i)
    (Reads.sum fun j _ => (hn.entry j i).mul (hv.apply j))

theorem reads_vmv {x y : K4} {X Y : Hy K4R}
    (hx : Reads x X) (hy : Reads y Y) :
    Reads (Matrix.vecMulVec x y) (Matrix.vecMulVec X Y) :=
  fun i j => (hx.apply i).mul (hy.apply j)

theorem reads_pols {f : Fin 2 → K4} {F : Hy (Fin 2 → K4R)} (h : Reads f F) (j) :
    Reads (SW.pols f j) (SW.pols F j) := by
  have t i k := reads_vmv (h.apply i) (h.apply k)
  unfold SW.pols
  exact reads_branch ((t 0 0).sub (t 1 1)) ((t 0 1).add (t 1 0))

end

structure MomentR where
  a : ℝ
  T : Vec2 ℝ
  L : Mat ℝ

def moments (t : Velocity ℝ) (wt : Weights ℝ) (h : Label) : MomentR :=
  let w := counts wt h.canon
  ⟨momentA w, momentT t w, momentL t w⟩

structure SheetR where
  F : Wing.M4R
  iF : Wing.M4R
  Γ : Wing.M2R
  G : Wing.M2R
  pol : Wing.M2R
  area : ℝ
  amp : ℝ
  ivol : ℝ

def sheet (r : Snap s ℝ) (e : Bool) (q : SpotR) : SheetR :=
  let w := r.stave.wing e
  let δ := r.mill.clip
  let F := w.rawFrame δ δ q.z q.a
  let Γ := w.rawScreen δ r.nom δ q.z q.a
  let area := w.rawArea δ r.nom δ q.z q.a
  ⟨F, clipMat δ F, Γ, clipMat δ Γ, w.pol q.z q.a,
    area, clipInv δ area, clipInv δ (volR (r.nom (w.hit q.z q.a)))⟩

def boost (β : ℝ) : Wing.M4R :=
  Matrix.diagonal fun i => if i = 0 then β ^ 2 else if i = 3 then 1 else β

namespace SheetR

variable (d : SheetR)

def p (m : MomentR) : K4R :=
  vec m.a m.T (EE.half * EE.pair d.G m.L)

def iq (δ : ℝ) (m : MomentR) : ℝ :=
  clipInv δ (SW.sq (metric d.G) (d.p m))

open Classical in
def v (δ : ℝ) (m : MomentR) (shadow : Prop) : K4R :=
  if shadow then d.iq δ m • (metric d.G *ᵥ d.p m)
  else gauge (clipInv δ m.a)

open Classical in
def b (δ : ℝ) (m : MomentR) (shadow : Prop) : ℝ :=
  if shadow then 0 else -clipInv δ m.a

def pixel (δ β ν : ℝ) (vel : Vec2 ℝ) (m : MomentR) (shadow : Prop) : Pixel ℂ where
  jac := (d.F * boost β).map Complex.ofReal
  ijac := (boost β⁻¹ * d.iF).map Complex.ofReal
  scale := ((β ^ 2)⁻¹ : ℝ)
  iscale := (β ^ 2 : ℝ)
  m := (metric d.Γ).map Complex.ofReal
  u := (metric d.G).map Complex.ofReal
  p i := d.p m i
  v i := d.v δ m shadow i
  iq := d.iq δ m
  h j := (SW.pols (co d.Γ d.pol vel) j).map Complex.ofReal
  amp := d.amp
  iamp := d.area
  b := b δ m shadow
  factor := (β ^ 4 * d.ivol : ℝ)
  n1 := Complex.I / ν
  n2 := ((ν : ℂ) ^ 2)⁻¹

end SheetR

section
variable [Zoom]

theorem reads_boost {β : K} {B : Hy ℝ} (h : Reads β B) :
    Reads (PoseChart.boost β) (boost B) := by
  intro i j
  simp only [PoseChart.boost, boost, Matrix.diagonal_apply, PoseChart.weights]
  exact reads_branch (reads_branch (h.pow 2) (reads_branch .one h)) .zero

theorem reads_half : Reads (EE.half : K) EE.half := by
  simp only [EE.half, map_inv₀, map_ofNat]
  exact (Reads.ofNat 2).inv (by norm_num)

structure MomentReads (m : Armor.Moment) (M : Hy MomentR) : Prop where
  a : Reads m.a M.a
  T : Reads m.T M.T
  L : Reads m.L M.L

theorem reads_moments {t : Velocity K} {w : Weights K} {T : Hy (Velocity ℝ)} {W : Hy (Weights ℝ)}
    (ht : Reads t T) (hw : Reads w W) (h : Label) :
    MomentReads (Armor.moments t w h) (moments T W h) :=
  let hc i := (Reads.intCast (h.canon i)).mul (hw.apply i)
  { a := Reads.sum (s := Finset.univ) fun i _ => hc i
    T := fun a => Reads.sum (s := Finset.univ) fun i _ => (hc i).mul ((ht.apply i).apply a)
    L := fun a b => Reads.sum (s := Finset.univ) fun i _ =>
      (hc i).mul (((ht.apply i).apply a).mul ((ht.apply i).apply b)) }

structure SheetReads (d : Armor.Sheet) (D : Hy SheetR) : Prop where
  F : Reads d.F D.F
  iF : Reads d.iF D.iF
  Γ : Reads d.Γ D.Γ
  G : Reads d.G D.G
  pol : Reads d.pol D.pol
  area : Reads d.area D.area
  amp : Reads d.amp D.amp
  ivol : Reads d.ivol D.ivol

theorem Checks.sheet_ok {k : Key} {p : Snap s K} {r : Hy (Snap s ℝ)}
    (c : Checks k p r) (e : Bool) {q : Spot} {Q : Hy SpotR} (hq : Reads q Q) :
    SheetReads (Armor.sheet p p.mill.clip e q) (sheet r e Q) :=
  let w := c.stave.wing e
  let t := c.showWing e
  let z := hq.fst.pair hq.snd.fst
  let f := t.frame trivial z
  let g := t.screen trivial z
  let a := t.area trivial z
  let h := c.mill.dials.clip
  { F := f
    iF := reads_clipMat h c.clip_ne f
    Γ := g
    G := reads_clipMat h c.clip_ne g
    pol := w.pol trivial z
    area := a
    amp := reads_clipInv h c.clip_ne a
    ivol := reads_clipInv h c.clip_ne (volume (c.nom trivial (w.hit trivial z))) }

omit [Zoom] in
open Classical in
theorem reads_if {A B : Type} [Reps A B] {x y : A} {X Y : Hy B}
    {p : Prop} {P : Hy Prop} (hp : Ev (p ↔ P))
    (hx : Reads x X) (hy : Reads y Y) :
    Reads (if p then x else y) (if P then X else Y) := by
  by_cases h : p
  · rw [ite_eq_left h]
    exact hx.congr (hp.mono fun e => (ite_eq_left (e.mp h)).symm)
  · rw [ite_eq_right h]
    exact hy.congr (hp.mono fun e => (ite_eq_right (h ∘ e.mpr)).symm)

namespace SheetReads
variable {d : Armor.Sheet} {D : Hy SheetR}
variable {m : Armor.Moment} {M : Hy MomentR}
variable {δ : K} {Δ : Hy ℝ}

theorem p (h : SheetReads d D) (hm : MomentReads m M) :
    Reads (d.p m) (D.p M) :=
  reads_vec hm.a hm.T (reads_half.mul (Checks.contract_ok h.G hm.L))

theorem iq (h : SheetReads d D) (hm : MomentReads m M)
    (hc : Reads δ Δ) (hne : δ ≠ 0) :
    Reads (d.iq δ m) (D.iq Δ M) :=
  let hp := h.p hm
  reads_clipInv hc hne (Reads.sum (s := Finset.univ) fun i _ =>
    (hp.apply i).mul (((reads_metric h.G).mulVec hp).apply i))

variable {s : Prop} {S : Hy Prop}

theorem v (h : SheetReads d D) (hm : MomentReads m M)
    (hc : Reads δ Δ) (hne : δ ≠ 0) (hs : Ev (s ↔ S)) :
    Reads (d.v δ m s) (D.v Δ M S) :=
  reads_if hs
    ((h.iq hm hc hne).smul ((reads_metric h.G).mulVec (h.p hm)))
    (reads_vec (reads_clipInv hc hne hm.a) .zero .zero)

theorem b (hm : MomentReads m M)
    (hc : Reads δ Δ) (hne : δ ≠ 0) (hs : Ev (s ↔ S)) :
    Reads (Armor.Sheet.b δ m s) (SheetR.b Δ M S) :=
  reads_if hs .zero (reads_clipInv hc hne hm.a).neg

theorem pixel {β ν : K} {B N : Hy ℝ} {v : Vec2 K} {V : Hy (Vec2 ℝ)}
    (h : SheetReads d D) (hm : MomentReads m M)
    (hc : Reads δ Δ) (hne : δ ≠ 0) (hs : Ev (s ↔ S))
    (hb : Reads β B) (hb0 : β ≠ 0) (hn : Reads ν N) (hn0 : ν ≠ 0)
    (hv : Reads v V) :
    (d.pixel δ β ν v m s).Renders (D.pixel Δ B N V M S) :=
  have hn' : (ν : KC) ≠ 0 := by simpa using hn0
  { jac := fun i j => ((h.F.mul (reads_boost hb)).entry i j).ofK
    ijac := fun i j => (((reads_boost (hb.inv hb0)).mul h.iF).entry i j).ofK
    scale := ((hb.pow 2).inv (pow_ne_zero _ hb0)).ofK
    iscale := (hb.pow 2).ofK
    m := fun i j => ((reads_metric h.Γ).entry i j).ofK
    u := fun i j => ((reads_metric h.G).entry i j).ofK
    p := fun i => ((h.p hm).apply i).ofK
    v := fun i => ((h.v hm hc hne hs).apply i).ofK
    iq := (h.iq hm hc hne).ofK
    h := fun t i j => ((reads_pols (reads_co h.Γ h.pol hv) t).entry i j).ofK
    amp := h.amp.ofK
    iamp := h.area.ofK
    b := (b hm hc hne hs).ofK
    factor := ((hb.pow 4).mul h.ivol).ofK
    n1 := Reads.I.div hn.ofK hn'
    n2 := (hn.ofK.pow 2).inv (pow_ne_zero _ hn') }

end SheetReads
end

section
variable (r : Snap s ℝ)

def conserved (i : s.Lane) (h : Label) :=
  moments (r.mill.paint i).t (r.mill.paint i).wt h

open Classical in
def model (e : Bool) (i : s.Lane) (h : Label) (q : SpotR) : MomentR :=
  if h.Vertex then moments (r.mill.paint i).t (weights r e i q) h else conserved r i h

def hardPixel (e : Bool) (i : s.Lane) (h : Label) (q : SpotR) :=
  (sheet r e q).pixel r.mill.clip r.mill.α r.mill.n
    ((r.mill.paint i).t (Armor.Flavor.column h)) (model r e i h q)
    ((r.mill.paint i).optic = true ∧ h.Half)

def lamp (β ν a : ℝ) : ℂ :=
  Complex.ofReal (β ^ 2) / (2 * Complex.I * ν * a)

def hardLamp (i : s.Lane) (h : Label) : ℂ :=
  lamp r.mill.α r.mill.n (conserved r i h).a

def β := Real.sqrt (r.mill.n / r.mill.toDials.ratio)

def ν := 2 * Real.pi * 1 * r.mill.n

def maskPixel (e : Bool) (q : SpotR) :=
  (sheet r e q).pixel r.mill.clip (β r) (ν r) 0 ⟨1,0,0⟩ False

def maskLamp : ℂ :=
  lamp (β r) (ν r) 1
end

namespace Checks
variable [Zoom] {k : Key} {p : Snap s K} {r : Hy (Snap s ℝ)} (c : Checks k p r)
variable (e : Bool) (i : s.Lane) (h : Label) {q : Spot} {Q : Hy SpotR}

open Armor (Flavor)

theorem lamp_ok {m : Mill s K} {f : Flavor s} {B N A : Hy ℝ}
    (hb : Reads (f.β m) B) (hn : Reads (f.ν m) N) (ha : Reads (f.conserved m).a A)
    (hn0 : f.ν m ≠ 0) (ha0 : (f.conserved m).a ≠ 0) :
    Reads (Armor.lamp m f) (lamp B N A) := by
  refine (hb.pow 2).ofK.div ((((Reads.ofNat 2).mul Reads.I).mul hn.ofK).mul ha.ofK) ?_
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) KC.I_ne_zero)
    (by simpa using hn0)) (by simpa using ha0)

include c

theorem conserved_ok :
    MomentReads ((Flavor.hard i h).conserved p.mill) (conserved r i h) :=
  reads_moments (c.mill.paint i).t (c.mill.paint i).wt h

theorem model_ok (hq : Reads q Q) :
    MomentReads ((Flavor.hard i h).model p e q) (model r e i h Q) := by
  by_cases hv : h.Vertex
  · simp only [Flavor.model, Flavor.secular, model, hv, ite_true]
    exact reads_moments (c.mill.paint i).t (c.weights_ok e i hq) h
  · simp only [Flavor.model, Flavor.secular, model, hv, ite_false]
    exact c.conserved_ok i h

theorem hardPixel_ok (hq : Reads q Q) :
    ((Flavor.hard i h).pixel p p.mill.clip e q).Renders (hardPixel r e i h Q) := by
  have d := c.mill.dials
  have f := c.fine.dials
  have ho : Ev ((r.mill.paint i).optic = (p.mill.paint i).optic) := (c.mill.paint i).optic
  have hs : Ev ((Flavor.hard i h).shadow p.mill ↔
      (r.mill.paint i).optic = true ∧ h.Half) :=
    ho.mono fun he => by rw [he]; rfl
  exact (c.sheet_ok e hq).pixel (c.model_ok e i h hq) d.clip c.clip_ne hs
    d.α f.α.pos.ne' d.n f.n.pos.ne' ((c.mill.paint i).t.apply _)

theorem hardLamp_ok (hn : h ≠ 0) (ht : s.Takes i h) :
    Reads (Armor.hLamp p.mill i h) (hardLamp r i h) := by
  refine lamp_ok (f := .hard i h) (m := p.mill) c.mill.dials.α c.mill.dials.n
    (c.conserved_ok i h).a c.fine.dials.n.pos.ne' ?_
  change momentA (counts (p.mill.paint i).wt h.canon) ≠ 0
  have f := c.fine.paint i
  cases hs : s.solo i
  · have g := f.txn hs
    by_cases hh : ((p.mill.paint i).optic = true ∧ h.Half)
    · exact (g.short (by rw [Label.label_canon]; exact hh.2) hh.1).ne_zero
    · exact (g.long (by rwa [Label.label_canon])
        (fun o e => hh ⟨o, Label.label_canon h ▸ e⟩)).ne_zero
  · obtain ⟨n, he⟩ := ht hs
    exact (f.vertex ⟨_, n, mt Label.single_eq_zero.mpr (he ▸ hn), he⟩).ne_zero

theorem ratio_pos : 0 < p.mill.toDials.ratio :=
  div_pos c.fine.dials.hc.pos (pow_pos c.fine.dials.α.pos _)

theorem ratio_ok : Reads p.mill.toDials.ratio r.mill.toDials.ratio :=
  c.mill.dials.hc.div (c.mill.dials.α.pow 2) (pow_ne_zero _ c.fine.dials.α.pos.ne')

theorem β_ok : Reads ((Flavor.mask 1).β p.mill) (β r) :=
  (c.mill.dials.n.div c.ratio_ok c.ratio_pos.ne').sqrt

theorem ν_ok : Reads ((Flavor.mask 1).ν p.mill) (ν r) :=
  (((Reads.ofNat 2).mul .pi_const).mul .one).mul c.mill.dials.n

theorem ν_ne : (Flavor.mask 1).ν p.mill ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) K.pi_ne_zero) one_ne_zero)
    c.fine.dials.n.pos.ne'

theorem maskLamp_ok : Reads (Armor.mLamp p.mill) (maskLamp r) :=
  lamp_ok c.β_ok c.ν_ok Reads.one c.ν_ne one_ne_zero

theorem maskPixel_ok (hq : Reads q Q) :
    ((Flavor.mask 1).pixel p p.mill.clip e q).Renders (maskPixel r e Q) := by
  rw [Flavor.pixel, Flavor.model_mask]
  have bp : 0 < (Flavor.mask 1).β p.mill :=
    K.sqrt_pos.mpr (div_pos c.fine.dials.n.pos c.ratio_pos)
  exact (c.sheet_ok e hq).pixel ⟨.one, .zero, .zero⟩ c.mill.dials.clip c.clip_ne
    (.of_forall Iff.rfl) c.β_ok bp.ne' c.ν_ok c.ν_ne Reads.zero

end Checks

/-! ## Hard and mask pickup -/

open Armor (Keys)

section
variable (r : Snap s ℝ)

def timed (cm : ℝ) (e : Bool) (z : ℝ) (a : Coord ℝ) : SpotR :=
  (z, a, cm + (r.stave.wing e).mask r.mill.toDials.ratio z a.1)

def pickup {S : Type} [AddCommMonoid S] [Module ℂ S] (ct : ℝ)
    (d : Bool → ℝ → Coord ℝ → S) :=
  r.stave.soundR ct fun e z a =>
    (r.stave.gateR e z a : ℂ) • d e z a

def carrier (e : Bool) (i : s.Lane) (h : Label) (q : SpotR) :=
  cisR (∑ j, (h.canon j : ℝ) * phases r e i q j)

def band (h : Label) : ClockR (Fin 23) := fun j => h j

def gate (κ : ClockR (Fin 23)) (e : Bool) (q : SpotR)
    (i : s.Lane) (h : Label) : ℝ :=
  (∏ j, max 0 (1 - |κ j - band h j|)) * (badge r e i q).taper

open Classical in
def oscillate (d : Pixel ℂ) (h : Label) (z : ℂ) :=
  if h.Vertex then d.along.tone z z⁻¹ else d.virtual

def listen (tests : ℕ) (κ : ClockR (Fin 23)) (e : Bool) (q : SpotR) :=
  Pulse.pile fun a : Keys s tests =>
    let i := a.lane
    let h := a.label
    (oscillate (hardPixel r e i h q) h (carrier r e i h q)).gate (gate r κ e q i h)

def hardButton (ct cm : ℝ) (κ : ClockR (Fin 23)) : ButtonR where
  stave := r.stave
  clk := ct
  pulse e z a := listen r r.mill.tests κ e (timed r cm e z a)

def maskButton (ct : ℝ) (κ : ClockR (Fin 1)) : ButtonR where
  stave := r.stave
  clk := ct
  pulse e z a := (maskPixel r e (z, a, 0)).along.shift (κ 0 : ℂ)⁻¹

def listenLamp (tests : ℕ) (κ : ClockR (Fin 23)) (e : Bool) (q : SpotR) : ℂ :=
  ∑ a : Keys s tests, (gate r κ e q a.lane a.label : ℂ) * hardLamp r a.lane a.label

def hardLight (ct cm : ℝ) (o : Bool) (κ : ClockR (Fin 23)) :=
  pickup r ct fun e z a =>
    if o = e then listenLamp r r.mill.tests κ e (timed r cm e z a) else 0

def maskLight (ct : ℝ) (o : Bool) (κ : ClockR (Fin 1)) :=
  pickup r ct fun e _ _ =>
    if o = e then maskLamp r / κ 0 else 0

end

theorem oscillate_ok [Zoom] {d : Pixel KC} {D : Hy (Pixel ℂ)}
    (hd : d.Renders D) (h : Label) {z : KC} {Z : Hy ℂ} (hz : Reads z Z) (hn : z ≠ 0) :
    (Armor.oscillate d h z).Renders (oscillate D h Z) := by
  by_cases hv : h.Vertex
  · simp only [Armor.oscillate, oscillate, ite_eq_left hv]
    exact hd.along.tone hz (hz.inv hn)
  · simp only [Armor.oscillate, oscillate, ite_eq_right hv]
    exact hd.virtual

namespace Checks
variable [Zoom] {k : Key} {p : Snap s K} {r : Hy (Snap s ℝ)} (c : Checks k p r)
variable {ct cm z : K} {CT CM Z : Hy ℝ} {a : Coord K} {A : Hy (Coord ℝ)}
include c

theorem pickup_ok {B S : Type} [Reps B S] [AddCommGroup B] [AddCommGroup S]
    [RepsGroup B S] [Module KC B] [Module ℂ S] [RepsSMul KC ℂ B S]
    {d : Bool → K → Coord K → B} {D : Hy (Bool → ℝ → Coord ℝ → S)}
    (ht : Reads ct CT)
    (h : ∀ e ⦃z⦄ ⦃Z : Hy ℝ⦄, Reads z Z → Models (d e z) (D e Z)) :
    Models (Armor.pickup p.stave ct d) (pickup r CT D) :=
  c.stave.sound ht fun e _ _ hz _ _ _ ha =>
    (c.stave.gate c.track.port e hz ha).ofK.smul (h e hz trivial ha)

variable (e : Bool) (i : s.Lane) (h : Label) {q : Spot} {Q : Hy SpotR}

theorem timed_ok (hm : Reads cm CM) (hz : Reads z Z) (ha : Reads a A) :
    Reads (Armor.timed p cm e z a) (timed r CM e Z A) :=
  let w := c.stave.wing e
  let hk := c.ratio_ok.mul (w.u trivial (hz.pair ha.fst))
  hz.pair (ha.pair (hm.add (hk.add (w.fine trivial ha.fst))))

theorem carrier_ok (hq : Reads q Q) : Reads (p.rep e i h q) (carrier r e i h Q) :=
  (Reads.sum (s := Finset.univ) fun j _ =>
    (Reads.intCast (h.canon j)).mul ((c.phases_ok e i hq).apply j)).phase

section Hard
variable {κ : Clock (Fin 23)} {x : Hy (ClockR (Fin 23))}

theorem gate_ok (hx : Reads κ x) (hq : Reads q Q) :
    Reads (Armor.gate p κ e q i h) (gate r x e Q i h) := by
  unfold Armor.gate Armor.select gate
  exact (Reads.finsetProd fun j _ =>
    Reads.zero.max (Reads.one.sub ((hx.apply j).sub (Reads.intCast (h j))).abs)).mul
    (c.badge_ok e i hq).taper

theorem listen_ok (hx : Reads κ x) (hq : Reads q Q) :
    (Armor.listen p.mill.tests p κ e q).Renders (listen r r.mill.tests x e Q) := by
  have h₀ : (Armor.listen p.mill.tests p κ e q).Renders (listen r p.mill.tests x e Q) :=
    Pulse.Renders.pile fun a =>
      (oscillate_ok (c.hardPixel_ok e a.lane a.label hq) a.label
        (c.carrier_ok e a.lane a.label hq) (KC.phase_ne_zero _)).gate
        (c.gate_ok e a.lane a.label hx hq).ofK
  exact h₀.congr (c.mill.tests.mono fun e => by rw [e])

theorem hardButton_ok (ht : Reads ct CT) (hm : Reads cm CM) (hx : Reads κ x) :
    (Armor.hButton p ct cm κ).Renders (hardButton r CT CM x) where
  stave := c.stave
  clk := ht
  pulse e _ _ hz _ _ ha := c.listen_ok e hx (c.timed_ok e hm hz ha)

theorem listenLamp_ok (hx : Reads κ x) (hq : Reads q Q) :
    Reads (Armor.listenLamp p.mill.tests p κ e q) (listenLamp r r.mill.tests x e Q) := by
  have h₀ : Reads (Armor.listenLamp p.mill.tests p κ e q) (listenLamp r p.mill.tests x e Q) :=
    Reads.sum fun a _ =>
      (c.gate_ok e a.lane a.label hx hq).ofK.mul (c.hardLamp_ok a.lane a.label a.2.1.1 a.2.2)
  exact h₀.congr (c.mill.tests.mono fun e => by rw [e])

theorem hardLight_ok (ht : Reads ct CT) (hm : Reads cm CM) (o : Bool) (hx : Reads κ x) :
    Models (Armor.hLight p ct cm o κ) (hardLight r CT CM o x) := by
  unfold Armor.hLight hardLight
  apply c.pickup_ok ht
  intro e _ _ hz _ _ _ ha
  exact reads_branch (c.listenLamp_ok e hx (c.timed_ok e hm hz ha)) .zero

end Hard

variable {κ : Clock (Fin 1)} {n : Hy (Fin 1 → ℤ)}

theorem maskButton_ok (ht : Reads ct CT) (hx : Clock.LatticeReads κ n) :
    (Armor.mButton p ct κ).Renders (maskButton r CT (Clock.freqR n)) where
  stave := c.stave
  clk := ht
  pulse e _ _ hz _ _ ha :=
    (c.maskPixel_ok e (hz.pair (ha.pair Reads.zero))).along.shift (latticeInv hx 0)

theorem maskLight_ok (ht : Reads ct CT) (o : Bool) (hx : Clock.LatticeReads κ n) :
    Models (Armor.mLight p ct o κ) (maskLight r CT o (Clock.freqR n)) := by
  unfold Armor.mLight maskLight
  apply c.pickup_ok ht
  intro e _ _ _ _ _ _ _
  simp only [div_eq_mul_inv]
  exact reads_branch (c.maskLamp_ok.mul (latticeInv hx 0)) .zero

end Checks

/-! ## Writing via pickup

This is where we need the promised periodicity *in K*; no such
demand is made on the real side. Pickup writes are calculated from
fields whose reads are faithful everywhere.
-/

section
variable (r : Snap s ℝ)

def weave (n : Nib s) (q : SpotR) : KMR :=
  let d := hardPixel r n.wing n.lane n.label q
  d.back (d.amp • d.h ((r.mill.paint n.lane).pol n.i))

def scalar (e : Bool) (i : s.Lane) (h : Label) (ch : ClockR (Fin 23)) (q : SpotR) : ℂ :=
  turnsR (band h ⬝ᵥ ch) * carrier r e i h q *
    Complex.ofReal ((r.stave.wing e).fringeR q.a * r.stave.glowR e q.z q.l *
      (badge r e i q).glow)

def mark (ch : ClockR (Fin 23)) (n : Nib s) (q : SpotR) : GlyphR :=
  { record r n.wing n.lane q with
    base := scalar r n.wing n.lane n.label ch q • weave r n q }

def write (ct cm : ℝ) (d : Drum ℂ) (u : Ink ℝ ℂ) (n : Nib s) (j : Bool → ℕ) :
    MPR (Fin 23) :=
  fun z => pickup r ct (fun e x a =>
    if n.wing = e then (mark r z.1 n (timed r cm e x a)).write n d u j else 0) z.2

end

namespace Checks
variable [Zoom] {k : Key} {p : Snap s K} {r : Hy (Snap s ℝ)} (c : Checks k p r)
variable {ct cm : K} {CT CM : Hy ℝ}
include c

section
variable (n : Nib s) {q : Spot} {Q : Hy SpotR} {ch : Clock (Fin 23)}
  {CH : Hy (ClockR (Fin 23))}

theorem weave_ok (hq : Reads q Q) :
    Reads (Armor.weave p p.mill.clip n q) (weave r n Q) := by
  have d := c.hardPixel_ok n.wing n.lane n.label hq
  unfold Armor.weave Armor.thread weave
  refine d.back (d.amp.smul ((d.h _).congr ?_))
  exact (c.mill.paint n.lane).pol.mono fun e => by rw [e]

theorem scalar_ok (e : Bool) (i : s.Lane) (h : Label)
    (hc : Reads ch CH) (hq : Reads q Q) :
    Reads (p.baseScalar e i h ch q) (scalar r e i h CH Q) := by
  have phase : Reads (h.band ⬝ᵥ ch) (band h ⬝ᵥ CH) :=
    Reads.sum (s := Finset.univ) fun j _ => (Reads.intCast (h j)).mul (hc.apply j)
  have fringe := (c.stave.wing e).fringe hq.snd.fst
  have glow := c.stave.glow c.track.port e hq.fst hq.snd.fst.fst
  exact (phase.wave.mul (c.carrier_ok e i h hq)).mul
    ((fringe.mul glow).mul (c.badge_ok e i hq).glow).ofK

theorem mark_ok (hc : Reads ch CH) (hq : Reads q Q) :
    GlyphReads (Armor.mark p p.mill.clip ch n q) (mark r CH n Q) :=
  { c.record_ok n.wing n.lane hq with
    base := (c.scalar_ok n.wing n.lane n.label hc hq).smul (c.weave_ok n hq) }

end

theorem write_ok [Armor.Theory]
    {d : Drum KC} {D : Hy (Drum ℂ)} {u : Ink K KC} {U : Hy (Ink ℝ ℂ)}
    {n : Nib s} (ht : Reads ct CT) (hm : Reads cm CM)
    (hd : d.Renders D) (hu : u.Renders U) (hp : p.Periodic u)
    (hn : n.Active) (j) :
    Models (Armor.write p ct cm 0 d u n j) (write r CT CM D U n j) := by
  intro z _ _ hz
  rw [(Armor.Theory.jacket c.ready).pickup ct cm z.1 hn (.zero _) hp d j z.2]
  unfold Armor.pickupWrite write
  refine c.pickup_ok ht ?_ trivial hz.snd
  intro e _ _ hx _ _ _ ha
  exact reads_branch ((c.mark_ok n hz.fst (c.timed_ok e hm hx ha)).write n hd hu j) .zero

end Checks

/-! ## Pilots

For the optical device, the multiplier in `Scope.device` uses the
angular data of the pen (glass). We already handled the microscopic
coefficients.
-/

section
variable (r : Snap s ℝ)

def cut (kind : Which) : OHR :=
  if kind = .tile then fun z => r.glass.χT z else fun z => r.glass.χH z

def fare (kind : Which) (e : Bool) : OHR :=
  if kind = .tile then fun z => r.glass.it z else fun z => r.glass.ih e z

def trace (kind : Which) : Fin 4 → Fin 4 → OHR :=
  if kind = .hard then fun i j z => r.nom z.1 i j else 0

def pipe {i : Type} [Finite i] (kind : Which) (h : HornR i)
    (μ : Bool → ClockR i → K4R → ℂ) : ScoreR.Pipe i where
  ops := h.ops r.mill.clip
  device := Lucid.Scope.deviceR r.mill.clip
    (fun κ z => ∑ e, fare r kind e z * μ e κ z.1) (cut r kind) (trace r kind)

def device : DeviceR s where
  hard ct cm := pipe r .hard (ButtonR.horn r.mill.clip (hardButton r ct cm)) (hardLight r ct cm)
  mask ct := pipe r .mask (ButtonR.horn r.mill.clip (maskButton r ct)) (maskLight r ct)
  tile := pipe r .tile (tileHorn r) (fun e κ _ => tileMu e κ)
  write := write r

end

namespace Checks

variable [Zoom] {k : Key} {p : Snap s K} {r : Hy (Snap s ℝ)} (c : Checks k p r)
include c

theorem cut_ok (kind) : Models (p.cut kind) (cut r kind) := by
  by_cases h : kind = .tile
  · simp only [Snap.cut, cut, ite_eq_left h]
    exact fun _ hz _ hx => (c.glass.χT hz hx).ofK
  · simp only [Snap.cut, cut, ite_eq_right h]
    exact fun _ hz _ hx => (c.glass.χH hz hx).ofK

theorem fare_ok (kind e) : Models (p.fare kind e) (fare r kind e) := by
  by_cases h : kind = .tile
  · simp only [Snap.fare, fare, ite_eq_left h]
    exact fun _ hz _ hx => (c.glass.it hz hx).ofK
  · simp only [Snap.fare, fare, ite_eq_right h]
    exact fun _ hz _ hx => (c.glass.ih e hz hx).ofK

theorem trace_ok (kind i j) : Models (p.traceM kind i j) (trace r kind i j) := by
  by_cases h : kind = .hard
  · simp only [Snap.traceM, trace, ite_eq_left h]
    exact fun _ _ _ hx => ((c.nom trivial hx.fst).entry i j).ofK
  · simp only [Snap.traceM, trace, ite_eq_right h]
    exact fun _ _ _ _ => Reads.zero

variable [Axis.RenderTheory] [Avg.ReadTheory]

theorem pipe_ok (Ω) {i : Type} [Finite i] {kind ct} {g : Hornet i}
    {h : Hy (HornR i)} {μ : Hy (Bool → ClockR i → K4R → ℂ)}
    (hg : g.Primed k p kind ct) (hr : g.horn.Renders h)
    (hm : ∀ e ⦃κ⦄ ⦃n : Hy (i → ℤ)⦄, Clock.LatticeReads κ n →
      Models (g.μ e κ) (μ e (Clock.freqR n))) :
    (g.pilot k p kind).Runs Ω (pipe r kind h μ) where
  ops :=
    let ho := hr.runs_cal c.scale (fun κ hk => (hg.range κ hk).2) hg.cal
    ⟨ho.C, ho.T⟩
  device :=
    Avg.ReadTheory.runs_device c.scale (fun κ hk _ => (hg.range κ hk).2)
      (fun _ _ hx _ _ _ hz => Reads.sum fun e _ =>
        (c.fare_ok kind e trivial hz).mul (hm e hx trivial hz.fst))
      ((c.cut_ok kind).restrict _) (fun i j => (c.trace_ok kind i j).restrict _)

variable {ct cm : K} {CT CM : Hy ℝ}

theorem hard_ok [Armor.Theory] (Ω) (ht : Reads ct CT) (hm : Reads cm CM) :
    ((Armor.hard k p ct cm).pilot k p .hard).Runs Ω ((device r).hard CT CM) :=
  c.pipe_ok Ω ((Armor.Theory.jacket c.ready).h_primed ct cm)
    (Button.renders_horn (fun _ _ hx => c.hardButton_ok ht hm hx.reads) (fun _ _ => c.track))
    (fun e _ _ hx => c.hardLight_ok ht hm e hx.reads)

theorem mask_ok [Armor.Theory] (Ω) (ht : Reads ct CT) :
    ((Armor.mask k p ct).pilot k p .mask).Runs Ω ((device r).mask CT) :=
  c.pipe_ok Ω ((Armor.Theory.jacket c.ready).m_primed ct)
    (Button.renders_horn (fun _ _ hx => c.maskButton_ok ht hx) (fun _ _ => c.track))
    (fun e _ _ hx => c.maskLight_ok ht e hx)

theorem tile_ok [Kiln.Theory] (Ω) :
    ((Kiln.hornet k p).pilot k p .tile).Runs Ω (device r).tile :=
  c.pipe_ok (μ := fun e κ _ => tileMu e κ) Ω (Kiln.Theory.primed c.ready) c.tileHorn_ok
    (fun e _ _ hx _ _ _ _ => tileMu_ok e hx)

end Checks

public section

theorem makeRenderTheory [Chief] [Equations]
    [Stave.Theory] [TransferTheory] [FilterTheory]
    [Axis.RenderTheory] [Avg.ReadTheory] [Armor.Theory] [Kiln.Theory] :
    RenderTheory where
  exists_valid := by
    refine ⟨fun _ => device, ⟨?_⟩⟩
    intro _ s k p r hp hr
    have c := checks hp hr
    exact {
      hard Ω _ _ _ _ ht hm := by rw [Equations.hard]; exact c.hard_ok Ω ht hm
      mask Ω _ _ ht := by rw [Equations.mask]; exact c.mask_ok Ω ht
      tile Ω := by rw [Equations.tile]; exact c.tile_ok Ω
      write ht hm hd hu hp hn := by
        rw [Equations.write]
        exact c.write_ok ht hm hd hu hp hn.1 _
    }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Pen.Realizer.makeRenderTheory

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Realizer
