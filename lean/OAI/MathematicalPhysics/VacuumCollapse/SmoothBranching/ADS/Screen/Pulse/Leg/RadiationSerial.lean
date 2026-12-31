module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg.RadiationReed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.RadiationSetup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.JointAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionStrip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Long legs: pricing and geometry

We work with a single admissible band spec T. A long solution is only needed on
the broad region, where **both** short radii are very large. In particular
the local WKB frequency N b is large (here b = sin x cos x with x the radius
angle). Widths for Cartesian slow-amplitude analysis take a small cut
`fee` from this natural b scale.

Here we also settle on dimensional prices for the calculation. The input
source, in natural units, will have price 2 coin; broad residual errors
at the end of the step will have price > 3 coin. Locally we have room for
much finer errors eps and gem. In many intermediate calculations we can
afford to work at price zero (with errors eps or gem), while a positive
coin of reserve on amplitudes lets us easily afford the slow derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc Wave Wave.Lab
open scoped FastAdd

section
variable [Zoom]

/-- Distance exponents at a point. -/
def α (x : K) : ℝ := (valZ x).toReal
def ζ (x : K) : ℝ := α (depth x)
abbrev β (x : K) : ℝ := α x + ζ x

lemma exact_α {x : K} (hx : x ≠ 0) : ExactPrice (α x) x := by
  obtain ⟨p,hp⟩ := exists_exact hx
  rwa [α, exactPrice_iff_valZ.mp hp, EReal.toReal_coe]

lemma depth_inv (x : K) : depth (depth x) = x := sub_sub_cancel _ _

lemma depth_price {x} (hx : x ∈ sector) : Price 0 (depth x) :=
  sector_price (sector_depth hx)

end

variable [Request] [Design] [Block]

abbrev fee : ℝ := s 410
abbrev coin : ℝ := s 441
abbrev eps : ℝ := s 443
abbrev gem : ℝ := s 444
abbrev rim : ℝ := s 445

/-- Local frequency. -/
def loud (T : BandSpec) (x : K) := T.N * b x

/-- Multiplier for a long density. -/
def key (T : BandSpec) (x : K) := b x ^ 2 / T.N

structure Broad (T : BandSpec) (x : K) : Prop where
  band : T.OK
  track : x ∈ track T.r
  low (d) : Low (-rim) (T.short d x)

variable {T : BandSpec} {x : K}

lemma pN (T : BandSpec) : ExactPrice (-T.r) T.N := .mon _
lemma Npos (T : BandSpec) : 0 < T.N := mon_pos _
lemma nz (T : BandSpec) : T.N ≠ 0 := (Npos T).ne'

lemma r₀ (ht : T.OK) : 0 ≤ T.r := by price [ht.high]

lemma margin (ht : T.OK) : T.r + (s 469 : ℝ) ≤ (s 800 : ℝ) := by
  have p := ht.top; unfold pitchExp at p
  price [ht.narrow, ht.span, p]

lemma low_short_iff (hx : x ∈ sector) :
    (∀ d, Low (-rim) (T.short d x)) ↔ Low (T.r-rim) x ∧ Low (T.r-rim) (depth x) := by
  rw [show (∀ d, Low (-rim) (T.short d x)) ↔
      Low (-rim) (T.N * rho x) ∧ Low (-rim) (T.N * depth x) from
    ⟨fun h => ⟨h .center, h .wall⟩,
      fun h d => match d with | .center => h.1 | .wall => h.2⟩]
  zprice [pN T,val_rho hx]

namespace Broad
variable (h : Broad T x)
include h

lemma sector : x ∈ sector := track_sector (r₀ h.band) h.track

lemma lows : Low (T.r-rim) x ∧ Low (T.r-rim) (depth x) :=
  (low_short_iff h.sector).mp h.low

lemma pos : 0 < x := by
  have hx := h.track
  rw [track_eq] at hx
  rcases hx.left with p|p
  · exact lt_of_le_of_ne p (Ne.symm h.lows.1.ne_zero)
  · rw [sub_zero] at p; exact (h.lows.1 (p.mono (by price []))).elim

lemma wall : x < wallAngle := by
  have hx := h.track
  rw [track_eq] at hx
  rcases hx.right with p|p
  · exact lt_of_le_of_ne p (Ne.symm (sub_ne_zero.mp h.lows.2.ne_zero))
  · exact (h.lows.2 (p.mono (by price []))).elim

lemma px : ExactPrice (α x) x := exact_α h.pos.ne'
lemma pd : ExactPrice (ζ x) (depth x) := exact_α h.lows.2.ne_zero

lemma pa : ExactPrice 0 (a x) := sector_exact_factor h.sector

lemma psin : ExactPrice (α x) (K.sin x) := by zprice [sector_val_sin h.sector,h.px]
lemma prho : ExactPrice (α x) (rho x) := by zprice [val_rho h.sector,h.px]
lemma pcos : ExactPrice (ζ x) (K.cos x) := by zprice [sector_val_cos h.sector,h.pd]
lemma pb : ExactPrice (β x) (b x) := h.psin.mul h.pcos
lemma pF : ExactPrice (α x - ζ x) (F x) := by unfold F; zprice [h.psin,h.pcos]

lemma live : Live x := ⟨h.psin.ne_zero,h.pcos.ne_zero,h.pa.ne_zero⟩

lemma span : 0 ≤ α x ∧ 0 ≤ ζ x ∧ β x ≤ T.r - rim := by
  have eq : wallAngle - x = depth x := rfl
  zprice [h.px,h.pd,sector_price h.sector,eq,exactPrice_wallAngle,h.lows]

lemma pl : ExactPrice (β x - T.r) (loud T x) := by unfold loud; zprice [h.pb, pN T]

lemma large : Price rim (loud T x)⁻¹ := by zprice [h.pl,h.span]

lemma pkey : ExactPrice (T.r + 2 * β x) (key T x) := by unfold key; zprice [h.pb, pN T]

lemma closed : x ∈ Set.Icc (bodyAngle 3) wallAngle := by
  refine ⟨?_, h.wall.le⟩
  zprice +sign [h.pos,h.lows.1,exact_gate,margin h.band]

lemma voy {w r} : x ∈ voyage w r := voyage_eq ▸ icc_ribbon h.closed

lemma shell (t n) : pt t x n ∈ shell gate 1 := by
  rw [show gate = massUnit * 3 / 2 by change 3/2 * massUnit = _; karith]
  exact pt_mem_shell (by norm_num) h.closed ..

lemma far [Loom] (P) : x ∈ far P := by
  refine far_closed ⟨?_, h.wall.le⟩
  zprice +sign [h.pos,h.lows.1,exact_burn,margin h.band]

lemma short_two (d) : 2 ≤ T.short d x := by
  have p : 0 < T.short d x := by
    cases d with
    | center => exact mul_pos (Npos _) ((rho_pos h.sector).mpr h.pos)
    | wall => exact mul_pos (Npos _) (sub_pos.mpr h.wall)
  zprice +sign [p,h.low d]

lemma keep : T.keep 1 x = 1 := by
  rw [BandSpec.keep, rise_one zero_lt_one (by simpa using h.short_two .center),
    rise_one zero_lt_one (by simpa using h.short_two .wall), mul_one]

lemma rhoP (t n) : rhoAt (pt t x n) = rho x := rhoAt_pt t n h.sector h.pos
lemma ang (t n) : angleAt (pt t x n) = x := angleAt_pt t n h.sector h.pos
lemma dir (t n) : dirAt (pt t x n) = n := dirAt_pt t n h.sector h.pos
lemma z (t n) : kZ (pt t x n) = K.cos x := kZ_pt _ _ h.sector

lemma weight (t n) : ExactPrice (T.r + 2 * β x) (T.weight (pt t x n)) := by
  rw [BandSpec.weight, h.z, show rhoDisk _ = _ from h.rhoP t n]
  zprice [h.span,h.prho,h.pcos,pN T]

lemma fee (t n) : ExactPrice (ζ x - T.r) (T.fee (pt t x n)) := by
  rw [BandSpec.fee, BandSpec.sx, h.z, show rhoDisk _ = _ from h.rhoP t n]
  zprice [h.span,h.prho,h.pcos,pN T]

lemma slide {y} (hy : High (β x) (y-x)) :
    Broad T y ∧ α y = α x ∧ ζ y = ζ x := by
  have near : High (β x) (depth y - depth x) := by
    rw [depth, depth, sub_sub_sub_cancel_left]; exact hy.sub_symm
  have span := h.span
  have core : 0 < y ∧ ExactPrice (α x) y := by zprice +sign [hy,h.px,h.pos,span]
  have edge : 0 < depth y ∧ ExactPrice (ζ x) (depth y) := by
    have : 0 < depth x := sub_pos.mpr h.wall
    zprice +sign [near,h.pd,this,span]
  have trackY : y ∈ Pulse.track T.r := by
    rw [track_eq]; exact icc_ribbon ⟨core.1.le,(sub_pos.mp edge.1).le⟩
  refine ⟨⟨h.band,trackY,
    (low_short_iff (track_sector (r₀ h.band) trackY)).mpr ?_⟩,?_,?_⟩
  · zprice [core.2,edge.2,span]
  · zprice [core.2,exact_α core.1.ne']
  · rw [ζ]; zprice [edge.2,exact_α edge.1.ne']

end Broad

/-! ## Cartesian width in polar information -/

/-- Slow width exponent. -/
abbrev pad (x : K) : ℝ := β x + fee

namespace Broad
variable (h : Broad T x) {t : K} {n : KS2} {y : KV 4}
  (hy : y ∈ disc (pad x) (pt t x n))
include h hy

lemma angle_move : High (pad x) (angleAt y - x) := by
  have e := val_angleAt_sub y (pt t x n)
  rw [h.ang] at e
  zprice [hy,e]

lemma move : Broad T (angleAt y) ∧ α (angleAt y) = α x ∧ ζ (angleAt y) = ζ x :=
  h.slide ((h.angle_move hy).mono (by price []))

lemma dir_move : dirAt y ∈ kBall Leg.fee n := by
  have e := val_dirAt_sub y (pt t x n)
  rw [h.rhoP,h.dir] at e
  rw [KSph.mem_kBall_iff]
  zprice [hy,e,h.span,h.prho]

lemma rho_move : ExactPrice (α x) (rhoAt y) := by
  obtain ⟨ha,he,_⟩ := h.move hy
  rw [← he, ← rho_angleAt]; exact ha.prho

lemma angle_rel : angleAt y ∈ relBall Leg.fee x := by
  rw [mem_relBall]
  zprice [h.angle_move hy,h.span,h.px]

lemma window : angleAt y ∈ Channel.window x (mon (c 190) * b x) := by
  rw [Channel.mem_window (mul_ne_zero (mon_pos _).ne' h.pb.ne_zero)]
  zprice [h.angle_move hy,h.pb]

omit hy

variable [KmanTheory]

lemma hol_n (t n) : Hol dirAt (disc (pad x) (pt t x n)) :=
  (hol_dirAt (α x)).mono fun _ hy => h.rho_move hy

lemma hol_x [ArcTheory] [ElemTheory] (t n) :
    Hol angleAt (disc (pad x) (pt t x n)) :=
  (hol_angleAt (α x)).mono fun _ hy => h.rho_move hy

end Broad

/-! ## From stave to slow amplitudes -/

section
variable [Loom] {A : Type}

/-- Stamped slow amplitude. -/
def note (θ : Phase) (f : Rail A) (q : K) (y : KV 4) :=
  f q θ (angleAt y) (dirAt y)

lemma Broad.note_at (h : Broad T x) (θ) (f : Rail A) (q t n) :
    note θ f q (pt t x n) = f q θ x n := by
  rw [note,h.ang,h.dir]

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

omit [Arcs A] [Cart A] in
lemma fast_note (θ) (f : Rail A) : fast (note θ f) = note θ f.dq := rfl

namespace Broad

variable [KmanTheory] [ArcTheory] [ElemTheory] [ParcelTheory]
variable (h : Broad T x) {S : Stage} (hs : S.OK)
  {σ : Echo.Rays.Dir} {f : Rail A} (hf : Stave S T σ f)
include h hs hf

lemma polar (q θ t n) :
    Hol (Function.uncurry (note θ f)) (disc 0 q ×ˢ disc (pad x) (pt t x n)) := by
  intro u hu d
  have dd : Set.MapsTo (fun s => (u s).2) delta (disc (pad x) (pt t x n)) :=
    fun _ e => (d e).2
  refine hf.hol_depth hs h.band q θ x h.track n
    (hu.fst.pair ((Arc.const θ).pair
      (((h.hol_x t n) hu.snd dd).pair ((h.hol_n t n) hu.snd dd)))) ?_
  intro i hi
  exact ⟨disc_anti (sub_nonpos.mpr h.band.freq) (d hi).1, mem_kBall, h.window (dd hi),
    kBall_anti (by price [hs.good.tier.2]) (h.dir_move (dd hi))⟩

lemma joint (q θ t n) :
    HolAt (Function.uncurry (note θ f)) (q,pt t x n) := by
  refine ⟨pad x,(h.polar hs hf q θ t n).mono ?_⟩
  intro z hz
  have e := high_prod_iff.mp (mem_disc.mp hz)
  exact ⟨e.1.mono (by price [h.span]),e.2⟩

lemma hol (q θ t n) :
    Hol (note θ f q) (disc (pad x) (pt t x n)) :=
  (h.polar hs hf q θ t n).comp ((Hol.const q).pair Hol.id) fun _ hy => ⟨mem_disc_self,hy⟩

end Broad
end

lemma tube {u : KV 4} (hu : u ∈ shell gate 1) : u ∈ kTube := by
  change space u ⬝ᵥ space u ≤ 1
  rw [← krad_sq]
  exact pow_le_one₀ (krad_nonneg _) hu.2

lemma lens_z [KmanTheory] {u : KV 4} (hu : u ∈ shell gate 1) : Lens 0 0 u kZ :=
  ⟨tightZ_kZ.hol.mono fun _ hy => ⟨u,tube hu,hy⟩, fun _ _ => price_kZ _⟩

lemma rail_time {A : Type} [Loom] [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {S : Stage} {σ : Echo.Rays.Dir} {f : Rail A} (hf : Stave S T σ f)
    (ht : T.OK) (hx : x ∈ track T.r) (θ n q) :
    Hol (fun u => f u θ x n) (disc 0 q) :=
  ((hf.string θ x hx n).band.hol q).mono (disc_anti (sub_nonpos.mpr ht.freq))

variable [Loom]

/-- Field price, in natural units. -/
def Amp (T : BandSpec) (v : ℝ) (f : Rail (KMat 4 4)) : Prop :=
  ∀ ⦃x⦄, Broad T x → ∀ q θ n, Price v (F x • f q θ x n)

/-- Source price, in natural units. -/
def Load (T : BandSpec) (v : ℝ) (f : Rail (KMat 4 4)) : Prop :=
  ∀ ⦃x⦄, Broad T x → ∀ q θ n, Price v (key T x • f q θ x n)

section
local notation "R" => Rail (KMat 4 4)
variable {S : Stage} {σ : Echo.Rays.Dir} {f g : R} {v : ℝ}

lemma Amp.dq [ArcTheory] (hf : Stave S T σ f) (p : Amp T v f) : Amp T v f.dq := by
  intro x h q θ n
  have a := rail_time hf h.band h.track θ n q
  have l := a.at_disc mem_disc_self
  change Price v (F x • difZ (fun u => f u θ x n) q 1)
  rw [← l.difZ_const_smul]
  exact (((Hol.const _).smul a).price_difZ_disc (fun u _ => p h u θ n)
    mem_disc_self Price.one).mono (by simp)

lemma Amp.dq_sub [ArcTheory] (hf : Stave S T σ f) (hg : Stave S T σ g)
    (p : Amp T v (f-g)) : Amp T v (f.dq - g.dq) := by
  intro x h q θ n
  have a := rail_time hf h.band h.track θ n q
  have b := rail_time hg h.band h.track θ n q
  change Price v (F x • (difZ (fun u => f u θ x n) q 1 - difZ (fun u => g u θ x n) q 1))
  rw [← (a.at_disc mem_disc_self).difZ_sub (b.at_disc mem_disc_self),
    ← ((a.sub b).at_disc mem_disc_self).difZ_const_smul]
  exact (((Hol.const _).smul (a.sub b)).price_difZ_disc (fun u _ => p h u θ n)
    mem_disc_self Price.one).mono (by simp)

variable [KmanTheory] [ArcTheory] [ElemTheory] [ParcelTheory]

lemma Amp.lens (hf : Stave S T σ f) (hs : S.OK) (p : Amp T v f) (h : Broad T x) (q θ t n) :
    Lens (pad x) v (pt t x n) (F x • note θ f q) where
  hol := (Hol.const _).smul (h.hol hs hf q θ t n)
  bound y hy := by
    obtain ⟨g,u,w⟩ := h.move hy
    simp only [Pi.smul_apply,note]
    zprice [p g q θ (dirAt y),h.pF,g.pF,u,w]

lemma Load.lens (hf : Stave S T σ f) (hs : S.OK) (p : Load T v f) (h : Broad T x) (q θ t n) :
    Lens (pad x) v (pt t x n) (key T x • note θ f q) where
  hol := (Hol.const _).smul (h.hol hs hf q θ t n)
  bound y hy := by
    obtain ⟨g,u,w⟩ := h.move hy
    simp only [Pi.smul_apply,note]
    zprice [p g q θ (dirAt y),h.pkey,g.pkey,u,w]

lemma amp_near (hf : Stave S T σ f) (hg : Stave S T σ g) (hs : S.OK)
    (pr : Amp T coin g) (p : Amp T gem (f - g)) (h : Broad T x) (q θ t n) :
    Near eps (K.sin x) (F x • weighted kZ (note θ f q) (pt t x n))
      (F x • weighted kZ (note θ g q) (pt t x n)) := by
  have m := pr.lens hg hs h q θ t n
  have d := p.lens (f := f-g) (hf.sub hg hs h.band) hs h q θ t n
  rw [show note θ (f-g) q = note θ f q - note θ g q from rfl, smul_sub] at d
  rw [← weighted_cmul _ ((h.hol hs hf q θ t n).at_disc mem_disc_self),
    ← weighted_cmul _ ((h.hol hs hg q θ t n).at_disc mem_disc_self)]
  refine (lens_z (h.shell t n)).weighted (Price.sin _) ?_
  rw [h.z]
  exact d.compare m.germ (m.near h.pb.price (by price []) (by price []))
    h.pb.price (by price []) (by price []) (by price [])

end

open Echo.Rays (Dir)
open Filter

local notation "V" => KV 4
local notation "M" => KMat 4 4

/-- One location on a stamped leg. -/
structure Spot (S : Stage) (T : BandSpec) (σ : Dir) where
  q : K
  θ : Phase
  x : K
  n : KS2
  ok : S.OK
  here : Broad T x
  fast : Price (-T.β) q

def ru (S : Stage) (σ : Dir) (θ : Phase) (y : V) : K :=
  y 0 - S.G.face σ θ (angleAt y) (dirAt y)

namespace Spot

variable {S : Stage} {σ : Dir} (r : Spot S T σ)

def time := S.G.face σ r.θ r.x r.n + r.q / T.N
def u : V := pt r.time r.x r.n

def line {A : Type} (f : TField A) : V → A := stamp S.ν f r.θ
def val {A : Type} (f : TField A) := r.line f r.u
def read {A : Type} (f : Rail A) := f r.q r.θ r.x r.n

def phase := ru S σ r.θ

def world (m : LabTen) : World :=
  ⟨scene kZ (r.line m) r.u, grad r.phase r.u,
    fun i => K.cos r.x • (hess r.phase r.u i)⟩

def film (f : Rail M) :=
  record kZ (note r.θ f) (F r.x) r.q r.u

lemma frame (f : Rail M) :
    (r.film f).d.1 = F r.x • r.read f.dq ∧
    (r.film f).dd = F r.x • r.read f.dq.dq := by
  exact ⟨congrArg (F r.x • ·) (r.here.note_at r.θ f.dq _ r.time _),
    congrArg (F r.x • ·) (r.here.note_at r.θ f.dq.dq _ r.time _)⟩

include r
lemma band : T.OK := r.here.band

lemma z : kZ r.u = K.cos r.x := r.here.z ..

lemma shell : r.u ∈ shell gate 1 := r.here.shell ..

lemma sea : r.u ∈ sea S.w T.r := pt_mem_sea r.ok.good.w0 (r₀ r.band) r.here.voy _ _

lemma time_back : T.N * (r.time - S.G.face σ r.θ r.x r.n) = r.q := by
  rw [time, add_sub_cancel_left]; field_simp [nz T]

lemma phase_u : T.N * r.phase r.u = r.q := by
  rw [phase,ru,u,r.here.ang,r.here.dir,pt_time,r.time_back]

lemma front : High 0 (r.time - σ.val * r.x) := by
  have e := r.ok.price σ r.θ r.x r.n
    (subset_kThick ⟨r.here.pos.le,r.here.wall.le⟩)
  rw [time, add_sub_right_comm]
  refine (e.high (by price [])).add ?_
  zprice [pN T,r.fast,r.band.high,r.band.buffer.2]

open Classical in
lemma follow {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (f : TField A) :
    r.read (follow S T σ f) = r.val f := by
  rw [read, Pulse.follow, ite_eq_left ⟨r.fast,fun d =>
    (show (1:K) ≤ 2 by norm_num).trans (r.here.short_two d)⟩]
  rfl

lemma stands {y} (hy : y ∈ disc (pad r.x) r.u) :
    y ∈ Lab.shell gate 1 ∧ |y 0 - σ.val * angleAt y| ≤ 3 := by
  have broad := (r.here.move hy).1
  constructor
  · rw [← pt_at y]; exact broad.shell ..
  · have ht : High (pad r.x) (y 0 - r.time) :=
      high_pi_iff.mp (mem_disc.mp hy) 0
    have he : y 0 - σ.val * angleAt y =
        (y 0 - r.time) + (r.time - σ.val * r.x) - σ.val * (angleAt y - r.x) := by karith
    rw [he]
    have s := r.here.span
    have hn : High 0 (y 0 - σ.val * angleAt y) := by
      rw [he]
      refine ((ht.mono (by price [s])).add r.front).sub ?_
      zprice [σ.price_val,r.here.angle_move hy,s]
    rw [← he]
    zprice +sign [hn]

variable [ParcelTheory]

lemma osc {f : Rail M} (hf : Long S T σ f) {g : LabTen}
    (eq : ∀ θ, Set.EqOn (g θ) (lay S T σ f θ) (Pulse.sea S.w T.r)) :
    r.line g =ᶠ[nhdsZ r.u] fun y => note r.θ f (T.N * r.phase y) y := by
  filter_upwards [disc_mem_nhdsZ (pad r.x)] with y hy
  have broad := (r.here.move hy).1
  have near := r.stands hy
  have e := hf.lay_eq r.ok r.band r.θ (y 0) _ broad.voy near.2 (dirAt y)
  rw [Stage.on,pt_at] at e
  exact (eq _ (gate_sub_sea near.1)).trans e

lemma lay_read {f : Rail M} (hf : Long S T σ f) :
    r.val (lay S T σ f) = r.read f := by
  have e := hf.lay_eq r.ok r.band r.θ r.time r.x r.here.voy
    (by zprice +sign [r.front]) r.n
  rw [r.time_back] at e
  exact e

variable [ArcTheory] [KmanTheory] [ElemTheory]

lemma look {f g : Rail M} (hf : Stave S T σ f) (hg : Stave S T σ g)
    (pr : Amp T coin g) (p : Amp T gem (f-g)) (hs : (r.read f.dq.dq).IsSymm) :
    Pair eps (K.sin r.x) (r.film f) (r.film g) where
  symm := (r.frame f).2.symm ▸ hs.smul _
  base := amp_near hf hg r.ok pr p r.here _ _ _ _
  slow :=
    amp_near (hf.dq r.ok r.band) (hg.dq r.ok r.band) r.ok (pr.dq hg)
      (p.dq_sub hf hg) r.here _ _ _ _

omit [KmanTheory] [ElemTheory] [ParcelTheory] in
lemma film_zero : r.film 0 = 0 := by
  have zq (θ) : note θ (0 : Rail M) = 0 := rfl
  have ze : Leg.fast (0 : K → V → M) = 0 := funext fun _ => funext fun _ => difZ_const _ _ _
  rw [film,record,zq,ze,ze]
  simp only [Pi.zero_apply,weighted_zero,smul_zero]
  rfl

def clock := T.N • r.phase

omit [KmanTheory] [ElemTheory] [ParcelTheory] [ArcTheory] in
lemma tick : r.clock r.u = r.q := r.phase_u

lemma note_hol {f : Rail M} (hf : Stave S T σ f) :
    HolAt (Function.uncurry (note r.θ f)) (r.clock r.u,r.u) :=
  r.here.joint r.ok hf _ _ _ _

open WAction Ext

lemma action {m : LabTen} (hm : HolAt (r.line m) r.u) (hp : HolAt r.phase r.u)
    {f : Rail M} (hf : Long S T σ f) :
    key T r.x • r.val (linRes S.ν m (lay S T σ f)) =
      (r.world m).J (r.film f) (K.sin r.x) (T.N * K.cos r.x) := by
  let lab := r.line (lay S T σ f)
  have ht : HolAt r.clock r.u := (HolAt.const _).smul hp
  have op : lab =ᶠ[nhdsZ r.u] fun y => note r.θ f (r.clock y) y :=
    r.osc hf fun _ _ _ => rfl
  have hu := r.note_hol hf.toStave
  have hl : HolAt lab r.u :=
    (hu.comp (f := fun y => (r.clock y,y)) (ht.pair .id)).congr op.symm
  have e : F r.x • weighted kZ lab r.u =
      (r.world m).theta (r.film f) (T.N * K.cos r.x) := by
    rw [weighted_congr _ op]
    have v := wave ht hu (z := kZ) (w := r.world m) (D_cmul hp T.N) (fun i j => by
      rw [clock, DD_cmul hp,r.z,smul_eq_mul,mul_left_comm]
      rfl) (F r.x)
    rw [r.z,r.tick] at v
    exact v
  have zn : kZ r.u ≠ 0 := by rw [r.z]; exact r.here.pcos.ne_zero
  rw [val,line,linRes,stamped₂,stamp_unstamp]
  change key T r.x • FG.dres (EE.Spot.vol (r.line m)) (r.line m) lab r.u = _
  rw [FG.dres, FG.stripM_of_ne zn]
  change key T r.x • (kZ r.u^4)⁻¹ • Raw.dS (data kZ _ (r.line m) r.u) (wjet kZ lab r.u) = _
  rw [scene_eq _ hm,wjet_def _ hl,r.z,World.J,residual,← e,(linear _).map_smul,
    smul_smul,smul_smul]
  have eq : key T r.x * (K.cos r.x^4)⁻¹ =
      K.sin r.x / (T.N * K.cos r.x) * F r.x := by
    unfold key b F; field_simp [nz T,r.here.pcos.ne_zero]
  rw [eq]
  rfl

open scoped Matrix
/-- Read the approximate Ward condition as a constraint on fast derivatives. -/
lemma transversality {m : LabTen} (hm : Lens (pad r.x) 0 r.u (r.line m))
    (hinv : Price 0 (r.val m)⁻¹) (hp : HolAt r.phase r.u)
    {g : LabTen} {f : Rail M} (hf : Long S T σ f) (p : Load T 0 f)
    (eq : ∀ θ, Set.EqOn (g θ) (lay S T σ f θ) (Pulse.sea S.w T.r))
    (hd : Price gem ((T.weight r.u / T.fee r.u) • r.val (Lab.divB S.ν m g))) :
    Price gem ((key T r.x • r.read f.dq)ᵀ *ᵥ (r.world m).p) := by
  have ht : HolAt r.clock r.u := (HolAt.const _).smul hp
  have zprice' : ExactPrice (ζ r.x) (kZ r.u) := by rw [r.z]; exact r.here.pcos
  have lf := p.lens hf.toStave r.ok r.here (r.clock r.u) r.θ r.time r.n
  have eqd : Leg.fast (note r.θ f) (r.clock r.u) r.u = r.read f.dq := by
    rw [fast_note,r.tick]
    exact r.here.note_at ..
  rw [← eqd]
  refine ward (q := key T r.x) (by price []) zprice'.ne_zero (nz T) hm.germ ht
    (D_cmul hp T.N) (r.note_hol hf.toStave) (r.osc hf eq)
    hm.price hinv ?_ ?_ lf.price ?_ ?_
  · intro i
    exact ((pN T).low.inv.smul (hm.D i).price).mono (by price [r.here.span])

  · exact (((pN T).mul zprice').low.inv.smul (lens_z r.shell).grad).mono
      (by price [r.here.span])
  · intro i
    have ln : HolAt (note r.θ f (r.clock r.u)) r.u :=
      (r.here.hol r.ok hf.toStave _ _ _ _).at_disc mem_disc_self
    rw [← D_cmul ln]
    exact ((pN T).low.inv.smul (lf.D i).price).mono (by price [r.here.span])
  · have ed : r.val (Lab.divB S.ν m g) = WAction.divB kZ (r.line m) (r.line g) r.u := by
      rw [val,line,Lab.divB,stamped₂,stamp_unstamp]; rfl
    rw [← ed]
    have w : ExactPrice (T.r + 2 * β r.x) (T.weight r.u) := r.here.weight ..
    have f₀ : ExactPrice (ζ r.x - T.r) (T.fee r.u) := r.here.fee ..
    zprice [hd,w,f₀,r.here.pkey,zprice',pN T]

end Spot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg
