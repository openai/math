module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.SpoolHinge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# Launch readiness and joint transport

All three launches (line, painted, clamped, the last only on active
bands) share the geometry of the same round-service trajectory up to
affine scale. Here we prove readiness, with joint microanalytic
estimates along any of them. This includes when the metric width
hypothesis is merely local along the trajectory.

Also:
* We can already render the lines (deterministic formula in the
  standard reals, projecting at representative input data).
* Equivariance when the metrics agree in a germ through a trajectory.
  In particular this extends the agreement with the Forge launch
  in the persistent metric to both hemispheres.

For the estimates we work at an internal fee (`Rack.base`,
`Rack.toll`). For example at `toll u` we can afford joint readiness
if the metric family's analytic width costs u along the path in
question. That still leaves room for optics operations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Probe KArith Ultra.Auction

open Ultra Set ZoomCalc AxK Geod DSL
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

open Geod.Round Tally Lookout Turnover

variable [Request] [Design] [Block] [Zoom]
open ZoomCalc.Cart hiding uIcc
open ZoomCalc.BigZ

attribute [local price_def] Forge.fee Forge.Room Geod.fee

/-! ## Labels and prices -/

section
omit [Request] [Design] [Block]

theorem flat {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [GenericTheory] {x : A} (hx : size x ≤ 1000) : Price 0 x :=
  Cart.price_size.mp ((show Price (0 : ℝ) (1000 : K) by zprice []).of_le (size_nonneg _) hx)

theorem floorPrice {k : ℝ} (hk : 0 ≤ k) {x : K} (hx : 0.1 ≤ |x|) : Low k x :=
  (show Low k (0.1 : K) by zprice [hk]).of_abs_le (by rwa [abs_of_nonneg (by karith)])

end

namespace Rack
variable (r : Rack)

abbrev base := Forge.fee r.dw 626.6
def toll (u) := max u r.base

theorem base0 : 0 ≤ r.base := by price [r.h.now]

theorem d_low (q) : Low (Forge.fee r.dw q) (r.f.d ^ s q) :=
  (r.h.exact_d.pow _).low.mono (by unfold Forge.fee; exact le_of_eq (mul_comm ..))

theorem floor {x : K} (hx : r.f.d ^ s 626.6 ≤ |x|) : Low r.base x :=
  (r.d_low _).of_abs_le (by rwa [abs_of_pos (pow_pos r.h.d_pos _)])

def thin (l : Launch K) := |l 2| ≤ 2*r.f.range

def inside (a : Coord K) := r.thin a.1 ∧ |a.2| ≤ 2

theorem range_pos : 0 < r.f.range := pow_pos r.h.d_pos _

theorem thin_here {l} (hl : r.thin l) : r.here l :=
  hl.trans r.h.beyond

theorem here_disc {l y} (hl : r.thin l) {h : ℝ} (hk : r.base ≤ h) (hy : y ∈ disc h l) :
    r.here y := by
  have d : High r.base (y 2 - l 2) := (hy.apply 2).mono hk
  have b := d.abs_lt (r.d_low 626.6)
  rw [abs_of_pos (pow_pos r.h.d_pos _)] at b
  have e := abs_sub_le (y 2) (l 2) 0
  simp only [sub_zero] at e
  rodprobe (unfold := [thin, Forge.range, here, Forge.breadth]) r.h.ruler [hl,b,e]

theorem inside_covers {a} (ha : r.inside a) : r.covers a := ⟨r.thin_here ha.1, ha.2⟩

theorem inside_run {a} (ha : r.f.runs a) : r.inside a :=
  ⟨ha.1.trans (by karith [r.range_pos]), (r.covers_run ha).2⟩

end Rack

/-! ## Rescaling -/

section
omit [Request] [Design] [Block]

theorem packed_smul (v : Launch K) (t c : K) :
    Geod.pack (c • v) (c * t) = c • Geod.pack v t := by
  funext i
  induction i using Fin.lastCases
  · rw [packed_last,Pi.smul_apply,packed_last,smul_eq_mul]
  · rw [Pi.smul_apply,packed_cast,packed_cast]; rfl

theorem socket_smul (x y : Socket K) {c : K} (hc : 0 < c) (g : y.g = x.g)
    (e : y.E = x.E) (k : y.k = c • x.k) :
    y.root = c • x.root ∧ y.b = c*x.b ∧ y.delta = c^2*x.delta := by
  have n : y.n = x.n := by unfold Socket.n; rw [e]
  have p : y.P = c • x.P := by
    unfold Socket.P
    rw [e,k, ← Matrix.mulVec_smul, ← packed_smul,mul_zero]
  have b : y.b = c*x.b := by
    unfold Socket.b Geod.bil
    rw [g,n,p,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,mul_neg]
  have q : y.c = c^2*x.c := by
    unfold Socket.c Geod.bil
    rw [g,p,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,
      sq,mul_assoc]
  have a : y.a = x.a := by unfold Socket.a; rw [g,n]
  have d : y.delta = c^2*x.delta := by unfold Socket.delta; rw [b,a,q]; ring
  refine ⟨?_,b,d⟩
  simp only [Socket.root_def,Socket.rootWith]
  rw [p,n,d,b,q,K.sqrt_mul (sq_nonneg _),K.sqrt_sq hc.le,← mul_add, sq, mul_assoc,
    mul_div_mul_left _ _ hc.ne', mul_div_assoc, smul_add, smul_smul]

theorem rescale_mul (c k : K) (z : Phase K) :
    rescale (c*k) z = rescale c (rescale k z) := Prod.ext rfl (smul_smul ..).symm

end

namespace Rack

variable [GenericTheory] [AxK.Theory] [ArcTheory]

def atScale (r : Rack) (c : K) (a : Coord K) : Coord K :=
  (a.1,r.i.hinge + c*a.2)

/-- Hypotheses on a launch calibrated at scale c.
The metric need not be persistent. -/
structure Fit (r : Rack) (d : Guide K) (l : Launch K) (c : K) : Prop where
  season : r.Season d.g
  here : r.here l
  band : c ∈ Icc 0.5 1
  q : d.q l = r.hinge l
  frame : d.frame l = (r.socket d.g l).E
  j : d.j l = c • (r.socket d.g l).k

variable {r : Rack} {d : Guide K} {l : Launch K} {a : Coord K} {c : K}

namespace Fit
section
variable (m : r.Fit d l c)
include m

omit [GenericTheory] [ArcTheory] [AxK.Theory] in
theorem pos : 0 < c := by karith [m.band.1]

theorem launch :
    d.start l (d.j l) = rescale (c*r.lam d.g l) (r.node d.g l) ∧
    0.45 ≤ (d.socket l (d.j l)).b ∧
    0.225 ≤ (d.socket l (d.j l)).delta := by
  obtain ⟨z,b,t⟩ := socket_smul (r.socket d.g l) (d.socket l (d.j l)) m.pos
    (congrArg d.g m.q) m.frame m.j

  rw [rescale_mul,r.node_scale m.here m.season,b,t]
  have h := r.secure m.here m.season
  refine ⟨Prod.ext m.q z, ?_⟩
  rodprobe r.h.ruler [m.band,h.b,h.delta]

theorem scale_ne : c*r.lam d.g l ≠ 0 := mul_ne_zero m.pos.ne' (r.lam_ne m.here m.season)

theorem pays {k : ℝ} (hk : 0 ≤ k) : (Round.scale (c*r.lam d.g l)).Pays k := by
  have b : |c*r.lam d.g l| ∈ Icc 0.4 2 := by
    rw [abs_mul, abs_of_pos m.pos]
    rodprobe r.h.ruler [m.band,r.lamp_abs m.here m.season]
  constructor <;> simp only [Round.scale] <;> zprice +sign [hk,b.1,b.2]

theorem margin {k} (hk : r.base ≤ k) : (d.socket l (d.j l)).Margin k := by
  obtain ⟨_,b,t⟩ := m.launch
  have hp := r.base0.trans hk
  refine ⟨?_, by karith [b], floorPrice hp (by rodprobe r.h.ruler [b]), by karith [t],
    floorPrice hp (by rodprobe r.h.ruler [t])⟩
  change Low k (d.frame l).det
  rw [m.frame]
  exact (r.floor ((le_trans (by rodprobe r.h.ruler) (r.frame_det d.g m.here)))).mono hk
end

variable (m : r.Fit d a.1 c)
include m

theorem affine : r.tick d.g (r.atScale c a) / (c*r.lam d.g a.1) = a.2 := by
  rw [div_eq_iff m.scale_ne]
  simp only [tick,atScale]
  ring

variable [ShootAPI]
variable (ha : r.covers (r.atScale c a))
include ha

theorem ride :
    d.ride a = rescale c (r.fly d.g (r.atScale c a)) := by
  rw [r.fly_scale m.season ha, ← rescale_mul]
  have h := (r.fuel m.season ha).scale _ m.scale_ne
  rw [m.affine] at h
  unfold Guide.ride Guide.run
  rw [m.launch.1]
  exact h

theorem prefix_pos {p : K} (hp : p ∈ Icc 0 1) :
    ∃ t ∈ uIcc r.i.hinge (r.atScale c a).2,
      d.Z (a.1,a.2*p) = (r.fly d.g (a.1,t)).1 := by
  let b := r.atScale c (a.1,a.2*p)
  have t : b.2 ∈ uIcc r.i.hinge (r.atScale c a).2 := by
    convert piece_mem r.i.hinge (r.atScale c a).2 hp using 1
    simp only [b,atScale]
    ring
  refine ⟨_, t, ?_⟩
  rw [Guide.Z, ride (a := (a.1,a.2*p)) m (r.prefix_cover ha t)]
  rfl

theorem disc_band {p : K} (hp : p ∈ Icc 0 1) {k : ℝ} (hk : 0 ≤ k)
    {x} (hx : x ∈ disc k (d.Z (a.1,a.2*p))) : x ∈ Round.band := by
  obtain ⟨t,ht,eq⟩ := m.prefix_pos ha hp
  rw [eq] at hx
  have h := (Cart.high_size.mpr hx).abs_lt (show Low k (0.001 : K) by zprice [hk])
  have ctr : |srad (r.fly d.g (a.1,t)).1 - 3| ≤ 0.001 :=
    r.fly_radius m.season (r.prefix_cover ha ht)
  rodprobe (unfold := [Round.band]) r.h.ruler [h,ctr,Compass.srad_lip x (r.fly d.g (a.1,t)).1]

theorem ready {k : ℝ} (hk : r.base ≤ k) (hw : FairZ k a.1 (d.probe (d.q a.1)))
    (hg : ∀ t ∈ uIcc r.i.hinge (r.atScale c a).2, Hol d.g (disc k (r.fly d.g (a.1,t)).1)) :
    ∃ w, d.Ready k w a := by
  have hp := r.base0.trans hk
  refine ⟨Round.scale (c*r.lam d.g a.1),hw,m.margin hk,?_, fun p ht x hx =>
    m.season.medium.1.symm _ (m.disc_band ha ht hp hx)⟩
  have h := (r.fuel m.season ha).paid _ k m.scale_ne (m.pays hp) hp
    ((r.floor (by rodprobe r.h.ruler [r.h.scales])).mono hk)
  rw [m.launch.1]
  rw [m.affine] at h
  apply h
  intro u hu
  obtain ⟨t,ht,eq⟩ := r.through m.season ha hu
  rw [eq]
  exact hg _ ht
end Fit

abbrev Broad (r : Rack) (G u v a) := r.f.Broad r.i r.σ G u v a

/-- Joint launch criteria. Our families vary only the metric.
We state this as constancy of probe. -/
theorem Fit.joint [ShootAPI] {D : K → Guide K} {v : K} {u k : ℝ}
    (m : r.Fit (D v) a.1 c)
    (ha : r.covers (r.atScale c a))
    (hc : r.Cycle (fun t => (D t).g))
    (hb : r.Broad (fun t => (D t).g) u v (r.atScale c a))
    (hk : r.toll u ≤ k)
    (hw : FairZ r.base a.1 ((D v).probe ((D v).q a.1)))
    (hs : ∀ t, (D t).probe = (D v).probe) :
    (∃ w, (D v).Ready k w a) ∧ Guide.Joint k D v a := by
  obtain ⟨kl,kb⟩ := max_le_iff.mp hk
  have kp := r.base0.trans kb
  have wide := hw.mono kb
  refine ⟨m.ready ha kb wide ?_, ?_, ?_, ?_⟩
  · intro t ht
    apply (hb _ ht).comp ((Hol.const v).pair Hol.id)
    intro x hx
    exact High.pair (by rw [sub_self]; exact High.zero) (hx.mono kl)
  · refine (wide.pull (z := (v,a.1)) Hol.id.snd (fun _ h => h.snd)).congr ?_
    intro x _
    exact congrFun (congrFun (hs x.1).symm _) _

  · intro p hp
    refine ⟨kp, ?_, fun x hx => (flat ((r.slate (hc.at_each x.1)
      (m.disc_band ha hp kp hx.snd)).norm.trans (by karith))).mono (neg_nonpos.mpr kp)⟩
    obtain ⟨t,ht,eq⟩ := m.prefix_pos ha hp
    rw [eq]
    exact (hb _ ht).mono (fun _ h => h.mono kl)
  · intro t _
    obtain ⟨_,h⟩ := (hc.at_each t).width
    exact h.lifts.mono (subset_univ _)
end Rack

/-! ## Probe bounds -/

section
omit [Request] [Design] [Block]

variable {A : Type} [Arcs A] {U : Set A}

theorem hol_triple {f g h : A → K} (a : Hol f U) (b : Hol g U) (c : Hol h U) :
    Hol (fun x => ![f x,g x,h x]) U :=
  hol_pi_iff.mpr (by intro i; fin_cases i; exact a; exact b; exact c)

theorem hol_sided [AxK.Theory] (σ) {f : A → K4} (hf : Hol f U) :
    Hol (fun x => sided σ (f x)) U :=
  ((Hol.const _).mulVecZ hf).congr (fun _ _ => turn_apply σ _)

end

namespace Rack

variable [AxK.Theory] (r : Rack) {l : Launch K}

theorem post_hol (hl : r.here l) :
    Hol (Forge.goods r.pendant) (disc r.base l) := by
  have h := (r.guide hl).hol.mono (V := disc r.base l)
    (fun _ hx => hx.mono (by price [r.h.now]))
  exact h.fst.pair ((hol_sided r.σ h.snd.fst).pair
    (h.snd.snd.fst.pair (hol_sided r.σ h.snd.snd.snd)))

omit [AxK.Theory] in
theorem cost (hl : r.here l) : r.pendant.cost (l 2) ∈ Icc 0.41569 0.41570 := (r.guide hl).cost

omit [AxK.Theory] in
theorem gain (hl : r.here l) : r.pendant.gain (l 2) ∈ Icc 1.7 1.8 := (r.guide hl).gain

variable [GenericTheory]

theorem hinge_price (hl : r.thin l) {y} (hy : y ∈ disc r.base l) :
    Price 0 (r.hinge y - r.hinge l) := by
  have hx := r.thin_here hl
  have hy' := r.here_disc hl le_rfl hy
  have t {z} (hz : r.here z) : Price 0 (r.hinge z 0 - sign r.σ * z 0) := by
    apply flat
    rw [size_k]
    change |sided r.σ (r.f.chart r.i (z,r.i.hinge)) 0 - _| ≤ _
    rw [sided_time, ← mul_sub, abs_mul, abs_sign, one_mul]
    exact ((r.traj hz (r.h.span_hinge r.i)).time).trans (by karith)
  rw [price_pi_iff]
  intro i
  rw [Pi.sub_apply]
  induction i using Fin.cases with
  | zero =>
    rw [show r.hinge y 0 - r.hinge l 0 =
      (r.hinge y 0 - sign r.σ * y 0) - (r.hinge l 0 - sign r.σ * l 0) +
        sign r.σ * (y 0 - l 0) by ring]
    have d : Price 0 (y 0 - l 0) := ((hy.apply 0).mono r.base0).price
    zprice [t hx,t hy',d,abs_sign r.σ]
  | succ i =>
    have spatial {z} (hz : r.here z) : Price 0 (r.hinge z i.succ) := by
      apply flat
      rw [size_k]
      refine (Compass.coord _ i).trans ?_
      have h : |srad (r.hinge z) - 3| ≤ 0.01 := r.hinge_band hz
      karith [(abs_le.mp h).2]
    exact (spatial hy').sub (spatial hx)

def signal (r : Rack) (u : Launch K → K) (l y : Launch K) :=
  (r.hinge y - r.hinge l,
    r.pendant.lead y, u y • ![1,r.pendant.cost (y 2),0])

theorem signal_fair (hl : r.thin l) {u : Launch K → K}
    (hu : Hol u (disc r.base l)) (hp : ∀ y, r.here y → Price 0 (u y)) :
    FairZ r.base l (r.signal u l) := by
  have h := r.post_hol (r.thin_here hl)
  refine ⟨r.base0,(h.snd.fst.sub (Hol.const _)).pair (h.snd.snd.snd.pair
    (hu.smul (hol_triple (Hol.const _) h.fst (Hol.const _)))), ?_⟩
  intro y hy
  have hx := r.here_disc hl le_rfl hy
  have lead : Price 0 (r.pendant.lead y) :=
    flat ((r.tangent_size hx (r.h.span_hinge r.i)).trans (by karith))
  unfold signal
  zprice +sign [r.hinge_price hl hy,lead,hp y hx,(r.cost hx).1,(r.cost hx).2,r.base0]

theorem line_fair (g) (hl : r.thin l) :
    FairZ r.base l ((r.line g).probe ((r.line g).q l)) := by
  apply r.signal_fair hl (u := fun y => r.pendant.gain (y 2))
    (r.post_hol (r.thin_here hl)).snd.snd.fst
  intro y hy
  zprice +sign [(r.gain hy).1,(r.gain hy).2]

end Rack

/-! ## Line conclusions -/

attribute [local price_def] Rack.toll

namespace Rack
open scoped ZoomCalc.ZDiff
variable (r : Rack)

def rewind (a : Coord K) : Coord K := (a.1,a.2-r.i.hinge)

theorem rewind_at (a) : r.atScale 1 (r.rewind a) = a := by
  simp [rewind,atScale]

theorem fit_line {g} (hg : r.Season g) {l} (hl : r.here l) :
    r.Fit (r.line g) l 1 :=
  ⟨hg,hl,⟨by karith,le_rfl⟩,rfl,rfl,(one_smul K _).symm⟩

variable [GenericTheory] [AxK.Theory] [ArcTheory] [ShootAPI]
variable {a : Coord K} {g : Background K} {k u : ℝ}

theorem line_ready (hg : r.Season g) (ha : r.inside a)
    (hw : UniformZ u g) (hk : r.toll u ≤ k) :
    ∃ w, (r.line g).Ready k w (r.rewind a) := by
  obtain ⟨kl,kb⟩ := max_le_iff.mp hk
  apply Fit.ready (a := r.rewind a) (r.fit_line hg (r.thin_here ha.1))
    (by rw [rewind_at]; exact r.inside_covers ha)
    kb ((r.line_fair _ ha.1).mono kb)
  exact fun _ _ => (hw.hol _).mono (fun _ h => h.mono kl)

theorem prepared (hg : r.Season g) (ha : r.inside a) :
    ∃ h w, (r.line g).Ready h w (r.rewind a) :=
  let ⟨_,hw⟩ := hg.width
  ⟨_,r.line_ready hg ha hw le_rfl⟩

theorem width {G} {v : K} (hc : r.Cycle G) (hr : Forge.Room r.dw u k)
    (ha : r.inside a) (hb : r.Broad G u v a) :
    r.f.flyWide r.i r.σ G k v a := by
  obtain ⟨⟨_,q⟩,j⟩ := Fit.joint (D := fun t => r.line (G t)) (a := r.rewind a) (v := v) (u := u)
    (r.fit_line (hc.at_each v) (r.thin_here ha.1))
    (by rw [rewind_at]; exact r.inside_covers ha) hc
    (by rw [rewind_at]; exact hb) le_rfl (r.line_fair _ ha.1) (fun _ => rfl)
  have f := (ShootAPI.ride_joint (d := fun t => r.line (G t)) q j).fst
  have g := f.mono (show Geod.fee (r.toll u) ≤ k by price [hr,r.h.now])
  apply g.pull (g := fun p : K × Coord K => (p.1,r.rewind p.2))
    (Hol.id.fst.pair (Hol.id.snd.fst.pair (Hol.id.snd.snd.sub (Hol.const _))))
  intro p hp
  have eq : (p.1,r.rewind p.2) - (v,r.rewind a) = p - (v,a) :=
    Prod.ext rfl (Prod.ext rfl (sub_sub_sub_cancel_right ..))
  exact mem_disc.mpr (eq.symm ▸ mem_disc.mp hp)

omit [Request] [Design] [Block] [AxK.Theory] [GenericTheory] [ArcTheory] in
theorem hol_ride {d : Guide K} {w} (p : d.Ready k w a) : HolAt d.ride a := by
  have h : HolAt (fun b => d.ride b - (d.Z a,0)) a := p.ride_fair.fst.holAt
  simpa only [sub_add_cancel] using h.add (HolAt.const (d.Z a,0))

theorem ride_line (hg : r.Season g) (ha : r.inside a) :
    HolAt (r.line g).ride (r.rewind a) :=
  let ⟨_,_,p⟩ := r.prepared hg ha
  hol_ride p

theorem fly_hol (hg : r.Season g) (ha : r.inside a) :
    HolAt (r.fly g) a :=
  (r.ride_line hg ha).comp (HolAt.id.fst.pair (HolAt.id.snd.sub (HolAt.const _)))

theorem fly_dif (hg : r.Season g) (ha : r.inside a) (v) :
    difZ (r.fly g) a v = difZ (r.line g).ride (r.rewind a) v := by
  change difZ (fun b : Coord K => (r.line g).ride (b.1,b.2-r.i.hinge)) a v = _
  zdiff [r.ride_line hg ha]
  · rw [sub_zero]; rfl
  · rfl

theorem time (hg : r.Season g) (ha : r.inside a) :
    (difZ (r.fly g) a (0,1)).1 = (r.pass g a).2 := by
  obtain ⟨_,_,p⟩ := r.prepared hg ha
  rw [r.fly_dif hg ha, p.ride_time]
  rfl
end Rack

/-! ## Equivariance and persistence -/

section
omit [Request] [Design] [Block]
theorem orthogonal_price {A : Mat4 K} (h : Aᵀ * A = 1) : Price 0 A := by
  rw [price_matrix_iff]
  intro i j
  have e := Matrix.ext_iff.mpr h j j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
  have p : A i j * A i j ≤ 1 := (Finset.single_le_sum
    (f := fun l => A l j * A l j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)).trans_eq e
  have q : |A i j| ≤ 1 := le_of_sq_le_sq (by rw [sq_abs,one_pow,sq]; exact p) zero_le_one
  zprice +sign [q]
end

namespace Rack

variable (r : Rack)

def hemi (σ : Bool) : Rack := { r with σ }

theorem rewind_add (b : Bool) (a : Coord K) (v : Launch K) :
    (r.hemi b).rewind (a+(v,0)) = r.rewind a + (v,0) :=
  Prod.ext rfl (by simp [rewind,hemi])

variable [AxK.Theory] [GenericTheory] [ArcTheory] [ShootAPI]
variable {g g' : Background K} {a : Coord K}

theorem neighborhood (hg : r.Season g) (ha : r.covers a) :
    disc 0 (r.fly g a).1 ⊆ Round.band := by
  intro x
  have h := Fit.disc_band (x := x) (a := r.rewind a) (r.fit_line hg ha.1) (by rwa [rewind_at])
    (right_mem_Icc.mpr zero_le_one) le_rfl
  rw [mul_one] at h
  exact h

variable [MatchAPI] {b : Bool} {t z : K}

theorem echo_germ (hg : r.Season g) (hg' : r.Season g') (ha : r.inside a)
    (he : ∀ s ∈ uIcc r.i.hinge a.2, Echo (motion r.σ b t z) g g' (r.fly g (a.1,s)).1) :
    ∀ᶠ x in nhdsZ a,
      (r.hemi b).fly g' (x+(jump t z,0)) = (motion r.σ b t z).phase (r.fly g x) := by
  obtain ⟨u,h⟩ := hg.width
  obtain ⟨u',h'⟩ := hg'.width
  let k := max (r.toll u) (r.toll u')
  obtain ⟨_,p⟩ := r.line_ready hg ha h (k := k) (le_max_left ..)
  have ha' : (r.hemi b).inside (a+(jump t z,0)) := by
    simpa only [inside,thin,Prod.fst_add,Prod.snd_add,add_zero,add_jump,hemi] using ha
  obtain ⟨_,p'⟩ := (r.hemi b).line_ready hg' ha' h' (k := k) (le_max_right ..)
  rw [rewind_add] at p'
  have m : (motion r.σ b t z).Match k (r.line g) ((r.hemi b).line g')
      (r.rewind a) (jump t z) := by
    refine ⟨motion_det _ _ _ _, (orthogonal_price (motion_iso ..)).mono
      (neg_nonpos.mpr p.wide.nonneg), ⟨r.base,fun l hl => ?_⟩, ?_⟩
    · obtain ⟨q,v⟩ := r.h.shift r.i r.σ b t z (r.here_disc ha.1 le_rfl hl)
      refine ⟨q,v,?_⟩
      simp only [line,Pendant.guide,add_jump]
      rfl

    · intro y hy
      obtain ⟨s,hs,eq⟩ := Fit.prefix_pos (a := r.rewind a) (r.fit_line hg (r.thin_here ha.1))
        (by rw [rewind_at]; exact r.inside_covers ha) hy
      rw [rewind_at] at hs
      rw [eq]
      obtain ⟨j,hj⟩ := mem_nhdsZ.mp (he s hs)
      exact ⟨j,fun x hx => hj hx⟩
  apply Filter.eventually_of_mem (disc_mem_nhdsZ (Geod.fee k))
  intro x hx
  change ((r.hemi b).line g').ride ((r.hemi b).rewind _) = _
  rw [rewind_add]
  apply m.ride p p'
  rw [mem_disc,show r.rewind x - r.rewind a = x-a from
    Prod.ext rfl (sub_sub_sub_cancel_right ..)]
  exact hx

theorem echo (hg : r.Season g) (hg' : r.Season g') (ha : r.inside a)
    (he : ∀ s ∈ uIcc r.i.hinge a.2, Echo (motion r.σ b t z) g g' (r.fly g (a.1,s)).1) :
    (r.hemi b).fly g' (a+(jump t z,0)) = (motion r.σ b t z).phase (r.fly g a) :=
  let ⟨_,h⟩ := mem_nhdsZ.mp (r.echo_germ hg hg' ha he)
  h mem_disc_self

theorem effective (hl : r.thin a.1) (ht : a.2 ∈ r.f.span) :
    r.fly r.f.g a = r.reference a := by
  let n := r.hemi false
  have ha : n.inside a := ⟨hl,(r.covers_span (r.thin_here hl) ht).2⟩
  have base : n.fly r.f.g a = r.arc a.1 a.2 := by
    change sail n.f.g (n.start n.f.g a.1) _ = _
    rw [(n.persistent (r.thin_here hl)).2.2]
    exact (r.traj (r.thin_here hl) ht).shot
  have he : ∀ s ∈ uIcc r.i.hinge a.2,
      Echo (motion false r.σ 0 0) r.f.g r.f.g (n.fly r.f.g (a.1,s)).1 := by
    intro s hs
    refine Filter.eventually_of_mem (disc_mem_nhdsZ 0) fun x hx => ?_
    have h := r.h.rev _ (n.neighborhood r.h.season (n.prefix_cover (n.inside_covers ha) hs) hx)
    rw [flip_pos,(north_flip _).1,sided_metric _ _ h,← mul_assoc, ← mul_assoc,
      turn_iso, one_mul,mul_assoc,turn_iso,mul_one]
  have q : r.fly r.f.g (a+(jump 0 0,0)) = (motion false r.σ 0 0).phase (n.fly r.f.g a) :=
    n.echo r.h.season r.h.season ha he
  rw [jump_zero, Prod.mk_zero_zero,add_zero,base,flip_phase] at q
  exact q

section
omit [AxK.Theory] [GenericTheory] [ArcTheory] [MatchAPI] [ShootAPI]

theorem thin_of_close {l y : Launch K} (hl : |l 2| ≤ r.f.range)
    (hy : |y 2 - l 2| ≤ r.f.range) : r.thin y := by
  have h := abs_sub_le (y 2) (l 2) 0
  rw [sub_zero,sub_zero] at h
  unfold thin
  karith [h,hl,hy]

theorem thin_disc {l y : Launch K} (hl : |l 2| ≤ r.f.range) (hy : y ∈ disc r.base l) :
    r.thin y := by
  have h := (High.apply hy 2).abs_lt
    (r.floor (x := r.f.range) (by rodprobe (unfold := [Forge.range]) r.h.ruler))
  rw [abs_of_pos r.range_pos] at h
  exact r.thin_of_close hl h.le

theorem span_close {t y} (ht : t ∈ r.f.runway) (hy : |y - t| ≤ r.f.toe) : y ∈ r.f.span := by
  obtain ⟨lo,hi⟩ := abs_le.mp hy
  constructor <;> karith [ht.1,ht.2,lo,hi]
end

theorem launches (ha : r.f.runs a) :
    ∀ᶠ b in nhdsZ a, r.fly r.f.g b = r.reference b := by
  refine Filter.eventually_of_mem (disc_mem_nhdsZ r.base) fun b hb =>
    r.effective (r.thin_disc ha.1 hb.fst) (r.span_close ha.2 ?_)
  have h := hb.snd.abs_lt
    (r.floor (x := r.f.toe) (by rodprobe (unfold := [Forge.toe]) r.h.ruler))
  rw [abs_of_pos r.h.toe_pos] at h
  exact h.le

end Rack

/-! ## Band launches -/

/-- Rack with a clean band. -/
structure Loom extends Rack where
  w : Band K
  hw : w.Clean f dw

namespace Loom
variable (r : Loom)

abbrev active (l : Launch K) := r.w.Active r.f r.i r.dw (l 2)
abbrev tests := r.f.usingAt r.i r.w r.dw
abbrev narrow := r.w.narrow

def factor (l : Launch K) := r.w.χ (l 2) * r.w.α (l 2)

def stretch (l : Launch K) := r.w.stretch r.pendant (l 2)
def align (a : Coord K) := r.atScale (r.stretch a.1) a

def paint (g) := r.w.painted r.pendant g
def clamp (g) := r.w.guide r.pendant g
def fringe (g) := r.w.fringe r.pendant g
def spool (g) := r.f.spool r.i r.σ g r.w

theorem factor_bounds (l) : r.factor l ∈ Icc 0.98 1.03 := by
  unfold factor
  rodprobe r.h.ruler [r.hw.α (l 2), r.hw.χ (l 2)]

variable {l y : Launch K}

theorem stretch_bounds (hl : r.here l) : r.stretch l ∈ Icc 0.5 0.7 := by
  change r.factor l / r.pendant.gain (l 2) ∈ _
  rodprobe r.h.ruler [r.factor_bounds l,r.gain hl]

theorem stretch_gain (hl : r.here l) :
    r.stretch l * r.pendant.gain (l 2) = r.factor l :=
  div_mul_cancel₀ _ (by karith [(r.gain hl).1])

theorem narrow_half (l) : |r.narrow l 2| ≤ r.f.range / 2 := r.hw.cut (l 2)

theorem narrow_range (l) : |r.narrow l 2| ≤ r.f.range :=
  (r.narrow_half l).trans (by karith [r.range_pos])

theorem range_thin (hl : |l 2| ≤ r.f.range) : r.thin l :=
  hl.trans (by karith [r.range_pos])

theorem narrow_thin (l) : r.thin (r.narrow l) := r.range_thin (r.narrow_range l)

theorem narrow_fixed (hl : r.active l) : r.narrow l = l := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact (hl _ mem_disc_self).1

theorem active_range (hl : r.active l) : |l 2| ≤ r.f.range := by
  simpa only [r.narrow_fixed hl] using r.narrow_range l

theorem active_thin (hl : r.active l) : r.thin l :=
  r.range_thin (r.active_range hl)

theorem active_here (hl : r.active l) : r.here l :=
  r.thin_here (r.active_thin hl)

theorem active_disc (hl : r.active l) (hy : y ∈ disc r.base l) :
    r.active y := by
  have h : y 2 ∈ disc (Forge.fee r.dw 626.5) (l 2) :=
    (hy.apply 2).mono (by price [r.h.now])
  obtain ⟨_,p,q,t,_⟩ := hl _ h
  intro z hz
  rw [p,q,t]
  exact hl _ (disc_subset h hz)

variable {g : Background K} {a : Coord K}

theorem tests_run (ha : r.tests a) : r.f.runs (r.align a) :=
  ⟨r.active_range ha.1,ha.2⟩

theorem paint_fit (hg : r.Season g) (hl : r.here l) :
    r.Fit (r.paint g) l (r.stretch l) := by
  have h := r.stretch_bounds hl
  refine ⟨hg,hl,⟨h.1,h.2.trans (by karith)⟩,rfl,rfl,?_⟩
  change r.factor l • _ = _ • r.pendant.gain (l 2) • _
  rw [smul_smul,r.stretch_gain hl]

theorem hol_values (l : Launch K) :
    Hol (fun y : Launch K => r.w.values (y 2)) (disc r.base l) :=
  (r.hw.uniform.hol (l 2)).comp (Hol.id.apply 2)
    (fun _ hy => (hy.apply 2).mono (by price [r.h.now]))

theorem hol_factor (l : Launch K) : Hol r.factor (disc r.base l) :=
  let h := r.hol_values l
  h.snd.snd.snd.fst.mul h.fst

variable [AxK.Theory]

theorem stretch_hol [ArcTheory] (hl : r.here l) : HolAt r.stretch l := by
  have h : HolAt r.factor l := ⟨_,r.hol_factor _⟩
  exact h.div ⟨_,(r.post_hol hl).snd.snd.fst⟩ (by karith [(r.gain hl).1])

variable [GenericTheory]

theorem paint_fair (g) (hl : r.thin l) :
    FairZ r.base l ((r.paint g).probe ((r.paint g).q l)) :=
  r.signal_fair hl (r.hol_factor l) (fun y _ => by
    show Price 0 (r.factor y)
    zprice +sign [(r.factor_bounds y).1,(r.factor_bounds y).2])

section
omit [GenericTheory] [AxK.Theory]
variable (g : Background K) (hl : r.active l)
include hl

theorem clamp_q : (r.clamp g).q l = (r.paint g).q l :=
  congrArg (r.paint g).q (r.narrow_fixed hl)

theorem clamp_lead : (r.clamp g).lead l = (r.paint g).lead l :=
  congrArg (r.paint g).lead (r.narrow_fixed hl)

theorem clamp_j : (r.clamp g).j l = (r.paint g).j l :=
  congrArg (r.paint g).j (r.narrow_fixed hl)

theorem clamp_frame : (r.clamp g).frame l = (r.paint g).frame l := by
  have h := difZ_congr (Filter.eventually_of_mem (disc_mem_nhdsZ (x := l) r.base)
    (fun _ hy => r.clamp_q g (r.active_disc hl hy)))
  unfold Guide.frame
  rw [r.clamp_lead g hl,funext h]
end

omit [GenericTheory] [AxK.Theory] in
theorem clamp_fit (hg : r.Season g) (hl : r.active l) :
    r.Fit (r.clamp g) l (r.stretch l) :=
  let h := r.paint_fit hg (r.active_here hl)
  ⟨hg,h.here,h.band,r.clamp_q g hl,r.clamp_frame g hl,(r.clamp_j g hl).trans h.j⟩

theorem clamp_fair (g) (hl : r.active l) :
    FairZ r.base l ((r.clamp g).probe ((r.clamp g).q l)) := by
  apply (r.paint_fair g (r.active_thin hl)).congr
  intro y hy
  have h := r.active_disc hl hy
  rw [Guide.probe, Guide.probe,r.clamp_q g hl,r.clamp_q g h,r.clamp_lead g h,r.clamp_j g h]

omit [AxK.Theory] [GenericTheory] in
theorem at_hinge (l) : r.align (l,0) = (l,r.i.hinge) := by
  simp [align,Rack.atScale]

omit [AxK.Theory] [GenericTheory] in
theorem hinge_inside (hl : r.thin l) : r.inside (r.align (l,0)) := by
  rw [at_hinge]
  exact ⟨hl,r.i.hinge_abs.trans (by karith)⟩

variable [ArcTheory] [ShootAPI] {u k : ℝ} {G : K → Background K} {v : K}

theorem paint_ready (hg : r.Season g) (ha : r.inside (r.align a))
    (hw : UniformZ u g) (hk : r.toll u ≤ k) :
    ∃ w, (r.paint g).Ready k w a :=
  let h := max_le_iff.mp hk
  Rack.Fit.ready (a := a) (r.paint_fit hg (r.thin_here ha.1)) (r.inside_covers ha)
    h.2 ((r.paint_fair g ha.1).mono h.2)
    (fun _ _ => (hw.hol _).mono (fun _ hy => hy.mono h.1))

theorem paint_prepared (hg : r.Season g) (ha : r.inside (r.align a)) :
    ∃ h w, (r.paint g).Ready h w a :=
  let ⟨_,hw⟩ := hg.width
  ⟨_,r.paint_ready hg ha hw le_rfl⟩

theorem paint_joint (hc : r.Cycle G) (ha : r.inside (r.align a))
    (hb : r.Broad G u v (r.align a)) (hk : r.toll u ≤ k) :
    (∃ w, (r.paint (G v)).Ready k w a) ∧ Guide.Joint k (fun t => r.paint (G t)) v a :=
  Rack.Fit.joint (a := a) (v := v) (D := fun t => r.paint (G t))
    (r.paint_fit (hc.at_each v) (r.thin_here ha.1)) (r.inside_covers ha) hc hb hk
    (r.paint_fair _ ha.1) (fun _ => rfl)

theorem clamp_joint (hc : r.Cycle G) (ha : r.tests a)
    (hb : r.Broad G u v (r.align a)) (hk : r.toll u ≤ k) :
    (∃ w, (r.clamp (G v)).Ready k w a) ∧ Guide.Joint k (fun t => r.clamp (G t)) v a :=
  Rack.Fit.joint (a := a) (v := v) (D := fun t => r.clamp (G t))
    (r.clamp_fit (hc.at_each v) ha.1) (r.covers_run (r.tests_run ha)) hc hb hk
    (r.clamp_fair _ ha.1) (fun _ => rfl)

theorem clamp_prepared (hg : r.Season g) (ha : r.tests a) :
    ∃ h w, (r.clamp g).Ready h w a :=
  let ⟨u,hw⟩ := hg.width
  ⟨r.toll u, Rack.Fit.ready (a := a) (r.clamp_fit hg ha.1) (r.covers_run (r.tests_run ha))
    (le_max_right ..) ((r.clamp_fair g ha.1).mono (le_max_right ..))
    (fun _ _ => (hw.hol _).mono (fun _ hy => hy.mono (le_max_left ..)))⟩

end Loom

/-! ## Rendering lines -/

section
open scoped ZoomCalc.ZRead
omit [Request] [Design] [Block]

theorem fine_exists (k : ℝ) : ∃ τ : Hy ℝ, Fine k τ :=
  ⟨rep (mon (max 1 k)), _, mon (max 1 k), by zread [], by zprice [],
    zero_lt_one.trans_le (le_max_left ..), le_max_right ..⟩

theorem fine_mono {u k : ℝ} {τ : Hy ℝ} (hf : Fine k τ) (h : u ≤ k) : Fine u τ :=
  let ⟨_,_,p,q,r,t⟩ := hf
  ⟨_,_,p,q,r,h.trans t⟩

theorem reads_sided (σ) {x : K4} {y : Hy (Vec4 ℝ)} (h : Reads x y) :
    Reads (sided σ x) (sided σ y) := by
  cases σ
  · exact h
  · intro i; fin_cases i
    · exact (h 0).neg
    · exact h 1
    · exact (h 2).neg
    · exact (h 3).neg

theorem reads_triple {a b c : K} {x y z : Hy ℝ} (h : Reads a x)
    (k : Reads b y) (l : Reads c z) : Reads ![a,b,c] ![x,y,z] := by
  intro i; fin_cases i; exact h; exact k; exact l

theorem Copy.reads_hinge (i : Copy) : Reads (i.hinge : K) (fun [UIdx] => (i.hinge : ℝ)) := by
  have e : K.real i.hinge = i.hinge := by
    cases i <;> simp [Copy.hinge,NNRatCast.ofScientific_eq_ite,map_ofNat]
  exact e ▸ Reads.real _
end

namespace Rack
variable (r : Rack)

/-- We take care of the hemisphere flip at source; p reads the sided pendant. -/
def Printed (p : Hy (Pendant ℝ)) :=
  ModelsOn (Forge.goods r.pendant) (Forge.goods p) {l | r.here l}

theorem printed_side {p : Hy (Pendant ℝ)} (hp : r.f.ReadsPendant r.i p) :
    r.Printed (p.side r.σ) :=
  fun _ hl _ hx =>
    let h := hp hl hx
    h.fst.pair ((reads_sided _ h.snd.fst).pair
      (h.snd.snd.fst.pair (reads_sided _ h.snd.snd.snd)))

theorem printed_exists : ∃ p : Hy (Pendant ℝ), r.Printed p := by
  obtain ⟨f,h⟩ := r.h.lifts r.i
  let p : Hy (Pendant ℝ) :=
    ⟨fun x => (f ![0,0,x]).1,
     fun l => (f l).2.1, fun x => (f ![0,0,x]).2.2.1, fun l => (f l).2.2.2⟩
  refine ⟨_,r.printed_side (p := p) ?_⟩
  intro l hl y hy
  have a := h hl hy
  have q : Reads ![0,0,l 2] ![0,0,y 2] := reads_triple .zero .zero (hy 2)
  have b := h (a := ![0,0,l 2]) hl q
  exact b.fst.pair (a.snd.fst.pair (b.snd.snd.fst.pair a.snd.snd.snd))

variable [AxK.Theory] [GenericTheory] [ArcTheory] [ShootAPI]

theorem renders {p : Hy (Pendant ℝ)} {g : Background K} {g' : Hy (Background ℝ)}
    {u k : ℝ} {τ : Hy ℝ}
    (hp : r.Printed p) (hg : r.Season g) (hw : UniformZ u g) (hm : Models g g')
    (hk : r.toll u ≤ k) (hf : Fine k τ) :
    ModelsOn (r.fly g) (p.lineRaw τ r.i g') {a | r.inside a} := by
  intro a ha x hx
  obtain ⟨_,h⟩ := r.line_ready hg ha hw hk
  apply ShootAPI.ride_reads (d' := p.guide g') (a' := (x.1,x.2-r.i.hinge)) h _ hf
    (hx.fst.pair (hx.snd.sub r.i.reads_hinge))
  have m := ModelsOn.mono hp (V := disc k a.1)
    (fun _ => r.here_disc ha.1 ((max_le_iff.mp hk).2))
  exact ⟨fun _ hl _ hy => (m hl hy).snd.fst,
    fun _ hl _ hy => (m hl hy).snd.snd.snd,
    fun _ hl _ hy => (m hl hy).snd.snd.fst.smul (reads_triple .one (m hl hy).fst .zero),
    fun _ _ => hm.mono (subset_univ _)⟩

theorem fly_lifts {g} (hg : r.Season g) : LiftsOn (r.fly g) {a | r.inside a} :=
  let ⟨_,hp⟩ := r.printed_exists
  let ⟨u,hw⟩ := hg.width
  let ⟨_,hm⟩ := hw.lifts
  let ⟨_,hf⟩ := fine_exists (r.toll u)
  ⟨_,r.renders hp hg hw hm le_rfl hf⟩

theorem pass_lifts {g} (hg : r.Season g) : LiftsOn (r.pass g) {a | r.inside a} := by
  obtain ⟨_,h⟩ := hg.width
  obtain ⟨p,hp⟩ := r.fly_lifts hg
  obtain ⟨g',hm⟩ := h.lifts
  refine ⟨fun a => (p a,Geod.vel g' (p a)), ?_⟩
  intro a ha x hx
  have y := hp ha hx
  exact y.pair (((hm trivial y.fst).inv_mat (r.metric_ne hg
    (r.fly_band hg (r.inside_covers ha)))).mulVec y.snd).neg

variable {G : K → Background K}

omit [AxK.Theory] [GenericTheory] [ArcTheory] [ShootAPI] in
theorem slice_width (hc : r.Cycle G) {u} (hw : UniformZ u (Function.uncurry G)) (v) :
    UniformZ u (G v) :=
  let ⟨_,h⟩ := (hc.at_each v).width
  ⟨h.lifts, fun x => (hw.hol (v,x)).comp ((Hol.const v).pair Hol.id)
    (fun _ hx => High.pair (by rw [sub_self]; exact High.zero) hx)⟩

theorem lifts (hc : r.Cycle G) :
    LiftsOn (fun p : K × Coord K => r.fly (G p.1) p.2) {p | r.inside p.2} := by
  obtain ⟨u,hw⟩ := hc.width
  obtain ⟨g',hm⟩ := hw.lifts
  obtain ⟨p,hp⟩ := r.printed_exists
  obtain ⟨τ,hf⟩ := fine_exists (r.toll u)
  refine ⟨fun x => p.lineRaw τ r.i (fun z => g' (x.1,z)) x.2, ?_⟩
  intro a ha x hx
  have m : Models (G a.1) (fun z => g' (x.1,z)) :=
    fun _ _ _ hy => hm trivial (hx.fst.pair hy)
  exact r.renders hp (hc.at_each a.1) (r.slice_width hc hw a.1) m le_rfl hf ha hx.snd

end Rack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
