module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather.Compass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pane.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Icefield: pure pulse Dock and inverses

## Pulse sheet

Construct a Penrose window for the slow pulse harmonics. The patched
momentum has nonzero model norm, so the inverse will be intrinsic.
For ADS dann, F.D.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather

open scoped KArith

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Place
open scoped Matrix

open Geo

variable [Request] [Design] [Forecast] [Zoom]

open Pane Axis

variable {b : Book}

/-! ### Speed -/

def tag (η : K) : ℝ := Classical.epsilon (ExactPrice · η)

namespace Snow

variable {η} (h : Snow b η)
include h

theorem exact : ExactPrice (tag η) η := Classical.epsilon_spec (exists_exact h.2.1)

theorem low : Low 0 η := by
  have z : 0 < |η| := abs_pos.mpr h.2.1
  have k : IntK |η| := by
    rcases abs_choice η with e|e
    · rw [e]; exact h.1
    · rw [e]; exact h.1.neg
  exact ExactPrice.one.low.of_abs_le (by simpa using IntK.zero.add_one_le k z)

theorem tag_bounds : -b.band ≤ tag η ∧ tag η ≤ 0 :=
  ⟨h.exact.price_iff.mp h.2.2,h.exact.low_iff.mp h.low⟩

end Snow

namespace Sheet

variable (a : Atlas b) (g : Glass) (η : K)

def plate : Pane.Plate where
  a := b.ann
  l := a.lamp
  g := g
  d := b.d
  w := b.w

def domain (_a : Atlas b) (g : Glass) := {z | z ∈ Glass.patch ∧ b.Shutter (g.port z)}

def yaw := a.lamp.χ ∘ g.port

def rad (η : K) := 2 * K.pi * η

def leaf (z : KV 4) : KV 4 :=
  fun i => a.lamp.L⁻¹ * difZ (yaw a g) z (Pi.single i 1)

def sq (z : KV 4) := SW.sq ((plate a g).M z)⁻¹ (leaf a g z)

def scene : Pane.Scene where
  sec := false
  φ z := rad η * yaw a g z
  n := rad η * a.lamp.L
  k := leaf a g
  gauge z := (sq a g z)⁻¹ • (((plate a g).M z)⁻¹ *ᵥ leaf a g z)
  fee := b.band
  rate := 2*b.band
  speed := b.clock - tag η
  S := domain a g
  rail _ := none
  socket _ := 0
  taper _ := 1

abbrev window : Window := (plate a g).window (scene a g η)

/-! ### Prices -/

variable {a g η} (d : Dawn a)
include d

theorem charges :
    0 < b.band ∧
    b.w < b.band ∧
    10^10 * b.band < b.clock ∧
    10 * b.clock < b.d := by
  refine ⟨by karith [d.roll],by karith [d.roll], ?_, by karith [d.roll]⟩
  eprice [b.yr.pos]

theorem freq (g : Glass) (h : Snow b η) :
    ExactPrice (-(scene a g η).speed) (scene a g η).n := by
  have k := (lap.mul h.exact).mul d.field.clock
  rw [zero_add, show tag η + -b.clock = -(b.clock - tag η) by ring] at k
  exact k

/-! ### Movement through box -/

variable (h : Lit a g)
include h

omit d in
/-- Crude bound, after a fiber slide. -/
theorem delta {z z'} (hz : z ∈ Glass.patch) (m : z' ∈ disc 0 z) :
    Price (0.9*b.d) (g.port z' - g.port z) := by
  let t := -z 0
  let u := -z 1
  have e : Price 0 (slide t u z) := by
    intro i
    fin_cases i <;> simp [slide,t,u]

    · exact hz.1
    · exact hz.2
  have f : Price 0 (slide t u z') := by
    have p := (mem_disc.mp m).price.add e
    unfold slide at *
    simpa only [← add_assoc, sub_add_cancel] using p
  have p := (h.drift f).sub (h.drift e)
  rw [sub_sub_sub_cancel_right, h.slide_eq,h.slide_eq,
    slide,slide,add_sub_add_right_eq_sub] at p
  exact p

variable [ArcTheory]

theorem move {z z'} (hz : z ∈ domain a g) (m : z' ∈ disc (2*b.band) z) :
    z' ∈ domain a g ∧
    g.port z' ∈ box (pane b) (g.port z) ∧
    Price (0.8*b.d) (g.port z' - g.port z) ∧
    High (2*b.d) (g.port z' 2 - g.port z 2) := by
  have cp := charges d
  have m₀ : z' ∈ disc 0 z := disc_anti (by karith [cp]) m
  have k := patch_disc hz.1
  have hol := h.hol.mono k
  have p := delta h hz.1 m₀
  have dep := (hol.apply 2).high_sub_disc (fun _ hy => (h.into (k hy)).1)
    m₀ mem_disc_self (mem_disc.mp m)
  have ang := ((hol.apply 3).sub (.const _)).high_sub_disc
    (fun _ hy => (h.into (k hy)).2) m₀ mem_disc_self (mem_disc.mp m)
  rw [sub_sub_sub_cancel_right] at ang
  have e : High (2*b.d) (g.port z' 2 - g.port z 2) := dep.mono (by karith [cp])
  refine ⟨⟨k m₀,Dawn.keep hz.2 e (ang.mono (by karith [d.roll]))⟩, ?_,
    p.mono (by karith [cp]),e⟩
  intro i
  have t : b.tz < 0.9*b.d := by karith [d.roll]
  fin_cases i
  · exact (p 0).high t
  · exact (p 1).high t
  · exact dep.mono (by simp [pane]; karith [cp])
  · exact ang.mono (by simp [pane]; karith [cp])

theorem wide {U} (hu : Windows b U) (η) :
    (window a g η).Wide ((window a g η).S ∩ (window a g η).chart ⁻¹' U) := by
  intro z hz _ m
  obtain ⟨k,_,p,e⟩ := move d h hz.1 m
  exact ⟨k,hu hz.1.2 k.2 hz.2 p e⟩

theorem soft {Y} (hy : Fresh a η Y) :
    (window a g η).Soft Y := by
  intro z hz
  refine ((hy.box _ hz.2).comp
    (h.hol.mono (fun _ m => (move d h hz m).1.1))
    (fun _ m => (move d h hz m).2.1)).congr ?_
  intro z' _
  dsimp only
  rw [KC.wave_neg,KC.wave, ← mul_assoc]
  rfl

/-! ### Patched momentum -/

omit d [ArcTheory] in
theorem yawAt {z} (hz : z ∈ Glass.patch) : HolAt (yaw a g) z :=
  ⟨_, h.hol_clock.mono (patch_disc hz)⟩

def model (g : Glass) : KV 4 := Pi.single 1 (-g.A)

omit d [ArcTheory] in
theorem model_price : Price 0 (model g) := by
  intro i
  rw [model,Pi.single_apply]
  split
  · exact h.unitA.price.neg
  · exact .zero

theorem leaf_model {z} (hz : z ∈ Glass.patch) :
    Price (0.3*b.d) (leaf a g z - model g) := by
  intro i
  let v : KV 4 := Pi.single i 1
  have pv : Price 0 v := by
    intro j
    rw [show v j = _ from Pi.single_apply ..]
    split
    · exact .one
    · exact .zero
  let u := a.lamp.χ (Glass.center g.y)
  let F (x) := a.lamp.L⁻¹ * (yaw a g x - u) - g.A * (a.lamp.τ^3 * x 0 - x 1)
  have hol : Hol F (disc 0 z) :=
    ((Hol.const _).mul ((h.hol_clock.mono (patch_disc hz)).sub (.const _))).sub
      ((Hol.const _).mul (((Hol.const _).mul (Hol.id.apply _)).sub (Hol.id.apply _)))
  have slip (x) (hx : x ∈ disc 0 z) : Price (0.3*b.d) (F x) := by
    unfold F
    rw [← div_eq_inv_mul]
    exact h.slip (patch_disc hz hx)
  have c := hol.price_difZ_disc slip mem_disc_self pv
  have y := (yawAt h hz).hasDifZ v
  have e : HasDifZ F z v (leaf a g z i - g.A * (a.lamp.τ^3 * v 0 - v 1)) := by
    have x := HasDifZ.id (x := z) (v := v)
    simpa using! (((HasDifZ.const a.lamp.L⁻¹).mul (y.sub (.const u))).sub
      ((HasDifZ.const g.A).mul
        (((HasDifZ.const (a.lamp.τ^3)).mul (x.apply 0)).sub (x.apply 1))))
  rw [add_zero, sub_zero,e.difZ] at c
  have n : model g i = -(g.A * v 1) := by
    simp [model, v,Pi.single_apply,eq_comm]
    split <;> simp
  rw [Pi.sub_apply,n,← sub_add_sub_cancel _ (g.A * (a.lamp.τ^3 * v 0 - v 1))]
  refine c.add ?_
  rw [mul_sub,sub_neg_eq_add,sub_add_cancel]
  exact (h.unitA.price.mul ((d.field.clear.price.pow 3).price.mul (pv 0))).mono
    (by push_cast; karith [d.dp])

theorem leaf_price {z} (hz : z ∈ Glass.patch) : Price 0 (leaf a g z) := by
  rw [← sub_add_cancel (leaf a g z) (model g)]
  exact ((leaf_model d h hz).mono (by karith [d.dp])).add (model_price h)

variable (l : (plate a g).Law)
include l

omit [ArcTheory] in
theorem inv_price {z} (hz : z ∈ Glass.patch) :
    Price 0 ((plate a g).M z)⁻¹ := by
  let m := (plate a g).M z
  have v := (l.price_vol hz).pow 2
  have s : (plate a g).sign ^ 2 = 1 := by
    rw [Plate.sign]; split <;> norm_num
  rw [mul_zero,l.vol hz,mul_pow,s,one_mul,
    K.sq_sqrt (neg_nonneg.mpr (l.det_M hz).le)] at v
  have pp : Price 0 (Glass.plane : KMat 4 4) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact Price.one | exact Price.one.neg | exact Price.zero
  have pm : Price 0 m := by
    rw [← sub_add_cancel m Glass.plane]
    exact ((h.flat hz).mono (by karith [d.dp])).add pp
  have lm : Low 0 m.det := by simpa using v.low.neg
  simpa using pm.matrix_invZ lm

theorem sq_price {z} (hz : z ∈ Glass.patch) :
    ExactPrice 0 (sq a g z) := by
  let m := (plate a g).M z
  have p : Price (0.3*b.d) (leaf a g z - m *ᵥ model g) := by
    rw [← sub_add_sub_cancel _ (model g)]
    refine (leaf_model d h hz).add ?_
    have v : Glass.plane *ᵥ model g = model g := by
      funext i; fin_cases i <;> simp [model,Glass.plane]
    nth_rw 1 [← v]

    rw [← neg_sub, ← Matrix.sub_mulVec]
    exact ((h.flat hz).mulVec (model_price h)).neg.mono (by karith [d.dp])
  have r := (inv_price d h l hz).mulVec p
  rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (l.det_M hz).ne),Matrix.one_mulVec] at r
  have q : Price (0.3*b.d) (sq a g z - (model g ⬝ᵥ model g)) := by
    rw [sq,SW.sq,← sub_add_sub_cancel _ (leaf a g z ⬝ᵥ model g),
      ← dotProduct_sub, ← sub_dotProduct]
    refine Price.add ?_ ?_
    · simpa using (leaf_price d h hz).dotZ r
    · simpa using (leaf_model d h hz).dotZ (model_price h)
  have b0 : ExactPrice 0 (model g ⬝ᵥ model g) := by
    simpa [model] using h.unitA.mul h.unitA
  simpa using b0.add (q.high (by karith [d.dp]))

omit l

/-! ### Window tickets -/

omit h
variable (i : (plate a g).Ink) (s : Snow b η)
include i s l

variable [TransferTheory] [FilterTheory]

theorem ready : (plate a g).Ready (scene a g η) := by
  have c := charges d
  have h : Lit a g := i.lit
  have k : LiftsOn (yaw a g) Glass.patch :=
    ((LiftsOn.const _).mul d.field.clear.lifts).comp i.lifts (fun _ _ => trivial)
  have o : Hol (yaw a g) Glass.patch := h.hol_clock
  have wd : WideZ Glass.patch := ⟨0, fun _ => patch_disc⟩
  have e : -b.band ≤ 0 := neg_nonpos.mpr c.1.le
  constructor
  · exact c.1
  · change 0 ≤ 2*b.band; karith [c]
  · change 2*b.band + 10^9*b.band ≤ b.clock - tag η
    karith [c,s.tag_bounds]
  · exact fun _ hz => hz.1
  · exact fun _ hz _ m => (move d h hz m).1
  · exact fun _ _ => Price.one.mono e
  · exact fun n => by cases n
  · exact fun n => by cases n
  · exact freq d _ s
  · exact ⟨(LiftsOn.const _).mul k, fun _ hz =>
      (Hol.const _).mul (o.mono (patch_disc hz))⟩
  · refine ⟨.pi (fun _ => (LiftsOn.const _).mul (k.difZ_const_dir o wd _)), ?_⟩
    intro _ hz _ arc m
    exact arc_pi_iff.mpr fun _ => (Arc.const _).mul
      (o.arc_difZ wd arc (.const _) (m.mono_right (patch_disc hz)))
  · intro z hz j
    change difZ (fun x => _ * yaw a g x) z _ = rad η * a.lamp.L * (a.lamp.L⁻¹ * _)
    rw [(HolAt.const _).difZ_mul (yawAt h hz)]
    simp [mul_assoc,d.field.clock.ne_zero]
  · intro _ z hz
    have p := leaf_price d h hz.1
    have q := sq_price d h l hz.1
    refine ⟨p.mono e,?_,?_,q.low.mono c.1.le⟩
    · apply Price.mono _ e
      simpa using! q.inv.price.smul ((inv_price d h l hz.1).mulVec p)
    · change _ ⬝ᵥ ((sq a g z)⁻¹ • _) = 1
      rw [dotProduct_smul,smul_eq_mul]
      exact inv_mul_cancel₀ q.ne_zero
  · exact fun n => by cases n

omit l

variable [Factory]

theorem ticket : (plate a g).Ticket (scene a g η) :=
  Factory.ticket i (ready d (Factory.plate i) i s)

omit s [TransferTheory] [FilterTheory] [ArcTheory] in
theorem scale (η) : Low (-3*b.d) (window a g η).scale := by
  have u := Factory.plate i
  have n := pow_ne_zero 2 u.unit_pos.ne'
  have p := u.unit.pow 2
  exact (p.inv n).ofK.mono (by
    push_cast
    change -(2*(1.9*b.d)) ≤ _
    karith [d.dp])

theorem bounds : (window a g η).Bounds (10000*b.d) := by
  refine (ticket d i s).bounds ?_ ?_
  · change b.clock - tag η ≤ _
    karith [charges d,s.tag_bounds]
  · change 100*b.d ≤ _
    karith [d.dp]

theorem flake : Flake a η (window a g η) where
  secular := rfl
  taper _ := rfl
  fee := rfl
  rate := rfl
  face _ hz := ⟨_,hz.2,rfl⟩
  soft _ hy := soft d i.lit hy
  fits _ guest := by
    obtain ⟨r,hr,guest⟩ := guest
    refine (ticket d i s).fits ?_ hr (fun _ hz => (guest _ ⟨_,hz.2,rfl⟩).1) ?_
    · exact (d.lam.ofK.div (scale d i η)).mono (by
        change -2*(2*b.band)-b.band ≤ _
        karith [charges d])
    · intro z hz
      exact (guest _ ⟨_,hz.2,rfl⟩).2.mono (by
        change 10^9*b.band + 2*r + 100*b.d ≤ _
        karith [charges d,hr])

/-! ### Intrinsic momentum -/

def mom (u : Azure) (η : K) (x : KV 4) : SW.Vec KC := cv (rad η • u.r x)

def gc (b : Book) (x : KV 4) : SW.Mat KC := cm (b.ann.gCart x)

def qCart (b : Book) (u : Azure) (η : K) (x : KV 4) : KC :=
  SW.sq (gc b x)⁻¹ (mom u η x)

variable {u : Azure} (hu : u.Valid a) {z} (hz : z ∈ domain a g)
include hu hz

theorem pull :
    let w := window a g η
    w.n • w.p z = (w.jac z)ᵀ *ᵥ mom u η (w.chart z) := by
  dsimp only
  have h : Lit a g := i.lit
  let P := plate a g
  rw [(ticket d i s).jac]
  funext j
  have e : difZ (yaw a g) z (Pi.single j 1) =
      (P.jac z).col j ⬝ᵥ u.r (P.chart z) := by
    have hol := h.holAt hz.1
    rw [yaw, Function.comp_def, (d.chiAt _).difZ_comp hol, d.pure_grad hz.2 hu, dotProduct_comm,
      ← jac_mulVec hol, Matrix.mulVec_mulVec, ← d.jcomp h hz.1,
      Matrix.mulVec_single_one]
    rfl
  change (↑(rad η * a.lamp.L) : KC) * ↑(leaf a g z j) =
    (cm (P.jac z)).col j ⬝ᵥ cv (rad η • u.r (P.chart z))
  rw [leaf,e,← KC.ofK_mul,mul_assoc,mul_inv_cancel_left₀ d.field.clock.ne_zero,
    ← smul_eq_mul, ← dotProduct_smul]
  simp [dotProduct,KC.ofK_sum,cm,cv]
def rateQ (b : Book) (η : K) : ℝ :=
  -(2 * (tag b.ann.pocketUnit + 2*b.d)) + 2 * (-(b.clock - tag η))

theorem q_exact :
    ExactPrice (rateQ b η) (qCart b u η ((plate a g).chart z)) ∧
    Low 0 (qCart b u η ((plate a g).chart z)) := by
  have h : Lit a g := i.lit
  let w := window a g η
  have f := freq d g s
  have t : ExactPrice (2 * (-(b.clock - tag η))) (w.n ^ 2) := by
    simpa only [Nat.cast_ofNat] using! f.ofK.pow 2
  have q : ExactPrice 0 (w.q z) := by
    have e : w.q z = ↑(sq a g z) := by
      change SW.sq (cm ((plate a g).M z)⁻¹) (cv (leaf a g z)) = _
      simp [sq, SW.sq,Matrix.mulVec,dotProduct,cm,cv,KC.ofK_sum]
    rw [e]
    exact (sq_price d h (Factory.plate i) hz.1).ofK
  have ex : qCart b u η ((plate a g).chart z) = w.scale * w.n ^ 2 * w.q z :=
    ((ticket d i s).intrinsic rfl _ hz rfl _ (pull d i s hu hz)).2.1
  rw [ex]
  constructor
  · have p : ExactPrice (tag b.ann.pocketUnit) b.ann.pocketUnit :=
      Classical.epsilon_spec (exists_exact d.regular.pocketUnit_pos.ne')
    have u := (h.ratio.mul p).mul (d.dpriceLamp.pow 2)
    simpa only [zero_add,Nat.cast_ofNat,add_zero] using! ((((u.pow 2).inv.ofK).mul t).mul q)

  · exact (((scale d i η).mul t.low).mul q.low).mono (by karith [charges d,s.tag_bounds])

omit hu hz i

omit [TransferTheory] [FilterTheory] [Factory] [ArcTheory] s in
theorem cover {x} (hx : lit b x) :
    ∃ g, (plate a g).Ink ∧ ∃ z ∈ domain a g, (plate a g).chart z = x := by
  obtain ⟨y,hy,z,hz,hp,e⟩ := d.eyes hx
  obtain ⟨_,g,l⟩ := d.eye y hy
  exact ⟨_,⟨d.regular,d.field.clear,g,l⟩,_,⟨hz,hp⟩,e⟩

include hu in
theorem abs_q {x} (hx : lit b x) :
    ExactPrice (rateQ b η) (qCart b u η x) ∧ Low 0 (qCart b u η x) := by
  obtain ⟨_,i,_,hz,rfl⟩ := cover d hx
  exact q_exact d i s hu hz

end Sheet

end
end

/-!
## Pure pellet

Global pure pulse pellet construction. Project to the intrinsic slice
and invert with the virtual inverse in each window. Also covariance
and through-box properties. For ADS dann.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Place
open scoped Matrix

open Geo

open Pane Weather.Sheet Place.Sheet SW EE

variable [Zoom]

/-! ### Algebra of a pellet -/

/-- Matrix and inverse, Cartesian covector, inverse-square and
inverse-volume scalars. -/
structure Pellet where
  g : KM
  m : KM
  r : SW.Vec KC
  h : KC
  t : KC

namespace Pellet

variable (p : Pellet)

def v := p.h • (p.m *ᵥ p.r)
def C := cut p.r p.v
def T (A) := p.t • virtual p.g p.r p.v p.h A
def act (temp : Bool) := if temp then p.T else p.C

theorem linear (temp) : IsLinearMap KC (p.act temp) := by
  cases temp
  · exact lin_cut _ _
  · exact (p.t • (lin_virtual _ _ _ _).mk' _).isLinear

def H := Matrix.vecMulVec p.r p.r
def P := SW.proj p.r p.v

theorem proj_eq : p.P = 1 - p.h • (p.m * p.H) := by
  simp only [P,H,v,SW.proj,Matrix.mul_vecMulVec]
  congr 1
  exact Matrix.ext fun _ _ => mul_assoc _ _ _

theorem trace : (p.m * p.H).trace = SW.sq p.m p.r := by
  rw [H,Matrix.mul_vecMulVec,SW.sq,dotProduct_comm]
  rfl

structure Rot (φ : Rotate.Map) (q : Pellet) : Prop where
  g : q.g = φ.mat p.g
  m : q.m = φ.mat p.m
  H : q.H = φ.mat p.H
  h : q.h = φ.scalar p.h
  t : q.t = φ.scalar p.t

namespace Rot
variable {φ : Rotate.Map} {p q : Pellet}

theorem trace_map (φ : Rotate.Map) (A : KM) :
    φ.scalar A.trace = (φ.mat A).trace := by
  rw [φ.mat_apply, Rotate.Iso.mat, Matrix.trace_mul_comm, ← mul_assoc,
    φ.iso.orth_mc, one_mul]
  simp [Matrix.trace]

theorem pair_map (φ : Rotate.Map) (A B : KM) :
    φ.scalar (EE.pair A B) = EE.pair (φ.mat A) (φ.mat B) := by
  change φ.scalar (A * Bᵀ).trace = _
  rw [trace_map,map_mul,φ.mat_transpose]
  rfl

theorem act_map (e : p.Rot φ q) (temp A) :
    q.act temp (φ.mat A) = φ.mat (p.act temp A) := by
  have k : φ.mat (SW.proj p.r p.v) = SW.proj q.r q.v := by
    rw [show SW.proj _ _ = p.P from rfl, show SW.proj _ _ = q.P from rfl,
      proj_eq,proj_eq,e.H,e.h,e.m,map_sub,map_one,φ.mat_smul,map_mul]
  have hh : φ.scalar half = half := by
    simp [half,map_ofNat]
  cases temp
  · change q.C _ = φ.mat (p.C _)
    simp only [C,cut,SW.symm,map_mul,φ.mat_transpose,k,φ.mat_smul,hh,map_add]
  · change q.T _ = φ.mat (p.T _)
    simp only [T,virtual,virtualTop,cut,SW.test,raise,SW.symm,φ.mat_smul,map_mul,
      map_add,map_sub,φ.mat_transpose,pair_map,k,hh,e.t,e.h,e.g]

end Rot

theorem lifts_act {X R : Type} [Reps X R] {p : X → Pellet}
    (g : Lifts fun z => (p z).g) (m : Lifts fun z => (p z).m)
    (r : Lifts fun z => (p z).r) (h : Lifts fun z => (p z).h)
    (t : Lifts fun z => (p z).t) {A : X → KM} (a : Lifts A) (temp) :
    Lifts fun z => (p z).act temp (A z) := by
  have v := h.smul (m.mulVec r)
  have s : Lifts fun z => (p z).P :=
    (LiftsOn.const _).sub (LiftsOn.matrix fun i j => (v.apply i).mul (r.apply j))
  have tr {Y : X → KM} (y : Lifts Y) : Lifts (fun z => (Y z)ᵀ) :=
    LiftsOn.matrix fun i j => y.entry j i
  have sym {Y : X → KM} (y : Lifts Y) : Lifts (fun z => SW.symm (Y z)) :=
    (LiftsOn.const _).smul (y.add (tr y))
  have slice {Y : X → KM} (y : Lifts Y) : Lifts (fun z => (p z).C (Y z)) :=
    ((tr s).matMul (sym y)).matMul s
  cases temp
  · exact slice a
  have y : Lifts fun z => SW.test (p z).r (p z).v (A z) := (s.matMul (sym a)).matMul (tr s)
  refine t.smul (h.smul (slice (((g.matMul y).matMul g).sub
    (((LiftsOn.const _).mul ?_).smul g))))
  exact LiftsOn.sum fun i _ => LiftsOn.sum fun j _ => (g.entry i j).mul (y.entry i j)

theorem arc_act {p : K → Pellet}
    (g : Arc fun z => (p z).g) (m : Arc fun z => (p z).m)
    (r : Arc fun z => (p z).r) (h : Arc fun z => (p z).h)
    (t : Arc fun z => (p z).t) {A : K → KM} (a : Arc A) (temp) :
    Arc fun z => (p z).act temp (A z) := by
  have ms {c : K → KC} {Y : K → KM} (u : Arc c) (y : Arc Y) :
      Arc (fun z => c z • Y z) :=
    arc_matrix_iff.mpr fun i j => u.mul (arc_matrix_iff.mp y i j)
  have v : Arc (fun z => (p z).v) :=
    arc_pi_iff.mpr fun i => h.mul ((m.mulVecZ r).apply i)
  have s : Arc fun z => (p z).P :=
    (Arc.const _).sub (arc_matrix_iff.mpr fun i j => (v.apply i).mul (r.apply j))
  have tr {Y : K → KM} (y : Arc Y) : Arc (fun z => (Y z)ᵀ) :=
    arc_matrix_iff.mpr fun i j => arc_matrix_iff.mp y j i
  have sym {Y : K → KM} (y : Arc Y) : Arc (fun z => SW.symm (Y z)) :=
    ms (Arc.const _) (y.add (tr y))
  have slice {Y : K → KM} (y : Arc Y) : Arc (fun z => (p z).C (Y z)) :=
    ((tr s).matMulZ (sym y)).matMulZ s
  cases temp
  · exact slice a
  have y : Arc fun z => SW.test (p z).r (p z).v (A z) := (s.matMulZ (sym a)).matMulZ (tr s)
  refine ms t (ms h (slice (((g.matMulZ y).matMulZ g).sub
    (ms ((Arc.const _).mul ?_) g))))
  exact Arc.sum fun i _ => Arc.sum fun j _ => (arc_matrix_iff.mp g i j).mul (arc_matrix_iff.mp y i j)

end Pellet

/-! ### Global pellet field -/

/-- Regularized reciprocal. -/
def reg (x : KC) : KC :=
  (x.abs * mon (-1) - 1).smoothTransition • x⁻¹

theorem reg_eq {x : KC} (h : Low 0 x) : reg x = x⁻¹ := by
  have v := h.norm.mul (ExactPrice.mon (-1)).low
  have k := (two.price.high (by norm_num)).abs_lt v
  rw [abs_of_nonneg (by norm_num),abs_of_nonneg
    (mul_nonneg x.abs_nonneg (mon_pos _).le)] at k
  rw [reg, K.smoothTransition.one_of_one_le (by karith [k]), one_smul]

theorem reg_lifts : Lifts reg := by
  have l : Lifts fun x : KC => x.abs * mon (-1) :=
    LiftsOn.id.norm.mul (.const _)
  refine LiftsOn.glue₂ (.lt l (.const 1)) (.lt (.const 0) l)
    (fun x _ => (lt_or_ge _ _).imp_right (lt_of_lt_of_le zero_lt_one)) ?_ ?_

  · refine (LiftsOn.const 0).congr fun x hx => ?_
    rw [reg,K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.2.le),zero_smul]
  · refine (((l.mono (Set.subset_univ _)).sub (.const _)).smoothTransition).smul
      (LiftsOn.id.inv ?_)
    rintro x hx rfl
    simpa using hx.2

/-- Extended metric pair. -/
structure Air where
  g : KV 4 → KMat 4 4
  m : KV 4 → KMat 4 4

def Air.pellet (f : Air) (u : Azure) (η : K) (x : KV 4) : Pellet where
  g := cm (f.g x)
  m := cm (f.m x)
  r := mom u η x
  h := reg (SW.sq (cm (f.m x)) (mom u η x))
  t := K.sqrt (-(f.m x).det)

theorem det_cast (g : KMat 4 4) : (cm g).det = g.det :=
  ((algebraMap K KC).map_det _).symm

theorem inv_cast {g : KMat 4 4} (h : g.det < 0) : cm g⁻¹ = (cm g)⁻¹ := by
  let i : KMat 4 4 →+* KM := (algebraMap K KC).mapMatrix
  symm; apply Matrix.inv_eq_left_inv
  change i g⁻¹ * i g = 1
  rw [← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.ne),map_one]

theorem sqrt_neg_inv {g : KMat 4 4} (h : g.det < 0) :
    (K.sqrt (-g⁻¹.det) : KC) = (-(cm g).det).sqrt⁻¹ := by
  rw [det_cast, ← KC.ofK_neg, KC.sqrt_ofK (neg_pos.mpr h), ← KC.ofK_inv,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv, ← inv_neg]
  congr 1
  rw [← K.sqrt_sq (inv_nonneg.mpr (K.sqrt_nonneg _)), inv_pow, K.sq_sqrt (neg_nonneg.mpr h.le)]

theorem lift_det {X R : Type} [Reps X R] {g : X → KMat 4 4} (h : Lifts g) :
    Lifts fun x => (g x).det := by
  simp only [Matrix.det_apply', Fin.prod_univ_four]
  exact LiftsOn.sum fun _ _ => (LiftsOn.const _).mul
    ((((h.entry _ _).mul (h.entry _ _)).mul (h.entry _ _)).mul (h.entry _ _))

variable [Request] [Design] [Forecast] {b : Book} {a : Atlas b}

structure Air.Valid (f : Air) (b : Book) : Prop where
  lift_g : Lifts f.g
  lift_m : Lifts f.m
  g {x} : lit b x → f.g x = b.ann.gCart x
  m {x} : lit b x → f.m x = (b.ann.gCart x)⁻¹

theorem Dawn.air [Locate] [ArcTheory] (d : Dawn a) : ∃ f, Air.Valid f b := by
  obtain ⟨g,l,ok⟩ := d.lift_cart d.regular.cart_reg.lifts
  obtain ⟨m,r,v⟩ := d.lift_cart d.regular.cart_inv_reg.lifts
  exact ⟨⟨g,m⟩,l,r,ok _,v _⟩

namespace Dawn

/-- Ideal pellet, not cut off. -/
def crystal (b : Book) (u : Azure) (η : K) (x : KV 4) : Pellet where
  g := gc b x
  m := (gc b x)⁻¹
  r := mom u η x
  h := (qCart b u η x)⁻¹
  t := (Raw.vol (gc b) x)⁻¹

variable (d : Dawn a) {f : Air} (hf : f.Valid b) {u : Azure} (hu : u.Valid a)

include hf hu in
theorem pellet_lifts (temp) :
    Lifts fun z : K × KV 4 × KM => (f.pellet u z.1 z.2.1).act temp z.2.2 := by
  let X := K × KV 4 × KM
  have x := (LiftsOn.id (U := Set.univ (α := X))).snd.fst
  have g := hf.lift_g.comp x (fun _ _ => trivial)
  have m := hf.lift_m.comp x (fun _ _ => trivial)
  have r := hu.wideGrad.lifts.comp x (fun _ _ => trivial)
  let p (z : X) := f.pellet u z.1 z.2.1
  have lm : Lifts fun z => (p z).m := LiftsOn.matrix fun i j => (m.entry i j).ofK
  have lr : Lifts fun z => (p z).r :=
    LiftsOn.pi fun i => (((LiftsOn.const _).mul LiftsOn.id.fst).mul (r.apply i)).ofK
  refine Pellet.lifts_act (LiftsOn.matrix fun i j => (g.entry i j).ofK) lm lr ?_
    (lift_det m).neg.sqrt.ofK LiftsOn.id.snd.snd _
  exact reg_lifts.comp (LiftsOn.sum (s := Finset.univ) fun i _ => (lr.apply i).mul ((lm.mulVec lr).apply i))
    (fun _ _ => trivial)

include d
theorem tube {x} (hx : lit b x) : x ∈ b.ann.tube := by
  obtain ⟨p,h,rfl⟩ := hx
  exact d.regular.toCharted.into (q := b.ann.pocket p) (d.band h)

variable [ArcTheory]

include hf hu in
theorem ideal [Factory] [TransferTheory] [FilterTheory] {η} (s : Snow b η)
    {x} (hx : lit b x) :
    f.pellet u η x = crystal b u η x := by
  have det := d.regular.cart_det (d.tube hx)
  unfold Air.pellet
  rw [hf.g hx,hf.m hx, inv_cast det, sqrt_neg_inv det]
  rw [reg_eq]
  · rfl
  · exact (abs_q d s hu hx).2

/-! ### Arc test -/

theorem cart_dust {p} (hp : b.Shutter p) :
    Hol b.ann.pocketChart (box (frost b (dust b)) p) ∧
    Set.MapsTo b.ann.pocketChart (box (frost b (dust b)) p)
      (disc (1000*b.w) (b.ann.pocketChart p)) := by
  have s : 0 < b.w ∧ 10^4*b.w < dust b ∧ 0 < b.d := by
    refine ⟨d.wp,by karith [d.roll],d.dp⟩
  have k := Spring.chart d.regular
  have sub : box (frost b (dust b)) p ⊆ disc (dust b) p :=
    fun q h => high_pi_iff.mpr fun i => (h i).mono
      (by fin_cases i <;> simp [frost] <;> karith [s])
  have w := sub.trans (disc_anti (by karith [s] : 3*b.w ≤ _))
  have y := k.hol p (d.band hp)
  refine ⟨y.mono w,fun q h => ?_⟩
  have v := (y.sub (Hol.const _)).high_sub_disc
    (fun _ hz => (k.diff _ (d.band hp) _ hz).price)
    (w h) mem_disc_self (mem_disc.mp (sub h))
  rw [sub_self,sub_zero] at v
  exact v.mono (by karith [s])

variable [ElemTheory]

theorem sqrt_arc {x} (hx : lit b x) {X : K → KV 4} (c : Arc X)
    (m : Set.MapsTo X ZoomCalc.delta (disc (1000*b.w) x))
    (l : lit b (X 0)) :
    Arc (fun t => K.sqrt (-((b.ann.gCart (X t))⁻¹).det)) := by
  have g := d.regular.cart_inv_reg
  have j := d.tube hx
  have w := m.mono_right (disc_anti (by karith [d.wp] : b.w ≤ _))
  have hol := (g.hol x j).detZ.neg
  refine (hol c w).sqrt (p := -(Fintype.card (Fin 4) * -b.w)) ?_ ?_
  · dsimp only
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact ((d.regular.cart_reg.val x j _ (w zero_mem_delta)).detZ.inv
      (d.regular.cart_det (d.tube l)).ne).neg
  intro t ht
  have v := (mem_disc.mp (m ht)).sub (mem_disc.mp (m zero_mem_delta))
  rw [sub_sub_sub_cancel_right] at v
  exact (hol.price_sub_disc (fun z hz => (g.val x j z hz).detZ.neg)
    (w ht) (w zero_mem_delta) v.price).mono (by simp; karith [d.wp])

include hu

theorem crystal_arc [Factory] [TransferTheory] [FilterTheory] {η} (s : Snow b η)
    {x} (hx : lit b x) {X : K → KV 4} (c : Arc X)
    (m : Set.MapsTo X ZoomCalc.delta (disc (1000*b.w) x))
    (l : ∀ t ∈ ZoomCalc.delta, lit b (X t))
    (temp A) :
    Arc (fun t => (crystal b u η (X t)).act temp A) := by
  let p := crystal b u η ∘ X
  have j := d.tube hx
  have w := m.mono_right (disc_anti (by karith [d.wp] : b.w ≤ _))
  have det (t) (h : t ∈ ZoomCalc.delta) := d.regular.cart_det (d.tube (l t h))
  have cv {G : K → KMat 4 4} (h : Arc G) : Arc (fun t => cm (G t)) :=
    arc_matrix_iff.mpr fun _ _ => (arc_matrix_iff.mp h _ _).ofK
  have g := cv (d.regular.cart_reg.hol x j c w)
  have u' : Arc (fun t => (p t).m) :=
    (cv (d.regular.cart_inv_reg.hol x j c w)).congr (fun t h => inv_cast (det t h))
  have r : Arc (fun t => (p t).r) :=
    arc_pi_iff.mpr (fun i => ((Arc.const _).mul ((hu.wideGrad.hol _ c m).apply i)).ofK)
  have q : Arc (fun t => qCart b u η (X t)) := r.dotZ (u'.mulVecZ r)
  have z (t) (h : t ∈ ZoomCalc.delta) := (abs_q d s hu (l t h)).1
  have v := (d.sqrt_arc hx c m (l _ zero_mem_delta)).ofK
  exact Pellet.arc_act g u' r
    (q.inv (fun t h => (z t h).price) (z _ zero_mem_delta).low)
    (v.congr fun t h => sqrt_neg_inv (det t h)) (.const _) _

include hf

theorem pellet_still [Factory] [TransferTheory] [FilterTheory] {η} (s : Snow b η)
    (temp A i j) :
    Still b (fun _ x => (f.pellet u η x).act temp A i j) where
  lifts := by
    exact ((pellet_lifts hf hu temp).entry i j).comp
      (f := fun x : KV 3 × KV 4 => (η,x.2,A))
      ((LiftsOn.const η).pair (LiftsOn.id.snd.pair (.const A))) (fun _ _ => trivial)
  clear p hp := by
    refine ⟨fun _ => rfl, ?_⟩
    intro _ z arc m
    have v := m.mono_right (d.blank_dust p)
    have c := d.cart_dust hp
    have l (t) (ht : t ∈ ZoomCalc.delta) : lit b (b.ann.pocketChart (z t)) :=
      ⟨_,d.frost_lit hp (v ht),rfl⟩
    refine (arc_matrix_iff.mp
      (d.crystal_arc hu s ⟨_,hp,rfl⟩ (c.1 arc v) (c.2.comp v) l temp A) i j).congr ?_
    intro t ht; dsimp only [Function.comp]
    rw [d.ideal hf hu s (l t ht)]

end Dawn

/-! ### Crystal under azimuth shifts -/

namespace Dawn

variable (d : Dawn a) {u : Azure} (hu : u.Valid a)
include d

open Rotate

theorem az {x} (hx : lit b x) (t z) : lit b ((Iso.az t z).pos x) := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨t,z,e⟩ := Spring.exists_wheel d.regular t z
  rw [e]
  exact ⟨_,d.peer hp (.of_slide ..), Spring.slide_chart d.regular (d.band hp) t z⟩

theorem g_az {x} (hx : lit b x) (t z) :
    b.ann.gCart ((Iso.az t z).pos x) =
      (Iso.az t z).m * b.ann.gCart x * (Iso.az t z).mᵀ := by
  have pos (t z) : (Iso.az t z).pos x = AxK.shiftT t (AxK.rot z x) := by
    rw [Iso.pos_az]; funext i; fin_cases i <;> rfl
  have r : lit b (AxK.rot z x) := by
    have h := d.az hx 0 z
    rw [pos,show AxK.shiftT 0 (AxK.rot z x) = AxK.rot z x by simp [AxK.shiftT]] at h
    exact h
  rw [pos, (d.regular.toric (d.tube r)).time, (d.regular.toric (d.tube hx)).axial,
    show (Iso.az t z).m = AxK.rotM z by ext i j; fin_cases i <;> fin_cases j <;> rfl]

variable [ArcTheory]

theorem chi_slide (p v t z) :
    difZ a.lamp.χ (slide t z p) v = difZ a.lamp.χ p v := by
  have h : HasDifZ (slide t z) p v v := by
    unfold slide; simpa using (HasDifZ.id (x := p) (v := v)).add (.const ![t,z,0,0])
  rw [← (h.comp (d.chiAt _)).difZ]
  simp only [Lamp.χ,d.field.clear.slide_eq,mul_add]
  simpa using! (d.chiAt p).difZ_add (HolAt.const (a.lamp.M*t)) v

variable [StaffTheory] [MeridianTheory]
include hu

theorem r_az {x} (hx : lit b x) (t z) :
    u.r ((Iso.az t z).pos x) = (Iso.az t z).m *ᵥ u.r x := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨t,z,e⟩ := Spring.exists_wheel d.regular t z
  rw [e, ← Spring.slide_chart d.regular (d.band hp)]
  let w := wheel b.ann t z
  have k : JC b (slide t z p) = w.m * JC b p := by
    rw [d.jc_eq,d.jc_eq, ((StaffTheory.line d.regular).bars (d.band hp)).slide,
      ← Spring.wheel_m (t := t),← mul_smul_comm]
  have hq := d.peer hp (.of_slide t z)
  have un := isUnit_iff_ne_zero.mpr (d.jac_good (d.band hq)).1
  funext i
  let v := (JC b (slide t z p))⁻¹ *ᵥ Pi.single i (1 : K)
  have y : JC b (slide t z p) *ᵥ v = Pi.single i 1 := by
    unfold v
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ un,Matrix.one_mulVec]
  have m := d.chi_slide p v t z
  rw [d.pure_grad hq hu,d.pure_grad hp hu,y,dotProduct_single_one] at m

  have y' : JC b p *ᵥ v = w.mᵀ *ᵥ Pi.single i 1 := by
    clear_value v
    rw [← y,k,Matrix.mulVec_mulVec,← mul_assoc,w.orth,one_mul]
  rw [m,y',Matrix.mulVec_single_one,dotProduct_comm]
  rfl

end Dawn

namespace Dawn
open Rotate

omit [Request] [Design] [Forecast] in
theorem tensor_map (φ : Rotate.Map) (A : KMat 4 4) :
    cm (φ.iso.m * A * φ.iso.mᵀ) = φ.mat (cm A) := by
  rw [φ.mat_apply,
    show (cm A).map φ.scalar = cm A from Matrix.ext fun _ _ => φ.scalar_ofK _]
  let i : KMat 4 4 →+* KM := (algebraMap K KC).mapMatrix
  change i _ = _
  rw [map_mul,map_mul]
  rfl

omit [Request] [Design] [Forecast] in
theorem vv_rotate (φ : Rotate.Map) (r : KV 4) :
    Matrix.vecMulVec (cv (φ.iso.m *ᵥ r)) (cv (φ.iso.m *ᵥ r)) =
      φ.mat (Matrix.vecMulVec (cv r) (cv r)) := by
  have e (s : KV 4) : Matrix.vecMulVec (cv s) (cv s) = cm (Matrix.vecMulVec s s) :=
    Matrix.ext fun _ _ => (KC.ofK_mul _ _).symm
  rw [e,e,← tensor_map,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose]

variable [ArcTheory] [StaffTheory] [MeridianTheory]
variable (d : Dawn a) {u : Azure} (hu : u.Valid a)
include d hu

theorem rotate {x} (hx : lit b x) (φ : Rotate.Map) {t z} (w : φ.iso = .az t z)
    {η η'} (e : η' = η ∨ η' = -η) :
    (crystal b u η x).Rot φ (crystal b u η' (φ.iso.pos x)) := by
  let y := φ.iso.pos x
  let p := crystal b u η x
  let q := crystal b u η' y
  have r : u.r y = φ.iso.m *ᵥ u.r x := by unfold y; rw [w, d.r_az hu hx]
  have g : b.ann.gCart y = φ.iso.m * b.ann.gCart x * φ.iso.mᵀ := by
    unfold y; rw [w, d.g_az hx]
  have dx := d.regular.cart_det (d.tube hx)
  have s : q.g = φ.mat p.g := by
    change cm (b.ann.gCart y) = _
    rw [g,tensor_map]
    rfl
  have m : q.m = φ.mat p.m := by
    have k : p.g.det ≠ 0 := by
      change (cm _).det ≠ 0; rw [det_cast]
      simpa using dx.ne
    change q.g⁻¹ = φ.mat p.g⁻¹
    apply Matrix.inv_eq_left_inv
    rw [s,← map_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr k),map_one]
  have h : q.H = φ.mat p.H := by
    change Matrix.vecMulVec (cv (Sheet.rad η' • u.r y)) (cv (Sheet.rad η' • u.r y)) = _
    rw [r, ← Matrix.mulVec_smul,vv_rotate]
    rcases e with rfl|rfl
    · rfl
    · apply congrArg
      ext i j : 1
      change _ = Matrix.vecMulVec (cv (Sheet.rad η • u.r x)) (cv (Sheet.rad η • u.r x)) i j
      simp [Sheet.rad,Matrix.vecMulVec,cv]
  refine ⟨s,m,h,?_,?_⟩
  · change (SW.sq q.m q.r)⁻¹ = φ.scalar (SW.sq p.m p.r)⁻¹
    rw [map_inv₀,← q.trace,← p.trace,m,h,Pellet.Rot.trace_map,map_mul]
  · have dy : (b.ann.gCart y).det = (b.ann.gCart x).det := by
      rw [g,Matrix.det_mul,Matrix.det_mul,mul_right_comm, ← Matrix.det_mul,φ.iso.orth',
        Matrix.det_one,one_mul]
    change (Raw.vol (gc b) y)⁻¹ = φ.scalar (Raw.vol (gc b) x)⁻¹
    rw [map_inv₀,Raw.vol,Raw.vol,gc,gc,det_cast,det_cast,dy, ← KC.ofK_neg,
      KC.sqrt_ofK (neg_pos.mpr dx),φ.scalar_ofK]

end Dawn

end
end

/-!
## Icefield

Assemble the pure pulse windows and local response. For ADS dann.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Place
open scoped Matrix

open Geo

variable [Request] [Design] [Forecast] [Zoom]

open Axis Weather.Sheet Place.Sheet Pane G.Lyre

variable [Size]

variable {b : Book}

namespace Icefield

def read (b : Book) (k : Clock (Reed b)) : K :=
  k (G.dial b.page (.inr none))

@[simp]
theorem read_hail (b : Book) (η) : read b (hail b η) = η := Pi.single_eq_same _ _

def plan (a : Atlas b) : Plan (Reed b) where
  Λ := {(b.lam : KC)}
  range := {k | ∃ η, Snow b η ∧ k = hail b η}
  face _ := {X | lit b X}
  windows k := {w | ∃ g, (plate a g).Ink ∧ w = window a g (read b k)}
  extra _ := True

variable (f : Air) (u : Azure)

def kernel (b : Book) (f : Air) (u : Azure) (temp : Bool) : Kernel (Reed b) :=
  fun k y x => (f.pellet u (read b k) x).act temp (y x)

def dock (a : Atlas b) (f : Air) (u : Azure) : Dock (Reed b) where
  plan := plan a
  horn := ⟨kernel b f u false,kernel b f u true⟩
  buzz
    | .full => 0
    | .wall => 0
    | .mac _ => fun _ => id

theorem point (temp k x) (g h : MF) (e : g x = h x) :
    kernel b f u temp k g x = kernel b f u temp k h x :=
  congrArg _ e

theorem nylon {a : Atlas b} (hf : f.Valid b) (hu : u.Valid a) (temp) :
    Nylon (kernel b f u temp) where
  linear k _ := {
    map_add g h := funext fun x =>
      ((f.pellet u (read b k) x).linear temp).map_add (g x) (h x)
    map_smul c g := funext fun x =>
      ((f.pellet u (read b k) x).linear temp).map_smul c (g x) }
  lifts := by
    intro g hg
    exact (Dawn.pellet_lifts hf hu temp).comp
      (f := fun z : Clock (Reed b) × KV 4 => (read b z.1,z.2,g z.1 z.2))
      ((LiftsOn.id.fst.apply (G.dial b.page (.inr none))).pair
        (LiftsOn.id.snd.pair hg)) (fun _ _ => trivial)
  joint := by
    intro X R _ g hg
    exact (Dawn.pellet_lifts hf hu temp).comp
      (f := fun z : Clock (Reed b) × X × KV 4 => (read b z.1,z.2.2,g z.1 z.2))
      ((LiftsOn.id.fst.apply (G.dial b.page (.inr none))).pair
        (LiftsOn.id.snd.snd.pair hg)) (fun _ _ => trivial)

variable (a : Atlas b)

theorem respects (temp k) {y : MF} (h : (plan a).OnFace k y) :
    (plan a).OnFace k (kernel b f u temp k y) := by
  intro x hx
  obtain ⟨r,g⟩ := h x hx
  refine ⟨r, ?_⟩
  intro z hz
  show kernel b f u temp k y z = 0
  rw [kernel, show y z = 0 from g hz, (Pellet.linear _ _).map_zero]

theorem has (k) : (plan a).Has k ↔ ∃ η, Snow b η ∧ k = hail b η := by
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  obtain ⟨η,s,rfl⟩ := h
  rw [cartInt_pi]
  intro j
  rw [cartInt_k,hail,Pi.single_apply]
  split
  · exact s.1
  · exact IntK.zero

theorem dc : 0 ∉ (plan a).range := by
  rintro ⟨η,s,e⟩
  exact s.2.1 (by rw [← read_hail b η,← e]; rfl)

theorem bounded : Clock.Bounded (plan a).range := by
  use -b.band
  rintro _ ⟨η,s,rfl⟩ _ j
  rw [hail,Pi.single_apply]
  split
  · exact s.2.2
  · exact Price.zero

theorem twin (k w) (h : w ∈ (plan a).windows (-k)) :
    ∃ v ∈ (plan a).windows k, w.S = v.S ∧ w.chart = v.chart ∧
      ∀ z ∈ w.S, w.v z = star (v.v z) := by
  obtain ⟨g,i,rfl⟩ := h
  refine ⟨_,⟨g,i,rfl⟩,rfl,rfl,fun z _ => ?_⟩
  funext j
  exact (KC.conj_ofK _).symm

theorem buzz_point (r k x) (g h : MF) (e : g x = h x) :
    (dock a f u).buzz r k g x = (dock a f u).buzz r k h x := by
  cases r <;> first | rfl | exact e

theorem nylon_zero : Nylon (0 : Kernel (Reed b)) where
  linear _ _ := (0 : MF →ₗ[KC] MF).isLinear
  lifts _ := .const _
  joint _ := .const _

theorem buzz_nylon (r) : Nylon ((dock a f u).buzz r) := by
  cases r
  · exact nylon_zero
  · exact nylon_zero
  · exact { linear := fun _ _ => LinearMap.id.isLinear, lifts := fun h => h, joint := fun h => h }

variable {a f u}

variable [ArcTheory] [TransferTheory] [FilterTheory] [Factory] (d : Dawn a)
include d

theorem flake {η} (s : Snow b η) (w) (h : w ∈ (plan a).windows (hail b η)) :
    Flake a η w := by
  obtain ⟨_,i,rfl⟩ := h
  rw [read_hail]
  exact Sheet.flake d i s

theorem solid [ClockTheory] {U} (hu : Windows b U) :
    (dock a f u).Solid U (10000*b.d) b.band where
  cost := by karith [d.dp]
  gain := (charges d).1
  entropy _ _ := (hail_weight (fun _ h _ => h.1.2)).mono (by karith [charges d])
  checks := by
    rintro k ⟨_,η,s,rfl⟩ w ⟨_,i,rfl⟩
    rw [read_hail]
    exact ⟨bounds d i s, le_rfl, wide d i.lit hu η, fun n => by cases n⟩
  tracks := by
    rintro y _ _ _ _ _ ⟨_,_,rfl⟩ _ _
    exact ⟨fun n => (by cases n),fun n => by cases n⟩

variable (hf : f.Valid b) (hu : u.Valid a)
include hf hu

theorem answers {k} (s : Snow b (read b k)) (y z : MF) {g} (i : (plate a g).Ink) :
    let w := window a g (read b k)
    w.Answers y z (kernel b f u false k y - kernel b f u true k z) := by
  intro w
  refine ⟨?_,fun n => (by cases n),fun n => by cases n⟩
  intro _ q h
  have v := (ticket d i s).intrinsic rfl _ h rfl _ (Sheet.pull d i s hu h)
  let b0 := Dawn.crystal b u (read b k) (w.chart q)
  have c : w.slice y q = w.Y (fun X => b0.act false (y X)) q := v.2.2.1 y
  have t : w.principal z q = w.Y (fun X => b0.act true (z X)) q := v.2.2.2 z
  have act (temp) (g) : w.Y (kernel b f u temp k g) q = w.Y (fun X => b0.act temp (g X)) q := by
    have l : lit b (w.chart q) := ⟨_,h.2,rfl⟩
    simp only [Window.Y,Window.metric,kernel,d.ideal hf hu s l,b0]
  rw [w.lin_Y.map_sub,Pi.sub_apply,act,act,show w.taper q = 1 from rfl,
    one_smul,Window.algebraic,c,t]

variable [ClockTheory]

omit [ArcTheory] [TransferTheory] [FilterTheory] [Factory] d in
theorem safe_temp (temp) : (plan a).Safe (kernel b f u temp) :=
  let n := nylon f u hf hu temp
  ⟨n.linear, fun h => n.lifts (ClockTheory.lifts_mode_seq h.lifts)⟩

theorem calibrated : (plan a).Calibrated (dock a f u).horn where
  nonempty := Set.singleton_nonempty _
  bounded := bounded a
  good := by
    rintro _ ⟨_,_,s,rfl⟩ _ ⟨_,i,rfl⟩
    rw [read_hail]
    exact (ticket d i s).good
  cover _ _ _ hx :=
    let ⟨g,i,v⟩ := cover d hx
    ⟨_,⟨g,i,rfl⟩,v⟩
  C_safe := safe_temp hf hu false
  T_safe := safe_temp hf hu true
  respects _ _ _ h _ := ⟨respects f u a false _ h,respects f u a true _ h⟩
  answers := by
    rintro _ ⟨_,_,s,rfl⟩ y z _ _ _ _ _ ⟨_,i,rfl⟩
    exact answers d hf hu (by rwa [read_hail]) y z i
  extra_zero := trivial
  extra_sub _ _ := trivial

theorem safe [GraftTheory] : (dock a f u).Safe where
  calibrated := calibrated d hf hu
  dc := dc a
  extra_sub _ _ := trivial
  extra_smul _ _ _ := trivial
  extra_void _ _ := trivial
  C := nylon f u hf hu false
  T := nylon f u hf hu true
  buzz := buzz_nylon f u a
  paths_C := GraftTheory.path_local (nylon f u hf hu false) (fun k _ => point f u false k)
  paths_T := GraftTheory.path_local (nylon f u hf hu true) (fun k _ => point f u true k)
  paths_buzz r := GraftTheory.path_local (buzz_nylon f u a r) (fun k _ => buzz_point f u a r k)
  full := rfl
  local_eq r k _ := buzz_point f u a r k
  resolution r k _ w _ z _ := by
    have h : w.Y 0 z = 0 := congrFun w.lin_Y.map_zero z
    cases r
    · exact Or.inl fun _ => h
    · exact Or.inl fun _ => h
    · exact Or.inr (Or.inr fun _ => rfl)

variable [StaffTheory] [MeridianTheory] [ElemTheory]

omit [ClockTheory] in
theorem crystal (temp) : Crystal (kernel b f u temp) where
  point := point _ _ _
  still _ s A i j := by
    simp only [kernel,read_hail]
    exact d.pellet_still hf hu s temp A i j
  rotate X hx η s φ t z e η' ep A := by
    have s' : Snow b η' := by
      rcases ep with rfl|rfl
      · exact s
      · exact ⟨s.1.neg,neg_ne_zero.mpr s.2.1,s.2.2.neg⟩
    have k : lit b (φ.iso.pos X) := by rw [e]; exact d.az hx _ _
    rw [kernel,kernel,read_hail,read_hail,d.ideal hf hu s' k,d.ideal hf hu s hx]
    exact (d.rotate hu hx φ e ep).act_map temp A

theorem ice [GraftTheory] : Ice a (dock a f u) where
  safe := safe d hf hu
  lambda := rfl
  has := has a
  face _ := rfl
  extra _ := trivial
  window _ := flake d
  C := crystal d hf hu false
  T := crystal d hf hu true
  wall := rfl
  mac _ _ _ := rfl
  twin k _ := twin a k
  solid _ := solid d

omit hf in
theorem exists_ice [GraftTheory] [Locate] : ∃ dock, Ice a dock :=
  let ⟨_,h⟩ := d.air
  ⟨_,ice d h hu⟩

end Icefield

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather
