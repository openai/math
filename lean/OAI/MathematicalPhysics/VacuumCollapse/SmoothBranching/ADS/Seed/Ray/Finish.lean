module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray.Voyage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIRay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Matching phase at peel

Matching and final assembly.

On the peel set the trajectory up to the current label uses
only K. Thus we obtain a common `patch`, an Eulerian phase slip
with cheap high derivatives despite the losses later on the ray.
Compute its size by the rate of the linearized comparison phase
on the actual ray, via a phase-space test state on the ring in
the actual K geometry (`Line.key`). The quadratic error there
comes from the ring-speed hypothesis, and we extend to nearby
states by a differential identity. Translate label estimates to
the peel set and show coverage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealLinear Ultra.Grow VRing

open _root_.Set _root_.Filter _root_.Matrix Hamilton
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

open Ultra Ultra.March Billing

/-!
## A common, gently varying phase slip
-/

section

open Tube (transverse)
open Chamber (psi)

attribute [local irreducible] mast mainsail land read listen Sail.run Sail.aim Sail.nav
attribute [local irreducible] Lens.back Lens.chart vector path hit

lemma hit_congr {a b : ℝ} {x : State} {g f : Form} (r : Flight f a x b)
    (e : ∀ u ∈ uIcc a b, g =ᶠ[𝓝 (hit f a (u,x))] f) :
    hit g a (b,x) = hit f a (b,x) := by
  unfold hit at *
  apply congrArg site
  refine (of_solution ((dynamics f).flow_self a x)
    (fun u hu => sound_congr (r.along u hu) (e u hu)) ?_).2
  intro u hu
  change HasDerivAt _ (vector g (reach f a (u,x))) u
  rw [vector_congr (e u hu)]
  exact (r.first hu).deriv_flow

lemma Cabin.agree [SlabAPI] {D : Deck} {q : V 4} (h : Cabin D q) (hD : D.Good)
    {g f : Form} (e : g =ᶠ[𝓝 (land D q)] f) :
    listen D g =ᶠ[𝓝 q] mast D f := by
  filter_upwards [(h.1.1.land_cd hD).continuousAt.eventually e,
    (isOpen_cabin hD).eventually_mem h] with y e k
  rw [mast_eq (Cabin.top k),listen,listen,e]

lemma label_mono {x y} (hx : -4 < x) (e : x ≤ y) : label x ≤ label y :=
  sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by rlinear [hx])
    (by rlinear [e])) _

lemma label_neg {x} (h : label x < 0) : x < 0 := by
  by_contra! e
  exact (label_mono (by norm_num) e).not_gt (by simpa [show label 0 = 0 by norm_num [label]])

lemma psi_loop (p q : V 4) (k : ℤ) (a : ℝ) :
    psi a (nativePolar (p + loop k)) - (q + loop k) 1 =
    psi a (nativePolar p) - q 1 := by vring

variable [Request] [Design] [Scene] (c : Line)

/-- Open peel regime. -/
def Low [UIdx] (q : V 4) := -4 < q 0 ∧ label (q 0) < -0.00002 * nick

lemma Low.hood [UIdx] {q} (h : Low q) : ∀ᶠ y in 𝓝 q, Low y := by
  have k : ContinuousAt label (q 0) :=
    continuousAt_const.sub (continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (ne_of_gt (by rlinear [h.1])))
  exact (continuous_apply 0).continuousAt.eventually
    ((lt_mem_nhds h.1).and (k.eventually (gt_mem_nhds h.2)))

lemma Low.neg [UIdx] {q} (l : Low q) : q 0 < 0 := by
  have p : 0 < nick := Real.rpow_pos_of_pos h_pos _
  exact label_neg (by rlinear [l.2,p])

namespace Line

def window [UIdx] := {q ∈ c.lens.bay | Low q}

def native [UIdx] := c.D.fromNative c.k.g
def basecoat [UIdx] := listen c.D c.native

def bare [UIdx] (s : Bool) := (c.base s).set c.basecoat (c.spin s)

def error [UIdx] (s : Bool) (q : V 4) :=
  psi (c.spin s) (nativePolar ((c.bare s).aim q)) - q 1

def patch [UIdx] (s : Bool) :=
  c.error s ∘ Function.invFunOn ((c.bare s).nav c.D) c.window

end Line

attribute [local irreducible] Line.basecoat

namespace Voyage

variable {c} (Vg : Voyage c) (s : Bool)

structure Shared [UIdx] : Prop where
  fit : c.lens.Fit (Vg.sail s)
  aim {q} : q ∈ c.window → (c.bare s).aim q = (Vg.sail s).aim q

lemma shared [SlabAPI] [Seeley.Theory] : Ev (Vg.Shared s) := by
  filter_upwards [Vg.agrees,Vg.fit s] with _ e fit
  refine ⟨fit,?_⟩
  intro q hq
  have w := (fit.bright hq.1).flying.flight
  -- The entire trajectory agrees.
  unfold Sail.aim
  change hit c.basecoat (Vg.sail s).a (q 0,(Vg.sail s).start q) = _
  refine hit_congr w (fun u hu => ?_)
  rw [← aim_shift]
  change u ∈ uIcc c.a (q 0) at hu
  rw [uIcc_of_le hq.1.1.1] at hu
  have n : u < 0 := hu.2.trans_lt hq.2.neg
  have k := fit.cabin (shift_berth hq.1 (u:=u) ⟨hu.1,n.le.trans c.beacon.zero.2⟩)
    (n.trans c.pos).le
  rw [Line.basecoat]
  apply k.agree c.good
  refine (e _ k.slab ?_ k.2.2.le).symm
  rw [k.1.1.phase c.good,Sail.aim_time]
  have v : -4 < c.a := by rlinear (expand := [Line.a, Line.U, launch]) [c.beacon.small]
  exact (label_mono (v.trans_le hu.1) hu.2).trans hq.2.2.le

namespace Shared

variable {Vg s} [UIdx] {p q : V 4} (d : Vg.Shared s)
include d

lemma nav (hq : q ∈ c.window) :
    (c.bare s).nav c.D q = (Vg.sail s).nav c.D q := by
  simp only [Sail.nav,Function.comp_apply,d.aim hq]

lemma unique (hp : p ∈ c.window) (hq : q ∈ c.window)
    (e : (c.bare s).nav c.D p = (c.bare s).nav c.D q) :
    c.error s p = c.error s q := by
  rw [d.nav hp,d.nav hq,Sail.nav] at e
  obtain ⟨k,t⟩ := (d.fit.bright hq.1).room.1.land_unique c.good (d.fit.bright hp.1).room.1 e.symm
  have v : p = q + loop k :=
    d.fit.single hp.1 ((berth_loop ..).mpr hq.1)
      (by rw [Sail.aim_loop d.fit.repeats,t])
  rw [Line.error,Line.error,d.aim hp,d.aim hq,t,v,psi_loop]

lemma patch (hq : q ∈ c.window) : c.patch s ((c.bare s).nav c.D q) = c.error s q := by
  have w := Function.invFunOn_pos (f:=(c.bare s).nav c.D) ⟨q,hq,rfl⟩
  exact d.unique w.1 hq w.2

end Shared
end Voyage

/-! ### K estimates in the port cabin -/

variable [SlabAPI]

section

omit [Request] [Design] [Scene]

variable {D : Deck} (hD : D.Good) {x : V 4} (e : D.omg x ≠ 0)
include e hD

lemma cd_fromNative {f : Form} (g : ContDiffAt ℝ ∞ f (D.native x)) :
    ContDiffAt ℝ ∞ (D.fromNative f) x :=
  let n := (hD.geometry.native e).cd
  (hD.geometry.cd_defining.contDiffAt.pow 2).smul
    ((g.comp x n).pull (n.jacmat (by decide)))

lemma jet_fromNative {f : Hy Form} {b : Budget} {R : Hy ℝ} {p : Hy (V 4)} (n : p ≈≫ x)
    (h : AllJetAt b R f (D.native p)) :
    AllJetAt b R (D.fromNative f) p := by
  have c := (hD.geometry.native e).cd
  have g := (AllJetAt.of_near c n).comp_left h
  have j := c.jacmat (by decide : ∞+1 ≤ (∞:ℕ∞ω))
  have r : AllJetAt b R (Coord.pullback D.native f) p :=
    fun k => jet_pull (g k) (AllJetAt.of_near j n k)
  simpa only [one_mul] using!
    (AllJetAt.of_near (hD.geometry.cd_defining.contDiffAt.pow 2) n).smul r

end

namespace Cabin

omit [Request] [Design] [Scene]

variable {D : Deck} {q : V 4} (h : Cabin D q) (hD : D.Good)
include h

omit [SlabAPI] in
lemma rad_pos : 0 < q 2 := by rlinear [h.2.1]

include hD

lemma omg_pos : 0 < D.omg (land D q) := by
  rw [h.1.1.omg hD]
  exact mul_pos (h.1.1.domain hD).1 h.rad_pos

lemma chamber (u : q 0 < 2) : Chamber.Here D.δ (D.native (land D q)) := by
  obtain ⟨v,p⟩ := native_polar hD h.1.1 h.rad_pos
  have r : Chamber.Here D.δ (Ax.polar (nativePolar q)) := by
    unfold Chamber.Here
    rw [show rad (sp (Ax.polar (nativePolar q))) = (q 2)⁻¹ from Ax.srad_polar v]
    change _ < (q 2)⁻¹ ∧ |q 0 + (q 2)⁻¹ - (q 2)⁻¹| < 2
    have a : (0.4:ℝ)⁻¹ < (q 2)⁻¹ := (inv_lt_inv₀ (by norm_num) h.rad_pos).mpr h.2.1.2
    norm_num at a
    rlinear [a,hD.delta,u,h.1.1.1]
  rwa [p]

lemma schw : listen D (D.fromNative Align.schw) q = model 1 0 q := by
  rw [← h.1.1.listen_vaidya hD,listen,listen,
    hD.geometry.model.schwarzschild (h.1.1.domain hD) (h.omg_pos hD)]

lemma schw_diff (g : Form) :
    listen D (D.fromNative g) q - model 1 0 q =
    listen D (D.fromNative (g - Align.schw)) q := by
  rw [← h.schw hD]
  simp only [listen,Deck.fromNative,Coord.pullback,Pi.sub_apply,sub_pull,smul_sub]

end Cabin

structure Cheap (g : Hy Form) (p : Hy (V 4)) : Prop where
  sym : Ev ((g p).IsSymm)
  cd : Ev (ContDiffAt ℝ ∞ g p)
  jet : AllJetAt loss h (g - model 1 0) p

lemma Line.cheap {q : V 4} (b : Cabin c.D q) (u : q 0 < 2) {p : Hy (V 4)} (n : p ≈≫ q) :
    Cheap c.basecoat p := by
  have m := n.map_nhds (b.1.1.land_cd c.good).continuousAt
  have e := (b.omg_pos c.good).ne'
  have f := whole (m.map_nhds (c.good.geometry.native e).cd.continuousAt)
  have y := n.open (isOpen_cabin c.good) b
  have g := (y.and ((n.apply 0).ev_lt (Near.const _) u)).mono fun v =>
    Cabin.chamber v.1 c.good v.2
  have vac := c.kGood.native _ g f
  unfold Line.basecoat Line.native
  constructor
  · filter_upwards [vac] with _ v
    unfold listen Deck.fromNative Coord.pullback
    exact ((((v.lorentz.isSymm.pull _).smul _).pull _).smul _)
  · exact (vac.and y).mono fun z => z.2.1.1.listen_cd c.good (cd_fromNative c.good
      (Cabin.omg_pos z.2 c.good).ne' z.1.cd)
  · intro k
    refine (jet_listen b.1.1 c.good n (jet_fromNative c.good e m
      (c.kGood.native_approx _ g f) k)).congr ?_
    filter_upwards [y] with _ v
    filter_upwards [(isOpen_cabin c.good).eventually_mem v] with _ w
    exact Cabin.schw_diff w c.good _

omit [Request] [Design] [Scene] [SlabAPI] in
lemma cd_unit (q : V 4) (k : ℕ∞ω) : ContDiffAt ℝ k (model 1 0) q :=
  cd_model contDiffAt_const contDiffAt_const contDiffAt_id

omit [SlabAPI] in
lemma Cheap.near {g : Hy Form} {p : Hy (V 4)} (k : Cheap g p)
    {q : V 4} (n : p ≈≫ q) (j : ℕ) : NearJet j g (model 1 0) p q :=
  .of_jnorm_sub n (k.cd.mono fun d =>
    d.of_le (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤)))
    (cd_unit ..) (near_zero_iff.mpr (by ugrow [fee,(k.jet j).bound]))

namespace Line

variable (s : Bool)

lemma k_source {q : V 4} (b : Cabin c.D q) (t : q 0 ≤ 0)
    (d : ContDiffAt ℝ ∞ (mainsail c.D c.b) q) :
    Source 1 c.basecoat (mainsail c.D c.b) q := by
  intro p n
  have k := c.cheap b (by rlinear [t]) n
  have cheap (j : ℕ) := k.near n j
  refine ⟨.of_forall le_rfl,⟨n,d.of_le (by decide),(cheap 100).cd,?_⟩,
    .of_all (fun j => ⟨(cheap j).cd,Budget.bound_base.mpr (scalar (cheap j).jnorm)⟩)
      (by ugrow []),k.cd⟩
  intro j hj
  -- At u=0 all jets agree by continuity.
  let r : Hy (V 4) := tx (q 0 - nick) (sp q)
  have nr : r ≈≫ q := by
    simpa [tx_sp] using! near_tx ((Near.const (q 0)).sub (near_zero_iff.mpr nick_small))
      (Near.const (sp q))
  have a : (j:ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤)
  have e := near_eq (nr.map_nhds (d.continuousAt_iteratedFDeriv a))
    (nr.map_nhds ((cd_unit ..).continuousAt_iteratedFDeriv a))
    (by
      filter_upwards [nr.open (isOpen_cabin c.good) b] with _ br
      exact ((c.beacon.before br (sub_neg.mpr (t.trans_lt
        (Real.rpow_pos_of_pos h_pos _)))).iteratedFDeriv ℝ _).self_of_nhds)
  rw [e]
  exact (cheap 100).tendsJet.iter j hj

lemma bare_shimmer (z : ℝ) : Shimmer 1 (c.bare s) (c.base s) (post 0 z) := by
  have v := c.beacon.zero
  refine shimmer (c.beacon.lights s _ _ v).flying (c.spin_limit s) (fun u hu => ?_)
  have r : u ∈ Icc c.a 0 := (uIcc_of_le v.1) ▸ hu
  rw [post_shift]
  have l := c.beacon.lights s u z ⟨r.1,r.2.trans v.2⟩
  refine c.k_source (l.cabin (r.2.trans c.pos.le)) (by rw [Sail.aim_time]; exact r.2) ?_
  rw [Sail.aim_site]
  exact l.flying.ok.cd

end Line

section

omit [Request] [Design] [Scene] [SlabAPI]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : V 4} {p : Hy (V 4)}

lemma cd_descend {f : V 4 → V 4} {g : V 4 → F} (h : ContDiffAt ℝ ∞ f x)
    (d : (fderiv ℝ f x).IsInvertible) (k : ContDiffAt ℝ ∞ (g ∘ f) x) :
    ContDiffAt ℝ ∞ g (f x) := by
  obtain ⟨_,r,t,_,l,_,e⟩ :=
    (h.tendsCAt (l:=pure ())).exists_inverse (by decide) d
  have c : ContDiffAt ℝ ∞ (g ∘ f) (r (f x)) := by rwa [l.self_of_nhds]
  refine (c.comp (f x) t.contDiffAt).congr_of_eventuallyEq ?_
  exact e.mono fun y he => (congrArg g he).symm

lemma Light.gentle {f : Hy (V 4 → F)} {f₀ : V 4 → F} (l : Light 1 f f₀ x) (n : p ≈≫ x) :
    AllJetAt .base 1 f p :=
  fun k => by simpa using (l.zoom n k).jet (.of_forall le_rfl)

lemma Light.descend {f : Hy (V 4 → V 4)} {f₀ : V 4 → V 4} (l : Light 1 f f₀ x)
    (d : (fderiv ℝ f₀ x).IsInvertible) (n : p ≈≫ x)
    {g : Hy (V 4 → F)} (k : AllJetAt .base 1 (g ∘ f) p) :
    AllJetAt .base 1 g (f p) := by
  obtain ⟨r,_,i,_⟩ := l.inverse d
  have m := l.near n
  have j : AllJetAt .base 1 (g ∘ f) (r (f p)) := k.congr_point ((i.left n).mono fun e => e.symm)
  refine ((i.light.gentle m).comp_left j).congr ?_
  exact (halo_up (fun y => f (r y)=y) (fun _ h => i.right h) m).mono fun e =>
    e.mono fun y he => (congrArg g he).symm

end

namespace Line

omit [SlabAPI] in
lemma bay_ring (z : ℝ) : c.lens.bay ∈ 𝓝 (post 0 z) := by
  have u : span c.U ∈ 𝓝 (post 0 z 0) :=
    Icc_mem_nhds c.beacon.negative (by change 0 < uEnd; norm_num [uEnd])
  filter_upwards [(continuous_apply 0).continuousAt.preimage_mem_nhds u,
    transverse_cd.continuous.norm.continuousAt.eventually
      (gt_mem_nhds (by dsimp only; rw [post_trans,norm_zero]; exact c.lens.pos))]
    with q hq h using ⟨hq,h.le⟩

variable (s : Bool) (z : ℝ)
local notation "S" => c.bare s
local notation "F₀" => c.base s
local notation "N" => Sail.nav (c.bare s) c.D

omit [SlabAPI] in
lemma base_bright : (F₀).Bright c.D (post 0 z) :=
  (c.beacon.lights s _ _ c.beacon.zero).toBright

lemma base_inv : (fderiv ℝ ((F₀).nav c.D) (post 0 z)).IsInvertible :=
  invert_deriv ((c.base_bright s z).det_nav c.good)

lemma bare_nav : Light 1 N ((F₀).nav c.D) (post 0 z) :=
  (c.bare_shimmer s z).nav c.good (c.base_bright s z).room.1

variable {z} {p : Hy (V 4)} (n : p ≈≫ post 0 z)
include n

lemma bare_bright : Ev ((S).Bright c.D p) :=
  (c.bare_shimmer s z).bright c.good (c.base_bright s z) n

lemma bare_aim : (S).aim p ≈≫ axis 0 z (1/3) := by
  rw [← c.beacon.ring_zero s z]
  exact (c.bare_shimmer s z).aim.near n

lemma bare_cabin : Ev (Cabin c.D ((S).aim p)) :=
  (c.bare_aim s n).open (isOpen_cabin c.good) (ring_cabin c.good z)

omit n [Request] [Design] [Scene] [SlabAPI] in
lemma cd_psi : ContDiff ℝ ∞ (fun x : ℝ × V 4 => psi x.1 x.2) := by
  unfold psi; fun_prop

lemma cheap_error :
    Ev (ContDiffAt ℝ ∞ (c.error s) p) ∧ AllJetAt .base 1 (c.error s) p := by
  constructor
  · filter_upwards [c.bare_bright s n,c.bare_cabin s n] with _ b k
    exact (cd_psi.contDiffAt.comp p (contDiffAt_const.prodMk
      ((cd_nativePolar k.rad_pos.ne').comp p b.flying.cd))).sub
      (contDiffAt_pi.mp contDiffAt_id 1)
  · have v := (c.bare_shimmer s z).aim.post (cd_nativePolar (by
      change ((ship c.D c.b s).aim _ 2) ≠ 0
      rw [c.beacon.ring_zero]; change (1:ℝ)/3 ≠ 0; norm_num))
    have i : Light 1 (fun x : V 4 => x 1) _ (post 0 z) := .fixed (by fun_prop)
    exact ((((Light.const (c.spin_limit s)).prodMk v).post cd_psi.contDiffAt).gentle n).sub
      (i.gentle n)

omit [SlabAPI] in
lemma hood (u : Ev (Low p)) : Ev (c.window ∈ 𝓝 p) := by
  filter_upwards [n.ev (eventually_eventually_nhds.mpr (c.bay_ring z)),u]
    with _ b l using b.and l.hood

omit n in
lemma hits {x : Hy (V 4)} (hx : x ≈≫ land c.D (axis 0 z (1/3)))
    (e : Ev (c.D.phase x < -0.00002 * nick)) :
    ∃ p : Hy (V 4), p ≈≫ post 0 z ∧ Ev (p ∈ c.window ∧ N p = x) := by
  obtain ⟨r,_,i,_⟩ := (c.bare_nav s z).inverse (c.base_inv s z)
  have y : x ≈≫ (F₀).nav c.D (post 0 z) := by
    rw [← c.beacon.ring_zero s z] at hx
    rw [Sail.nav]; exact hx
  have n := i.near y
  refine ⟨_,n,?_⟩
  filter_upwards [n.mem (c.bay_ring z),i.right y,c.bare_cabin s n,e] with _ b h k g
  have v := k.1.1
  have w := v.1.1
  rw [← h,Sail.nav,Function.comp_apply,v.phase c.good,Sail.aim_time] at g
  rw [Sail.aim_time] at w
  exact ⟨⟨b,by rlinear [w],g⟩,h⟩

end Line

lemma Voyage.cheap_patch [Seeley.Theory] {c} (Vg : Voyage c) (s : Bool)
    {z : ℝ} {p : Hy (V 4)} (n : p ≈≫ post 0 z) (u : Ev (Low p)) :
    Ev (ContDiffAt ℝ ∞ (c.patch s) ((c.bare s).nav c.D p)) ∧
    AllJetAt .base 1 (c.patch s) ((c.bare s).nav c.D p) := by
  have e : Ev (c.patch s ∘ (c.bare s).nav c.D =ᶠ[𝓝 p] c.error s) := by
    filter_upwards [Vg.shared s,c.hood n u] with _ h w
    filter_upwards [w] with q hq using h.patch hq
  obtain ⟨d,k⟩ := c.cheap_error s n
  refine ⟨?_,(c.bare_nav s z).descend (c.base_inv s z) n (k.congr e)⟩
  filter_upwards [d,e,c.bare_bright s n] with _ d e b
  exact cd_descend (b.cd_nav c.good) (invert_deriv (b.det_nav c.good))
    (d.congr_of_eventuallyEq e)

end

/-!
## Accuracy of the phase
-/

section

open Tube (transverse)

attribute [local irreducible] land listen model Sail.run Sail.aim Sail.nav
attribute [local irreducible] vector hit path Line.basecoat

lemma cd_tune (σ : ℝ) : ContDiff ℝ ∞ (tune σ) :=
  vec3_cd contDiff_const (contDiff_const.mul contDiff_id) contDiff_const

lemma tune_ring (s : Bool) (w : ℝ) : tune (face s) (Chamber.speed s) = (ring w (face s)).2 := by
  rw [chamber_speed,P₀_inv]
  vring_mod [face_sq s]

lemma rate_zero (s : Bool) (t w : ℝ) :
    rate (model 1 0) (face s) (Chamber.speed s) (t,ring w (face s)) = 0 := by
  rw [rate,ring_vector (face_sq s),chamber_speed,dotProduct,Fin.sum_univ_three]
  vring

def pref (g : Form) (σ spin : ℝ) (z : Param) :=
  2*lapse g z + rate g σ spin z * bil (g (site z))⁻¹ (tx 1 0) (tx 1 0)

def lapser (z : Mat 4 4 × V 3) := √(Hamilton.poly (co z.1) z.2).disc

lemma lapse_eq (f : Form) (z : Param) : lapse f z = lapser (f (site z),z.2.2) := rfl

lemma lapser_cont {z : Mat 4 4 × V 3} (d : z.1.det ≠ 0) : ContinuousAt lapser z := by
  unfold lapser
  exact (cd_disc ((cd_co d (k:=∞)).comp z contDiffAt_fst)
    contDiffAt_snd).continuousAt.sqrt

lemma Test.prefactor {g : Hy Form} {u spin : Hy ℝ} {x : Hy State} {f : Form}
    {σ t c : ℝ} {p : State} (k : Test g u x f t p)
    (n : spin ≈≫ c) (e : rate f σ c (t,p) = 0) : 1 ≲ pref g σ spin (u,x) := by
  have d := k.base.allows.1
  have v : lapse g (u,x) ≈≫ lapse f (t,p) := by
    simp only [lapse_eq]
    exact (k.form.prodMk k.state.snd).map_nhds (lapser_cont d)
  have r : rate g σ spin (u,x) ≈≫ 0 := by
    rw [← e]
    exact (((n.map_nhds (cd_tune σ).continuous.continuousAt).prodMk k.vec.fst).map_nhds
      (continuousAt_fst.dotProduct continuousAt_snd)).sub ((Near.const _).mul n)
  have i := k.form.map_nhds (continuousAt_id.matrix_inv d)
  have l : pref g σ spin (u,x) ≈≫ (2*lapse f (t,p)) := by
    simpa using! ((Near.const 2).mul v).add
      (r.mul (near_bil i (Near.const (tx 1 0)) (Near.const (tx 1 0))))
  ugrow [unit l (mul_pos (by norm_num) k.base.lapse_pos).ne']

lemma dot_cost (x y : Hy (V 3)) : x ⬝ᵥ y ≲ ‖x‖ * ‖y‖ := by
  have e : Ev (‖x ⬝ᵥ y‖ ≤ 3 * ‖x‖ * ‖y‖) := by
    filter_upwards with _; simpa using norm_dotProduct_le x y
  ugrow [e]

lemma snd_cost (x y : Hy State) : ‖x.2‖ ≲ ‖x-y‖+‖y.2‖ := by
  have e : Ev (‖x.2‖ ≤ ‖x-y‖+‖y.2‖) := by
    filter_upwards with _
    calc
      _ = ‖(x-y).2+y.2‖ := by simp
      _ ≤ _ := (norm_add_le ..).trans (by gcongr; exact norm_snd_le _)
  ugrow [e]

lemma rate_difference {g : Hy Form} {u spin : Hy ℝ} {x y : Hy State}
    {f : Form} {σ t : ℝ} {p : State} {A : Hy ℝ} {b : Budget}
    (l : Halo g u f t p) (nx : x ≈≫ p) (ny : y ≈≫ p)
    (tuned : Ev (tune σ spin = y.2)) (dist : ‖x-y‖ ≲[b] A)
    (v : ‖(vector g (u,y)).2‖ ≲[b] A) :
    rate g σ spin (u,x)-rate g σ spin (u,y) ≲[b] A^2 := by
  let d : Hy (State → ℝ) := fun z =>
    (tune σ spin - z.2) ⬝ᵥ (lin g u z (x-y)).1 - (vector g (u,z)).2 ⬝ᵥ (x-y).1
  have r : Route 0 1 (fun a => rate g σ spin (u,AffineMap.lineMap y x a))
      (fun a => d (AffineMap.lineMap y x a)) := by
    intro a ha
    filter_upwards [(l (seg_slides ny nx (seg_line ha))).sound] with _ s
    unfold d
    rw [lin_apply s]
    exact rate_test AffineMap.hasDerivAt_lineMap s σ spin
  obtain ⟨a,ha,e⟩ := r.mean
  simp only [AffineMap.lineMap_apply_one,AffineMap.lineMap_apply_zero,sub_zero,one_mul] at e
  let z : Hy State := AffineMap.lineMap y x a
  have s : Seg y x z := seg_line ha
  have nz := seg_slides ny nx s
  have i : ‖tune σ spin - z.2‖ ≲[b] A := by
    have e : Ev (‖tune σ spin - z.2‖ ≤ ‖z-y‖) :=
      tuned.mono fun e => by rw [e,norm_sub_rev]; exact norm_snd_le (z-y)
    ugrow [e,s.close,dist]
  have j : ‖(vector g (u,z)).2‖ ≲[b] A := by
    ugrow [snd_cost (vector g (u,z)) (vector g (u,y)),l.lip ny nz,v,s.close,dist]
  have k : ‖(lin g u z (x-y)).1‖ ≲[b] A := by vgrow [dist,whole (l nz).mat]
  have w : ‖(x-y).1‖ ≲[b] A := by vgrow [dist]
  change Ev (_ = d z) at e
  unfold d at e
  ugrow [e,i,j,k,w,dot_cost (tune σ spin-z.2) (lin g u z (x-y)).1,
    dot_cost (vector g (u,z)).2 (x-y).1]

variable [Request] [Design] [Scene] [SlabAPI]

namespace Line

variable (c : Line) (s : Bool)

section Rate

variable {u z : Hy ℝ} {t w : ℝ} {x : Hy State}
variable (n : u ≈≫ t) (ht : t ∈ Icc c.a 0) (m : z ≈≫ w)
local notation "σ" => face s
local notation "p₀" => ring w (face s)
local notation "p" => ring z (face s)
local notation "f" => model 1 0
local notation "g" => c.basecoat

include n ht

lemma at_ring (hx : x ≈≫ p₀) : Cheap g (site (u,x)) :=
  c.cheap (q:=site (t,p₀)) (c.beacon.cabin _ _ ht)
    (by change t < _; rlinear [ht.2])
    ((n.prodMk hx).map_nhds (cd_site (k:=∞)).continuous.continuousAt)

lemma ring_halo (w : ℝ) : Halo g u f t (ring w σ) :=
  fun {_} hx =>
    have k := c.at_ring s n ht hx
    test_full (model_sound 1 0 t (ring_ready ..)) k.cd n hx
      (k.near ((n.prodMk hx).map_nhds (cd_site (k:=∞)).continuous.continuousAt) 2)

include m

lemma ring_parallel : Parallel loss h f g u p :=
  ⟨_,_,_,n,near_ring m σ,fun {_} hy => test_model (.const _) (.const _) n hy (ring_ready ..),
    fun _ hy => ⟨(c.at_ring s n ht hy).cd,(c.at_ring s n ht hy).jet 2⟩⟩

/-- Test state at the ring, using the improved spin. -/
def key [UIdx] (z : ℝ) : State := ((ring z σ).1,tune σ (c.spin s))

local notation "y" => c.key s z

omit m n ht [SlabAPI] in
lemma key.close : ‖y - p‖ ≲[loss] h := by
  have v : ‖tune σ (c.spin s)-tune σ (Chamber.speed s)‖ ≲[loss] h :=
    (loss.of_bound (lip ((cd_tune σ).contDiffAt.of_le (by decide))
      (c.spin_limit s) (Near.const (Chamber.speed s)))).trans (by ugrow [c.speed.error s])
  have e : Ev (‖y - p‖=‖tune σ (c.spin s)-tune σ (Chamber.speed s)‖) := by
    filter_upwards with _
    rw [tune_ring s z]
    simp [key,Prod.norm_def]
  ugrow [v,e]

omit n ht [SlabAPI] in
lemma key.near : y ≈≫ p₀ :=
  closer (near_ring m σ) (by ugrow [key.close c s (z:=z),fee])

lemma key.second : ‖(vector g (u,y)).2‖ ≲[loss] h := by
  have l := (c.ring_halo s n ht w).lip (near_ring m σ) (key.near c s m)
  have r := (parallel (c.ring_parallel s n ht m) fee.1).2
  have e : Ev (‖(vector f (u,p)).2‖ = 0) := by
    filter_upwards with _
    rw [ring_vector (face_sq s)]
    exact norm_eq_zero.mpr (by vring)
  ugrow [key.close c s (z:=z),l,r,e,snd_cost (vector g (u,y)) (vector g (u,p)),
    snd_cost (vector g (u,p)) (vector f (u,p))]

lemma key.rate_cost : rate g σ (c.spin s) (u,y) ≲[loss] h^2 := by
  let q : Hy (V 4) := site (u,y)
  have small := c.speed.null_error s (nativePolar q) (by
    filter_upwards [n.ev_lt (Near.const 2) (by rlinear [ht.2]),
      (Near.const (-2)).ev_lt n (by
        rlinear (expand := [a,U,launch]) [ht.1,c.beacon.small])] with _ v r
    change |u+(1/3)⁻¹ - 3| < 2 ∧ (1/3:ℝ)⁻¹ = 3 ∧ (0:ℝ)=0
    rlinear [v,r])
  have ny := key.near c s m
  have k := c.ring_halo s n ht w ny
  have pref_ok := k.prefactor
    (show c.spin s ≈≫ Chamber.speed s from c.spin_limit s) (rate_zero s t w)
  have e : Ev (9 * Chamber.quadratic (c.spin s) c.k.g (nativePolar q) =
      rate g σ (c.spin s) (u,y) * pref g σ (c.spin s) (u,y)) := by
    have nq : q ≈≫ axis t w (1/3) :=
      (n.prodMk ny).map_nhds (cd_site (k:=∞)).continuous.continuousAt
    filter_upwards [k.sound,(c.at_ring s n ht ny).sym,
      nq.open isOpen_here (c.beacon.cabin t w ht).1.1] with _ a b r
    exact rate_ring c.good (face_sq s) a b r rfl rfl (by rw [basecoat,native])
  ugrow [small,e,pref_ok]

lemma rate_cost {A : Hy ℝ} (base : h ≲[loss] A) (tiny : A ≺[loss] 1)
    (hx : ‖x - p‖ ≲[loss] A) :
    rate g σ (c.spin s) (u,x) ≲[loss] A^2 := by
  have dist : ‖x-y‖ ≲[loss] A := by
    have rev : Ev (‖p-y‖=‖y-p‖) := .of_forall (norm_sub_rev ..)
    ugrow [hx,base,triangle x p y,rev,key.close c s (z:=z)]
  have r := rate_difference («σ»:=σ) (spin:=c.spin s) (c.ring_halo s n ht w)
    (closer (near_ring m σ) (by ugrow [hx,tiny])) (key.near c s m) (.of_forall rfl)
    dist ((key.second c s n ht m).trans base)
  ugrow [r,key.rate_cost c s n ht m,base]

end Rate

section Track

variable {q : Hy (V 4)} {w : ℝ} (n : q ≈≫ post 0 w)
local notation "σ" => face s
local notation "g" => c.basecoat
local notation "C" => Chamber.speed s
local notation "ωs" => c.spin s
local notation "S" => c.bare s

def track [UIdx] (q : V 4) (u : ℝ) := path g c.a ((S).start q) u

def orbit (z u : ℝ) := ring (z+C*u) σ

local notation "size" => h + ‖transverse q‖

include n

omit [SlabAPI] in
lemma start_cost :
    ‖(S).start q - orbit s (q 1) c.a‖ ≺ 1 ∧
    ‖(S).start q - orbit s (q 1) c.a‖ ≲[loss] size := by
  have p := start_lip (s:=s) (a:=c.a) n
    (near_post (show q 0 ≈≫ 0 from n.apply 0) (show q 1 ≈≫ w from n.apply 1))
    (c.spin_limit s) (Near.const C)
  simp only [send_post,central] at p
  change ‖(S).start q - orbit s (q 1) c.a‖ ≲ |ωs-C| + ‖transverse q‖ at p
  have tiny : ‖transverse q‖ ≺ 1 := near_zero_iff.mp (by
    simpa [post_trans] using (n.map_nhds transverse_cd.continuous.continuousAt).norm)
  ugrow [p,c.speed.error s,fee,tiny]

lemma track_cost {u : Hy ℝ} {t : ℝ} (m : u ≈≫ t) (ht : t ∈ Icc c.a 0) :
    ‖c.track s q u - orbit s (q 1) u‖ ≲[loss] size := by
  have r : Run (model 1 0) c.a u (orbit s (q 1)) := by
    intro v _
    filter_upwards with _
    rw [show orbit s (q 1) = circle 0 σ (q 1) by ext1; simp [orbit,circle,chamber_speed]]
    exact circle_deriv (face_sq s) ..
  have near (v : Hy ℝ) (d : Stop c.a u v) :
      Parallel loss h (model 1 0) g v (orbit s (q 1) v) := by
    obtain ⟨b,hb,l⟩ := shadowStop (Near.const _) m d
    rw [uIcc_of_le ht.1] at hb
    exact c.ring_parallel s l ⟨hb.1,hb.2.trans ht.2⟩ ((n.apply 1).add ((Near.const C).mul l))
  obtain ⟨a,b⟩ := c.start_cost s n
  exact (follow r (scalar (m.sub (Near.const _))) a fee.1 near).2.trans
    (by ugrow [b,fee])

lemma route_linear : Route c.a (q 0) (fun u => linear ωs (site (u,c.track s q u)))
    (fun u => σ*rate g σ ωs (u,c.track s q u)) := by
  intro u hu
  filter_upwards [hu,c.bare_bright s n] with _ h b
  have d := (b.flying.flight.first h).deriv_hit
  apply deriv_linear _ (face_sq s)
  unfold hit at d
  unfold track path
  exact d

omit n [SlabAPI] in
lemma track_aim [UIdx] (q : V 4) :
    site (q 0,c.track s q (q 0)) = (S).aim q := by
  rw [Sail.aim_site,Sail.run,track]; rfl

omit n [SlabAPI] in
lemma linear_start [UIdx] (q : V 4) :
    linear ωs (site (c.a,c.track s q c.a)) =
      q 1 - σ*50*((q 2)^2+(q 3)^2) := by
  rw [track,path_self]
  change linear ωs (site (c.a,(send c.a σ ωs q).2)) = _
  vring

local notation "point" => Sail.aim (c.bare s) q

lemma linear_cost (tiny : size ≺[loss] 1) :
    linear ωs point - q 1 ≲[loss] size^2 := by
  obtain ⟨u,d,e⟩ := (c.route_linear s n).mean
  simp only [track_aim,linear_start,sub_sub_eq_add_sub,add_sub_right_comm] at e
  have nq : q 0 ≈≫ 0 := n.apply 0
  obtain ⟨t,ht,m⟩ := shadowStop (Near.const _) nq d
  rw [uIcc_of_le c.beacon.negative.le] at ht
  have k : rate g σ ωs (u,c.track s q u) ≲[loss] size^2 :=
    c.rate_cost s m ht ((n.apply 1).add ((Near.const C).mul m)) (by ugrow [fee]) tiny
      (c.track_cost s n m ht)
  have b : Ev (‖q 2‖ ≤ ‖transverse q‖ ∧ ‖q 3‖ ≤ ‖transverse q‖) :=
    .of_forall ⟨norm_le_pi_norm (transverse q) 0, norm_le_pi_norm (transverse q) 1⟩
  ugrow [fee,k,b,e,scalar (nq.sub (Near.const c.a))]

omit n [Request] [Design] [Scene] [SlabAPI] in
def _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray.offset (v : V 4) := transverse v - ![1/3,0]

omit n [Request] [Design] [Scene] [SlabAPI] in
lemma orbit_offset (u z : ℝ) (x : State) : ‖offset (site (u,x))‖ ≤ ‖x-orbit s z u‖ := by
  refine le_trans ?_ (norm_fst_le _)
  change ‖_‖ ≤ ‖x.1-(orbit s z u).1‖
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  fin_cases i
  · exact norm_le_pi_norm (x.1-(orbit s z u).1) 1
  · exact norm_le_pi_norm (x.1-(orbit s z u).1) 2

lemma offset_upper : ‖offset point‖ ≲[loss] size := by
  refine (Budget.Bound.of_abs_le ?_).trans (c.track_cost s n
    (show q 0 ≈≫ 0 from n.apply 0) ⟨c.beacon.negative.le,le_rfl⟩)
  filter_upwards with _
  rw [← track_aim]
  simpa using orbit_offset s (q 0) (q 1) (c.track s q (q 0))

lemma error_cost : c.error s q ≲[loss] size^2 := by
  by_cases tiny : size ≺[loss] 1
  · have e : Ev (c.error s q = linear ωs point - q 1 +
        -27*ωs*(point 2)⁻¹*(point 2-1/3)^2) := by
      filter_upwards [c.bare_cabin s n] with _ b
      rw [error,← psi_eq (Cabin.rad_pos b).ne']
      ring
    have y : 1 ≲ point 2 := by
      ugrow [unit ((c.bare_aim s n).apply 2) (by change (1:ℝ)/3 ≠ 0; norm_num)]
    have i : Ev (‖point 2-1/3‖ ≤ ‖offset point‖) := .of_forall (norm_le_pi_norm (offset point) 0)
    ugrow [e,y,i,scalar (c.spin_limit s),c.offset_upper s n,c.linear_cost s n tiny]
  · ugrow [tiny,((c.cheap_error s n).2 0).val]

lemma offset_lower : ‖transverse q‖ ≲[loss] h + ‖offset point‖ := by
  obtain ⟨y,ny,k⟩ := transverse_distance (c.bare_shimmer s w).aim (c.base_bright s w) n
  have nq : q 0 ≈≫ 0 := n.apply 0
  have r := c.offset_upper s (near_post nq ny)
  simp only [post_trans,norm_zero,add_zero] at r
  let b : Hy (V 4) := (S).aim (post (q 0) y)
  have e : Ev (‖transverse point - transverse b‖ ≤ ‖offset point‖ + ‖offset b‖) := by
    filter_upwards with _
    simpa only [offset,sub_sub_sub_cancel_right] using norm_sub_le (offset point) (offset b)
  change ‖_‖ ≲ ‖transverse point - transverse b‖ at k
  change ‖offset b‖ ≲[loss] h at r
  ugrow [k,e,r,fee]

end Track
end Line

omit [Request] [Design] [Scene] [SlabAPI] in
lemma gap_nn (x) : 0 ≤ Chamber.gap x := by unfold Chamber.gap; positivity

omit [Request] [Design] [Scene] in
lemma gap_offset {D : Deck} (hD : D.Good) {p : Hy (V 4)} (b : Ev (Cabin D p)) :
    Chamber.gap (D.native (land D p)) ≐ ‖offset p‖ := by
  have v : Ev (
      Chamber.gap (D.native (land D p)) =
        |-3*(p 2)⁻¹*(p 2-1/3)| + |(p 2)⁻¹ * Real.sin (p 3)| ∧
      2 / Real.pi * |p 3| ≤ |Real.sin (p 3)| ∧ |Real.sin (p 3)| ≤ |p 3| ∧
      (0.3 < p 2 ∧ p 2 < 0.4) ∧
      ‖offset p‖ ≤ |p 2-1/3| + |p 3| ∧
      ‖p 2-1/3‖ ≤ ‖offset p‖ ∧ ‖p 3‖ ≤ ‖offset p‖) := by
    filter_upwards [b] with _ d
    have e : offset p 1 = p 3 := by vring
    have r := norm_le_pi_norm (offset p) 1
    rw [e] at r
    refine ⟨?_,Real.mul_abs_le_abs_sin d.1.1.2.2.le,Real.abs_sin_le_abs,d.2.1,?_,
      norm_le_pi_norm (offset p) 0,r⟩
    · rw [gap_eq hD d.1.1 d.rad_pos]
      congr 2; field_simp [d.rad_pos.ne']; ring
    · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i; fin_cases i
      · exact le_add_of_nonneg_right (abs_nonneg _)
      · change ‖offset p 1‖ ≤ _
        rw [e]; exact le_add_of_nonneg_left (abs_nonneg _)
  ugrow [v,Real.pi_pos]

namespace Line

variable (c : Line) (s : Bool) {p : Hy (V 4)} {w : ℝ} (n : p ≈≫ post 0 w)
include n

lemma gap_cost : h + Chamber.gap (c.D.native ((c.bare s).nav c.D p)) ≐[loss]
    h + ‖transverse p‖ := by
  unfold Sail.nav
  simp only [Function.comp_apply]
  let x : Hy (V 4) := (c.bare s).aim p
  have v : Ev (0 ≤ Chamber.gap (c.D.native (land c.D x))) := .of_forall (gap_nn _)
  dsimp only [x] at v
  ugrow [v,fee,c.offset_upper s n,c.offset_lower s n,gap_offset c.good (c.bare_cabin s n)]

end Line

end

/-!
## Final optical certificate
-/

section

open Tube (transverse disc)
open Chamber (psi)
open Deck.Slab

attribute [local irreducible] land Sail.aim Sail.nav Lens.back Lens.chart Line.patch

section
open scoped KArith

variable {D : Deck}

lemma ring_lift (x : V 4) (ht : x 0 = 3) (hr : R x = 3) (hv : x 3 = 0) :
    ∃ w, Ax.polar (nativePolar (axis 0 w (1/3))) = x := by
  change Ax.srad x = 3 at hr
  have c : 0 < Ax.cylrad x := by
    have e := Ax.srad_sq' (p:=x)
    rw [hr,hv] at e
    apply lt_of_le_of_ne (Ax.cylrad_nonneg x)
    intro g; rw [← g] at e; norm_num at e
  obtain ⟨q,hq,rfl⟩ := Ax.exists_polar c
  rw [Ax.srad_polar hq] at hr
  have y : q 3 = 0 := by rw [← Ax.latitude_polar hq,Ax.latitude,hv]; simp
  change q 0 = 3 at ht
  refine ⟨q 1,congrArg _ ?_⟩
  vring_mod [hr,y,ht]

lemma gap_cont : Continuous Chamber.gap :=
  (Ax.continuous_srad.sub continuous_const).abs.add (continuous_apply _).abs

lemma mark_le {x} (o : 0 < D.omg x) :
    |D.mark x| ≤ D.omg x * Chamber.gap (D.native x) := by
  rw [Deck.mark,show R x - 3 * D.omg x = D.omg x * (R (D.native x)-3) from by
    rw [R_native o]; field_simp [o.ne'],abs_mul,abs_of_pos o]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) o.le

variable [SlabAPI] (hD : D.Good)
include hD

lemma at_bead {x} (hx : x ∈ slab) (t : x 0 = D.star)
    (g : Chamber.gap (D.native x) = 0) :
    ∃ w, x = land D (axis 0 w (1/3)) := by
  have p := (hD.geometry.peel.positive hx
    (by rw [t]; exact hD.geometry.peel.star.2.le)).1
  obtain ⟨a,_,b,hb,e⟩ := mark_all hD hx
  have phase : D.phase x = 0 := by
    have r := mark_le p.2
    rw [g,mul_zero,abs_nonpos_iff,e,t,sub_self,mul_zero,zero_sub,neg_eq_zero] at r
    exact (mul_eq_zero.mp r).resolve_left (by rlinear [hb])
  have v : D.p x = 0.25 := by rlinear (expand := [Deck.p,Deck.phase]) [phase]
  have u := hD.geometry.ret p
  rw [Deck.ret,v] at u
  change |R (D.native x) - 3| + _ = 0 at g
  obtain ⟨w,l⟩ := ring_lift (D.native x)
    (by rlinear [g,u]) (by rlinear [g]) (by rlinear [g])
  have k := ring_cabin hD w
  have i := (native_polar hD k.1.1 k.rad_pos).2.trans l
  exact ⟨w,((hD.geometry.native p.2.ne').left.self_of_nhds.symm.trans
    (congrArg D.unNative i.symm)).trans
    (hD.geometry.native (k.omg_pos hD).ne').left.self_of_nhds⟩

lemma before_slit {x} (hx : x ∈ slab) {r : ℝ} (p : 0 < r)
    (t : x 0 ≤ D.star - 0.55*r)
    (m : D.omg x * Chamber.gap (D.native x) ≤ 0.001 * r) :
    D.phase x < -0.00002 * r := by
  have h := (hD.geometry.peel.positive hx (by rlinear [hD.geometry.peel.star,p,t])).1
  obtain ⟨a,ha,b,hb,e⟩ := mark_all hD hx
  have v := (abs_le.mp (mark_le h.2)).1
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ b by rlinear [hb])
  karith [mul_le_mul_of_nonneg_left t (show 0 ≤ a by rlinear [ha]),
    mul_le_mul_of_nonneg_right ha.1.le p.le,
    mul_le_mul_of_nonneg_right hb.2.le p.le,p,v,e,m]

end

variable [Request] [Design] [Scene]

lemma nick_pos [UIdx] : 0 < nick := Real.rpow_pos_of_pos h_pos _

variable [SlabAPI] (c : Line)

namespace Line
open Ultra.Extensions

lemma slit_le [UIdx] {t} (e : t ∈ c.D.slit) : t ≤ 0.25 := by
  rlinear [c.good.geometry.peel.star,nick_pos,e.2]

lemma bead_near {x : Hy (V 4)} (hx : Ev (x ∈ c.D.bead)) :
    (∃ w, x ≈≫ land c.D (axis 0 w (1/3))) ∧
    Ev (c.D.phase x < -0.00002 * nick) := by
  obtain ⟨y,hy,n⟩ := SlabAPI.compact_slab.exists_near (hx.mono fun e => e.1)
  have a : Ev (|x 0 - c.D.star| ≤ 2.5 * nick) :=
    hx.mono fun e => by rlinear [e.2.1.1,e.2.1.2]
  have g : Chamber.gap (c.D.native x) ≺ nick := by
    have k : Ev (0 ≤ Chamber.gap (c.D.native x) ∧
        Chamber.gap (c.D.native x) ≤ nick^(1.5:ℝ)) :=
      hx.mono fun e => ⟨gap_nn _,e.2.2⟩
    ugrow [fee,k]
  have t : y 0 = c.D.star :=
    (n.apply 0).unique (slides_iff.mpr (by ugrow [a,fee]))
  constructor
  · have o := (c.good.geometry.peel.positive hy
      (by rw [t]; exact c.good.geometry.peel.star.2.le)).1.2
    have d := n.map_nhds
      (gap_cont.continuousAt.comp (c.good.geometry.native o.ne').cd.continuousAt)
    obtain ⟨w,rfl⟩ := at_bead c.good hy t
      (d.unique (near_zero_iff.mpr (show Chamber.gap (c.D.native x) ≺ 1 by ugrow [g,fee])))
    exact ⟨w,n⟩
  · have e : Ev (c.D.omg x * Chamber.gap (c.D.native x) ≤ 0.001 * nick) := by
      ugrow [g,fee,scalar (n.map_nhds c.good.geometry.cd_omg.continuous.continuousAt)]
    exact (hx.and e).mono fun k => before_slit c.good k.1.1 nick_pos k.1.2.1.2 k.2

end Line

namespace Voyage

variable {c} (Vg : Voyage c) (s : Bool)

local notation "F" => Vg.chart s
local notation "r" => c.lens.w

section

variable [UIdx]

structure Catch (x p z : V 4) : Prop where
  same : Vg.Shared s
  window : p ∈ c.window
  hit : (c.bare s).nav c.D p = x
  cabin : Cabin c.D ((c.bare s).aim p)
  dot : c.lens.Dot (Vg.sail s) z p
  thin : z ∈ disc (r/4)

namespace Catch

variable {Vg s} {x p z y : V 4} (k : Vg.Catch s x p z)
include k

omit [SlabAPI] in
lemma patch : c.patch s x = c.error s p := k.hit ▸ k.same.patch k.window

lemma chart : F z = x := k.dot.eq.trans ((k.same.nav k.window).symm.trans k.hit)

lemma preimage (hy : y ∈ disc r) (e : F y = x) : ∃ n, y = z + loop n :=
  k.same.fit.chart_inj k.dot.narrow (Lens.narrow hy) (k.chart.trans e.symm)

lemma transverse_eq (hy : y ∈ disc r) (e : F y = x) : transverse y = transverse p := by
  obtain ⟨n,rfl⟩ := k.preimage hy e
  rw [trans_loop,k.dot.trans]

lemma psi_eq (hy : y ∈ disc r) (e : F y = x) {q} (hq : q ∈ Ax.polarDom)
    (a : Ax.polar q = c.D.native x) :
    ∃ n : ℤ, psi (c.spin s) q = y 1 + c.patch s x + 2*Real.pi*n := by
  obtain ⟨m,rfl⟩ := k.preimage hy e
  obtain ⟨v,b⟩ := native_polar c.good k.cabin.1.1 k.cabin.rad_pos
  rw [← k.hit,Sail.nav,Function.comp_apply,b] at a
  obtain ⟨n,rfl⟩ := (Ax.polar_eq_polar_iff v hq).mp a.symm
  have d : z 1 = p 1 := by rw [← k.dot.stamp]; rfl
  refine ⟨n-m,?_⟩
  rw [Pi.add_apply,d,k.patch,Line.error,Int.cast_sub]
  vring

end Catch
end

variable [Seeley.Theory]
variable {x y : Hy (V 4)}

lemma catch_bead (hx : Ev (x ∈ c.D.bead)) :
    ∃ w, ∃ p z : Hy (V 4), p ≈≫ post 0 w ∧ Ev (Vg.Catch s x p z) := by
  obtain ⟨⟨w,t⟩,a⟩ := c.bead_near hx
  obtain ⟨p,n,k⟩ := c.hits s t a
  have v : Ev (‖transverse p‖ < r/4) :=
    (near_transverse n).norm.ev_lt (Near.const _)
      (by rw [post_trans,norm_zero]; rlinear [c.lens.radius])
  refine ⟨w,p,(Vg.sail s).stamp c.D p,n,?_⟩
  filter_upwards [hx,k,v,c.bare_cabin s n,Vg.shared s,c.season] with _ h kp v b i u
  have l : (Vg.sail s).stamp c.D p 0 ∈ c.D.slit := by
    change (Vg.sail s).nav c.D p 0 ∈ _
    rw [← i.nav kp.1,kp.2]
    exact h.2.1
  rw [← (Vg.sail s).stamp_trans c.D] at v
  exact ⟨i,kp.1,kp.2,b,
    ⟨i.fit,⟨⟨u.trans l.1,c.slit_le l⟩,by rlinear [v,c.lens.radius]⟩,i.fit.left kp.1.1⟩,v⟩

lemma covers : Ev (∀ x ∈ c.D.bead, ∃ z ∈ disc (r/4), F z = x) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨_,_,_,_,k⟩ := Vg.catch_bead s hx
  exact k.mono fun e => ⟨_,e.thin,e.chart⟩

include Vg in
lemma patch_cost (hx : Ev (x ∈ c.D.bead)) :
    Ev (ContDiffAt ℝ ∞ (c.patch s) x) ∧
    AllJetAt .base 1 (c.patch s) x ∧ c.patch s x ≲[loss] (h+Chamber.gap (c.D.native x))^2 := by
  obtain ⟨w,p,_,n,k⟩ := Vg.catch_bead s hx
  have e := k.mono fun a => a.hit
  obtain ⟨d,g⟩ := Vg.cheap_patch s n (k.mono fun a => a.window.2)
  refine ⟨(d.and e).mono (fun h => h.2 ▸ h.1),g.congr_point e,?_⟩
  have eq : Ev (c.patch s x = c.error s p ∧
      Chamber.gap (c.D.native ((c.bare s).nav c.D p)) = Chamber.gap (c.D.native x)) :=
    k.mono fun a => ⟨a.patch,by rw [a.hit]⟩
  have pos : Ev (0 ≤ Chamber.gap (c.D.native x)) := .of_forall (gap_nn _)
  ugrow [fee,pos,eq,c.error_cost s n,c.gap_cost s n]

lemma gap_cost (hy : Ev (y ∈ disc r ∧ F y ∈ c.D.bead)) :
    ‖transverse y‖ ≲[loss] h + Chamber.gap (c.D.native (F y)) ∧
      Chamber.gap (c.D.native (F y)) ≲[loss] h + ‖transverse y‖ := by
  obtain ⟨w,p,_,n,k⟩ := Vg.catch_bead s (hy.mono fun e => e.2)
  have eq : Ev (‖transverse y‖ = ‖transverse p‖ ∧
      Chamber.gap (c.D.native ((c.bare s).nav c.D p)) = Chamber.gap (c.D.native (F y)) ∧
      0 ≤ Chamber.gap (c.D.native (F y))) :=
    (k.and hy).mono fun a => ⟨by rw [a.1.transverse_eq a.2.1 rfl],by rw [a.1.hit],gap_nn _⟩
  ugrow [fee,eq,c.gap_cost s n]

lemma Mark.on_bead {Vg : Voyage c} {s : Bool} (b : Vg.Mark s y)
    (hy : Ev (y 0 ∈ c.D.slit ∧ transverse y = 0)) :
    Ev (Vg.chart s y ∈ c.D.bead) := by
  have z : Ev (‖transverse y‖ = 0) := hy.mono fun e => norm_eq_zero.mpr e.2
  have tiny : ‖transverse y‖ ≺ 1 := by ugrow [z]
  have later : Ev (y 0 < (Vg.sail s).nav c.D (shift 0 b.q) 0) := by
    have e : Ev (0.55*nick ≤ c.D.star-y 0) := hy.mono fun e => by rlinear [e.1.2]
    have v : Ev (-0.55*nick < (Vg.sail s).nav c.D (shift 0 b.q) 0 - c.D.star) := by
      have k := b.tick tiny (Near.const _)
      unfold smear at k
      ugrow [k,fee,z]
    filter_upwards [e,v] with _ i j; rlinear [i,j]
  have g : Ev (b.q 0 ∈ Icc c.a 0) := by
    filter_upwards [b.here,later] with _ d e
    exact ⟨d.berth.1.1, ((d.later c.beacon.zero).mp e).le⟩
  have t : Ev (b.q 0 ≤ c.U) := g.mono fun i => i.2.trans c.pos.le
  let p : Hy (V 4) := (Vg.sail s).aim b.q
  have k : Ev (Cabin c.D p) :=
    (b.here.and t).mono fun i => i.1.fit.cabin i.1.berth i.2
  have v : ‖offset p‖ ≲[loss] smear := by
    have e := Vg.near_bank s (b.early tiny t)
    change ‖transverse p - _‖ ≲[loss] _ at e
    have w : Ev (‖offset p‖ = ‖transverse p - bank c s (b.q 0)‖ ∧
        ‖transverse b.q‖ = 0) := by
      filter_upwards [Vg.depth_before g s,b.trans,z] with _ d t z
      rw [t,z,bank,d]
      exact ⟨by rw [offset,show (![1/3,0] : V 2) = tx (1/3) 0 by ext i; fin_cases i <;> rfl],rfl⟩
    ugrow [w,e]
  have small : Ev (Chamber.gap (c.D.native (land c.D p)) ≤ nick^(1.5:ℝ)) := by
    unfold smear at v
    ugrow [gap_offset c.good k,fee,v]
  filter_upwards [b.here,hy,small] with _ d i j
  exact ⟨d.in_slab,by rw [chart,Lens.time]; exact i.1,by rw [chart,d.site]; exact j⟩

lemma axis (hy : Ev (y 0 ∈ c.D.slit ∧ transverse y = 0)) :
    Chamber.gap (c.D.native (F y)) ≲[loss] h := by
  have v : Ev (y ∈ disc r) := hy.mono fun i => by
    show ‖_‖ < _; rw [i.2,norm_zero]; exact c.lens.radius.1
  have a : Ev (y ∈ c.lens.glass) := by
    filter_upwards [hy,v,c.mast_glass] with _ i v g
    exact g ⟨v,i.1.1,c.slit_le i.1⟩
  obtain ⟨k,w,_,n⟩ := c.glass_wrap a
  let b : Vg.Mark s (y+loop k) := ⟨w,by simpa only [Lens.glass_loop],n⟩
  have d := b.on_bead (by simpa only [time_loop,trans_loop])
  have e : Ev (F y ∈ c.D.bead) := by
    filter_upwards [d,Vg.periodic s k] with _ h p
    rwa [p y] at h
  have z : Ev (‖transverse y‖=0) := hy.mono fun i => norm_eq_zero.mpr i.2
  ugrow [(Vg.gap_cost s (v.and e)).2,z]

lemma slip : Slip c.D r (c.spin s) F (c.patch s) where
  eqn := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun d => ev_imp.mpr fun hx => ?_
    obtain ⟨_,_,_,_,k⟩ := Vg.catch_bead s hx
    exact (k.and d).mono fun i _ => i.1.psi_eq i.2 rfl
  axis _ := Vg.axis s
  covers _ e := (Vg.gap_cost s e).1
  smooth := ev_forall.mpr fun _ => ev_imp.mpr fun e => (Vg.patch_cost s e).1
  cheap _ e := (Vg.patch_cost s e).2.1
  small _ e := (Vg.patch_cost s e).2.2

/-! ### Assembly -/

omit [Request] [Design] [Scene] [SlabAPI] [Seeley.Theory] in
lemma deck_loop (k : ℤ) : Tube.deck k = loop k := by vring

lemma rayChart : Ev (RayChart c.D (cloth Vg.W) r F) := by
  filter_upwards [Vg.fit s,Vg.covers s,c.mast_glass] with _ f v m
  exact {
    time := Lens.time _ _
    turn := fun z k => by rw [deck_loop]; exact f.period k z
    bound := fun _ => f.bound _
    det := fun d => f.det (Lens.narrow d)
    inj := fun d d' e => by
      simpa only [deck_loop] using f.chart_inj (Lens.narrow d) (Lens.narrow d') e
    small := fun d => ⟨(f.dot (m d)).in_slab,f.radius _⟩
    side := fun d => (f.dot (m d)).side
    optical := fun d _ h => (f.dot (m d)).optical rfl (sym _) h
    covers := fun d => v _ d }

lemma pair : Ev (RayPair c.D (cloth Vg.W) r Vg.chart) := by
  have charts : Ev (∀ s, RayChart c.D (cloth Vg.W) r (Vg.chart s)) :=
    eventually_all.mpr fun s => Vg.rayChart s
  have sep : Ev (∀ s s' z z', s ≠ s' → z ∈ c.D.mast r → z' ∈ disc r →
      c.D.star + h ^ (peelPower / 3) ≤ z 0 → Vg.chart s z = Vg.chart s' z' →
        h^(0.6:ℝ) ≤ ‖transverse z‖ + ‖transverse z'‖) :=
    eventually_all.mpr fun s => eventually_all.mpr fun s' =>
      ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun d =>
        ev_imp.mpr fun a => ev_imp.mpr fun b => ev_imp.mpr fun l => ev_imp.mpr fun e =>
          (clasp (d.exists.choose_spec) (a.and (b.and e))).separate l
  exact (charts.and sep).mono fun k => ⟨k.1,k.2 _ _ _ _⟩

lemma rigging : Rigging c.D c.b Vg.W r Vg.chart where
  steady s _ hx := Vg.steady s ((c.mast_glass.and hx).mono fun k => k.1 k.2)
  det s _ hx := by
    obtain ⟨_,p⟩ := Vg.plate s ((c.mast_glass.and hx).mono fun k => k.1 k.2)
    exact p.det
  margin _ _ d e := by
    have b := clasp d e
    obtain ⟨_,p⟩ := Vg.plate _ b.glass
    obtain ⟨_,q⟩ := Vg.plate _ b.glass'
    exact p.margin q d b.e
  transition _ _ l d e := (clasp d e).transition (e.mono fun k => k.2.1) l
  scrape s _ hx := by
    obtain ⟨_,p⟩ := Vg.plate s ((c.mast_glass.and hx).mono fun k => k.1 k.2)
    exact p.scrape

end Voyage

variable [Seeley.Theory]

lemma Line.optics {P : Type} [TopologicalSpace P] [FirstCountableTopology P] [Nonempty P]
    {f : Hy (P → V 4 → CEFE.Raw)} (r : Raft c.D c.b c.k c.boost f) :
    Optics c.D c.b f c.spin c.lens.w (fun p => c.chart (f p)) where
  radius := c.lens.radius
  runs := c.runs r
  pair := ev_forall.mpr fun p => (c.voyage r p).pair
  costs p := (c.voyage r p).rigging
  slip s := ⟨_,fun p => (c.voyage r p).slip s⟩

lemma Beacon.litmus {D b} (h : Beacon D b) : Litmus D b := by
  obtain ⟨v,hv,l⟩ := h.width
  obtain ⟨lens,rfl⟩ := lens (U:=b.U) h.good (by rlinear [h.small]) hv
  intro P _ _ _ _ k ρ spin boost f good speeds wind r
  let g : Line := ⟨D,b,lens,h,l,ρ,k,spin,boost,good,speeds,wind⟩
  exact ⟨_,_,g.optics r⟩

theorem rayAPI [RigAPI] : RayAPI where
  beacon h := by
    filter_upwards [beacon h] with _ e
    exact fun a b c d => (e a b c d).mono fun k => k.litmus

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Seed.Ray.rayAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray
