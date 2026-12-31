module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortReleaseProvider
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortSpineProvider
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortSong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalPrimary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Jewel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrimaryOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Lace

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Primary solutions and KT response

Reflecting proof. Solving the primary cell via the membrane system (ADS hcell).

* Axial profiles in the cell chart: `Seat.Carousel`, `Seat.Matinee`.
* Sharp response in the axial sector: `Seat.Encore.respond`.
* Solution at a prescribed pose: `runPresetOK`.
* The tuned primary: `Crown.kt`, `Crown.probe`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Portraying a sharp primary

(ADS hcell.) Axial seat anatomy and comparison estimates.
-/

/-!
### Rendering a flat pair

L² price comparisons for packs with constant envelope.
-/

open ZoomCalc Pack WGeo

section
variable [Zoom]

theorem port_card : Nat.card (Cart.Index Y) = 2 := by
  change Nat.card ((_:Fin 2) × Unit) = 2
  simp [Nat.card_eq_fintype_card]

theorem port_sq {a : K} (ha : 0 ≤ a) {t q} (h : Price q (a^2)) (le : t ≤ q/2) : Price t a := by
  rw [← K.sqrt_sq ha]
  exact h.sqrt.mono le

structure Spool (p r : ℝ) (a : Sheets) : Prop where
  web (j) : CutWeb p r r (a j)
  flat (j ψ) : a j ψ = a j 0

namespace Spool
variable {p r : ℝ} {a : Sheets} (h : Spool p r a)
include h

theorem sub {b} (k : Spool p r b) : Spool p r (a-b) :=
  ⟨fun j => (h.web j).sub (k.web j), fun j ψ => congrArg₂ (·-·) (h.flat j ψ) (k.flat j ψ)⟩

variable [Kinematics] [KIPTheory] [IntegrationTheory]
variable {s ℓ L g} (k : TunedPair s p r r ℓ L g)
include k

theorem sq :
    knorm2 (L.render ℓ g a)^2 = ℓ^2 * ∑ j, knorm2 (a j 0)^2 := by
  rw [knorm2, ← kip2_re, k.render_kip2 h.web h.web, KC.smul_re]
  have u (j) :
      (∫ᶻ ψ, kip2 (a j ψ) (a j ψ) ∂circleZ) = kip2 (a j 0) (a j 0) := by
    rw [show a j = fun _ => a j 0 from funext (h.flat j)]
    exact circleZ_const _
  rw [Fin.sum_univ_two, u, u, KC.add_re, kip2_re, kip2_re,
    ← ((h.web 0).band 0).integrableZ.knorm2_sq,
    ← ((h.web 1).band 0).integrableZ.knorm2_sq, Fin.sum_univ_two]
  exact K.sq_sqrt (by positivity)

theorem lift {t} (b : Price t a) :
    Price (r+t-(p-r)) (knorm2 (L.render ℓ g a)) := by
  have f := ((k 0).scale.price.pow 2).mul (Price.sum (s := Finset.univ) (fun j _ =>
    (((h.web j).band 0).price_knorm2 (b j 0)).pow 2))
  rw [← h.sq k, port_card] at f
  exact port_sq (knorm2_nonneg _) f (by push_cast; linarith)

theorem drop {t} (b : Price t (knorm2 (L.render ℓ g a))) :
    Price (t-r-(p-r)) a := by
  have f := (b.pow 2).div ((k 0).scale.pow 2).low
  rw [h.sq k, mul_div_cancel_left₀ _ ((k 0).scale.pow 2).ne_zero] at f
  intro j ψ
  have v : Price (t-r) (knorm2 (a j 0)) := port_sq (knorm2_nonneg _)
    (f.of_le (sq_nonneg _) (Finset.single_le_sum (fun i _ => sq_nonneg (knorm2 (a i 0))) (Finset.mem_univ j)))
    (by push_cast; linarith)
  rw [h.flat]
  exact (((h.web j).band 0).price_of_price_knorm2 v).mono
    (by rw [port_card]; push_cast; linarith)

end Spool

end

/-!
### Amplitude comparison

Elementary lipschitz at prices.
-/

section
variable [Request] [Design] [Block] [MoldTheory] [ArcTheory]
namespace Mold

theorem port_lip {m n : Mold} {j t}
    (a : m.Good j 0) (b : n.Good j 0) (same : m.β = n.β) (fix : m.f = n.f)
    (k : Price t (m - n)) :
    Price (t-100*j) (m.amp - n.amp) := by
  have price {m} (h : Good m j 0) : Price 0 m.amp := (MoldTheory.shape h).price.2.2.2
  by_cases le : t-100*j ≤ 0
  · exact ((price a).sub (price b)).mono le
  let c := mon (t-100*j)
  let f (u : K) := n + u • c⁻¹ • (m-n)
  have g u (hu : u ∈ delta) : (f u).Good j 0 :=
    MoldTheory.perturb b
      ⟨((a.band.1.sub b.band.1).const_smul c⁻¹).const_smul u,
        ((a.band.2.sub b.band.2).const_smul c⁻¹).const_smul u⟩
      (((mem_delta.mp hu).smul_price ((ExactPrice.mon _).inv.price.smul k)).mono (by linarith))
  have e : Arc f := by
    exact Gauze.arc fun Q => by
      simp only [f, Q.add, Q.smul]
      exact .add (.const _) (.smul .id (.const _))
  have path : Arc (fun u => (f u).amp) :=
    (MoldTheory.arc g e (fun u _ => by
      simp only [f, Mold.β, Mold.f] at same fix ⊢
      simp [same, fix, High.zero])).2.2.2
  have h₀ : f 0 = n := by simp [f]
  have h₁ : f c = m := by dsimp only [f, c]; rw [smul_inv_smul₀ (mon_pos _).ne', add_sub_cancel]
  rw [← h₁, ← h₀, ← zero_add (t-100*j)]
  intro y
  exact (path.apply y).price_sub (fun _ hu => price (g _ hu) y)
    ((Price.mon _).high (not_le.mp le)) zero_mem_delta (by rw [sub_zero]; exact Price.mon _)

end Mold

end

/-!
### Carousel

Axial configurations throughout the primary chart.
-/

local notation "r" => (1-a₀)

namespace Seat

open WGeo WGeo.Pose WGeo.PoseTheory
variable [Request] [Design] [Book] [Block] [Loom] [Through] [UniformPair]

structure Carousel (p : Pose) (V : KS2 → K) (ν : Word) (q : ℝ) (z : Vars) : Prop where
  stop : (spine p V ν).Stop true r r q z
  calm : (spine p V ν).Rest
  rest : z.Rest

-- Internal diagram lemmas work over the same background theory throughout;
-- this keeps intermediate lemmas easy to add, reorder or extract.

set_option linter.unusedSectionVars false
variable [PoseTheory] [PayloadTheory] [MoldTheory] [CoverTheory] [BowlTheory]
variable [Kinematics] [ArcTheory] [KIPTheory] [IntegrationTheory] [WallTheory]
variable [TubeTheory] [LinChangeTheory] [GenericTheory]

section Portrait

variable {p : Pose} {V : KS2 → K} {ν : Word} {z : Vars}
local notation "s" => spine p V ν
local notation "x" => atZ s z
local notation "ampX" => amp s x
local notation "E" => ember s true z

namespace Carousel
variable {q : ℝ}
local notation "v" => venue s r r q

variable (h : Carousel p V ν q z)
include h

theorem aligned : Aligned s p := spine.aligned ..

theorem can : (E).can = p.can := h.aligned.board

theorem frame : (s).Frame true r r q z 0 :=
  CoverTheory.frame h.stop (Permit.port_zero ..)

theorem zero_freq : z.f = 0 := by
  funext i j ψ
  have k := h.stop.visit.mean i j
  rw [show z.f i j = fun _ => z.f i j ψ from
      funext fun _ => (h.rest.f ..).trans (h.rest.f ..).symm, circleZ_const] at k
  exact k

theorem opening : (s).Opening true r r q z q :=
  ⟨le_rfl, h.stop.panorama.ge, .inr ⟨h.stop.visit, fun _ => h.zero_freq.symm ▸ Price.zero⟩⟩

theorem carrier : CarrierOnly (E).X := by
  intro w nz
  change (s).waves x w ≠ 0 at nz
  rcases port_words w with g | ⟨i, rfl⟩
  · have e : (x).harm = 0 := add_eq_right.mpr h.stop.harm |>.trans h.rest.harm
    exact False.elim (nz (by rw [waves_other _ _ g, packH_nil _ (by rw [e]; rfl)]))
  · rw [h.frame.view.waves_car] at nz
    have u : (s).Active i := not_not.mp fun b => nz (h.stop.pack_off b)
    obtain ⟨e, rfl⟩ := (active p i).mp u
    exact ⟨_, rfl⟩

theorem pole : (E).Pole Pose.wind where
  axial θ := by
    have u := (CoverTheory.turns h.stop (Permit.port_zero ..) θ (s).frm (s).χ).bud
    rw [h.calm.port_next, h.rest.turn, h.aligned.wind, sub_self, zero_add,
      show (s).frm = 1 from rfl, one_mul, inv_one, mul_one] at u
    exact u.symm
  frm := ⟨0, (by rw [← KS3.exp_az, zero_div, zero_smul, KS3.exp_zero]; rfl)⟩
  const _ _ := by rw [h.can]; rfl

theorem axial : Sheaf.Axial Pose.wind (E).X :=
  fun θ => congrArg Bud.X (h.pole.axial θ)

theorem pc (i) : (v).pc i = q := by
  unfold Venue.pc Venue.pw; split
  · rfl
  · exact max_eq_left h.stop.aperture

theorem ec (i) : (v).ec i = r := by
  unfold Venue.ec Venue.ew; split <;> rfl

theorem f : (x).f = (s).base.f := by
  change (s).base.f + z.f = _
  rw [h.zero_freq, add_zero]

theorem flat (i j ψ) : (s).mold z i j ψ = (s).mold z i j 0 := by
  simp only [mold]
  rw [h.rest.f, h.rest.u, h.rest.m]
  rfl

theorem spool (i) : Spool q r (ampX i) where
  web j := by simpa only [h.pc, h.ec] using h.frame.view.amp i j
  flat j ψ := by rw [amp_eq, amp_eq, h.flat]

variable (e : Side)
local notation "ci" => clr e
local notation "L" => poseLine p e
local notation "g" => (fun _ : Fin 2 => poseStamp e)
local notation "C" => p.can

theorem active : (s).Active ci := (PoseTheory.active p ci).mpr ⟨e, rfl⟩

theorem line : (s).line ci = L := h.aligned.line _

theorem stamp : (s).g x ci = g := by
  unfold Menu.g
  rw [h.f]
  exact funext (h.aligned.g _)

theorem bowl (j) : (s).bowl x ci j = poseBowl p e := by
  unfold Menu.bowl
  rw [h.f]
  exact h.aligned.bowl ..

theorem tuned : TunedPair ((C).row false (poseLabel e)) q r r plume L g := by
  have b := (h.frame.window h.opening).tuned (h.active e)
  change TunedPair ((E).can.row _ _) ((v).pc ci) _ _ _ _ _ at b
  rwa [h.can, h.line, h.stamp, h.pc, h.ec] at b

theorem render : (E).X (poseLabel e) = (L).render plume g (ampX ci) := by
  change (s).waves x (Stem.car ci) = _
  rw [h.frame.view.waves_car, pack, h.line, h.stamp]
  rfl

theorem unpack (j) : part p e j (E).X = (poseBowl p e).std (ampX ci j) := by
  unfold part
  rw [h.render]
  exact congrArg (poseBowl p e).std
    (congrFun ((h.tuned e).recover_render (h.spool ci).web) j)

theorem norm (w) : Price (r-(q-r)) (knorm2 ((E).X w)) := by
  by_cases nz : (E).X w ≠ 0
  · obtain ⟨d, rfl⟩ := h.carrier _ nz
    change Price _ (knorm2 ((E).X (poseLabel d)))
    rw [h.render]
    exact ((h.spool _).lift (h.tuned d) (h.frame.view.price_amp _)).mono (by linarith)
  · rw [not_not.mp nz, knorm2_zero]
    exact Price.zero

theorem good (j ψ) : ((s).mold z ci j ψ).Good (q-r) 0 := by
  simpa only [h.pc, h.ec, sub_self] using h.stop.skin.good (h.active e) j ψ

theorem amp_eq (j ψ) : ampX ci j ψ = ((s).mold z ci j ψ).amp := by
  rw [Seat.amp_eq]
  simp [dye, spine, Menu.phase]

variable {t : ℝ} {V' ν' z'} (h' : Carousel p V' ν' q z')
include h'
local notation "s₂" => spine p V' ν'
local notation "b" => amp s₂ (atZ s₂ z')
local notation "F" => ember s₂ true z'

theorem amp_diff (k : Price t (z-z')) :
    Price (t-100*(q-r)) (ampX ci - b ci) := by
  intro j ψ
  rw [Pi.sub_apply, Pi.sub_apply, h.amp_eq, h'.amp_eq]
  refine Mold.port_lip (h.good ..) (h'.good ..) rfl rfl ?_
  refine ⟨?_, ?_, ?_, ?_, k.2.1 ci j ψ, k.2.2.1 ci j ψ⟩ <;>
    simp only [mold, spine, Prod.fst_sub, Prod.snd_sub, sub_self, add_sub_add_left_eq_sub]
  · exact Price.zero
  · exact k.1 ci j ψ
  · exact Price.zero
  · exact Price.zero

theorem diff (k : Price t (z-z')) (w) :
    Price (r+t-101*(q-r)) (knorm2 ((E).X w - (F).X w)) := by
  by_cases car : ∃ d, w = poseLabel d
  · obtain ⟨d, rfl⟩ := car
    rw [h.render, h'.render]
    have u : ∀ (L' : Line) k' x' y',
        L'.render plume k' x' - L'.render plume k' y' = L'.render plume k' (x'-y') :=
      fun L' k' _ _ => (map_sub (L'.renderLinear plume k') ..).symm
    rw [u]
    exact (((h.spool _).sub (h'.spool _)).lift (h.tuned d)
      (h.amp_diff d h' k)).mono (by linarith)
  rw [not_not.mp (mt (h.carrier w) car), not_not.mp (mt (h'.carrier w) car),
    sub_self, knorm2_zero]
  exact Price.zero

end Carousel

/-!
### Portrait

Full profile at the primary sharp width.
-/

variable [BarTheory] [KGeom] [RibbonTheory] [MomentTheory]

namespace Carousel
variable (h : Carousel p V ν r z)
include h

theorem nil : Carousel p V ν r 0 :=
  ⟨h.stop.nil, h.calm, .zero⟩

variable (e : Side) (j : Fin 2) (ψ : K)
local notation "ci" => clr e
local notation "L" => portStd (beta e) (Pose.f e)
local notation "u" => UniformPair.u e

theorem profile :
    part p e j (E).X ψ = L (ampX ci j ψ) := by rw [h.unpack]; rfl

theorem flat_profile :
    part p e j (E).X ψ = part p e j (E).X 0 := by
  rw [h.profile, h.profile, (h.spool ci).flat]

theorem band : PhaseBand 0 0 (ampX ci j ψ) :=
  ((h.spool ci).web j |>.band ψ).mono (by linarith) (by linarith)

theorem web : Web 0 0 0 (part p e j (E).X) := by
  rw [show part p e j (E).X = fun _ => part p e j (E).X 0 from funext (h.flat_profile e j),
    h.profile]
  apply Web.const
  exact (band_qStd (beta_price e) (f_pos e) (d := 0)
    (by simpa using f_price e) (h.band ..)).mono (by norm_num) (by norm_num)

theorem raw :
    (s).naked (s).base ci j ψ = qPhys (beta e) (Pose.f e) u := by
  unfold Menu.naked
  rw [h.aligned.bowl]
  change qPhys _ _ _ = _
  rw [h.aligned.u]
  rfl

theorem tint : (s).tint (s).base ci j ψ = 1 := by
  rw [Seat.tint, h.raw, kip2_qPhys (beta_price _).ne_zero (f_pos _)
    (UniformPair.tame _).band.softZ (UniformPair.tame _).band.softZ, UniformPair.unit]
  have t : (s).phase (Stem.car ci) = 1 := by simp [Menu.phase, spine]
  rw [t, one_mul, show (s).sign ci = 1 from rfl, ite_self]
  have m : ((Pose.f e)⁻¹ • (1 : KC)).abs = (Pose.f e)⁻¹ := by
    rw [KC.smul_def, mul_one, KC.abs_ofK, abs_of_pos (inv_pos.mpr (f_pos e))]
  rw [m, one_div, inv_inv, smul_inv_smul₀ (f_pos e).ne']

theorem pure :
    L ((s).amp ((s).atZ 0) ci j ψ) = K.sqrt (p.energy e / 2) • u := by
  rw [port_atZ_zero, Seat.amp, h.tint, one_smul, h.raw, h.aligned.m, (L).map_smul_of_tower]
  exact congrArg (_ • ·) (qStd_qPhys (beta_price _).ne_zero (f_pos _) u)

theorem error (k : Price r z) :
    Price r (part p e j (E).X ψ - K.sqrt (p.energy e / 2) • u) := by
  rw [h.profile, ← h.pure e j ψ, ← map_sub]
  exact (price_qStd (beta_price e) (f_pos e)
    (h.amp_diff e h.nil (t := r) (by rwa [sub_zero]) j ψ)).mono (by linarith)

theorem ears (i) : (E).ears i = waveMass ((E).wave i) := by
  let y := E
  have a : y.toBud.Air := (h.stop.ledger (Permit.port_zero ..)).air
  let b (i : Clr) := (if i = 0 then y.lam else 1) * waveMass (y.wave i)
  have mass : y.σ = ∑ i, b i := by
    refine sub_eq_zero.mp (zero_of_price fun _ => BarTheory.mass a Price.zero fun w hw => ?_)
    have e : y.X w = 0 := not_not.mp fun nz => by
      obtain ⟨_, rfl⟩ := h.carrier w nz
      exact hw _ rfl
    rw [e, quiet_mass]
    exact Price.zero
  change y.ears i = _
  rw [Stem.ears]
  split
  · next hi =>
      subst i
      rw [mass, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
      rw [show b 1 = waveMass (y.wave 1) from by simp only [b, ite_eq_right clr_one_ne_zero, one_mul]]
      exact add_sub_cancel_right _ _
  · rfl

end Carousel

structure Matinee (p : Pose) (V : KS2 → K) (ν : Word) (z : Vars) : Prop extends
    Carousel p V ν r z where
  script : (spine p V ν).Ember true r z
  small : Price r z

namespace Matinee
variable (h : Matinee p V ν z)
include h

theorem ears_all : (E).ears = p.ears := h.script.ears.trans h.aligned.energy

theorem gain : (s).gain z = p.ears :=
  funext fun i => by rw [h.script.gain, ← h.toCarousel.ears, h.ears_all]

theorem level : (E).b = - integralZ kProb2 V := h.script.b

theorem posed : Posed p V E ((s).heat z) where
  ready := h.script.ready
  can := h.can
  ears := h.ears_all
  w := (Reads.one.rotate_mulVec (.rep (s).w)).eq (.rep _)
    (.of_forall (by intro; rw [S3.rotate_one, Matrix.one_mulVec]; rfl))
  b := h.level
  field n := by
    have e : KS2.rotate 1 n = n :=
      (Reads.one.ks2_rotate (.rep n)).eq (.rep n) (.of_forall (S2.rotate_one _))
    change (s).W (KS2.rotate 1⁻¹ n) = _
    rw [inv_one, e, h.level, ← sub_eq_add_neg]
    rfl
  pole := h.pole
  carrier := h.carrier
  norm w := (h.norm w).mono (by linarith)
  energy e := (h.ears _).symm.trans (by rw [h.ears_all]; exact color_clr _ _)
  eqn := h.script.G
  knobs := by
    intro i
    rw [h.script.heat]
    exact (((h.stop.cost i).2.div plume_price.low).smul
      (h.small.2.2.2.2.2.1 i)).mono (by linarith)
  inactive hi := h.script.idle (by rw [← ember_pin (primary := true) (z := z)]; exact hi)
  tilt i := by rw [h.script.heat]; simp [h.rest.geo]
  const := h.flat_profile
  web := h.web
  error _ _ _ := h.error _ _ _ h.small

end Matinee

end Portrait

/-!
### Primary session

Continuing axial solutions.
-/

variable [BarTheory] [KGeom] [RibbonTheory] [MomentTheory]

namespace Matinee

variable {p : K → Pose} {V : K → KS2 → K} {ν : K → Word} {z : K → Vars}
local notation "s[" t "]" => spine (p t) (V t) (ν t)
local notation "E[" t "]" => ember s[t] true (z t)

theorem path (h : ∀ t ∈ delta, Matinee (p t) (V t) (ν t) (z t))
    (a : Arc (fun t => s[t])) (b : Arc z) :
    Arc (fun t => (s[t]).heat (z t)) ∧
    Arc (fun t => (E[t]).nu) ∧
    (∀ e j, Arc (fun t => part (p t) e j (E[t]).X)) ∧
    ((∀ t ∈ delta, Price 300 (p t - p 0)) → Arc (fun t => E[t])) := by
  have u := PayloadTheory.arc (fun _ ht => (h _ ht).stop.payload)
    ⟨a.2, .const _, .const _, .const _, .const _, .const _⟩ b
    (fun _ _ => by simp only [spine, sub_self]; exact High.zero)
  refine ⟨?_, fun i => (Arc.const (plume^2)⁻¹).mul (u.1.2.2.2.1 i),
    fun e j ψ => ?_, fun near => ?_⟩
  · intro i
    have rate : Arc (fun t => (s[t]).gain (z t) i / (s[t]).ell) :=
      (((a.2.1 i 0 0).mul (.const 2)).mul (.const plume⁻¹)).congr fun t ht => by
        rw [(h _ ht).gain]
        change (p t).ears i / 2 * 2 * plume⁻¹ = (p t).ears i / plume
        ring
    intro k
    exact (rate.mul (b.2.2.2.2.2.1 i k)).congr
      (fun _ ht => (congrFun ((h _ ht).script.heat i) k).symm)
  · exact (BowlTheory.arc_pair (p := 0) (q := 0) (d := 0) (by norm_num) (fun t ht =>
      ⟨beta_price e, f_pos e, by simpa using f_price e, (h _ ht).band e j ψ⟩)
      (.const _) (.const _) (u.2.2.1 _ j ψ)
      (fun _ _ => by simp [High.zero])).1.congr (fun _ ht => ((h _ ht).profile ..).symm)
  · refine (CoverTheory.arc (fun _ ht => ⟨(h _ ht).stop, Permit.port_zero ..⟩)
      a b (.const 0) (fun i => .const |color beta i|) (fun t ht => ?_)).1
    simp only [motion, (h t ht).zero_freq, (h _ zero_mem_delta).zero_freq, spine, Pose.can,
      Prod.mk_sub_mk, sub_self]
    refine ⟨Price.zero, Price.zero, fun i => ?_, Price.zero, Price.zero, Price.zero, Price.zero⟩
    simp only [Pi.sub_apply]
    by_cases k : i ∈ Set.range clr
    · obtain ⟨e, rfl⟩ := k
      rw [color_clr, color_clr]
      exact (near t ht).1 _
    · rw [color_off _ _ k, color_off _ _ k, sub_self]
      exact Price.zero

end Matinee
end Seat

/-!
### Sharp primary comparison

Varying an axial sky at fixed pose.
-/

namespace RawSky
variable [Request] [Design] [Block]

variable [KGeom] [ArcTheory] {V U : KS2 → K}

theorem adjust (h : RawSky V) (e : EvenZ r U) (a : KS2.Axial U) (k : Price r U) :
    RawSky (V+U) where
  even := h.even.add e
  axial := h.axial.add a
  price := h.price.add (k.mono (by price []))
  grad n := by
    have hu := e.reg.hol n trivial
    have low i : Price 0 (kRderiv i U n) :=
      ((hu.pull_ksph (by price [])).price_difZ_disc
        (fun _ _ => k _) mem_disc_self (price_kRframe i n)).mono (by linarith)
    rw [KS2.grad, show (fun i => kRderiv i (V+U) n) =
        (fun i => kRderiv i V n) + (fun i => kRderiv i U n) from
      funext fun i => (((h.even.reg.hol n trivial).has_kRderiv i).add (hu.has_kRderiv i)).difZ,
      show ∀ x y : Fin 3 → K, cross3 (x+y) n.1 = cross3 x n.1 + cross3 y n.1 from by
        intro x y; funext i; fin_cases i <;> simp [cross3] <;> ring]
    refine (h.grad n).add ?_
    have term i j : Price 0 (kRderiv i U n * n.1 j) :=
      by simpa using (low i).mul ((exactPrice_ksph_val _).price j)
    intro i
    fin_cases i <;> simp [cross3] <;> exact (term _ _).sub (term _ _)

theorem interpolation [Loom] (F : (KS2 → K) → Vars)
    (bound : ∀ {X}, RawSky X → Price r (F X))
    (path : ∀ {X}, (∀ t ∈ delta, RawSky (X t)) → Arc X →
      (∀ t ∈ delta, Price r (X t - X 0)) → Arc (fun t => F (X t)))
    (h : RawSky V) (g : RawSky U) {q} (k : Price q (U-V)) :
    Price q (F U - F V) := by
  by_cases le : q ≤ r
  · exact ((bound g).sub (bound h)).mono le
  let c := mon (q-r)
  let X (t : K) := V + t • c⁻¹ • (U-V)
  have small t (ht : t ∈ delta) : Price r (t • c⁻¹ • (U-V)) :=
    ((mem_delta.mp ht).price.smul ((ExactPrice.mon _).inv.price.smul k)).mono (by linarith)
  have fit t (ht : t ∈ delta) : RawSky (X t) := h.adjust
    (((g.even.sub h.even).smul _).smul _) (((g.axial.sub h.axial).smul _).smul _) (small t ht)
  have y := path fit (.gline _ _) (fun t ht => by simpa [X] using small t ht)
  have hc : Price (q-r) c := .mon _
  rw [← show X c = U by unfold X c; rw [smul_inv_smul₀ (mon_pos _).ne', add_sub_cancel],
      ← show X 0 = V by simp [X]]
  refine Gauze.price fun e => ?_
  rw [e.sub]
  exact ((e.arc y).price_sub (q := q-r) (fun _ ht => e.price (bound (fit _ ht)))
    (hc.high (by linarith)) zero_mem_delta (by rwa [sub_zero])).mono (by linarith)

end RawSky

/-!
## Axial response for the primary KT system

(ADS hcell.) Passage through chart coordinates.
The L² norm of an axial forcing controls its profile amplitude
since it is flat in longitude. Phase
corrections are also under direct L² control. See `Seat.Encore.respond`.
-/

/-!
### Axial sheaves

Estimates at primary scale.
-/

variable [Request] [Design] [Book] [Block] [Loom]

section
open WGeo.Pose

/-- Carrier-only, axial, and L² controlled. -/
structure Filament (t : ℝ) (X : Sheaf) : Prop where
  carrier : CarrierOnly X
  axial : Sheaf.Axial Pose.wind X
  band (w) : Band 10 (X w)
  norm (w) : Price t (knorm2 (X w))

namespace Filament

variable {s t : ℝ} {X Y : Sheaf}

theorem blank (h : Filament t X) {w} (e : ¬ ∃ d, w = poseLabel d) :
    X w = 0 :=
  not_not.mp (mt (h.carrier w) e)

theorem mono (h : Filament t X) (e : s ≤ t) : Filament s X :=
  { h with norm := fun w => (h.norm w).mono e }

theorem zero : Filament t 0 where
  carrier := fun _ nz => (nz rfl).elim
  axial θ := Sheaf.act_zero ..
  band _ := .zero
  norm w := by rw [Pi.zero_apply, knorm2_zero]; exact Price.zero

theorem times (h : Filament t X) (k : ∀ w, ∃ a : KC, Price s a ∧ Y w = a • X w) :
    Filament (s+t) Y where
  carrier w nz := h.carrier _ (by
    obtain ⟨_, _, e⟩ := k w
    exact fun n => nz (by rw [e, n, smul_zero]))
  axial θ := by
    funext w
    obtain ⟨a, _, e⟩ := k w
    conv => lhs; rw [Sheaf.turn, Sheaf.act, e]
    change Sheaf.turn Pose.wind θ (a • X) w = _
    rw [Sheaf.turn, Sheaf.act_smulC, ← Sheaf.turn, h.axial θ]
    exact e.symm
  band w := by
    obtain ⟨a, _, e⟩ := k w
    rw [e]
    exact (h.band w).const_smul a
  norm w := by
    obtain ⟨_, b, e⟩ := k w
    rw [e, knorm2_smul]
    exact b.norm.mul (h.norm w)

theorem scale (h : Filament t X) {a : K} (k : Price s a) :
    Filament (s+t) (a • X) :=
  h.times (fun w => ⟨(a : KC), k.ofK, by rw [show (a : KC) = a • (1 : KC) by simp [KC.smul_def], smul_assoc, one_smul]; rfl⟩)

theorem neg (h : Filament t X) : Filament t (-X) := by
  simpa using h.scale Price.one.neg

section
variable [KIPTheory] [IntegrationTheory]

theorem add (h : Filament t X) (k : Filament t Y) : Filament t (X+Y) where
  carrier w nz := not_not.mp fun e => nz (by rw [Pi.add_apply, h.blank e, k.blank e, add_zero])
  axial θ := by rw [Sheaf.turn, Sheaf.act_add, ← Sheaf.turn, h.axial θ, k.axial θ]
  band w := (h.band w).add (k.band w)
  norm w := (h.band w).integrableZ.price_knorm2_add (k.band w).integrableZ
    (h.norm w) (k.norm w)

theorem sub (h : Filament t X) (k : Filament t Y) : Filament t (X-Y) :=
  sub_eq_add_neg X Y ▸ h.add k.neg

theorem sum {ι : Type} {I : Finset ι} {f : ι → Sheaf}
    (h : ∀ i ∈ I, Filament t (f i)) : Filament t (∑ i ∈ I, f i) :=
  Finset.sum_induction _ (Filament t) (fun _ _ => add) zero h

theorem kip (h : Filament t X) (k : Filament s Y) (w) :
    Price (t+s) (kip2 (X w) (Y w)) :=
  (h.band w).integrableZ.price_kip2 (k.band w).integrableZ (h.norm w) (k.norm w)

theorem close (b : ∀ w, Band 10 (X w))
    (h : ∀ q, ∃ Y, Filament t Y ∧ Price q (X-Y)) :
    Filament t X where
  band := b
  carrier w nz := not_not.mp fun e => nz (zero_of_price fun q => by
    obtain ⟨_, k, p⟩ := h q
    simpa only [Pi.sub_apply, k.blank e, sub_zero] using p w)
  axial θ := sub_eq_zero.mp (zero_of_price fun q => by
    obtain ⟨Y, k, p⟩ := h q
    have a : Price q (Sheaf.turn Pose.wind θ (X-Y)) := by
      intro w x
      simpa only [zero_add] using! (Price.phase _).smul (p w (spin (KS3.az θ)⁻¹ x))
    rw [show Sheaf.turn Pose.wind θ (X-Y) = Sheaf.turn Pose.wind θ X - Y from
      (eq_sub_iff_add_eq).mpr (by
        conv => lhs; rhs; rw [← k.axial θ]
        simp only [Sheaf.turn, ← Sheaf.act_add, sub_add_cancel])] at a
    simpa using a.sub p)
  norm w := by
    obtain ⟨Y, k, p⟩ := h (t + ↑(Nat.card (Cart.Index Sp))*10/2)
    have d : Band 10 (X w - Y w) := (b w).sub (k.band w)
    have sum := d.integrableZ.price_knorm2_add (k.band w).integrableZ
      ((d.price_knorm2 (p w)).mono (by linarith)) (k.norm w)
    simpa using sum

end

theorem harm (h : Filament t X) (w) (e : Harm w) : X w = 0 :=
  h.blank (by rintro ⟨_, rfl⟩; exact e _ rfl)

theorem clear (h : Filament t X) (C) : Carried C X := .harm h.harm

theorem rPhase (h : Filament t X) {α : Word} (k : Price s α) :
    Filament (s+t) (X.rPhase α) :=
  h.times fun w => by
    by_cases e : X w = 0
    · exact ⟨0, Price.zero, by simp [Sheaf.rPhase, e]⟩
    obtain ⟨d, rfl⟩ := h.carrier _ e
    refine ⟨_, ?_, rfl⟩
    rw [show α ⬝ᵥ Stem.car (clr d) = α (clr d) by simp [Stem.car]]
    simpa using Price.I.mul (k _).ofK

theorem tap [KIPTheory] [IntegrationTheory] (h : Filament t X) (k : Filament s Y) :
    Price (t+s) (phaseTap 0 X Y) := by
  intro i
  rw [tap_on_car _ _ k.harm]
  simpa using two_exact.price.mul (h.kip k _).im.neg

theorem column {m : Stem} (h : Filament t m.X) (i)
    (k : m.Active i → ExactPrice (2*t) (m.number i)) :
    Filament (-t) (m.phCol i) := by
  rw [Stem.phCol]
  split
  swap; · exact .zero
  rw [show -t = -(2*t)+t by ring]
  refine h.times fun w => ?_
  by_cases e : w = Stem.car i
  · subst w
    refine ⟨(m.number i)⁻¹ • KC.I, ?_, by rw [smul_assoc, Pi.single_eq_same]; rfl⟩
    simpa using (k ‹_›).inv.price.smul Price.I
  · exact ⟨0, Price.zero, by simp [e]⟩

end Filament

end

/-!
### Primary response

Small axial variations.
-/

variable [Through] [UniformPair]

namespace Seat
open WGeo.Pose WGeo.PoseTheory

local notation "q" => auxTop

structure Encore (p : Pose) (V : KS2 → K) (ν : Word) (z : Vars) : Prop extends
    Matinee p V ν z where
  gig : (spine p V ν).Gig true r r z
  refund {b} :
    let a := spine p V ν
    let y := a.answer r r z false b
    (a.venue r r q).Fit b → b.Rest → Price (-0.001) b →
    y.Rest ∧ Price (-0.002) y

def flute (P : Sheaf) : Aux := { (0 : Aux) with y.X := P }
def baton (w : Word) : Aux := { (0 : Aux) with phase := w }

-- Internal diagram lemmas work over the same background theory throughout;
-- this keeps intermediate lemmas easy to add, reorder or extract.

set_option linter.unusedSectionVars false
variable [PoseTheory] [KGeom] [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory] [Kinematics]
variable [TubeTheory] [LinChangeTheory] [KIPTheory] [MomentTheory]
variable [RibbonTheory] [IntegrationTheory] [GenericTheory]
variable [FitKit.Sheaves] [ElemTheory] [CellarTheory]
variable [WardLaw] [HighCellarTheory] [ChaseTheory] [AFTheory]
variable [ArcTheory] [BarTheory] [CoverTheory]
variable [SingleTheory] [Degree.PairTheory]
variable {p : Pose} {V : KS2 → K} {ν : Word} {z : Vars}
local notation "s" => spine p V ν
local notation "x" => atZ s z
local notation "v" => venue s r r q
local notation "E" => ember s true z
local notation "F" => Sheaf.Fits (Stem.can E) false q
local notation "L" => Stem.out E false
local notation "T" => ticket s true z false

namespace Encore
variable (h : Encore p V ν z)
include h

theorem tour : (s).Tour true r r z q false false :=
  h.gig.tour h.gig.top_r le_rfl le_rfl (Bool.false_le _)

theorem wide : Carousel p V ν q z :=
  ⟨h.tour.start, h.calm, h.rest⟩

theorem band {X} (f : F X) (w) : Band 10 (X w) :=
  ((f.plain h.tour.bed).band w).band

theorem seed : Filament r (E).X :=
  ⟨h.carrier, h.axial, h.band h.tour.ready_up.fits.X, h.posed.norm⟩

theorem column (i) : Filament (-r) ((E).phCol i) :=
  h.seed.column i fun hi => by
    simpa only [h.ec] using (h.tour.number (ember_active ▸ hi)).2

open Engine
local notation "S" => satchel s r r q
local notation "o" => ((0, z) : K × Vars)
local notation "D" => Wallet.ball S 300 o

theorem flick {a : K × Vars} (k : o+a ∈ D) (l : a.2.Rest)
    {t} (g : Price t a) :
    Filament (r+t-101*(q-r)) ((s).puff (o+a) - (s).puff o).X := by
  have u : Carousel p V ν q (z+a.2) :=
    ⟨(h.tour.start.persist k).1, h.calm, h.rest.add l⟩
  let B := (s).ember true (z+a.2)
  change Filament _ (B.X-(E).X)
  have f : Filament (r-(q-r)) B.X :=
    ⟨u.carrier, u.axial, h.band (h.tour.socket_buf k).fits.X, u.norm⟩
  have d := f.sub (h.seed.mono (by linarith [h.gig.top_r]))
  exact { d with norm := u.diff h.wide (by rw [add_sub_cancel_left]; exact g.2) }

/-- Axial variation remains a filament; the small loss in the exponent
absorbs the bandwidth enlargement at the target width. -/
theorem dress {y} (f : (v).Fit y) (a : y.Rest) (g : Price (-0.002) y) :
    Filament (r-0.01) ((s).dress z (0, y)).y.X := by
  have b := carry_zero f g
  refine .close (h.band (h.tour.holds b.has).X) fun t => ?_
  let d := max 300 t + 1000
  have k : 300 ≤ d+ -0.002 := by unfold d; linarith [le_max_left 300 t]
  have w := b.smul (Price.mon d)
  have n := h.flick (Wallet.add_mem_ball Wallet.ball_self (w.mono k)) (a.smul _) w.price
  exact ⟨_, ((n.scale (ExactPrice.mon _).inv.price).mono (by price [])),
    ((port_secant h.tour.cloud b k).mono (by unfold d; linarith [le_max_right 300 t])).2.2.2.2.2⟩

/-- Settling outstanding phase slots does not spoil the filament. -/
theorem settle {b c : Aux} {t} (g : Filament t c.y.X)
    (b0 : b.phase = 0) (c0 : c.phase = 0) :
    Filament t (settle E false b c).y.X := by
  have k : Price (-r+t) (b-L c).phase := by
    rw [Aux.sub_phase, b0, zero_sub]
    apply Price.neg
    intro i
    rw [Stem.port_phase]
    split
    · exact (two_exact.price.mul ((h.column i).kip g (Stem.car i)).re).mono (by linarith)
    rw [c0]; exact Price.zero
  exact g.add ((h.seed.rPhase k).mono (by linarith))

end Encore

/-!
### Encoding axial forcings

Measure them by physical L² norm.
-/

namespace Encore
variable (h : Encore p V ν z)
include h

variable {P} (f : Sheaf.Fits ((spine p V ν).ember true z).can false q P) (g : Filament (-r) P)
include f g
local notation "y" => rows s x P
local notation "A" => rawAmp s x P
local notation "U" => rawState s x P

theorem strand : (s).Strand true r r q z 1.1 P :=
  ⟨h.wide.stop, h.wide.stop.panorama, false, Bool.false_le _, f.mono h.wide.stop.panorama.ge⟩

theorem ride (θ) : (s).ride θ (s).frm (s).χ P = P := by
  rw [Seat.ride, orb, show (s).frm = 1 from rfl, inv_one, mul_one, one_mul,
    sub_self, zero_add, h.aligned.wind]
  exact g.axial θ

theorem resting : (y).Rest := by
  apply Vars.port_rest
  · intro θ
    have e := (h.strand f g).rows_step θ (s).frm (s).χ
    rw [h.calm.port_next, h.rest.turn, h.ride f g] at e
    exact e.symm
  funext w
  exact not_not.mp fun nz => by
    obtain ⟨k, _, b⟩ := (s).rows_harm_nonzero _ _ nz
    exact b (g.harm _ k)

theorem f_zero : (y).f = 0 := by
  funext i j ψ
  have b := (h.strand f g).mean i j
  rw [show (y).f i j = fun _ => (y).f i j 0 from funext ((h.resting f g).f i j),
    circleZ_const] at b
  exact ((h.resting f g).f i j ψ).trans b

variable {i : Clr} (hi : (spine p V ν).Active i)
include hi

theorem spool : Spool q r (A i) where
  web j := by simpa only [h.wide.pc, h.wide.ec] using ((h.tour.strand f).amp hi).web j
  flat j ψ := by
    have e := (h.strand f g).amp_step ψ (s).frm (s).χ hi
    rw [h.calm.port_next, h.rest.turn, h.ride f g] at e
    simpa [rowRoll, dyeStep] using congrFun (congrFun e j) ψ

theorem readout : Price (-(q-r)) (A i) := by
  have k := h.tour.strand f
  have t := k.stop.walls.tuned k.hole hi
  have e := t.render_recover (k.tube (port_car_pure _ i))
  have d : ((s).line i).render (s).ell ((s).g x i) (A i) =
      (s).ell^2 • P (Stem.car i) :=
    (LinearMap.map_smul_of_tower (((s).line i).renderLinear ..) ((s).ell^2) _).trans
      (congrArg ((s).ell^2 • ·) e)
  rw [show (v).reset q = v from rfl, h.wide.pc, h.wide.ec] at t
  refine ((h.spool f g hi).drop t (t := r) ?_).mono (by linarith)
  rw [d, knorm2_smulK]
  exact ((h.tour.ell.price.pow 2).abs.mul (g.norm _)).mono (by push_cast; linarith)

theorem state : Price (-(q-r)) (U i) := by
  intro j ψ
  have k := h.tour.strand f
  have b := k.staves.carriers hi j
  have a := k.mf hi j ψ
  rw [h.wide.ec] at a
  have c : Price 0 ((s).tint x i j ψ) := by
    rw [← price_norm_iff, k.stop.hue hi j ψ]
    exact Price.one
  exact (a.inv.price.smul (c.conj.smul
    (price_qStd b.beta (b.freq ψ).1 (h.readout f g hi j ψ)))).mono (by linarith)

omit hi

theorem row_price : Price (-0.001) y := by
  have k := h.tour.strand f
  have rows' i : Price (-0.001) ((y).m i) ∧ Price (-0.001) ((y).u i) := by
    by_cases hi : (s).Active i
    swap
    · rw [(k.blank hi).1, (k.blank hi).2.2]; exact ⟨Price.zero, Price.zero⟩
    suffices ∀ j ψ, Price (-0.001) ((y).m i j ψ) ∧ Price (-0.001) ((y).u i j ψ)
      from ⟨fun j ψ => (this j ψ).1, fun j ψ => (this j ψ).2⟩
    intro j ψ
    have a := (k.actual.u i).web j
    have b := (k.state i).web j
    have c := (k.base.u i).web j
    rw [h.wide.pc, h.wide.ec] at a b c
    have d := k.stop.skin.u_price i j ψ
    have e := h.state f g hi j ψ
    have m := price_kip (a.band ψ) (b.band ψ) d e
    refine ⟨m.re.mono (by price []), ?_⟩
    have n : Price (-3*(q-r)) (across ((x).u i j ψ) (U i j ψ)) :=
      (e.mono (by price [])).sub ((m.smul d).mono (by linarith))
    have u := k.stop.u i j ψ
    exact (n.mono (by price [])).sub
      (((price_kip (c.band ψ) ((a.across b).band ψ) u n).smul u).mono (by price []))
  exact ⟨fun i => (rows' i).1, by change Price _ (y).f; rw [h.f_zero f g]; exact Price.zero,
    fun i => (rows' i).2, Price.zero, Price.zero, Price.zero,
    by change Price _ (y).harm; rw [(h.resting f g).harm]; exact Price.zero⟩

end Encore

/-!
### Playing the axial KT response

Use the phase column and then sharp row estimates.
-/

namespace Encore
variable (h : Encore p V ν z)
include h

theorem flute_fit {P} (f : F P) : (flute P).Fits (E).can false q :=
  { (show (0 : Bud).Fits _ false _ from .zero) with X := f }

theorem flute_insert {P} (a : (E).Output q (flute P)) (g : Filament (-r) P) :
    Filament (r-0.01) ((s).insertCoin true r r z false (flute P)).y.X := by
  have e : T (flute P) = (s).rows x P := by
    rw [ticket_apply, show (flute P).geo = 0 from rfl, map_zero]
    exact add_zero _
  have k := h.tour.ticket_fit a
  obtain ⟨u, w⟩ := h.refund k (e.symm ▸ h.resting a.fits.X g) (e.symm ▸ h.row_price a.fits.X g)
  exact h.settle (h.dress (h.tour.works.fits k) u w) rfl rfl

variable {P : Sheaf}
local notation "τ" => phaseTap 0 P (Bud.X (Stem.toBud E))
local notation "b" => baton τ
local notation "C" => (∑ i, τ i • Stem.phCol E i)

theorem baton_fit : (b).Fits (E).can false q := Bud.Fits.zero

theorem baton_out : L b = flute C := by
  have y : (b).y = 0 := rfl
  refine Aux.ext (Bud.ext rfl rfl rfl rfl ?_ ?_) ?_ ?_
  · funext i
    rw [Stem.port_nu, y, Stem.dEars, difZ_dir_zero]
    split <;> rfl
  · rw [Stem.port_X, Stem.cols, y, Stem.dG, difZ_dir_zero,
      show (b).geo = 0 from rfl, show (b).phase = τ from rfl]
    simp; rfl
  · funext i
    rw [Stem.port_geo, y, Stem.dPins, difZ_dir_zero]
    split <;> rfl
  · funext i
    rw [Stem.port_phase, y]
    split
    · rw [Stem.phaseTest, Bud.zero_X, Pi.zero_apply, kip2_zero_right]
      simp; rfl
    · exact h.tour.ready_up.tap_dead ‹_› _

theorem diff : flute (P-C) = flute P - L b := by
  rw [h.baton_out]
  exact Aux.ext (Bud.ext (sub_self _).symm (sub_self _).symm (sub_self _).symm
    (sub_self _).symm (sub_self _).symm rfl) (sub_self _).symm (sub_self _).symm

theorem respond (f : F P) (g : Filament (-r) P) :
    Filament (r-0.01) ((E).back true false (flute P)).y.X := by
  have u : Filament (-r) (P-C) :=
    g.sub (.sum fun i _ => ((h.column i).scale (g.tap h.seed i)).mono (by linarith))
  have a : (E).Output q (flute (P-C)) := {
    fits := by
      rw [h.diff]
      exact (h.flute_fit f).sub (h.tour.exam.out _ h.baton_fit)
    clear := u.clear _
    w := rfl
    W := rfl
    nu _ := rfl
    geo _ := rfl
    phase _ := rfl
    tap i := by
      by_cases e : (E).Active i
      swap; · exact h.tour.ready_up.tap_dead e _
      rw [h.diff, Aux.sub_y, Bud.sub_X, phaseTap_bilinear.sub_left,
        h.tour.ready_up.signal h.tour.solved (Bool.false_le _) h.baton_fit, ite_eq_left e]
      exact sub_self _ }
  obtain ⟨k, n⟩ := h.tour.insert a rfl
  rw [h.tour.saved (h.gig.grand le_rfl) (Aux.Fits.add (h.baton_fit (P := P)) k)
      (by rw [h.tour.exam.out_add _ h.baton_fit k, n, h.diff, add_sub_cancel]),
    Aux.add_y, Bud.add_X, show (b).y.X = 0 from rfl, zero_add]
  exact h.flute_insert a u

end Encore
end Seat

/-!
## The primary solution at fixed pose

Sharp primary cell estimates (ADS hcell).
-/

local notation "M" => Meter.preset

section
def paint (p : Pose) (V : KS2 → K) : Vars :=
  (primarySeat p V).solve M

@[instance_reducible] def runPreset : Preset where
  cell p V := (primarySeat p V).ember true (paint p V)
  knobs p V := (primarySeat p V).heat (paint p V)

class Fresco [Preset] : Prop where
  cell (p V) : Preset.cell p V = (primarySeat p V).ember true (paint p V)
  knobs (p V) : Preset.knobs p V = (primarySeat p V).heat (paint p V)

theorem runFresco : @Fresco _ _ _ _ _ _ _ runPreset := by
  let := runPreset
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable [SolTheory] [PrimarySeed] [ReleaseTheory]

theorem paint_matinee {p : Pose} {V} (h : p.Valid) (k : RawSky V) :
    Seat.Matinee p V (primaryNu p V) (paint p V) := by
  have a := PrimarySeed.head h k
  have b := a.resolution
  refine ⟨⟨b.spot, a.rest rfl, b.rest rfl⟩, ReleaseTheory.ember b.toHot, ?_⟩
  have t := b.ball.light.price
  simpa only [Meter.toll, Meter.m_primary (show (M).primary = true from rfl),
    zero_mul, neg_zero, zero_add] using! t

omit [ReleaseTheory] in
theorem paint_arc {p : K → Pose} {V : K → KS2 → K}
    (h : ∀ t ∈ delta, (p t).Valid ∧ RawSky (V t))
    (a : Arc p) (b : Arc V)
    (k : ∀ t ∈ delta, Price 0.0001 (p t - p 0, V t - V 0)) :
    Arc (fun t => paint (p t) (V t)) := by
  have e : Price (if (M).primary then 0 else 40*(M).H) (1:K) := Price.one
  simpa only [one_mul] using! (PrimarySeed.arc h a b k).arc e

theorem paint_lip [KGeom] [ArcTheory] {p : Pose} {V U} (h : p.Valid) (b : RawSky V)
    (c : RawSky U) {q} (k : Price q (U-V)) :
    Price q (paint p U - paint p V) :=
  RawSky.interpolation (paint p) (fun d => (paint_matinee h d).small)
    (fun e f g => paint_arc (fun t ht => ⟨h, e t ht⟩) (.const _) f fun t ht =>
      ⟨by rw [sub_self]; exact Price.zero, (g t ht).mono (by price [])⟩)
    b c k

variable [Preset] [Fresco] [SpineTheory]
variable [PoseTheory] [PayloadTheory] [MoldTheory] [CoverTheory] [BowlTheory]
variable [Kinematics] [ArcTheory] [KIPTheory] [IntegrationTheory]
variable [WallTheory] [TubeTheory] [LinChangeTheory] [GenericTheory] [BarTheory]
variable [KGeom] [RibbonTheory] [MomentTheory]

theorem runPresetOK : PresetOK where
  posed h k := by
    rw [Fresco.cell, Fresco.knobs]; exact (paint_matinee h k).posed
  joint g a b := by
    simp only [Fresco.cell, Fresco.knobs]
    have j := PrimarySeed.joint g a b
    have u := CoverTheory.joint (fun t ht => ⟨_, _, _, (j.head t ht).resolution.spot,
      Seat.Permit.port_zero ..⟩) j.joint (SolTheory.joint j) (.const _)
    exact ⟨u.2.1, u.2.2.1⟩
  arc g a b k := by
    simp only [Fresco.cell, Fresco.knobs]
    exact Seat.Matinee.path (fun t ht => paint_matinee (g t ht).1 (g t ht).2)
      (SpineTheory.arc (fun t ht => (g t ht).2) a b (PrimarySeed.arc g a b k).base.2.2.2.1)
      (paint_arc g a b k)
  lip h b c k w := by
    rw [Fresco.cell, Fresco.cell]
    exact ((paint_matinee h c).toCarousel.diff (paint_matinee h b).toCarousel
      (paint_lip h b c k) w).mono (by linarith)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.runPreset
  SmoothBranching.ADS.Wave.Mem.runFresco SmoothBranching.ADS.Wave.Mem.runPresetOK

end

/-!
## The tuned primary

Responses and KT solution.
-/

variable [Preset] [Fresco] [Prime] [PrimeOK]

namespace Crown

local notation "V" => compensator (Bud.X (Stem.toBud Prime.stem))
local notation "s" => primarySeat Prime.pose V
local notation "z" => paint Prime.pose V
local notation "ν" => primaryNu Prime.pose V

theorem cell : (s).ember true z = Prime.stem :=
  (Fresco.cell ..).symm.trans PrimeOK.cell

theorem heat : (s).heat z = 0 :=
  (Fresco.knobs ..).symm.trans PrimeOK.knobs

variable [PrimeLaws]

variable [SolTheory] [PrimarySeed] [ReleaseTheory]

omit [Fresco] in
theorem showtime : Seat.Matinee Prime.pose V ν z :=
  paint_matinee PrimeLaws.valid PrimeOK.raw

omit [ReleaseTheory] in
theorem ember : EmberPrimary where
  get := ⟨s, z, (PrimarySeed.head PrimeLaws.valid PrimeOK.raw).resolution.toHot, cell⟩

variable [PresetOK] [MajorClear]

omit [PrimarySeed] [ReleaseTheory] [SolTheory] [Fresco] in
theorem major : (s).Major := by
  have g := PresetOK.posed PrimeLaws.valid PrimeOK.raw
  rw [PrimeOK.cell] at g
  apply MajorClear.major PrimeOK.raw
  rw [g.field, add_sub_cancel_right]

theorem dial : (s).Dial true r r z :=
  major.head.dial (showtime.script.silent.mp heat)

theorem hardy : (s).Hardy true r r z where
  toHot := dial.toHot
  skew := major.skew
  hardy_price := showtime.small.mono (by rw [show weaveScale true = a₀ from rfl]; price [])
  freq := showtime.small.2.1.mono (by rw [show weaveScale true = a₀ from rfl]; price [])

variable [IrregularTheory]

theorem encore : Seat.Encore Prime.pose V ν z where
  toMatinee := showtime
  gig := ⟨dial, IrregularTheory.half hardy⟩
  refund f a k := by
    have g := major.head.sensitive Meter.preset_good.top (Bool.false_le _)
    obtain ⟨u, w⟩ := g.rest rfl f a k
    exact ⟨u, w.mono (by price [(M).m_cost auxTop, (M).a_cost])⟩

theorem chorus {P R : Type} [Reps P R] (U : Set P) :
    Seat.Chorus U (fun _ => s) true (fun _ => r) (fun _ => r) (fun _ => z) where
  answer b j k _ l := SolTheory.returner_joint (major.joint U)
    (fun t ht => ⟨l, b t ht, k t ht⟩) j
  half b a j k := IrregularTheory.joint (major.joint U).joint
    (SolTheory.joint (major.joint U)) (fun _ _ => ⟨_, _, hardy⟩) j
    (fun t ht => ⟨b t ht, a t ht, k t ht⟩)

variable [KGeom] [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory] [Kinematics]
variable [TubeTheory] [LinChangeTheory] [KIPTheory] [MomentTheory]
variable [RibbonTheory] [IntegrationTheory] [GenericTheory]
variable [FitTheory] [ElemTheory] [CellarTheory]
variable [WardLaw] [HighCellarTheory] [ChaseTheory] [AFTheory]
variable [ArcTheory] [BarTheory]
variable [SingleTheory] [Degree.PairTheory]

theorem kt [PoseTheory] [CoverTheory] : PrimeKT where
  perfect := cell ▸ encore.gig.perfect
  joint j k f := by
    rw [← cell] at f ⊢
    exact ReleaseTheory.joint (fun _ _ => dial) (fun _ _ => encore.gig.half)
      (major.joint _).joint (SolTheory.joint (major.joint _)) (chorus _) f j k
      (Bool.false_le _)
  response f c a k := by
    rw [← cell] at f ⊢
    have g := encore.respond f ⟨c, a, encore.band f, k⟩
    exact ⟨g.carrier, g.axial, g.norm⟩

open Pr

theorem probe [Tide] [Chime] [FloodLaw] [PulseClearTheory] : ProbePrimary where
  get := by
    obtain ⟨_, _, u, w⟩ := major.notes
    have h : (s).Minstrel M := ⟨major.head, encore.gig⟩
    rw [← cell]
    exact ⟨_, _, h.voice u fun t f g => w t f (by cases t <;> first | rfl | cases g)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Crown.ember
  SmoothBranching.ADS.Wave.Mem.Crown.kt SmoothBranching.ADS.Wave.Mem.Crown.probe

end Crown

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
