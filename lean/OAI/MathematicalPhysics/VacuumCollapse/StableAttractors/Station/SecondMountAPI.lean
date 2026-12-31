module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondHomeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondEncounter -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.NearId -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthConeTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Barrier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeForgeAPI

-- internal

/-!
# The lineup mounting theorem

Following [V] I/K: prepare the whole packet geometry of a venue
for a finite lineup of nominal ports just from the tests on individual
rays and their interactions, with any home affording the predicted
records.

## Coordinates on one beam

Local coordinates/IFT part of mounting. Nominal label and axis
fixed by the port. The limiting ray map to comoving positions
is a diffeomorphism near this label (past rank and contact).
This gives the sail as well as coordinates to analyze packets in
the far tail.

That the packets give off-vertex coordinates all the way to the
vertex is proved by considering any sequence of possible collisions
or rank defects as aperture tends to zero:
* At finite times off vertex, sky rank and contact.
* Near vertex, polar coordinates through the vertex.
* In the tail, the comoving map is close to its limit, hence
  (using sail labels) close to identity.

Hence the beam decoder and sail. Uses a slightly extended terminal
time and slightly larger aperture to avoid boundary issues.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

open scoped Accelerate FastAdditive
set_option autoImplicit false
noncomputable section

-- begin internal

section
namespace Install

open Set Filter Topology Ray Cyl Veil Kernel Wedge
variable {c : Source.Config}

section
def axis (s : Station c) (p : Port) := Axis.atPoint s.glass p.1

def origin (p : Port) := X.cons p.time p.2

def launch (s : Station c) (p : Port) (x : Pt) : Spot :=
  (x 0, Sky.phase s.glass ((axis s p).pos (x 0)) (X.tail x))

def shoot (s : Station c) (p : Port) := (axis s p).fire s.glass

def beam (s : Station c) (p : Port) (hi : ℝ) (dec : Pt → Pt) : Beam :=
  ⟨axis s p, origin p, hi, dec⟩
end

variable [c.Ready] {s : Station c} {p : Port} (hp : s.Sight p) (hs : s.Good)
variable {x y : Pt} {t u : ℝ}

local notation "o" => (origin p)
local notation "a" => (axis s p)
local notation "G" => s.glass
local notation "L" => (launch s p)

set_option linter.unusedSectionVars false -- work under [c.Ready] throughout

open StageRay

section

lemma launch_reg (ha : (a).GoodAt G (x 0)) : CAt ⊤ L x :=
  let h0 := c_head (x := x) (k := ⊤) contDiffAt_id
  h0.prodMk (CAt.thenPost ((h0.thenPost ha.pos_reg).prodMk (c_tail contDiffAt_id))
    (Sky.phase_reg ha.at_pos (X.tail x)))

include hp

lemma label : Label o := by simpa [Label, origin] using hp.unit

include hs

lemma axis_good : (a).GoodAt G (o 0) :=
  Axis.good_atPoint (eventually_temporal_clear (hs.clear_inside hp.inside))

lemma axis_eq : (a).pos (o 0) = p.1 :=
  Axis.pos_atPoint ((temporal_clear (hs.clear_inside hp.inside)).of_le le_top)

lemma launch_eq : L o = (p.time, s.aim p) := by
  rw [launch, axis_eq hp hs, aim, ang_of_mem hp.unit]
  simp [origin]

lemma launch_tendsto : Tendsto L (𝓝 o) (𝓝 (p.time, s.aim p)) :=
  launch_eq hp hs ▸ (launch_reg (axis_good hp hs)).continuousAt

lemma pilot : s.Pilot p.time (s.aim p) := ⟨(hp.view hs).ne, (hp.view hs).inside⟩

lemma lt_reach : p.time < s.reach p := (pilot hp hs).time_gt hs

end

section

def Flown (s : Station c) (p : Port) (x : Pt) (t : ℝ) :=
  Segment s.glass (launch s p x).1 t (launch s p x).2 s.clear

lemma Flown.mem (h : Flown s p x t) : shoot s p x t ∈ s.clear :=
  Segment.mem h

lemma Flown.clear (h : Flown s p x t) : (a).Clear G x t :=
  Segment.subset h (fun _ => eventually_temporal_clear)

lemma Flown.seg (h : Flown s p x t) : Segment G (L x).1 t (L x).2 (tube 1) :=
  Segment.subset h clear_subset_tube

lemma Flown.near (h : Flown s p x t) (ha : (a).GoodAt G (x 0)) :
    ∀ᶠ z in 𝓝 (x, t), Flown s p z.1 z.2 :=
  ha.segment_near isOpen_clear h

include hp hs

lemma flown (ht : t ≤ s.reach p) : Flown s p o t := by
  rw [Flown, launch_eq hp hs]
  rcases ht.lt_or_eq with ht|rfl
  · exact (pilot hp hs).before hs ht
  · exact ((pilot hp hs).through hs hp.cross).self_of_nhds

lemma shoot_reg {t} (ht : Flown s p o t) :
    CAt ⊤ (fun z => shoot s p z.1 z.2) (o, t) :=
  ht.clear.fire_reg (axis_good hp hs)

end

/-! ### Two rank arguments

We test the kernel of each label-to-position map extended by a **spare**
radius. The angular step common to both uses sky rank: a tangent-plane
variation with no vertex-time variation and no position variation is zero.
Contact pairs position variation with momentum to read off vertex-time
variation.

For finite off-vertex times, use `Axis.spare` directly (also varying
observation time). For the tail, `store` gives comoving position at −∞.
-/

lemma angular_kernel {f : Pt → X 3} (hx : Label x)
    (hr : SkyRank (fun d => f (X.cons (x 0) d)) (X.tail x))
    {v : Pt} (hf : Moves f x v (f x) 0)
    (hclock : v 0 = 0) (hrad : fderiv ℝ radius x v = 0) : v = 0 := by
  have hm := ((Moves.id x v).tail.len hx.ne).velocity
  change fderiv ℝ radius x v = _ at hm
  rw [show len (X.tail x) = 1 from hx.radius_eq, div_one, hrad] at hm
  have hi := ((Moves.const (X.tail x) (X.tail v) (x 0)).cons (Moves.id _ _)).change
    (X.cons_tail x) (hclock ▸ X.cons_tail v)
  have hv := hr _ hm.symm (hi.trans hf).velocity
  rw [← X.cons_tail v, hclock, hv]
  simp

lemma moves_reel (hx : Label x) (v : Pt) : Moves reel x v x (fderiv ℝ reel x v) :=
  (Moves.of_diff ((reel_reg hx.radius_pos').diff le_top)).change hx.reel_eq rfl

lemma sky_transfer {f : Spot → X 3} (hp : s.Sight p) (hs : s.Good)
    (df : DifferentiableAt ℝ (fun q => f (p.time, ((s.aim p).1, q))) (s.aim p).2)
    (hf : ∀ r : ℝ, 0 < r → f (p.time, Ray.dil r (s.aim p)) = f (p.time, s.aim p))
    (hr : SkyRank (fun q => f (p.time, ((s.aim p).1, q))) (s.aim p).2) :
    SkyRank (fun d => f (L (reel (X.cons (o 0) d)))) (X.tail o) := by
  simp only [launch, reel, X.cons_zero, X.tail_cons, axis_eq hp hs]
  rw [show X.tail o = p.2 by simp [origin]]
  exact Lobby.rank_port (ne_zero_of_mem_shell hp.unit)
    (temporal_clear (hs.clear_inside hp.inside)).temporal df hf hr

section
include hp hs
variable (ht : t ≤ s.reach p) (hne : t ≠ p.time)
include ht hne

lemma sky_shoot :
    SkyRank (fun d => X.tail (shoot s p (reel (X.cons (o 0) d)) t)) (X.tail o) := by
  have h := pilot hp hs
  have hs' := h.flight hs ht
  apply sky_transfer (f := fun z => X.tail (s.land z.1 z.2 t)) hp hs
  · simp only [land, event, X.tail_cons]
    exact Good.diff_sky hs'.1
  · exact fun r hr => congrArg X.tail (h.land_dil hs hr ht)
  · simp only [land, event, X.tail_cons]
    exact (hs.euler_rank hs').mp (hp.rank t ht hne)

lemma spare_kernel (w : Pt × ℝ) (e : fderiv ℝ ((a).spare G) (o, t) w = 0) : w = 0 := by
  have hx := label hp
  have ha := axis_good hp hs
  have hc := (flown hp hs ht).clear
  have hm := (Moves.of_diff ((hc.spare_reg ha hx).diff le_top)).change rfl e
  rcases w with ⟨v, dt⟩
  have he : dt = 0 := (Moves.id (o, t) (v, dt)).snd.eq (hm.fst.apply 0) (.refl ..)
  subst dt
  -- Thus already a kernel element at fixed time.
  have obs := Moves.const o v t
  have fix := ((Moves.id o v).pair obs).trans hm
  refine Prod.ext (angular_kernel hx (sky_shoot hp hs ht hne) fix.fst.tail ?_
    fix.snd.velocity) rfl
  -- Vertex-time variation is zero by contact.
  have hr := moves_reel hx v
  have fire := (hr.pair obs).trans (Moves.of_diff ((hc.fire_reg ha).diff le_top))
  have h := hc.contact ha hx (fderiv ℝ reel o v, 0)
  rw [fire.eq fix.fst (.refl ..), Prod.fst_zero, dotProduct_zero] at h
  exact (((Moves.id o v).apply 0).eq (hr.apply 0) (.refl ..)).trans h.symm

lemma decoder_finite : ∃ d, (a).Decodes G d o t := by
  have hx := label hp
  have ha := axis_good hp hs
  have hc := (flown hp hs ht).clear
  obtain ⟨j, hj⟩ := inverseAt (hc.spare_reg ha hx) le_top rfl (spare_kernel hp hs ht hne)
  rw [Axis.spare_eq _ _ hx] at hj
  refine ⟨fun y => (j (y, 1)).1, hc.decodes ha hx ?_ ?_⟩
  · filter_upwards [hj.left] with z hz hl
    exact congrArg Prod.fst (show j _ = z by rw [← (a).spare_eq _ hl]; exact hz)
  · exact ((CAt.thenPost (contDiffAt_id.prodMk contDiffAt_const) hj.reg).diff le_top).fst
end

def store (s : Station c) (p : Port) (x : Pt) : X 3 :=
  let z := launch s p (reel x)
  (s.flake z.1 z.2).1

structure Fair (s : Station c) (p : Port) (x : Pt) : Prop where
  axis : (Install.axis s p).GoodAt s.glass (x 0)
  pilot : s.Pilot (launch s p x).1 (launch s p x).2
  tail : s.airLabel (launch s p x).1 (launch s p x).2 ∉ s.poles

lemma fair (hp : s.Sight p) (hs : s.Good) : Fair s p o :=
  ⟨axis_good hp hs, by rw [launch_eq hp hs]; exact pilot hp hs,
    by rw [launch_eq hp hs]; exact hp.tail⟩

lemma Fair.near (h : Fair s p x) (hs : s.Good) : ∀ᶠ y in 𝓝 x, Fair s p y := by
  have l := (launch_reg h.axis).continuousAt.tendsto
  have c' := (hs.airLabel_reg (h.pilot.tube_mem hs) h.pilot.ne).continuousAt
  filter_upwards [l.fst_nhds.eventually h.axis.near, l.eventually (h.pilot.near hs),
    (c'.tendsto.comp l).eventually (hs.poles_finite.isClosed.isOpen_compl.eventually_mem h.tail)]
    with y hy hp hf
  exact ⟨hy, hp, hf⟩

local notation "S" => (store s p)

lemma store_reg (hs : s.Good) (hx : Label x) (h : Fair s p x) : CAt ⊤ S x := by
  apply (reel_reg hx.radius_pos').thenPost (g := fun y => (s.flake (L y).1 (L y).2).1)
  rw [hx.reel_eq]
  exact ((launch_reg h.axis).thenPost (h.pilot.flake_reg hs h.tail)).fst

lemma contact (hs : s.Good) (hx : Label x) (h : Fair s p x) (v : Pt) :
    (s.flake (L x).1 (L x).2).2 ⬝ᵥ fderiv ℝ S x v = -v 0 := by
  -- Launch variation for the normalized labels.
  have hm := (moves_reel hx v).trans (Moves.of_diff ((launch_reg h.axis).diff le_top))
  let w := fderiv ℝ L x (fderiv ℝ reel x v)
  rw [show fderiv ℝ S x v =
    fderiv ℝ (fun z => (s.flake z.1 z.2).1) (L x) w from
      (hm.trans (Moves.of_diff ((h.pilot.flake_reg hs h.tail).diff le_top).fst)).velocity,
    h.pilot.flake_contact hs h.tail]
  have he (y) : event (L y).1 (L y).2 = (a).pos (y 0) :=
    Sky.event_phase G ((a).pos (y 0)) (X.tail y)
  have hw := (hm.fst.cons hm.snd.fst).eq (((Moves.id x v).apply 0).deriv h.axis.vel)
    (.of_forall fun y => he (reel y))
  have hg := h.axis.at_pos.temporal
  rw [show X.cons w.1 w.2.1 = _ from hw, he, show cov _ 0 (L x).2.2 = _ from hg.cov_skyMom hx,
    neg_dotProduct, dotProduct_smul, hg.skyQ_normal]
  simp

structure Disk (s : Station c) (p : Port) (j : X 3 → Pt) (x : Pt) : Prop where
  label : Label x
  fair : Fair s p x
  load : CAt ⊤ j (store s p x)
  left : ∀ᶠ y in 𝓝 x, Label y → j (store s p y) = y
  right : ∀ᶠ z in 𝓝 (store s p x), Label (j z) ∧ store s p (j z) = z

section
include hp hs

lemma sky_store : SkyRank (fun d => S (X.cons (o 0) d)) (X.tail o) := by
  have h := pilot hp hs
  let f q := (s.flake p.time ((s.aim p).1, q)).1
  have df : DifferentiableAt ℝ f (s.aim p).2 :=
    ((CAt.thenPost (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
      (h.flake_reg hs hp.tail)).diff le_top).fst
  refine sky_transfer (f := fun z => (s.flake z.1 z.2).1) hp hs df
    (fun r hr => (congrArg Prod.fst (hs.flake_dil (h.tube_mem hs) h.ne hp.tail hr)).trans rfl) ?_
  intro v hv he
  apply (h.flake_rank hs hp.tail).mp hp.past v hv
  exact ((Moves.of_diff df).change rfl he).tail.velocity

lemma disks : ∃ j, ∀ᶠ x in 𝓝 o, Label x → Disk s p j x := by
  let f x := X.cons (radius x) (S x)
  have hr x (hx : Label x) (h : Fair s p x) : CAt ⊤ f x :=
    c_cons (radius_reg hx.radius_pos') (store_reg hs hx h)
  have ho := fair hp hs
  have hf := hr o (label hp) ho
  obtain ⟨g, hg⟩ := inverseAt hf le_top rfl (by
    intro v he
    have hm := (Moves.of_diff (hf.diff le_top)).change rfl he
    have ht : Moves S o v (S o) 0 := by simpa [f] using hm.tail
    refine angular_kernel (label hp) (sky_store hp hs) ht ?_ (hm.apply 0).velocity
    simpa [ht.velocity] using (contact hs (label hp) ho v).symm)
  use fun z => g (X.cons 1 z)
  filter_upwards [ho.near hs, hg.left.eventually_nhds,
    hf.continuousAt.eventually ((hg.reg.lower (show 1 ≤ _ from le_top)).ev (by decide))]
    with x h hl hd hx
  obtain ⟨hr', hb⟩ := Axis.left_germ_upgrade (hr x hx h) hd.diff1 hl
  have e y (hy : Label y) : f y = X.cons 1 (S y) := by simp [f, hy.radius_eq]
  rw [e x hx] at hr' hb
  have r := c_cons (f := fun _ => 1) (x := S x) (k := ⊤) contDiffAt_const contDiffAt_id
  refine ⟨hx, h, r.thenPost hr', ?_, ?_⟩
  · filter_upwards [hl] with y hy hly
    rw [← e y hly, hy]
  · filter_upwards [r.continuousAt.tendsto.eventually hb] with z hz
    exact ⟨congrFun hz 0, by simpa only [id_eq, f, X.tail_cons] using congrArg X.tail hz⟩
end

variable {j : X 3 → Pt}

namespace Disk
variable (h : Disk s p j x)
include h

lemma value : j (S x) = x := h.left.self_of_nhds h.label

include hs

lemma reg : CAt ⊤ S x := store_reg hs h.label h.fair

lemma positive : 0 < pd 0 (fun z => j z 0) (S x) := by
  let w := StableAttractors.axis (X 3) 0
  have m := (Moves.of_diff (v := w) (h.load.diff le_top)).change h.value rfl
  have e := (m.trans (.of_diff ((h.reg hs).diff le_top))).eq
    (Moves.id (S x) w) (h.right.mono fun _ h => h.2)
  have he := contact hs h.label h.fair (fderiv ℝ j (S x) w)
  rw [e, show w = Pi.single 0 1 from rfl, dotProduct_single, mul_one] at he
  have hp' := h.fair.pilot
  have hneg := hs.flake_neg (hp'.tube_mem hs) hp'.ne h.fair.tail
  rw [he] at hneg
  rw [pd, (m.apply 0).velocity]
  exact neg_neg_iff_pos.mp hneg
end Disk

/-! ### Far tail -/

def send (s : Station c) (p : Port) (j : X 3 → Pt) (z : Pt) :=
  uncom focus s.v 0 (shoot s p (j (X.tail z)) (z 0))

def gain (s : Station c) (t : ℝ) := depth s.v 0 t ^ (αs s.v 0 / 5)

local notation "F" => (send s p j)

open Gauge

lemma error (hs : s.Good) (h : Disk s p j x) {z : ℋ Pt}
    (ht : Follows (z 0) atBot) (hz : Cv (X.tail z) (S x)) :
    ordinary.Sym ⊤ (F - id) z 1 (gain s (z 0)) := by
  have hl : CAt ⊤ (L ∘ j) (S x) := h.load.thenPost (by rw [h.value]; exact launch_reg h.fair.axis)
  have hw : Cv (L (j (X.tail z))) (L x) := by
    simpa [h.value] using hz.post hl.continuousAt
  have hi : ordinary.Drift ⊤ id z 1 1 := Drift.id
  let i (v : Pt) := (v 0, L (j (X.tail v)))
  have hg : ordinary.Fits ⊤ i z 1 1 :=
    ((hi.apply 0).prodMk ((CvJet.fixed hl hz).sym.drift.comp (f := X.tail)
      (hi.clm (X.tailL 3)).fits_one)).fits_one
  have he := ((h.fair.pilot.frost_error hs h.fair.tail hw ht).comp (f := i) hg).fst
  let A := (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ ℝ (X 3))
  refine (he.clm A).congr ?_
  evt [hz.ev h.right.eventually_nhds] with hr
  filter_upwards [(X.continuous_tail.tendsto z).eventually hr] with y hy
  let l := L (j (X.tail y))
  have e : (s.flake l.1 l.2).1 = X.tail y := by
    simpa [l, store, hy.1.reel_eq] using hy.2
  change F y - y = X.cons 0 ((s.frost l.1 l.2 (y 0)).1 - (s.flake l.1 l.2).1)
  rw [e, show (0 : ℝ) = y 0 - y 0 by simp, X.cons_sub, X.cons_tail]
  simp [send, uncom, show shoot s p (j (X.tail y)) (y 0) = s.land l.1 l.2 _ from rfl,
    land, event, frost, uncomPhase, dilPhase]

lemma gain_cv (hs : s.Good) {t : ℋ ℝ} (ht : Follows t atBot) : Cv (gain s t) 0 :=
  Pilot.cvpow (Pilot.cv_depth hs ht) (div_pos (hs.source.weights 0).1 (by norm_num))

lemma send_pair (hs : s.Good) (h : Disk s p j x) {t : ℋ ℝ} (ht : Follows t atBot)
    {v w : ℋ (X 3)} (hv : Cv v (S x)) (hw : Cv w (S x)) :
    Ev (F (X.cons t v) = F (X.cons t w) → v = w) := by
  -- The sending map tends to identity in C¹. In particular
  -- also when viewed as a map between spatial slices.
  refine Ev.imp_iff.mpr fun e => CvJet.inj (f := X.tail ∘ F ∘ X.cons t) (f₀ := id) ?_
    (by simp [Function.injective_id]) hv hw (e.mono fun eq => congrArg X.tail eq)
  exact fun y hy => NearId.slice (error hs h ht (by simpa)) (gain_cv hs ht) hy

namespace Disk
variable (h : Disk s p j x)
include h

lemma send_eq (t : ℝ) :
    F (X.cons t (S x)) = uncom focus s.v 0 (shoot s p x t) := by
  simp [send, h.value]

lemma send_reg (hc : (a).Clear G x t) : CAt ⊤ F (X.cons t (S x)) := by
  have hl := h.load.comp (X.cons t (S x))
    (f := X.tail) (by exact X.contDiff_tail.contDiffAt)
  have he : CAt ⊤ (fun z => shoot s p (j (X.tail z)) (z 0)) (X.cons t (S x)) := by
    refine CAt.thenPost (g := fun z => shoot s p z.1 z.2)
      (hl.prodMk (c_head contDiffAt_id)) ?_
    simpa [shoot, h.value] using hc.fire_reg h.fair.axis
  exact he.thenPost (uncom_reg focus s.v 0 _)

lemma decoder (hs : s.Good) (hc : (a).Clear G x t)
    (hl : (fderiv ℝ F (X.cons t (S x))).det ≠ 0) :
    ∃ d, (a).Decodes G d x t := by
  obtain ⟨g, hg⟩ := inverseAt (h.send_reg hc) le_top rfl
    (fun _ e => ((fderiv ℝ _ _).toLinearMap.equivOfDetNeZero hl).map_eq_zero_iff.mp e)
  refine ⟨fun y => j (X.tail (g (uncom focus s.v 0 y))), hc.decodes h.fair.axis h.label ?_ ?_⟩
  · have ht : Tendsto (fun z => X.cons z.2 (S z.1)) (𝓝 (x, t)) (𝓝 (X.cons t (S x))) := by
      exact X.continuous_cons.continuousAt.tendsto.comp
        (continuousAt_snd.prodMk ((h.reg hs).continuousAt.comp (continuousAt_fst (p := (x, t)))))
    filter_upwards [ht.eventually hg.left, (continuous_fst.tendsto _).eventually h.left]
      with z hz he hm
    simp only [send, X.cons_zero, X.tail_cons, he hm] at hz
    change j (X.tail (g (uncom _ _ _ (shoot s p z.1 z.2)))) = _
    rw [hz, X.tail_cons, he hm]
  · rw [h.send_eq] at hg
    have r := c_tail ((uncom_reg focus s.v 0 (shoot s p x t)).thenPost hg.reg)
    exact (r.thenPost (g := j) (by simpa [hg.value] using h.load)).diff le_top
end Disk

/-! ### Embedding the beam -/

lemma labels_cv {w : ℋ ℝ} (hw : Cv w 0) {x : ℋ Pt} {z} (hx : Ev (x ∈ Labels z w)) : Cv x z := by
  apply Metric.tendsto_nhds.mpr
  intro r hr
  exact (hx.and (hw.ev (gt_mem_nhds hr))).mono fun h => h.1.2.trans_lt h.2

/-- Pair test at fixed observation time. -/
def Separated (s : Station c) (p : Port) (x y : Pt) (t : ℝ) :=
  t ≠ x 0 →
    (∃ d, (axis s p).Decodes s.glass d x t) ∧
    (shoot s p x t = shoot s p y t → x = y)

def projection (s : Station c) (p : Port) (z : Pt) :=
  X.tail ((axis s p).localize z) ⬝ᵥ X.tail (origin p)

include hp in
lemma heart_near {h : Heart} {R : ℝ} (hr : 0 < R) (hh : h.Good a G (o 0) R) :
    ∀ᶠ z in 𝓝 (o, o 0), Label z.1 →
      ∃ k > 0, projection s p (shoot s p z.1 z.2) = (z.2 - z.1 0) * k ∧
        ∀ B : Branch, 0 < B.sgn * (z.2 - z.1 0) →
          (a).Decodes G (h.read a B) z.1 z.2 := by
  have hn : ∀ᶠ t in 𝓝 (o 0), |t - o 0| ≤ R :=
    (continuousAt_id.sub continuousAt_const).abs.tendsto.eventually (ge_mem_nhds (by simpa))
  have hw := (hh.front_short (label hp) hn.self_of_nhds hn.self_of_nhds).works
  have hc : ContinuousAt (fun z : Pt × ℝ =>
      X.tail (h.front (z.2 - z.1 0, z.1)).2 ⬝ᵥ X.tail o) (o, o 0) := by
    have := hw.smooth.continuousAt
    fun_prop (disch := assumption)
  have he := hc.tendsto.eventually (lt_mem_nhds (show 0 < _ from by
    rw [hw.fixed (sub_self _)]
    exact lt_of_lt_of_eq (pow_pos (label hp).radius_pos' 2) (len_sq_dot _)))
  filter_upwards [he, (((continuous_apply 0).comp continuous_fst).tendsto _).eventually hn,
    (continuous_snd.tendsto _).eventually hn] with z hz hx ht hl
  have hw' := (hh.front_short hl hx ht).works
  refine ⟨_, mul_pos hw'.pos hz, ?_, hh.decodes_fire hl hx ht⟩
  rw [projection, shoot, ← hh.front_fire hl hx ht, blow, X.tail_cons, smul_dotProduct, hw'.factor]
  exact mul_assoc ..

section
include hp hs
variable {x y : ℋ Pt} {t : ℋ ℝ}
variable (hx : Cv x (origin p)) (hy : Cv y (origin p)) (lx : Ev (Label x)) (ly : Ev (Label y))
include hx hy lx ly

lemma vertex_sep (ht : Cv t (o 0)) : Ev (Separated s p x y t) := by
  obtain ⟨R, hr, h, hh, _⟩ := (axis_good hp hs).heart
  have hn := heart_near hp hr hh
  evt [lx, ly, (hx.prodMk_nhds ht).eventually hn, (hy.prodMk_nhds ht).eventually hn]
    with lx ly hx hy
  obtain ⟨r, hr, er, dr⟩ := hx lx
  obtain ⟨u, hu, eu, du⟩ := hy ly
  intro ne
  obtain ⟨B, hb⟩ := Branch.exists_of_ne (sub_ne_zero.mpr ne)
  refine ⟨⟨_, dr B hb⟩, fun e => ?_⟩
  have ht := mul_pos hb hr
  rw [mul_assoc, ← er, e, eu, ← mul_assoc] at ht
  exact ((dr B hb).read lx).symm.trans ((congrArg _ e).trans
    ((du B (pos_of_mul_pos_left ht hu.le)).read ly))

lemma finite_sep {r} (ht : Cv t r) (hr : r ≤ s.reach p) : Ev (Separated s p x y t) := by
  by_cases he : r = p.time
  · exact vertex_sep hp hs hx hy lx ly (by subst r; exact ht)
  obtain ⟨d, hd⟩ := decoder_finite hp hs hr he
  have hn := hd.near (label hp) (axis_good hp hs) (flown hp hs hr).clear
  evt [lx, ly, (hx.prodMk_nhds ht).eventually hn, (hy.prodMk_nhds ht).eventually hn]
    with lx ly hx hy
  exact fun _ => ⟨⟨d, hx lx⟩, fun e =>
    ((hx lx).read lx).symm.trans ((congrArg d e).trans ((hy ly).read ly))⟩

lemma early_sep (ht : Follows t atBot) (hc : Ev (Flown s p x t)) :
    Ev (Separated s p x y t) := by
  obtain ⟨k, hk⟩ := disks hp hs
  have h := hk.self_of_nhds (label hp)
  have hsx := hx.post (h.reg hs).continuousAt
  have hd := NearId.det_cv (error hs h (z := X.cons t (S x)) ht hsx) (gain_cv hs ht)
  evt [lx.mp (hx.ev hk), ly.mp (hy.ev hk), hc, hd.eventually_ne one_ne_zero,
    send_pair hs h ht hsx (hy.post (h.reg hs).continuousAt)] with hx hy hc hl he
  intro _
  refine ⟨hx.decoder hs hc.clear hl, fun e => ?_⟩
  rw [hx.send_eq, hy.send_eq, e] at he
  exact hx.value.symm.trans ((congrArg k (he rfl)).trans hy.value)
end

lemma flown_early (hp : s.Sight p) (hs : s.Good)
    {x : ℋ Pt} (cx : Cv x o) {t : ℋ ℝ} (ct : Follows t atBot) :
    Ev (Flown s p x t) := by
  evt [cx.ev ((fair hp hs).near hs), ct.ev (eventually_le_atBot (o 0 - 1)),
    (cx.post (continuous_apply 0).continuousAt).ev (lt_mem_nhds (sub_one_lt _))] with h ht hx
  exact h.pilot.before hs (lt_trans (ht.trans_lt hx) (h.pilot.time_gt hs))

def Wide (s : Station c) (p : Port) (r : ℝ) :=
  ∀ x ∈ Labels (origin p) r, ∀ y ∈ Labels (origin p) r, ∀ t ≤ s.reach p + r,
    Flown s p x t ∧ Separated s p x y t

lemma wide (hp : s.Sight p) (hs : s.Good) : ∃ r > 0, Wide s p r := by
  suffices ∀ᶠ r in 𝓝 0, Wide s p r from
    (Eventually.and (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin)
      (this.filter_mono nhdsWithin_le_nhds)).exists
  refine eventually_of_follows fun r hr => Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx =>
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy =>
      Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
  have cx := labels_cv hr hx
  have cy := labels_cv hr hy
  have cb : Cv (s.reach p + r) (s.reach p) := by simpa using hr.const_add (s.reach p)
  have lx : Ev (Label x) := hx.mono fun h => h.1
  have ly : Ev (Label y) := hy.mono fun h => h.1
  rcases early_or cb ht with ct|⟨u, hu, ct⟩
  · have hc := flown_early hp hs cx ct
    exact hc.and (early_sep hp hs cx cy lx ly ct hc)
  · refine Ev.and ?_ (finite_sep hp hs cx cy lx ly ct hu)
    exact (cx.prodMk_nhds ct).eventually ((flown hp hs hu).near (axis_good hp hs))

/-! ### One-sight kit

Assemble the beam, heart and sail for a single port.
At this stage stick to the station cylinder; no wedge yet.
Build on all sufficiently small widths (also used for terminal
overhang). Use one fixed wider width `R` and its separation
property as a lookup table to globalize the decoder (`reader`).
-/

section
structure Kit where
  dec : Pt → Pt
  sail : Sail
  heart : Heart

def packet (s : Station c) (p : Port) (extra : ℝ) (k : Kit) : Beam :=
  beam s p (s.reach p + extra) k.dec

structure Fit (s : Station c) (p : Port) (k : Kit) (r : ℝ) : Prop where
  sight : s.Sight p
  long : p.time < s.reach p
  heart : k.heart.Good (Install.axis s p) s.glass p.time r
  close : ∀ z ∈ Heart.patch p.time r,
    len (X.tail z.2 - X.tail (k.heart.back z).2) < 1/8
  flown : ∀ x ∈ Labels (origin p) r, ∀ t ≤ s.reach p + r, Flown s p x t
  decoder : ∀ x ∈ Labels (origin p) r, ∀ t ≤ s.reach p + r, t ≠ x 0 →
    (Install.axis s p).Decodes s.glass k.dec x t
  no_vertex : ∀ x ∈ Labels (origin p) r, ∀ t : ℝ, |t - p.time| ≤ r → t ≠ x 0 →
    shoot s p x t ≠ (Install.axis s p).pos t
  store : Tendsto k.sail.store (𝓝 (origin p)) (𝓝 (s.record p))
  sail : ∀ w ≤ r, ∀ (D : Drum), D.o = focus → D.b = s.v →
    k.sail.Good D (packet s p r k) s.glass w
end

variable {r R : ℝ}

def reader (s : Station c) (p : Port) (R : ℝ) (y : Pt) :=
  Classical.epsilon (fun x => x ∈ Labels (origin p) R ∧ shoot s p x (y 0) = y)

lemma reader_ok (sep : Wide s p R)
    (hr : r < R) (hx : x ∈ Labels o r) (ha : (a).GoodAt G (x 0))
    (ht : t ≤ s.reach p + r) (hne : t ≠ x 0) :
    (a).Decodes G (reader s p R) x t := by
  have hx' := labels_mono hr.le hx
  have ht' : t < s.reach p + R := ht.trans_lt (by gcongr)
  obtain ⟨hc, h⟩ := sep x hx' x hx' t ht'.le
  obtain ⟨d, hd⟩ := (h hne).1
  have hf : ∀ᶠ z in 𝓝 (x, t), Label z.1 → reader s p R (shoot s p z.1 z.2) = z.1 := by
    filter_upwards [(continuous_fst.tendsto _).eventually (labels_near hr hx),
      (continuous_snd.tendsto _).eventually (ge_mem_nhds ht'),
      (isOpen_ne_fun continuous_snd ((continuous_apply 0).comp continuous_fst)).eventually_mem hne]
      with z hz ht hn hl
    have hh : reader s p R (shoot s p z.1 z.2) ∈ Labels o R ∧
        shoot s p (reader s p R (shoot s p z.1 z.2)) z.2 = shoot s p z.1 z.2 :=
      Classical.epsilon_spec
        (show ∃ x ∈ Labels o R, shoot s p x z.2 = shoot s p z.1 z.2 from ⟨_, hz hl, rfl⟩)
    exact ((sep _ (hz hl) _ hh.1 _ ht).2 hn).2 hh.2.symm |>.symm
  refine hc.clear.decodes ha hx.1 hf ((hd.smooth.diff le_top).congr_of_eventuallyEq ?_)
  filter_upwards [(hd.tendsto hx.1).eventually hf, hd.back] with y hy hb
  have he : shoot s p (d y) (y 0) = y := hb.2
  simpa only [he] using hy hb.1

theorem make (hp : s.Sight p) (hs : s.Good) : ∃ k, ∀ᶠ r in 𝓝 0, Fit s p k r := by
  obtain ⟨T, hT, h, hh, hc⟩ := (axis_good hp hs).heart
  obtain ⟨R, hR, sep⟩ := wide hp hs
  obtain ⟨j, hj⟩ := disks hp hs
  obtain ⟨u, hu, hb⟩ := Metric.mem_nhds_iff.mp hj
  have he := lt_reach hp hs
  refine ⟨⟨reader s p R, ⟨S, j⟩, h⟩, ?_⟩
  filter_upwards [gt_mem_nhds hR, gt_mem_nhds hu, gt_mem_nhds hT] with r rR ru rT
  have sp (x) (hx : x ∈ Labels o r) (y) (hy : y ∈ Labels o r)
      (t) (ht : t ≤ s.reach p + r) : Flown s p x t ∧ Separated s p x y t :=
    sep x (labels_mono rR.le hx) y (labels_mono rR.le hy) t (ht.trans (by gcongr))
  have discs (x) (hx : x ∈ Labels o r) : Disk s p j x :=
    hb (Metric.mem_ball.mpr (hx.2.trans_lt ru)) hx.1
  have dec (x) (hx : x ∈ Labels o r) (t) (ht : t ≤ s.reach p + r) :=
    reader_ok sep rR hx (discs x hx).fair.axis ht
  refine ⟨hp, he, hh.mono rT.le,
    fun z hz => hc z (Heart.patch_mono rT.le hz),
    fun x hx t ht => (sp x hx x hx t ht).1, dec, ?_, ?_, ?_⟩
  · intro x hx t ht ne eq
    obtain ⟨y, hy, rfl⟩ := labels_times (label hp) ht
    have eq' := eq.trans ((discs y hy).fair.axis.fire_self hy.1).symm
    have := ((sp x hx y hy _ (by linarith only [he, abs_le.mp ht])).2 ne).2 eq'
    exact ne (congrFun this.symm 0)
  · have e : S o = s.record p := by rw [store, (label hp).reel_eq, launch_eq hp hs]; rfl
    rw [← e]
    exact ((hj.self_of_nhds (label hp)).reg hs).continuousAt
  intro w hw D hDo hDb
  have dj x (hx : x ∈ Labels o w) := discs x (labels_mono hw hx)
  constructor
  · exact fun x hx => ⟨(dj x hx).reg hs, (dj x hx).left⟩
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨(dj x hx).load, (dj x hx).right⟩
  · rintro _ ⟨x, hx, rfl⟩; exact (dj x hx).positive hs
  · intro z ht hz
    obtain ⟨_, ⟨x, hx, rfl⟩, cv⟩ := exists_cv_mem
      ((labels_compact o w).image_of_continuousOn
        (fun x hx => ((dj x hx).reg hs).continuousAt.continuousWithinAt))
      (x := X.tail z) hz
    unfold Sail.gain Sail.send
    rw [hDo, hDb, show 0.2 * _ = αs s.v 0 / 5 by ring]
    exact error hs (dj x hx) ht cv

end Install
end

-- end internal

open Set Filter Topology Focus Wedge Veil Kernel
variable {c : Source.Config} [c.Ready]
variable {s : Station c} {box : Set (X 3)} {F : Forge} {u η : ℝ}

variable {N : ℕ} {p : Fin N → Port}

/-- One can include any finitely or compactly many observation positions;
existence of boxes. -/
public theorem Lineup.exists_box (hp : s.Lineup p) (hs : s.Good)
    (K : Set (X 3)) (hc : IsCompact K) (ho : ∀ x ∈ K, X.tail x ≠ 0) :
    ∃ b : Set (X 3), IsCompact b ∧ (∀ x ∈ b, X.tail x ≠ 0) ∧ K ⊆ interior b ∧
      ∀ i, s.record (p i) ∈ interior b := /-impl-/ by
  let K' := K ∪ range (s.record ∘ p)
  have hc' : IsCompact K' := hc.union (finite_range _).isCompact
  have sub : K' ⊆ {x | X.tail x ≠ 0} := by
    rintro x (hx | ⟨i, rfl⟩)
    · exact ho x hx
    · exact (hp.sight i).record_y hs
  obtain ⟨b, hb, h1, h2⟩ := exists_compact_between hc'
    (isOpen_ne_fun X.continuous_tail continuous_const) sub
  exact ⟨b, hb, fun _ hx => h2 hx, fun _ hx => h1 (.inl hx), fun i => h1 (.inr ⟨i, rfl⟩)⟩

-- begin internal

/-! ## Array separation and choices of scales

Combine the kits on a fixed aperture small enough for:
* cove and channel margins (`equip`);
* isolation of different packets and echoes (`isolate`);
* timing requirements (`timing`).

This fixes a positive terminal overhang (same as aperture).
Take wedge level δ small so the nominal rays are strictly outside
the wedge by terminal time (`exits`). Use smaller aperture for
the actual venue: this ensures that all nearby rays exit.
-/
namespace Install

open Cyl
set_option linter.unusedSectionVars false -- work under [c.Ready] throughout

local notation "G" => s.glass

abbrev Lands (s : Station c) (q : Port) := s.RayLimit (s.rimArc q) (s.record q)

variable {q : Port} {k : Kit}

section
variable (hp : s.Sight q) (hs : s.Good) {e : ℋ ℝ} (he : Cv e 0) {x : ℋ Pt}
include hp hs he

lemma tube_lands (hx : Ev (x ∈ (packet s q e k).tube G e)) : Lands s q x := by
  obtain ⟨l, hl⟩ := Ev.exists_iff.mp (hx.mono fun h => h.2)
  have cl := labels_cv (z := origin q) he (hl.mono fun h => h.1)
  have eq : Ev (shoot s q l (x 0) = x) := hl.mono fun h => h.2
  have cb : Cv (s.reach q + e) (s.reach q) := by simpa using he.const_add (s.reach q)
  exact hp.rayLimit hs ((launch_tendsto hp hs).comp cl) cb eq (hx.mono fun h => h.1)

lemma core_cv (hx : Ev (x ∈ (packet s q e k).core e)) : Cv x q.1 := by
  change Ev (∃ y ∈ diamond q.time e, (axis s q).lab y = x) at hx
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp hx
  have cy : Cv y (X.cons q.time 0) := by
    refine Metric.tendsto_nhds.mpr fun r hr => (hy.and (he.ev (gt_mem_nhds hr))).mono ?_
    rintro _ ⟨⟨h, _⟩, he⟩
    exact (diamond_dist h).trans_lt he
  rw [← axis_eq hp hs, ← Axis.lab_zero]
  have hc := Axis.GoodAt.lab_reg (x := X.cons q.time 0) (axis_good hp hs)
  exact (cy.post hc.continuousAt).congr_ev (hy.mono fun h => h.2)

lemma scene_lands (hx : Ev (x ∈ (packet s q e k).scene G e e)) : Lands s q x := by
  rcases Ev.or_iff.mp hx with h | h
  · exact tube_lands hp hs he h
  left
  refine ⟨_, ⟨_, (lt_reach hp hs).le, ?_⟩, clear_nonfocus (hs.clear_inside hp.inside),
    core_cv hp hs he h⟩
  rw [Port.hit, Port.time, Sky.hit, Sky.ride, Ray.flow_self, Sky.event_phase]
end

/-! ### The barrier cove -/

def cove (F : Forge) (u e : ℝ) := (F.drum u e).cove ((F.drum u e).tail)

lemma no_cove (hw : Weights F.b) {e : ℋ ℝ} (he : Cv e 0) {x : ℋ Pt} {y}
    (hx : Cv x y) (hne : X.tail y ≠ focus) : Ev (x ∉ cove F u e) := by
  refine Ev.not_iff.mpr fun hc => hne ?_
  let D := F.drum u 0
  have cr : Continuous D.ρ := hw.rho_reg.continuous.comp D.θ_reg.continuous
  have ce : Cv (e^2) 0 := by simpa using he.pow 2
  have hθ := le_of_tendsto_of_tendsto (hx.post cr.continuousAt) ce (hc.mono fun h => h.1)
  have hv := le_of_tendsto_of_tendsto (hx.post D.v_reg.continuous.continuousAt).abs
    (ce.const_mul (D.upper - D.lower + 2)) (hc.mono fun h => h.2)
  change D.ρ y ≤ 0 at hθ
  rw [mul_zero, abs_nonpos_iff] at hv
  have ht : D.θ y = 0 := by
    by_contra h
    exact hθ.not_gt (hw.rho_pos.mpr h)
  exact sub_eq_zero.mp (show D.rel y = 0 from X.ext_tail hv (by rw [X.tail_zero]; exact ht))

lemma packed_pos {D : Drum} (hd : s.Deck D) {x : Pt}
    (hx : Packed D (logPos s x)) : Packed D (D.rel x) := by
  have ht := hx.scale hd.nest.sound (depth_pos s.v 0 (x 0))
  rwa [logPos, tail_uncom, hd.nest.rates, dil_dil_inv (depth_pos ..), ← hd.nest.sound.center] at ht

/-- As we shrink overhang and aperture `e`, we achieve cove
and channel margins and zoom into the nominal record patch.
Here use also `e` to set cove size. Later shrink further. -/
structure Equipped (s : Station c) (box : Set (X 3)) (F : Forge) (u η : ℝ)
    (K : Set Pt) (q : Port) (k : Kit) (e : ℝ) : Prop extends Fit s q k e where
  patch_margin : k.sail.patch (packet s q e k) e ⊆ interior box ∩ Metric.ball (s.record q) η
  core_margin : ∀ x ∈ (packet s q e k).core e, s.airGap x < 0 ∧ x ∉ cove F u e
  tube : ∀ x ∈ (packet s q e k).tube s.glass e, x ∈ cove F u e → logPos s x ∈ box
  quiet : ∀ x ∈ (packet s q e k).core e, ∀ n, s.orbit.phi (s.step n x) ∉ K

def Support (s : Station c) (K : Set Pt) : Prop :=
  ∀ W, (∃ d > 0, (s.par .inner).Channels ⊤ W d) ↔ K ⊆ W

variable {K : Set Pt}

lemma equip (hs : s.Good) (hk : ∀ᶠ e in 𝓝 0, Fit s q k e) (hw : Weights F.b)
    (hb : s.record q ∈ interior box) (hη : 0 < η) (hK : Support s K) :
    ∀ᶠ e in 𝓝 0, Equipped s box F u η K q k e := by
  have hp := hk.self_of_nhds.sight
  have hstore := hk.self_of_nhds.store
  refine eventually_of_follows fun e he => ?_
  let b : ℋ Beam := packet s q e k
  have cp : Ev (k.sail.patch b e ⊆ interior box ∩ Metric.ball (s.record q) η) := by
    have cp : Ev (∀ x ∈ Labels (origin q) e,
        k.sail.store x ∈ interior box ∩ Metric.ball (s.record q) η) :=
      Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx =>
        (hstore.comp (labels_cv he hx)).eventually
          (inter_mem (isOpen_interior.mem_nhds hb) (Metric.ball_mem_nhds _ hη))
    evt [cp]
    rintro _ ⟨x, hx, rfl⟩; exact cp x hx
  obtain ⟨U, hU, hq⟩ := hp.quiet
  have cc : Ev (∀ x ∈ b.core e, (s.airGap x < 0 ∧ x ∉ cove F u e) ∧ x ∈ U) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    have cx := core_cv hp hs he hx
    exact Ev.and (Ev.and (cx.ev (hs.airGap_open.mem_nhds hp.inside))
      (no_cove hw he cx (clear_nonfocus (hs.clear_inside hp.inside)))) (cx.ev hU)
  have ct : Ev (∀ x ∈ b.tube G e, x ∈ cove F u e → logPos s x ∈ box) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => Ev.imp_iff.mpr fun hcv => ?_
    rcases tube_lands hp hs he hx with ⟨_, _, hy, cx⟩ | ⟨_, _, cx⟩
    · exact (Ev.not_iff.mp (no_cove hw he cx hy) hcv).elim
    · exact cx.ev (mem_interior_iff_mem_nhds.mp hb)
  evt [cp, cc, ct, he.ev hk] with cp cc ct he
  refine ⟨he, cp, fun x hx => (cc x hx).1, ct, fun x hx n hn => ?_⟩
  exact (hK _).mp hq hn ⟨_, mem_iUnion.mpr ⟨n, x, (cc x hx).2, rfl⟩, rfl⟩

/-! ### Restricting to the actual wedge -/

def arena (D : Drum) := D.wedge ∩ D.punct

lemma stay {D : Drum} (hd : s.Deck D) {x : Pt} {t : ℝ}
    (hf : ∀ u ≤ t, Flown s q x u)
    (ht : shoot s q x t ∈ arena D) (r) (hr : r ≤ t) : shoot s q x r ∈ arena D := by
  have hg : D.Guards G D.full := glass_align s ▸ hd.nest.guards
  obtain ⟨ε, hε, hg⟩ := hg
  let f := shoot s q x
  have punct u (hu : u ≤ t) : f u ∈ D.punct := hd.punct_of_clear (hf u hu).mem
  have hc : ContinuousOn f (Icc r t) :=
    fun u hu => (hf u hu.2).clear.q_unique_vel.continuousAt.continuousWithinAt
  have hd' : IsClosed (f ⁻¹' D.wedge ∩ Icc r t) := by
    rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc hd.nest.sound.isClosed_wedge
  refine ⟨hd'.mem_of_ge_of_forall_exists_lt ht.1 hr ?_, punct r hr⟩
  rintro u ⟨d, lt, hu⟩
  obtain ⟨v, hdv, hv⟩ := (hf u hu).clear.light_path
  have e := (hg (f u) d.1).earlier hd.nest.sound hε ⟨d, punct u hu⟩
    hdv.hasDerivWithinAt hv.future hv.ne
  obtain ⟨s, hs, h⟩ := (e.and (Ico_mem_nhdsLT lt)).exists
  exact ⟨s, show f s ∈ D.wedge from interior_subset hs, h⟩

variable {δ e T w : ℝ}

def Exit (s : Station c) (q : Port) (F : Forge) (u e δ w : ℝ) :=
  ∀ x ∈ Labels (origin q) w, shoot s q x (s.reach q + e) ∉ (F.drum u δ).wedge

structure Grounds (s : Station c) (box : Set (X 3)) (F : Forge) (u e δ : ℝ) : Prop where
  deck : s.Deck (F.drum u δ)
  packed : ∀ x ∈ box, Packed (F.drum u δ) x
  cove_sub : cove F u δ ⊆ cove F u e

namespace Equipped

variable (h : Equipped s box F u η K q k e)
include h
local notation "b" => (packet s q e k)

lemma gap (ht : T ≤ e) : q.time + T < s.reach q + e :=
  (add_le_add_right ht _).trans_lt (add_lt_add_left h.long _)

lemma clear_tube (hw : w ≤ e) : (b).tube G w ⊆ s.clear := by
  rintro y ⟨ht, x, hx, eq⟩
  exact eq ▸ (h.flown x (labels_mono hw hx) _ ht).mem

lemma exits (hpos : 0 < e) (hs : s.Good) (he : s.Engine F) :
    ∀ᶠ δ in 𝓝 0, Grounds s box F u e δ → ∀ᶠ w in 𝓝 0, Exit s q F u e δ (32 * w) := by
  let x := origin q
  let t := s.reach q + e
  let y := shoot s q x t
  have hf := h.flown x ((label h.sight).center hpos.le) t le_rfl
  have hg : ¬ s.airGap y ≤ 0 := by
    have hseg := hf.seg
    rw [launch_eq h.sight hs] at hseg
    show ¬ s.airGap (s.land (launch s q (origin q)).1 (launch s q (origin q)).2 t) ≤ 0
    rw [launch_eq h.sight hs, (pilot h.sight hs).land_le hs hseg]
    exact not_le.mpr (lt_add_of_pos_right _ hpos)
  have hp : 0 < F.radial y :=
    not_le.mp ((he.sign y (clear_subset_tube hf.mem)).not.mpr hg)
  filter_upwards [gt_mem_nhds hp] with δ hd gr
  have hy : y ∉ (F.drum u δ).wedge := fun hy => hd.not_ge (sub_nonpos.mp hy.1.2)
  refine eventually_of_follows fun w hw => Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => ?_
  have cz := labels_cv (by simpa using hw.const_mul 32) hz
  have cy := Cv.post (cz.prodMk_nhds (cvK t)) (shoot_reg h.sight hs hf).continuousAt
  exact cy.ev (gr.deck.nest.sound.isClosed_wedge.isOpen_compl.mem_nhds hy)

lemma patch (hw : w ≤ e) : k.sail.patch b w ⊆ interior box ∩ Metric.ball (s.record q) η :=
  (image_mono (labels_mono hw)).trans h.patch_margin

variable (gr : Grounds s box F u e δ)
include gr
local notation "D" => (F.drum u δ)

lemma packed (hw : w ≤ e) {y} (hy : y ∈ (b).tube G w) (hc : y ∈ (D).cove (D).tail) :
    Packed D ((D).rel y) :=
  packed_pos gr.deck
    (gr.packed _ (h.tube y (Beam.tube_mono hw hy) (gr.cove_sub hc)))

lemma core : (b).core e ⊆ interior (arena D) \ cove F u δ :=
  fun x hx => ⟨gr.deck.air_inside (h.core_margin x hx).1,
    fun hc => (h.core_margin x hx).2 (gr.cove_sub hc)⟩

lemma beam (hw : w ≤ e) (hex : Exit s q F u e δ w) :
    (b).Good G (arena D) w := by
  refine ⟨label h.sight, fun t ht => h.heart.axis_short (ht.trans hw), h.gap hw,
    fun x hx t ht => (h.flown x (labels_mono hw hx) t ht).clear, fun x hx t ht =>
      stay gr.deck (fun _ hu => h.flown x (labels_mono hw hx) _ (hu.trans ht)), ?_, ?_,
    fun x hx => h.decoder x (labels_mono hw hx), ?_⟩
  · intro t ht
    have hmem : (b).a.pos t ∈ (b).core e := by
      refine ⟨X.cons t 0, ?_, Axis.lab_zero _ _⟩
      simpa [diamond, radius] using ht.trans hw
    exact interior_subset (h.core gr hmem).1
  · exact fun x hx hy => hex x hx
      (closure_minimal inter_subset_left gr.deck.nest.sound.isClosed_wedge hy)
  · rintro t ht ⟨_, x, hx, eq, ne⟩
    exact h.no_vertex x (labels_mono hw hx) t (ht.trans hw) ne eq

end Equipped

lemma grounds (h : s.Home F box) (hs : s.Good) (he : 0 < e)
    (hu : u ∈ Ico F.upper (2 * F.upper)) :
    ∀ᶠ δ in 𝓝[>] 0, Grounds s box F u e δ := by
  filter_upwards [Ioo_mem_nhdsGT h.engine.top, Ioo_mem_nhdsGT he] with δ hd he
  have gr := h.deck hs hu hd
  refine ⟨gr, fun _ hx => h.packed_at hu.1 δ (Or.inl hx), ?_⟩
  exact gr.nest.sound.cove_mono (show δ^2 ≤ e^2 by gcongr; exacts [he.1.le, he.2.le])

def Isolated (s : Station c) (p : Fin N → Port) (kits : Fin N → Kit) (e : ℝ) :=
  ∀ i j n, ∀ x ∈ (packet s (p i) e (kits i)).scene s.glass e e,
    s.step n x ∈ (packet s (p j) e (kits j)).scene s.glass e e → i = j ∧ n = 0

lemma isolate (hp : s.Lineup p) (hs : s.Good) (kits : Fin N → Kit) :
    ∀ᶠ e in 𝓝 0, Isolated s p kits e := by
  unfold Isolated
  refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_of_follows fun _ he => Ev.forall_iff.mpr fun _ => Ev.forall_iff.mpr fun _ =>
      Ev.imp_iff.mpr fun hx => Ev.imp_iff.mpr fun hy =>
        hp.isolate_limit hs (scene_lands (hp.sight i) hs he hx) (scene_lands (hp.sight j) hs he hy)

structure Timing (s : Station c) (p : Fin N → Port) (e : ℝ) : Prop where
  start : ∀ i, e < (p i).time
  stop : ∀ i, s.reach (p i) + e < s.L
  apart : ∀ i j, i ≠ j → 2 * e < |(p i).time - (p j).time|

lemma timing : ∀ᶠ e in 𝓝 0, s.Defensible p → Timing s p e := by
  refine eventually_all.mpr fun hp => ?_
  have ha : ∀ᶠ e in 𝓝 0, ∀ i j, i ≠ j → 2 * e < |(p i).time - (p j).time| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun ne => ?_
    simp only [← lt_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
    exact gt_mem_nhds (half_pos (abs_pos.mpr (sub_ne_zero.mpr (hp.times.ne ne))))
  have hb : ∀ᶠ e in 𝓝 0, ∀ i, e < (p i).time :=
    eventually_all.mpr fun i => gt_mem_nhds (hp.start i)
  have hc : ∀ᶠ e in 𝓝 0, ∀ i, e < s.L - s.reach (p i) :=
    eventually_all.mpr fun i => gt_mem_nhds (sub_pos.mpr (hp.stop i))
  filter_upwards [ha, hb, hc] with e ha hb hc using ⟨hb, fun i => lt_sub_iff_add_lt'.mp (hc i), ha⟩

def bundle (s : Station c) (p : Fin N → Port) (kits : Fin N → Kit) (e : ℝ) : Cast N :=
  ⟨fun i => packet s (p i) e (kits i), fun i => (kits i).heart, fun i => (kits i).sail⟩

variable {kits : Fin N → Kit}

lemma mounted (hp : s.Lineup p) (hs : s.Good) (he : e < η) :
    (bundle s p kits e).Mounted s p η :=
  ⟨fun i => Prod.ext (axis_eq (hp.sight i) hs) (X.tail_cons (p i).time _), fun _ => rfl,
    fun _ => add_lt_add_right he _⟩

lemma core_mono (ht : T ≤ e) {b : Beam} : b.core T ⊆ b.core e :=
  image_mono fun _ hx => le_trans hx ht

lemma finish (hp : s.Lineup p) (h : s.Home F box)
    (hk : ∀ i, Equipped s box F u η K (p i) (kits i) e)
    (hK : Support s K)
    (hm : (bundle s p kits e).Mounted s p η)
    (hi : Isolated s p kits e)
    (htm : s.Defensible p → Timing s p e)
    (gr : Grounds s box F u e δ) (ht : T ≤ e) (ht' : T ≤ 1)
    (hw : 0 < w) (hn : 32 * w < T/1000)
    (hex : ∀ i, Exit s (p i) F u e δ (32 * w))
    (order : ℕ) :
    let v := (bundle s p kits e).venue s (F.drum u δ) box w order T
    v.Prepared ∧ (s.Defensible p → v.Guarded) ∧
      (∀ i, v.patch i (32 * w) ⊆ Metric.ball (s.record (p i)) η) := by
  intro v
  let j := (bundle s p kits e).job s (F.drum u δ) box w order
  have we : 32 * w ≤ e := by linarith only [hn, ht, hw]
  have eq : j.nominal = p := funext hm.nominal
  have bigger (i : j.Id) : (j.beam i).scene j.G T (32 * w) ⊆ (j.beam i).scene j.G e e :=
    union_subset_union (Beam.tube_mono we) (core_mono ht)
  have sound : v.Sound :=
    { pos := hw
      small := ht'
      narrow := hn
      beam := fun i => (hk i).beam gr we (hex i)
      hi := fun i => (hk i).gap ht
      heart := fun i => (hk i).heart.mono ht
      close := fun i z hz => (hk i).close z (Heart.patch_mono ht hz)
      core := fun i => (core_mono ht).trans ((hk i).core gr)
      channels := by
        refine (hK _).mpr ?_
        rintro _ hx ⟨y, ⟨i, n, hy⟩, rfl⟩
        have hq := (hk i).quiet (s.step n y) (core_mono ht hy) (-n)
        rw [step_neg] at hq
        exact hq hx
      avoids := fun i _ hx => clear_nonfocus ((hk i).clear_tube we hx)
      cove := fun i _ hx => (hk i).packed gr we hx.1 hx.2
      isolated := fun i k n x hx hy => hi i k n x (bigger i hx) (bigger k hy)
      sail := fun i => (hk i).sail _ we _ rfl gr.deck.nest.rates
      patch := fun i _ hx => ((hk i).patch we hx).1
      compact := h.compact
      packed := gr.packed }
  have prep : v.Prepared :=
    ⟨sound, show s.Lineup j.nominal from eq.symm ▸ hp,
      fun i _ hx => clear_subset_interior_tube ((hk i).clear_tube we hx)⟩
  refine ⟨prep, ?_, fun i _ hx => ((hk i).patch we hx).2⟩
  intro hd
  have tm := htm hd
  exact ⟨prep, ⟨fun i => ht.trans_lt (tm.start i), tm.stop,
    fun i k ne => (mul_le_mul_of_nonneg_left ht (by norm_num)).trans_lt (tm.apart i k ne)⟩,
    show s.Defensible j.nominal from eq.symm ▸ hd⟩
end Install

open Install

-- end internal

/-- An arbitrary lineup with record room can be installed as beams.
Order is free. The overhang tolerance η, forge, and upper width are
fixed; then radial level δ may be taken small, then diamond size T, then
label width w. The cast data do not have to change when decreasing w.
In the defensible case the stronger venue conditions are achieved. -/
public theorem Lineup.mount (hp : s.Lineup p) (hs : s.Good) (h : s.Home F box)
    (hr : ∀ i, s.record (p i) ∈ interior box)
    (hu : u ∈ Ico F.upper (2 * F.upper)) (he : 0 < η) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ T in 𝓝[>] 0, ∃ a : Cast N, a.Mounted s p η ∧
      ∀ᶠ w in 𝓝[>] 0, ∀ order,
        let v := a.venue s (F.drum u δ) box w order T
        v.Prepared ∧ (s.Defensible p → v.Guarded) ∧
        (∀ i, v.patch i (32 * w) ⊆ Metric.ball (s.record (p i)) η) := /-impl-/ by
  obtain ⟨K, _, hK⟩ := hs.channel_support
  have hw : Weights F.b := h.engine.rates.symm ▸ hs.source.weights
  -- At a common small aperture and overhang get margin,
  -- isolation, timing.
  choose k hk using fun i => make (hp.sight i) hs
  have hm : ∀ᶠ e in 𝓝 0, ∀ i, Equipped s box F u η K (p i) (k i) e :=
    eventually_all.mpr fun i => equip hs (hk i) hw (hr i) he hK
  have hall := hm.and ((isolate hp hs k).and (timing (s := s) (p := p)))
  obtain ⟨e, ⟨he, hη⟩, hk, hi, htm⟩ :=
    ((show ∀ᶠ e in 𝓝[>] 0, e ∈ Ioo 0 η from Ioo_mem_nhdsGT he).and
      (hall.filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [grounds h hs he hu,
    (eventually_all.mpr fun i => (hk i).exits he hs h.engine).filter_mono nhdsWithin_le_nhds]
    with δ gr hx
  filter_upwards [Ioc_mem_nhdsGT he, Ioc_mem_nhdsGT zero_lt_one] with T ht ht'
  have hm : (bundle s p k e).Mounted s p η := mounted hp hs hη
  refine ⟨_, hm, ?_⟩
  have hsm : 0 < T/32000 := div_pos ht.1 (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT hsm,
    (eventually_all.mpr fun i => hx i gr).filter_mono nhdsWithin_le_nhds] with w hw hx
  exact finish hp h hk hK hm hi htm gr ht.2 ht'.2 hw.1 (by linarith only [hw.2]) hx

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
