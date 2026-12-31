module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Cone.SkyCoord
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCommon
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthConeTools
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCausal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.IsHorizon
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthBarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Global cone foliation (proofs for `SkyAPI`)

We thicken the map (emission time, sky, endpoint time) ↦ event by
also recording sky length. Contact pairing and the sky-rank test
then give ordinary inverse functions in ambient coordinates.

Off the horizon where the leg accumulates, a sequence of shots with
converging endpoints must have bounded emission times; hence the
properness needed in the global arguments.

These facts already control the regions of the three maps (in particular by proper
continuation at the outer leg). With no-return to the line (`Charted`) we prove
uniqueness of launches on either inner leg by extremality of emission read along
a shot; then global coverage/uniqueness, including the outer leg, by propagation.

Finally we prove no-return itself in general, via optical monotonicity using
vertical columns first (`Lens.charts`).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Cone

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped Est

open Set Function Filter Topology Ray

/-- Setup at a vertex line. -/
structure Lens (g : Pair) (h : Side → Horizon) (R : ℝ) (a : ℝ → X 3) : Prop where
  cone : ConeTube g h R
  line : IsLine 1 g R a

/-- A shot along one of the legs. -/
structure Target (g : Pair) (h : Side → Horizon) (R : ℝ) (l : Leg) (a : ℝ → X 3)
    (u : ℝ) (d : X 3) (t : ℝ) : Prop extends Lens g h R a where
  unit : d ∈ shell 3
  time : t ∈ times g l a u d

abbrev point (g : Pair) (l : Leg) (a : ℝ → X 3) (p : ℝ × X 3 × ℝ) :=
  hit g l a p.1 p.2.1 p.2.2

abbrev tangent (a : ℝ → X 3) (u : ℝ) := X.cons 1 (deriv a u)

variable {g : Pair} {h : Side → Horizon} {R : ℝ} {a : ℝ → X 3}
  {l : Leg} {u t : ℝ} {d : X 3} {x : X 4} {k : ℕ∞}

lemma vertex_time (a : ℝ → X 3) (u : ℝ) : vertex a u 0 = u := X.cons_zero ..

lemma hit_time (g : Pair) (l : Leg) (a : ℝ → X 3) (u : ℝ) (d : X 3) (t : ℝ) :
    hit g l a u d t 0 = t := by rw [hit, event, X.cons_zero]

lemma start_fst (g : Pair) (a : ℝ → X 3) (u : ℝ) (d : X 3) :
    (start g a u d).1 = a u := X.tail_cons u (a u)

lemma event_start (g : Pair) (a : ℝ → X 3) (u : ℝ) (d : X 3) :
    event u (start g a u d) = vertex a u := by rw [event, start_fst]; rfl

lemma hit_self (hs : l.side = .inner) : hit g l a u d u = vertex a u := by
  rw [hit, ride, hs, through, flow_self, event_start]

lemma vertex_reg (hu : CAt k a u) : CAt k (vertex a) u := by unfold vertex; est

namespace Lens

variable (e : Lens g h R a)
include e

lemma vertex_mem (u : ℝ) : vertex a u ∈ tube R := tube_mem_cons.mpr (e.line.bound u)

lemma vertex_at (hg : Good k g) (u : ℝ) : TemporalAt k (g .inner) (vertex a u) :=
  (hg.side .inner).good _ (e.cone.standard (e.vertex_mem _))

lemma vertex_met (u : ℝ) : Temporal (g .inner (vertex a u)) :=
  (e.vertex_at e.cone.good u).temporal

lemma vertex_deriv (u : ℝ) : HasDerivAt (vertex a) (tangent a u) u :=
  ((Moves.id u 1).cons
    (Moves.of_deriv (e.line.reg u).diff1.hasDerivAt)).to_deriv

lemma start_reg (hu : CAt k a u) (hg : Good k g) :
    CAt k (fun p => start g a p.1 p.2) (u, d) :=
  CAt.thenPost (show CAt k (fun p => (vertex a p.1, p.2)) (u, d) by unfold vertex; est)
    (Sky.phase_reg (e.vertex_at hg u) d)

lemma start_one : CAt 1 (fun p => start g a p.1 p.2) (u, d) :=
  e.start_reg (e.line.reg _) (e.cone.good.of_le (by decide))

lemma start_ball (u : ℝ) (d : X 3) : len (start g a u d).1 ≤ R := by
  rw [start_fst]
  exact e.line.bound u

lemma start_nonzero (u : ℝ) (hd : d ∈ shell 3) : (start g a u d).2 ≠ 0 :=
  Oriented.skyMom_ne (e.vertex_met _) (ne_zero_of_mem_shell hd)

lemma start_ride (u : ℝ) (hd : d ∈ shell 3) : Ride g u (start g a u d) :=
  e.cone.rides_here _ (e.start_ball u d) (e.start_nonzero u hd)

lemma initial_time (hs : l.side = .inner) (u : ℝ) (hd : d ∈ shell 3) :
    u ∈ times g l a u d := by
  cases l with
  | past => exact le_refl u
  | future => exact ⟨le_rfl, (e.start_ride u hd).exits.lt.le⟩
  | outer => cases hs

lemma vertex_shot (hs : l.side = .inner) (u : ℝ) (hd : d ∈ shell 3) :
    Shot g l a u d (vertex a u) := by
  rw [Shot, vertex_time]
  exact ⟨hd, e.initial_time hs u hd, hit_self hs⟩

lemma target (p : Shot g l a u d x) : Target g h R l a u d (x 0) := ⟨e, p.1, p.2.1⟩

end Lens

namespace Target
open scoped EO

variable (p : Target g h R l a u d t)
include p

lemma run : Ride g u (start g a u d) := p.start_ride u p.unit

lemma pass : RayPass g h u (start g a u d) :=
  p.cone.ray_pass _ (p.start_ball u d) p.run.nz

lemma window : Window g l.side u t (start g a u d) := Leg.window p.run.exits p.time

lemma shot : Shot g l a u d (hit g l a u d t) := by
  rw [Shot, hit_time]; exact ⟨p.unit, p.time, rfl⟩

lemma good : Ray.Good (g l.side) 0 t (ride g l a u d t) :=
  p.run.ray_good p.window

lemma ball : hit g l a u d t ∈ tube 1 := tube_mem_cons.mpr (p.run.len_win p.window)

lemma point_reg (hu : CAt k a u) (hg : Good (k+1) g) :
    CAt k (point g l a) (u, d, t) := by
  have sa := p.start_reg (d := d) hu (hg.of_le (by enat_omega))
  have args : CAt k (fun q => (q.1, q.2.2, start g a q.1 q.2.1)) (u, d, t) := by
    have s := CAt.thenPost (show CAt k (fun q => (q.1, q.2.1)) (u, d, t) by est) sa
    est
  have y : CAt k (fun q => ride g l a q.1 q.2.1 q.2.2) (u, d, t) :=
    CAt.thenPost args (p.run.reg p.window hg)
  unfold point hit event
  est

lemma point_one : CAt 1 (point g l a) (u, d, t) :=
  p.point_reg (p.line.reg _) (p.cone.good.of_le (by decide))

lemma point_diff : DifferentiableAt ℝ (point g l a) (u, d, t) :=
  p.point_one.diff1

lemma inside_segment (hs : l.side = .inner) :
    Segment (g .inner) u t (start g a u d) (tube 1) :=
  p.run.inner.mpr (show Window g .inner u t _ by rw [← hs]; exact p.window)

/-! ## Pairing and local diffeomorphism -/

lemma tangent_pair (v : ℝ × X 3 × ℝ) :
    conormal (g l.side) t (ride g l a u d t) ⬝ᵥ fderiv ℝ (point g l a) (u, d, t) v =
      -((g .inner (vertex a u)).skyQ d ⬝ᵥ tangent a u) * v.1 := by
  have act := p.run.active p.window
  have i := Moves.id (u, d, t) v
  have s := (i.fst.pair i.snd.fst).trans (Moves.of_diff p.start_one.diff1)
  let W := fderiv ℝ (fun q => start g a q.1 q.2) (u, d) (v.1, v.2.1)
  have base : event v.1 W = v.1 • tangent a u :=
    (i.fst.cons s.fst).eq (i.fst.deriv (p.vertex_deriv u))
      (Eventually.of_forall fun _ => event_start ..)
  have m := (i.fst.pair (i.snd.snd.pair s)).trans (Moves.of_diff act.diff)
  have me : fderiv ℝ (point g l a) (u, d, t) v = event v.2.2
      (fderiv ℝ (fullThrough g l.side) (u, t, start g a u d) (v.1, v.2.2, W)) :=
    (i.snd.snd.cons m.fst).velocity
  have covv : conormal (g .inner) u (start g a u d) = -(g .inner (vertex a u)).skyQ d := by
    unfold conormal Ray.momentum
    rw [event_start]
    exact Oriented.cov_skyMom (p.vertex_met u) p.unit
  have eq := act.contact v.1 v.2.2 W
  rw [theta_eq, theta_eq, base, covv, neg_dotProduct, dotProduct_smul, smul_eq_mul] at eq
  rw [me, ride, eq]
  ring

lemma flux : 0 < (g .inner (vertex a u)).skyQ d ⬝ᵥ tangent a u :=
  Oriented.skyQ_pos (p.vertex_met _) p.unit (p.line.time _)

end Target

abbrev liftSky (g : Pair) (a : ℝ → X 3) (u : ℝ) (w : X 3) : Phase 3 :=
  (0, (g .inner (vertex a u)).skyMom w)

lemma Lens.start_motion (e : Lens g h R a) (u : ℝ) (d w : X 3) :
    Moves (start g a u) d w (start g a u d) (liftSky g a u w) := by
  unfold start Sky.phase liftSky
  simp only [Oriented.skyMom (e.vertex_met u)]
  let A := (g .inner (vertex a u)).skyFrame.slice.inv.tp
  exact (Moves.const _ _ _).pair (Moves.clm A.clm)

lemma Lens.lift_kernel (e : Lens g h R a) {w : X 3}
    (hw : d ⬝ᵥ w = 0) (he : liftSky g a u w ∈ axial (start g a u d)) : w = 0 := by
  obtain ⟨c, hc⟩ := mem_axial.mp he
  have hm := e.vertex_met u
  have eq : (g .inner (vertex a u)).skyMom (w - c • d) = 0 := by
    have h : c • (g .inner (vertex a u)).skyMom d = (g .inner (vertex a u)).skyMom w :=
      congrArg Prod.snd hc
    rw [Oriented.skyMom hm, Mat.mv_sub, Mat.mv_smul,
        ← Oriented.skyMom hm, ← Oriented.skyMom hm, h, sub_self]
  have v : w = c • d :=
    sub_eq_zero.mp (not_ne_iff.mp (fun hn => (Oriented.skyMom_ne hm hn) eq))
  refine dotProduct_self_eq_zero.mp ?_
  nth_rw 1 [v]
  rw [smul_dotProduct, hw, smul_zero]

namespace Target

variable (p : Target g h R l a u d t) (hf : l.Away u t)
include p hf

lemma rank : SkyRank (fun d => X.tail (hit g l a u d t)) d := by
  intro w hw he
  apply p.lift_kernel (u := u) hw
  have rx : Projects 2 (relay g l.side u t (start g a u d) vertPlane) :=
    (p.run.sight_projects p.window).mp (p.pass.rank l t p.time hf)
  refine ((p.run.can p.window).projects (lag_vert _) p.run.nz).mp rx _ rfl ?_
  simp only [hit, event, X.tail_cons, ride] at he
  exact (((p.start_motion u d w).trans
    (Moves.of_diff (p.run.slice_diff p.window))).fst.velocity).symm.trans he

lemma kernel {v : ℝ × X 3 × ℝ}
    (hw : d ⬝ᵥ v.2.1 = 0) (he : fderiv ℝ (point g l a) (u, d, t) v = 0) : v = 0 := by
  rcases v with ⟨du, w, dt⟩
  have ha := p.tangent_pair (du, w, dt)
  rw [he, dotProduct_zero] at ha
  have hu := (mul_eq_zero.mp ha.symm).resolve_left (neg_ne_zero.mpr p.flux.ne')
  have ht := ((Moves.of_diff (v := (du, w, dt)) p.point_diff).apply 0).eq
    (Moves.id _ _).snd.snd (Eventually.of_forall (fun _ => hit_time ..))
  rw [he] at ht
  change 0 = dt at ht
  change du = 0 at hu
  subst dt; subst du
  have ne := (((Moves.const d w u).pair ((Moves.id d w).pair (.const _ _ t))).trans
    (Moves.of_diff p.point_diff)).tail.velocity
  rw [he] at ne
  have wh := p.rank hf w hw ne
  rw [wh]; rfl

end Target

abbrev Emission := ℝ × X 3

/-- An inverse branch around one shot (without any other root exclusion). -/
structure Branch (g : Pair) (l : Leg) (a : ℝ → X 3) (k : ℕ∞) (u : ℝ) (d : X 3) (t : ℝ)
    (b : X 4 → Emission) : Prop where
  value : b (hit g l a u d t) = (u, d)
  reg : CAt k b (hit g l a u d t)
  left : ∀ᶠ q in 𝓝 (u, d, t), q.2.1 ∈ shell 3 →
    b (point g l a q) = (q.1, q.2.1)
  right : ∀ᶠ y in 𝓝 (hit g l a u d t),
    (b y).2 ∈ shell 3 ∧ hit g l a (b y).1 (b y).2 (y 0) = y

namespace Target

variable (p : Target g h R l a u d t) (hf : l.Away u t)
include p hf

lemma inverse (hr : CAt k (point g l a) (u, d, t)) :
    ∃ b, Branch g l a k u d t b := by
  let F := fun q => (point g l a q, len q.2.1)
  have ld : len d = 1 := p.unit
  have nd : d ≠ 0 := ne_zero_of_mem_shell p.unit
  have rf : CAt (max k 1) F (u, d, t) := by
    have hr' : CAt (max k 1) (point g l a) (u, d, t) := by
      rcases max_choice k 1 with e|e <;> rw [e]
      · exact hr
      · exact p.point_one
    unfold F
    est
  obtain ⟨G, i⟩ := inverseAt rf (le_max_right _ _) (by simp [Module.finrank_prod, X]) (fun v hv => by
    have m := ((Moves.of_diff p.point_diff).pair ((Moves.id _ v).snd.fst.len nd)).velocity
    change fderiv ℝ F _ _ = (_, d ⬝ᵥ v.2.1 / len d) at m
    rw [hv, ld, div_one] at m
    exact p.kernel hf (congrArg Prod.snd m.symm) (congrArg Prod.fst m.symm))
  have val : F (u, d, t) = (hit g l a u d t, 1) := Prod.ext rfl ld
  rw [val] at i
  refine ⟨fun y => ((G (y, 1)).1, (G (y, 1)).2.1), ?_, ?_, ?_, ?_⟩
  · rw [i.value]
  · have rg := CAt.thenPost (f := fun y => (y, 1)) (by est)
      (i.reg.of_le (WithTop.coe_le_coe.mpr (le_max_left k 1)))
    exact rg.fst.prodMk rg.snd.fst
  · filter_upwards [i.left] with q h hq
    have v : F q = (point g l a q, 1) := Prod.ext rfl hq
    rw [← v, h]
  · filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually i.right] with y h
    refine ⟨congrArg Prod.snd h, ?_⟩
    have e : point g l a (G (y, 1)) = y := congrArg Prod.fst h
    have te : y 0 = (G (y, 1)).2.2 := (congrFun e.symm 0).trans (hit_time ..)
    rw [te]
    exact e

lemma basic_inverse : ∃ b, Branch g l a 1 u d t b := p.inverse hf p.point_one

lemma valid_near :
    ∀ᶠ q in 𝓝 (u, d, t), point g l a q ∈ tube 1 → q.2.2 ∈ times g l a q.1 q.2.1 := by
  have fst := continuousAt_fst (p := (u, d, t))
  have lst := continuousAt_snd (p := (u, d, t)) |>.snd
  have snd := continuousAt_snd (p := (u, d, t)) |>.fst
  have win : ∀ᶠ q in 𝓝 (u, d, t), point g l a q ∈ tube 1 →
      Window g l.side q.1 q.2.2 (start g a q.1 q.2.1) := by
    have cv := fst.tendsto.prodMk_nhds (lst.tendsto.prodMk_nhds
      (p.start_one.continuousAt.tendsto.comp (fst.prodMk snd).tendsto))
    filter_upwards [cv.eventually (p.run.active p.window).near] with _ h hx
    exact h.window (tube_mem_cons.mp hx)
  cases l with
  | past =>
      have lt := lt_of_le_of_ne p.time (hf.resolve_left (by decide))
      filter_upwards [lst.tendsto.eventually_lt fst.tendsto lt] with _ h _ using h.le
  | future =>
      have lt := lt_of_le_of_ne p.time.1 (Ne.symm (hf.resolve_left (by decide)))
      filter_upwards [win, fst.tendsto.eventually_lt lst.tendsto lt] with _ h le hx using
        And.intro le.le (h hx)
  | outer => exact win

end Target

namespace Branch

variable {b : X 4 → Emission} (i : Branch g l a k u d t b)
include i

lemma tendsto : Tendsto b (𝓝 (hit g l a u d t)) (𝓝 (u, d)) :=
  i.value ▸ i.reg.continuousAt.tendsto

lemma continues (p : Target g h R l a u d t) (hf : l.Away u t) :
    ∀ᶠ y in 𝓝 (hit g l a u d t), y ∈ tube 1 → Shot g l a (b y).1 (b y).2 y := by
  have tm : Tendsto (fun y => y 0) (𝓝 (hit g l a u d t)) (𝓝 t) := by
    simpa only [hit_time] using (continuous_apply 0).continuousAt.tendsto
      (x := hit g l a u d t)
  have cv := i.tendsto.fst_nhds.prodMk_nhds (i.tendsto.snd_nhds.prodMk_nhds tm)
  filter_upwards [i.right, cv.eventually (p.valid_near hf)] with y he h hy
  exact ⟨he.1, h (show hit g l a _ _ _ ∈ _ by rw [he.2]; exact hy), he.2⟩

end Branch

/-! ## Optical derivative on one branch -/

lemma angle_of_blade {G : GField} {z : Phase 3} (hz : Ray.Good G 0 t z) :
    ang z.2 = ang (X.tail ((G (event t z)).mv (blade G t z))) := by
  rw [blade, hz.base, Mat.mv_smul, hz.mv_velocity, X.tail_smul, ang_smul hz.tick_pos,
    Ray.momentum, cov, X.tail_cons]

lemma strict_blade {G : GField} {z w : Phase 3} (hz : Ray.Good G 0 t z)
    (hw : Ray.Good G 0 t w) (eq : event t z = event t w) (hne : ang z.2 ≠ ang w.2) :
    conormal G t z ⬝ᵥ blade G t w < 0 := by
  have fut : Future (G (event t z)) dtCov (blade G t w) := by
    rw [eq]; exact hw.lightlike.future
  refine lt_of_le_of_ne (Blade.dot_le hz fut) (fun he => hne ?_)
  rw [angle_of_blade hz, angle_of_blade hw, Blade.eq hz fut (X.cons_zero ..) he, eq]

lemma Branch.optical (p : Target g h R l a u d t)
    {b : X 4 → Emission} (i : Branch g l a 1 u d t b) (v : X 4) :
    fderiv ℝ (fun y => (b y).1) (hit g l a u d t) v =
      -(conormal (g l.side) t (ride g l a u d t) ⬝ᵥ v) /
      ((g .inner (vertex a u)).skyQ d ⬝ᵥ tangent a u) := by
  have m := Moves.of_diff (v := v) i.reg.diff1
  rw [i.value] at m
  have tm := (Moves.id (hit g l a u d t) v).apply 0
  rw [hit_time] at tm
  have n := m.fst.pair (m.snd.pair tm)
  have k := (n.trans (Moves.of_diff p.point_diff)).eq (.id _ _)
    (i.right.mono fun _ h => h.2)
  rw [eq_div_iff p.flux.ne']
  have mv := m.fst.velocity
  change fderiv ℝ (fun y => (b y).1) _ v = _ at mv
  rw [mv]
  conv_rhs => rw [← k]
  rw [p.tangent_pair]
  ring

lemma Branch.rises (p : Target g h R l a u d t)
    {b : X 4 → Emission} (i : Branch g l a 1 u d t b)
    {f : ℝ → X 4} {w : X 4} (eq : f t = hit g l a u d t) (hf : HasDerivAt f w t)
    (neg : conormal (g l.side) t (ride g l a u d t) ⬝ᵥ w < 0) :
    ∃ r > 0, HasDerivAt (fun c => (b (f c)).1) r t := by
  have df := i.reg.diff1.fst
  rw [← eq] at df
  refine ⟨_, ?_, df.hasFDerivAt.comp_hasDerivAt _ hf⟩
  rw [eq, i.optical p]
  exact div_pos (neg_pos.mpr neg) p.flux

/-! ## Properness -/

abbrev root (g : Pair) (l : Leg) (a : ℝ → X 3) (x : X 4) (p : Emission) : Prop :=
  Shot g l a p.1 p.2 x

abbrev Aim (p : Emission) (x : X 4) : ℝ × X 3 × ℝ := (p.1, p.2, x 0)

def Safe (l : Leg) (h : Side → Horizon) (x : X 4) : Prop :=
  l ≠ .future → gap (h l.side) x ≠ 0

lemma region_safe (hx : x ∈ l.region h) : Safe l h x := by
  cases l with
  | past => exact fun _ => (show _ < _ from hx).ne
  | future => exact fun h => (h rfl).elim
  | outer => exact fun _ => hx.2.ne'

lemma cv_time {y : ℋ (X 4)} (hy : Cv y x) : Cv (y 0) (x 0) :=
  hy.post (continuous_apply 0).continuousAt

lemma cv_aim {q : ℋ Emission} {p : Emission} {y : ℋ (X 4)} (hq : Cv q p) (hy : Cv y x) :
    Cv (Aim q y) (Aim p x) :=
  hq.fst_nhds.prodMk_nhds (hq.snd_nhds.prodMk_nhds (cv_time hy))

lemma gap_age {s : Side} {G : GField} {Hh : Horizon} (ha : IsAttractor 0 s G Hh)
    (hsafe : gap Hh x ≠ 0) {e : ℋ ℝ} {z : ℋ (Phase 3)} {y : ℋ (X 4)}
    (hy : Cv y x)
    (hs : Ev (Segment G e (y 0) z (tube 1) ∧
      event (y 0) (flow G 0 e (y 0) z) = y)) :
    ∃ T : ℝ, Ev (s.sign * (y 0 - e) ≤ T) := by
  have o : IsOpen {y | gap Hh y ≠ 0} := by
    simp_rw [ne_iff_lt_or_gt]
    exact ha.horizon.open_gap_neg.union ha.horizon.open_gap_pos
  obtain ⟨δ, pos, m⟩ := Metric.eventually_nhds_iff.mp (o.eventually_mem hsafe)
  obtain ⟨T, -, late⟩ := ha.attracts (δ/2) (half_pos pos)
  refine ⟨T, ?_⟩
  evt [hs, hy.ev (Metric.ball_mem_nhds _ (half_pos pos))] with h b
  by_contra! long
  obtain ⟨θ, hθ, close⟩ := late _ _ _ long h.1
  let z' := horLift s Hh (y 0) θ
  suffices dist (event (y 0) z') y < δ/2 from
    m ((dist_triangle _ _ _).trans_lt (by rw [← add_halves δ]; exact add_lt_add this b))
      (ha.horizon.gap_lift trivial (ne_zero_of_mem_shell hθ))
  rw [dist_comm]
  nth_rw 1 [← h.2]
  change dist (X.consEquiv _ (y 0, (dflow G e (y 0) z).1)) (X.consEquiv _ (y 0, z'.1)) < _
  rw [(X.consEquiv 3).isometry.dist_eq, Prod.dist_eq]
  rw [Prod.dist_eq] at close
  exact max_lt ((dist_self _).trans_lt (half_pos pos)) ((le_max_left ..).trans_lt close)

namespace Lens

variable (e : Lens g h R a)
include e

lemma end_bound : ∃ C, ∀ {α}, Lens g h R α → ∀ u, ∀ d ∈ shell 3,
    endTime g u (start g α u d) ≤ u + C := by
  obtain ⟨C, hC⟩ := e.cone.duration
  exact ⟨C, fun b u d hd => hC _ _ (b.start_ball ..) (b.start_nonzero u hd)⟩

variable {p : Emission} {q : ℋ Emission} {y : ℋ (X 4)} {α : ℋ (ℝ → X 3)}

lemma shot_limit (hy : Cv y x) (hq : Cv q p)
    (hv : Cv (α q.1) (a p.1)) (hs : Ev (root g l α y q)) :
    root g l a x p ∧ Cv (ride g l α q.1 q.2 (y 0)) (ride g l a p.1 p.2 (x 0)) := by
  have hd := Cv.mem_closed hq.snd_nhds (isCompact_shell _).isClosed
    (hs.mono fun s => s.1)
  have cx := cv_time hy
  have cz : Cv (start g α q.1 q.2) (start g a p.1 p.2) := by
    have v := Cv.post (hq.fst_nhds.prodMk_nhds hv) X.continuous_cons.continuousAt
    exact Cv.post (v.prodMk_nhds hq.snd_nhds)
      (Sky.phase_reg (e.vertex_at e.cone.good p.1) p.2).continuousAt
  have r := e.start_ride p.1 hd
  have t : Target g h R l a p.1 p.2 (x 0) := by
    have cv := hq.fst_nhds.prodMk_nhds cz
    refine ⟨e, hd, ?_⟩
    cases l with
    | past =>
      exact cvLe cx hq.fst_nhds (hs.mono fun s => s.2.1)
    | future =>
      exact ⟨cvLe hq.fst_nhds cx (hs.mono fun s => s.2.1.1),
        cvLe cx (Cv.post cv r.end_cont) (hs.mono fun s => s.2.1.2)⟩
    | outer =>
      exact cvLe (Cv.post cv (r.birth_reg (k := 2) r.good).continuousAt)
        cx (hs.mono fun s => s.2.1)
  have fl := Cv.post (hq.fst_nhds.prodMk_nhds (cx.prodMk_nhds cz))
    (r.reg2 t.window).continuousAt
  exact ⟨⟨hd, t.time,
    cvEq (Cv.post (cx.prodMk_nhds fl.fst_nhds) X.continuous_cons.continuousAt)
      hy (hs.mono fun s => s.2.2)⟩, fl⟩

lemma closed (hy : Cv y x) (hq : Cv q p) (hs : Ev (root g l a y q)) :
    root g l a x p :=
  (e.shot_limit hy hq (Cv.post hq.fst_nhds (e.line.reg _).continuousAt) hs).1

lemma emission_limit (he : Ev (Lens g h R α)) (hy : Cv y x) (hsafe : Safe l h x)
    (hs : Ev (root g l α y q)) : ∃ b, Cv q b := by
  let eTime : ℋ ℝ := (entry g l.side q.1 (start g α q.1 q.2)).1
  have age (ne : l ≠ .future) : ∃ T : ℝ, Ev (l.side.sign * (y 0 - eTime) ≤ T) := by
    refine gap_age (z := (entry g l.side q.1 (start g α q.1 q.2)).2)
      (e.cone.attractor l.side) (hsafe ne) hy ?_
    evt [he, hs]
    have t := he.target hs
    exact ⟨t.run.side_seg t.window, by rw [← through_eq]; exact hs.2.2⟩
  obtain ⟨C, hC⟩ := e.end_bound
  have bound : ∃ L U : ℝ, Ev (q.1 ∈ Icc L U) := by
    have cv := (cv_time hy).ev (Icc_mem_nhds
      (sub_one_lt (x 0)) (lt_add_one (x 0)))
    cases l with
    | past =>
      obtain ⟨T, hT⟩ := age (by decide)
      refine ⟨x 0 - 1, x 0 + 1 + T, ?_⟩
      evt [cv, hT, hs]
      change -1 * (y 0 - q.1) ≤ T at hT
      exact ⟨cv.1.trans hs.2.1, by linarith only [cv.2, hT]⟩
    | future =>
      refine ⟨x 0 - 1 - C, x 0 + 1, ?_⟩
      evt [he, cv, hs]
      exact ⟨sub_le_iff_le_add.mpr (cv.1.trans (hs.2.1.2.trans (hC he _ _ hs.1))),
        hs.2.1.1.trans cv.2⟩
    | outer =>
      obtain ⟨T, hT⟩ := age (by decide)
      refine ⟨0.5-(x 0+1)-C, 0.5-(x 0-1)+T, ?_⟩
      evt [he, cv, hT, hs]
      let b := gate g q.1 (start g α q.1 q.2)
      have r := (he.target hs).run
      have lo : q.1 ≤ b := r.bottom.lt.le
      have hi : b ≤ q.1 + C := (r.inner.mp r.bottom.seg).trans (hC he _ _ hs.1)
      have bt : 0.5-b ≤ y 0 := hs.2.1
      change 1 * (y 0 - (0.5-b)) ≤ T at hT
      constructor <;> linarith only [lo, hi, bt, hT, cv.1, cv.2]
  obtain ⟨L, U, he⟩ := bound
  obtain ⟨b, -, cv⟩ := exists_cv_mem (isCompact_Icc.prod (isCompact_shell _))
    (x := q) (he.and (hs.mono fun s => s.1))
  exact ⟨b, cv⟩

/-- With the vertex line also varying, use `emission_limit` + `shot_limit`. -/
lemma proper (hy : Cv y x) (hsafe : Safe l h x) (hs : Ev (root g l a y q)) :
    ∃ b, Cv q b ∧ root g l a x b := by
  obtain ⟨b, cv⟩ := e.emission_limit (Ev.all e) hy hsafe hs
  exact ⟨_, cv, e.closed hy cv hs⟩

end Lens

/-! ## Fiber tests (proper local inverses) -/

lemma off_away (hx : l.Off a (hit g l a u d t)) : l.Away u t := by
  by_cases hs : l = .outer
  · exact Or.inl hs
  have si : l.side = .inner := by cases l <;> simp_all [Leg.side]
  right
  rintro rfl
  rw [hit_self si] at hx
  exact (hx.resolve_left hs) (by rw [vertex_time, vertex, X.tail_cons])

lemma shot_away (s : Shot g l a u d x) (hx : l.Off a x) : l.Away u (x 0) :=
  off_away (g := g) (d := d) (by rw [s.2.2]; exact hx)

def HasRoot (g : Pair) (l : Leg) (a : ℝ → X 3) (x : X 4) : Prop :=
  ∃ p, root g l a x p

abbrev One (g : Pair) (l : Leg) (a : ℝ → X 3) (x : X 4) : Prop :=
  ∃! p, root g l a x p

/-- A regular root continues. -/
lemma Lens.more (e : Lens g h R a) {p : Emission}
    (s : root g l a x p) (hx : l.Off a x)
    {y : ℋ (X 4)} (hy : Cv y x) (ht : Ev (y ∈ tube 1)) :
    ∃ q : ℋ Emission, Cv q p ∧ Ev (root g l a y q) := by
  have t := e.target s
  have aw := shot_away s hx
  obtain ⟨b, i⟩ := t.basic_inverse aw
  have cv : Cv y (hit g l a p.1 p.2 (x 0)) := by rw [s.2.2]; exact hy
  exact ⟨b y, i.tendsto.comp cv, ht.mp (cv.ev (i.continues t aw))⟩

lemma Branch.select {p : Emission} {b : X 4 → Emission}
    (i : Branch g l a k p.1 p.2 (x 0) b) {q : ℋ Emission} {y : ℋ (X 4)}
    (hy : Cv y x) (hq : Cv q p)
    (hv : Ev (q.2 ∈ shell 3 ∧ hit g l a q.1 q.2 (y 0) = y)) : Ev (b y = q) := by
  evt [(cv_aim hq hy).ev i.left, hv] with h w
  exact (congrArg b w.2.symm).trans (h w.1)

namespace Lens

variable (e : Lens g h R a) (hx : l.Off a x) {y : ℋ (X 4)} (hy : Cv y x)
variable (hsafe : Safe l h x)
include e hy hsafe

lemma converges {p : Emission} (ho : One g l a x) (r : root g l a x p)
    {q : ℋ Emission} (hq : Ev (root g l a y q)) : Cv q p := by
  obtain ⟨b, cv, s⟩ := e.proper hy hsafe hq
  exact ho.unique s r ▸ cv

variable (ht : Ev (y ∈ tube 1))
include hx ht

lemma hasRoot_iff : HasRoot g l a x ↔ Ev (HasRoot g l a y) := by
  constructor
  · rintro ⟨_, s⟩
    obtain ⟨q, -, hq⟩ := e.more s hx hy ht
    exact Ev.exists_iff.mpr ⟨q, hq⟩
  · intro h
    obtain ⟨q, hq⟩ := Ev.exists_iff.mp h
    obtain ⟨b, -, s⟩ := e.proper hy hsafe hq
    exact ⟨b, s⟩

lemma one_iff : One g l a x ↔ Ev (One g l a y) := by
  constructor
  · intro one
    obtain ⟨p, s⟩ := one.exists
    obtain ⟨b, i⟩ := (e.target s).basic_inverse (shot_away s hx)
    have all : Ev (∀ q, root g l a y q → b y = q) := by
      refine Ev.forall_iff.mpr fun q => Ev.imp_iff.mpr fun h => ?_
      exact i.select hy (e.converges hy hsafe one s h) (h.mono fun h => ⟨h.1, h.2.2⟩)
    obtain ⟨q, -, h⟩ := e.more s hx hy ht
    evt [all, h]
    exact ⟨q, h, fun _ w => (all _ w).symm.trans (all _ h)⟩
  · intro oe
    obtain ⟨p, s⟩ := (e.hasRoot_iff hx hy hsafe ht).mpr (oe.mono fun h => h.exists)
    refine ⟨p, s, fun _ s' => ?_⟩
    obtain ⟨q, c, h⟩ := e.more s hx hy ht
    obtain ⟨q', c', h'⟩ := e.more s' hx hy ht
    exact cvEq c' c (by evt [oe, h', h]; exact oe.unique h' h)

end Lens

/-! ## Where each leg lands -/

namespace Lens

variable (e : Lens g h R a)
include e

lemma propagate {Z : Type} [MetricSpace Z] {S : Set Z} (conn : IsPreconnected S)
    {F : Z → X 4} (co : Continuous F)
    (hs : ∀ z ∈ S, F z ∈ tube 1 ∧ Safe l h (F z) ∧ l.Off a (F z))
    {w z : Z} (hw : w ∈ S) (hz : z ∈ S) :
    (HasRoot g l a (F w) ↔ HasRoot g l a (F z)) ∧ (One g l a (F w) ↔ One g l a (F z)) := by
  refine conn.induction₂ (fun w z => (HasRoot g l a (F w) ↔ HasRoot g l a (F z)) ∧
    (One g l a (F w) ↔ One g l a (F z))) ?_
    (fun _ _ _ _ _ _ p q => ⟨p.1.trans q.1, p.2.trans q.2⟩)
    (fun _ _ _ _ p => ⟨p.1.symm, p.2.symm⟩) hw hz
  intro x hx
  obtain ⟨-, safe, off⟩ := hs x hx
  refine eventually_of_follows fun y hy => ?_
  have cv := co.continuousAt.tendsto.comp (hy.mono_right nhdsWithin_le_nhds)
  have mem := (hy.ev self_mem_nhdsWithin).mono fun m => (hs _ m).1
  rw [Ev.and_iff, Ev.iff_iff, Ev.iff_iff]
  exact ⟨Ev.const_iff.trans (e.hasRoot_iff off cv safe mem),
    Ev.const_iff.trans (e.one_iff off cv safe mem)⟩

lemma tube_region (hx : x ∈ l.region h) : x ∈ tube 1 := by
  cases l with
  | past => exact (e.cone.hor .inner).tube_of_gap (le_of_lt hx)
  | future => exact hx
  | outer => exact hx.1

lemma vertex_region (hs : l.side = .inner) (t : ℝ) : vertex a t ∈ l.region h := by
  cases l with
  | past => exact e.cone.low (e.vertex_mem _)
  | future => exact e.cone.standard (e.vertex_mem _)
  | outer => cases hs

lemma no_center (t : ℝ) : ¬ HasRoot g .outer a (X.cons t 0) := by
  rintro ⟨p, s⟩
  have d := e.target s
  apply d.pass.outer _ d.window
  have val := congrArg X.tail s.2.2
  rw [hit, event, X.tail_cons, X.tail_cons] at val
  exact val

lemma outer_region (s : HasRoot g .outer a x) : x ∈ Leg.outer.region h := by
  obtain ⟨p, r⟩ := s
  have d := e.target r
  have tube := d.ball
  rw [r.2.2] at tube
  refine ⟨tube, ?_⟩
  by_contra! low
  obtain ⟨m, i⟩ := d.basic_inverse (Or.inl rfl)
  have cont := i.continues d (Or.inl rfl)
  rw [r.2.2] at cont
  have hh := e.cone.hor .outer
  obtain ⟨y, ⟨_, gap⟩, shot⟩ := ((hh.frequently_gap_neg low).and_eventually cont).exists
  -- Continue existence across negative gaps to the axis.
  refine e.no_center 0 ((e.propagate (l := .outer) (F := id)
    hh.connected_gap_spacetime.isPreconnected continuous_id
    (fun _ (h : _ < _) => ⟨hh.tube_of_gap h.le, fun _ => h.ne, Or.inl rfl⟩)
    gap (hh.gap_axis 0)).1.mp ⟨m _, shot (hh.tube_of_gap gap.le)⟩)

end Lens

lemma region_before {y : X 4} (hc : BiAttractor g h) (hx : x ∈ tube 1)
    (hle : (spacetime (g l.side)).Le x y) (hy : y ∈ l.region h) :
    x ∈ l.region h := by
  have imp := (hc.hor₁ l.side).barrier_le (hc.side₁ _) hle
  cases l
  · simp only [Leg.side, Side.sign, neg_one_mul, neg_nonpos] at imp
    exact lt_of_not_ge fun he => not_lt_of_ge (imp he) hy
  · exact hx
  · simp only [Leg.side, Side.sign, one_mul] at imp
    exact ⟨hx, lt_of_not_ge fun he => not_lt_of_ge (imp he) hy.2⟩

lemma Target.le_vertex (p : Target g h R .past a u d t) :
    (spacetime (g .inner)).Le (hit g .past a u d t) (vertex a u) := by
  rw [← event_start g a u d]
  exact le_segment_of_ge (p.cone.side₁ .inner).regular p.time (p.inside_segment rfl)

lemma Target.region (p : Target g h R l a u d t) : hit g l a u d t ∈ l.region h := by
  cases l with
  | future => exact p.ball
  | outer => exact p.outer_region ⟨(u, d), p.shot⟩
  | past =>
    exact region_before p.cone.toBiAttractor p.ball p.le_vertex (p.vertex_region rfl _)

/-! ## Uniqueness along an inner ray -/

/-- No return to the line (an input for the first, vertical application). -/
def ClearLine (g : Pair) (l : Leg) (a : ℝ → X 3) : Prop :=
  ∀ t, ∀ p : Emission, root g l a (vertex a t) p → p.1 = t

lemma not_off (h : ¬ l.Off a x) : l.side = .inner ∧ vertex a (x 0) = x := by
  simp only [Leg.Off, not_or, not_not] at h
  refine ⟨by cases l <;> simp_all [Leg.side], ?_⟩
  rw [vertex, ← h.2, X.cons_tail]

/-- Add no-return, en route to showing fibers single. -/
structure Charted (g : Pair) (h : Side → Horizon) (R : ℝ) (a : ℝ → X 3) : Prop
    extends Lens g h R a where
  clear (l : Leg) : l.side = .inner → ClearLine g l a

namespace Charted

variable (e : Charted g h R a)
include e

lemma vertex_label (hn : ¬ l.Off a x) {p : Emission} (r : root g l a x p) : p.1 = x 0 :=
  e.clear _ (not_off hn).1 _ _ (by rw [(not_off hn).2]; exact r)

lemma off_iff (p : Target g h R l a u d t) : l.Off a (hit g l a u d t) ↔ l.Away u t := by
  refine ⟨off_away, fun hf => ?_⟩
  by_contra hn
  obtain ⟨hs, -⟩ := not_off hn
  have eq := e.vertex_label hn (p := (u, d)) p.shot
  rw [hit_time] at eq
  exact (hf.resolve_left (by rintro rfl; cases hs)) eq.symm

lemma region_near (hn : ¬ l.Off a x) : l.region h ∈ 𝓝 x := by
  obtain ⟨hs, hv⟩ := not_off hn
  rw [← hv]
  cases l with
  | past => exact (e.cone.hor .inner).open_gap_neg.mem_nhds (e.cone.low (e.vertex_mem _))
  | future =>
    change tube 1 ∈ _
    rw [← mem_interior_iff_mem_nhds, tube_interior]
    exact (e.cone.small (e.vertex_mem _)).trans_le half_mem.2
  | outer => cases hs

end Charted

def orientation (l : Leg) : ℝ := if l = .past then -1 else 1

lemma backward {G : GField} {z w : Phase 3} {v : ℝ}
    (p : Segment G u t z (tube 1)) (q : Segment G v t w (tube 1))
    (here : event t (flow G 0 u t z) = event t (flow G 0 v t w))
    (angle : ang (flow G 0 u t z).2 = ang (flow G 0 v t w).2) :
    dflow G v u w = dir z := by
  have h : dflow G u t z = dflow G v t w :=
    Prod.ext (congrArg X.tail here) angle
  have s := p.dsymm
  rw [h] at s
  rw [← q.flows.dflow_trans s.flows, ← h, p.flows.dflow_symm]

lemma compact_cv {X : Type} [MetricSpace X] {S : Set X}
    (h : ∀ x : ℋ X, Ev (x ∈ S) → ∃ v ∈ S, Cv x v) : IsCompact S := by
  rw [isCompact_iff_isSeqCompact]
  intro f hf
  obtain ⟨v, hv, cv⟩ := h (f Cur.n) (Ev.all (hf _))
  exact ⟨v, hv, (MapClusterPt.of_comp follows_n cv.mapClusterPt).tendsto_subseq⟩

namespace Target
variable (p : Target g h R l a u d t) (hs : l.side = .inner)
include p hs

lemma earlier {v : ℝ} (hv : v ∈ uIcc u t) : Target g h R l a u d v := by
  refine ⟨p.toLens, p.unit, ?_⟩
  cases l with
  | past => exact hv.2.trans (max_le le_rfl p.time)
  | future =>
    rw [uIcc_of_le p.time.1] at hv
    exact ⟨hv.1, hv.2.trans p.time.2⟩
  | outer => cases hs

lemma trace_deriv : HasDerivAt (hit g l a u d) (blade (g l.side) t (ride g l a u d t)) t := by
  unfold hit ride
  rw [hs]
  exact track_deriv (p.inside_segment hs).flows

section

variable {v : ℝ} {d' : X 3}
  (q : Target g h R l a v d' t) (eq : hit g l a u d t = hit g l a v d' t)
include q eq

lemma aligned (chart : Charted g h R a)
    (angle : ang (ride g l a u d t).2 = ang (ride g l a v d' t).2)
    (he : orientation l * v ≤ orientation l * u) :
    v = u ∧ d' = d := by
  rw [hit, hit] at eq
  unfold ride at eq angle
  rw [hs] at eq angle
  have align := backward (p.inside_segment hs) (q.inside_segment hs) eq angle
  have vertexHit : hit g l a v d' u = vertex a u := by
    rw [hit, ride, hs, ← event_start g a u d]
    have hh := congrArg (event u) align
    exact hh
  have qt := q.earlier hs (v := u) (by
    cases l with
    | past =>
      exact mem_uIcc.mpr (Or.inr ⟨p.time, by simpa [orientation] using he⟩)
    | future =>
      exact mem_uIcc.mpr (Or.inl ⟨by simpa [orientation] using he, p.time.1⟩)
    | outer => cases hs)
  have hv : v = u := chart.clear l hs u (v, d') (vertexHit ▸ qt.shot)
  subst v
  rw [dflow_self] at align
  have he := congrArg (Sky.label (g .inner (vertex a u))) (congrArg Prod.snd align)
  change Sky.label _ (Sky.raw _ d') = Sky.label _ (Sky.raw _ d) at he
  rw [(p.vertex_met u).label_raw, (p.vertex_met u).label_raw,
    ang_of_mem q.unit, ang_of_mem p.unit] at he
  exact ⟨rfl, he⟩

/-- If the competing emission minimizes (for past cones: maximizes)
over this ray segment, then it's the very same shot (mod vertex collapse). -/
lemma extreme (chart : Charted g h R a)
    (hm : ∀ b ∈ uIcc u t, ∀ r, root g l a (hit g l a u d b) r →
      orientation l * v ≤ orientation l * r.1) :
    v = u ∧ (l.Away u t → d' = d) := by
  by_cases ne : t = u
  · subst t
    rw [hit_self hs] at eq
    refine ⟨chart.clear l hs u (v, d') (eq.symm ▸ q.shot), fun hf => ?_⟩
    exact ((hf.resolve_left (by rintro rfl; cases hs)) rfl).elim
  suffices angle : ang (ride g l a u d t).2 = ang (ride g l a v d' t).2 by
    obtain ⟨h₁, h₂⟩ := p.aligned hs q eq chart angle
      (hm t right_mem_uIcc (u, d) p.shot)
    exact ⟨h₁, fun _ => h₂⟩
  by_contra transverse
  have hf : l.Away v t := (chart.off_iff q).mp (eq ▸ (chart.off_iff p).mpr (Or.inr ne))
  obtain ⟨f, i⟩ := q.basic_inverse hf
  let score (b : ℝ) := orientation l * (f (hit g l a u d b)).1
  have min : IsLocalMinOn score (uIcc u t) t := by
    have near := i.continues q hf
    rw [← eq] at near
    filter_upwards [nhdsWithin_le_nhds ((p.trace_deriv hs).continuousAt.eventually near),
      self_mem_nhdsWithin] with b co hb
    unfold score
    rw [eq, i.value]
    exact hm b hb _ (co (p.earlier hs hb).ball)
  obtain ⟨r, pos, d⟩ := i.rises q eq (p.trace_deriv hs)
    (strict_blade q.good p.good eq.symm (Ne.symm transverse))
  have ds : HasDerivAt score (orientation l * r) t := d.const_mul _
  have h := min.hasFDerivWithinAt_nonneg ds.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset
      ((convex_uIcc u t).segment_subset right_mem_uIcc left_mem_uIcc))
  change 0 ≤ (u-t) * (_ * _) at h
  rw [← mul_assoc] at h
  refine h.not_gt (mul_neg_of_neg_of_pos ?_ pos)
  cases l with
  | past => simpa [orientation] using lt_of_le_of_ne (show t ≤ u from p.time) ne
  | future => simpa [orientation] using lt_of_le_of_ne p.time.1 (Ne.symm ne)
  | outer => cases hs

end

/-- Every launch attains that extremum over its own segment. -/
lemma minimum (chart : Charted g h R a) :
    ∀ b ∈ uIcc u t, ∀ r, root g l a (hit g l a u d b) r →
      orientation l * u ≤ orientation l * r.1 := by
  let S : Set (ℝ × Emission) :=
    {x | x.1 ∈ uIcc u t ∧ root g l a (hit g l a u d x.1) x.2}
  have compact : IsCompact S := by
    refine compact_cv fun x hx => ?_
    obtain ⟨b, hb, cv⟩ := exists_cv_mem isCompact_uIcc (hx.mono fun h => h.1)
    have m := p.earlier hs hb
    obtain ⟨r, c, hr⟩ := p.proper (cv.post (m.trace_deriv hs).continuousAt)
      (region_safe m.region) (hx.mono fun h => h.2)
    exact ⟨(b, r), ⟨hb, hr⟩, cv.prodMk_nhds c⟩
  obtain ⟨⟨b, r⟩, ⟨hb, hr⟩, min⟩ := compact.exists_isMinOn
    ⟨(t, u, d), right_mem_uIcc, p.shot⟩
    (f := fun x => orientation l * x.2.1) (by fun_prop)
  have q := p.target hr
  have eq := hr.2.2
  rw [hit_time] at q eq
  have id := ((p.earlier hs hb).extreme hs q eq.symm chart
    (fun c hc s shot => @min (c, s) ⟨uIcc_subset_uIcc left_mem_uIcc hb hc, shot⟩)).1
  intro c hc s shot
  rw [← id]
  exact @min (c, s) ⟨hc, shot⟩

lemma unique (chart : Charted g h R a) (hf : l.Away u t) :
    One g l a (hit g l a u d t) := by
  refine ⟨(u, d), p.shot, fun r hr => ?_⟩
  have q := p.target hr
  have eq := hr.2.2
  rw [hit_time] at q eq
  have le := q.minimum hs chart t right_mem_uIcc (u, d) (eq.symm ▸ p.shot)
  obtain ⟨v, angle⟩ := p.extreme hs q eq.symm chart
    (fun b hb s shot => le.trans (p.minimum hs chart b hb s shot))
  exact Prod.ext v (angle hf)

end Target

/-! ## Puncturing and propagation -/

lemma dimX {n : ℕ} (hn : 1 < n) : 1 < Module.rank ℝ (X n) := by
  rw [← Module.finrank_eq_rank]
  simpa [X]

open OpenPartialHomeomorph in
lemma punctured {n : ℕ} (hn : 1 < n) (p : X n) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball p r \ {p}) := by
  have e := (univBall p r).bijOn
  rw [univBall_source, univBall_target _ hr] at e
  have h := e.injOn.image_sdiff (t := {0})
  rw [univ_inter, image_singleton, univBall_apply_zero, e.image_eq, sdiff_eq, univ_inter] at h
  rw [← h]
  exact (isConnected_compl_singleton_of_one_lt_rank (dimX hn) 0).image _
    (continuous_univBall ..).continuousOn

lemma bridge_connect {A B : Set (X 3)} (ca : IsConnected A) (sub : B ⊆ A)
    (bridge : ∀ x ∈ A \ B, x ∈ closure B ∧
      ∃ K ⊆ B, IsPreconnected K ∧ ∀ᶠ y in 𝓝 x, y ∈ B → y ∈ K) :
    IsConnected B := by
  have dense : A ⊆ closure B := fun x h => by
    by_cases n : x ∈ B
    · exact subset_closure n
    · exact (bridge x ⟨h, n⟩).1
  refine ⟨closure_nonempty_iff.mp (ca.nonempty.mono dense), isPreconnected_closed_iff.mpr ?_⟩
  intro U V hU hV cover u v
  have cov : A ⊆ closure (B ∩ U) ∪ closure (B ∩ V) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_self_of_subset_left cover]
    exact dense
  have ne {U} (u : (B ∩ U).Nonempty) : (A ∩ closure (B ∩ U)).Nonempty :=
    u.mono (fun _ h => ⟨sub h.1, subset_closure h⟩)
  obtain ⟨x, hx, c, d⟩ := isPreconnected_closed_iff.mp ca.isPreconnected _ _
    isClosed_closure isClosed_closure cov (ne u) (ne v)
  by_cases n : x ∈ B
  · exact ⟨x, n, closure_minimal inter_subset_right hU c,
      closure_minimal inter_subset_right hV d⟩
  obtain ⟨K, s, ck, h⟩ := (bridge x ⟨hx, n⟩).2
  have near {U} (c : x ∈ closure (B ∩ U)) : (K ∩ U).Nonempty := by
    obtain ⟨y, ⟨m, u⟩, j⟩ := ((mem_closure_iff_frequently.mp c).and_eventually h).exists
    exact ⟨y, j m, u⟩
  exact (isPreconnected_closed_iff.mp ck _ _ hU hV (s.trans cover)
    (near c) (near d)).mono (inter_subset_inter_left _ s)

lemma puncture {S : Set (X 3)} (conn : IsConnected S) {x : X 3} (hx : S ∈ 𝓝 x) :
    IsConnected (S \ {x}) := by
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hx
  apply bridge_connect conn sdiff_subset
  rintro y ⟨m, n⟩
  have : y = x := by_contra fun h => n ⟨m, h⟩
  subst y
  rw [mem_closure_iff_nhdsWithin_neBot, sdiff_eq, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds hx)]
  exact ⟨inferInstance, _, sdiff_subset_sdiff_left sub,
    (punctured (by decide) _ hr).isPreconnected,
    (Metric.eventually_nhds_iff_ball.mpr ⟨r, hr, fun _ h m => ⟨h, m.2⟩⟩)⟩

namespace Charted
variable (e : Charted g h R a) (hs : l.side = .inner)
include e hs

lemma slice (t : ℝ) :
    IsConnected ({y | X.cons t y ∈ l.region h} \ {a t}) := by
  have ct : Continuous (X.cons t : X 3 → X 4) := by fun_prop
  have n : ¬ l.Off a (vertex a t) := by
    unfold Leg.Off
    rw [not_or, vertex_time, vertex, X.tail_cons]
    exact ⟨(by rintro rfl; cases hs), not_not.mpr rfl⟩
  refine puncture ?_ (ct.continuousAt (e.region_near n))
  refine ⟨⟨_, e.vertex_region hs t⟩, ?_⟩
  cases l with
  | past => exact ((e.cone.hor .inner).connected_gap t).isPreconnected
  | future => simpa [Leg.region, tube_mem_cons] using (ball_convex 1).isPreconnected
  | outer => cases hs

lemma seed (hd : d ∈ shell 3) (t : ℝ) :
    ∃ u, Target g h R l a u d t ∧ t ≠ u := by
  cases l with
  | past =>
    obtain ⟨u, h⟩ := exists_gt t
    exact ⟨u, ⟨e.toLens, hd, h.le⟩, h.ne⟩
  | future =>
    have r := e.start_ride t hd
    have zc := (e.start_one (u := t) (d := d)).continuousAt.tendsto.comp
      (tendsto_id.prodMk_nhds tendsto_const_nhds)
    have cv := r.end_cont.tendsto.comp (tendsto_id.prodMk_nhds zc)
    obtain ⟨u, lt, he⟩ := ((show ∀ᶠ u in 𝓝[<] t, u < t from self_mem_nhdsWithin).and
      ((cv.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds r.exits.lt))).exists
    exact ⟨u, ⟨e.toLens, hd, lt.le, he.le⟩, lt.ne'⟩
  | outer => cases hs

lemma inner_one (hx : x ∈ l.region h) : l.Off a x → One g l a x := by
  obtain ⟨u, p, ne⟩ := e.seed hs (axis_mem_shell 0) (x 0)
  rw [← X.cons_tail x] at hx ⊢
  intro off
  have no : l ≠ .outer := by rintro rfl; cases hs
  have start := ((e.off_iff p).mpr (Or.inr ne)).resolve_left no
  rw [hit_time, hit, event, X.tail_cons] at start
  have step := (e.propagate (l := l) (F := X.cons (x 0))
    (e.slice hs _).isPreconnected (by fun_prop)
    (fun y ⟨hy, hn⟩ => ⟨e.tube_region hy, region_safe hy,
      Or.inr (by simpa only [X.tail_cons, X.cons_zero])⟩)
    ⟨p.region, start⟩ ⟨hx, by simpa using off.resolve_left no⟩).2
  exact step.mp (p.unique hs e (Or.inr ne))

end Charted

/-! ## Count one in outer chart via overlap with future leg -/

def mainLeg : Side → Leg
  | .inner => .future
  | .outer => .outer

lemma main_side (s : Side) : (mainLeg s).side = s := by cases s <;> rfl

lemma Lens.root_mk {s : Side} (e : Lens g h R a) (hx : x ∈ over)
    {p : Emission} (hd : p.2 ∈ shell 3)
    (w : Window g s p.1 (x 0) (start g a p.1 p.2))
    (eq : event (x 0) (through g s p.1 (x 0) (start g a p.1 p.2)) = x) :
    root g (mainLeg s) a x p := by
  refine ⟨hd, ?_, by rw [hit, ride, main_side, eq]⟩
  cases s with
  | outer => exact w
  | inner =>
    have r := e.start_ride p.1 hd
    have over' := r.over_inner w (by
      change event _ (through g .inner _ _ _) ∈ _
      rw [eq]; exact hx)
    exact ⟨r.bottom.lt.le.trans over'.1, w⟩

lemma Lens.cross_root {s : Side} (e : Lens g h R a) (hx : x ∈ over)
    {p : Emission} (r : root g (mainLeg s) a x p) :
    root g (mainLeg s.other) a (cross s x) p := by
  have eq := r.2.2
  rw [hit, ride, main_side] at eq
  have t := e.target r
  have w := t.window
  rw [main_side] at w
  have c := t.run.cross_rule w (by rw [eq]; exact hx)
  have te : cross s x 0 = crossTime s (x 0) (through g s p.1 (x 0) (start g a p.1 p.2)) := by
    rw [crossTime, eq]
  exact e.root_mk (cross_over hx) r.1 (by rw [te]; exact c.1)
    (by rw [te, c.2, event_crossPhase, eq])

lemma Lens.off_over (e : Lens g h R a) (hx : x ∈ over) : Leg.future.Off a x := by
  right
  intro h
  have mem : x ∈ tube R := tube_mem.mpr (by rw [rad, h]; exact e.line.bound _)
  exact (e.cone.small mem).not_ge (over_mem.mp hx).1

namespace Charted

variable (e : Charted g h R a)
include e

lemma outer_overlap (hx : x ∈ over) : One g .outer a x := by
  have y := cross_over (s := .outer) hx
  obtain ⟨p, r, u⟩ := e.inner_one rfl (over_subset y) (e.off_over y)
  refine ⟨p, ?_, fun _ r' => u _ (e.cross_root (s := .outer) hx r')⟩
  have ret := e.cross_root (s := Side.outer.other) y r
  rw [cross_cross (over_rad hx)] at ret
  exact ret

lemma outer_one (hx : x ∈ Leg.outer.region h) : One g .outer a x := by
  rw [← X.cons_tail x] at hx ⊢
  generalize x 0 = t, X.tail x = v at *
  have vn : 0 < len v := by simpa using (e.cone.hor .outer).high_zero hx.2.le
  have vle : len v ≤ 1 := by simpa using tube_mem.mp hx.1
  have m : 1 ≤ (len v)⁻¹ := (one_le_inv₀ vn).mpr vle
  have path (c) (hc : c ∈ Icc 1 (len v)⁻¹) : X.cons t (c • v) ∈ Leg.outer.region h := by
    have pos := lt_of_lt_of_le zero_lt_one hc.1
    refine ⟨tube_mem.mpr ?_, ?_⟩
    · rw [rad_cons, len_smul, abs_of_pos pos, ← le_div_iff₀ vn, one_div]
      exact hc.2
    · have hi := hx.2
      rw [gap, rad_cons, sub_pos] at hi ⊢
      rw [len_smul, abs_of_pos pos, (e.cone.hor .outer).radial_smul t v pos]
      exact hi.trans_le (le_mul_of_one_le_left vn.le hc.1)
  have test := (e.propagate (l := .outer) (F := fun c => X.cons t (c • v))
    isPreconnected_Icc (by fun_prop)
    (fun c hc => ⟨(path c hc).1, region_safe (path c hc), Or.inl rfl⟩)
    (left_mem_Icc.mpr m) (right_mem_Icc.mpr m)).2
  rw [one_smul] at test
  refine test.mpr (e.outer_overlap ?_)
  rw [over_mem, rad_cons, len_smul, abs_of_pos (inv_pos_of_pos vn), inv_mul_cancel₀ vn.ne']
  exact one_mem

end Charted

/-! ## The selected decoder -/

abbrev foot (x : X 4) := X.cons (x 0) ((max 1 (rad x))⁻¹ • X.tail x)

abbrev anchor (g : Pair) (l : Leg) (a : ℝ → X 3) (x : X 4) :=
  Classical.epsilon (root g l a (foot x))

abbrev tentative (g : Pair) (l : Leg) (a : ℝ → X 3) (x : X 4) (p : Emission) :=
  p.2 ∈ shell 3 ∧ hit g l a p.1 p.2 (x 0) = x

lemma foot_mem (x : X 4) : foot x ∈ tube 1 := by
  have hp := lt_of_lt_of_le zero_lt_one (le_max_left 1 (rad x))
  rw [tube_mem, foot, rad_cons, len_smul, abs_of_pos (inv_pos_of_pos hp), inv_mul_le_one₀ hp]
  exact le_max_right _ _

lemma foot_eq (hx : x ∈ tube 1) : foot x = x := by
  simp [foot, max_eq_left (tube_mem.mp hx)]

lemma foot_cont : Continuous foot := by
  have hp (x) := (lt_of_lt_of_le zero_lt_one (le_max_left 1 (rad x))).ne'
  unfold foot
  fun_prop (disch := exact hp _)

lemma nearest_eq {oa p : Emission} {P : Emission → Prop} (hp : P p)
    (h : ∀ q, P q → dist oa q ≤ dist oa p → p = q) : nearest oa P = p := by
  have min : ∀ q, P q → dist oa p ≤ dist oa q := by
    intro q hq
    by_contra! lt
    exact lt.ne (by rw [h q hq lt.le])
  have s : P (nearest oa P) ∧ _ := Classical.epsilon_spec
    (show ∃ p, P p ∧ ∀ q, P q → dist oa p ≤ dist oa q from ⟨p, hp, min⟩)
  exact (h _ s.1 (s.2 p hp)).symm

lemma HasRoot.decode_root (hr : HasRoot g l a x) (hx : x ∈ tube 1) :
    root g l a x (decode g l a x) := by
  have ah : root g l a x (anchor g l a x) := by
    rw [anchor, foot_eq hx]; exact Classical.epsilon_spec hr
  have eq : decode g l a x = anchor g l a x :=
    nearest_eq (P := tentative g l a x) ⟨ah.1, ah.2.2⟩ (by
      intro q _ le
      rw [dist_self] at le
      exact dist_le_zero.mp le)
  rw [eq]; exact ah

namespace Charted

variable (e : Charted g h R a)
include e

lemma single (hx : x ∈ l.region h) : l.Off a x → One g l a x := by
  cases l with
  | past => exact e.inner_one rfl hx
  | future => exact e.inner_one rfl hx
  | outer => exact fun _ => e.outer_one hx

lemma shot (hx : x ∈ l.region h) :
    Shot g l a (emit g l a x) (sky g l a x) x := by
  refine HasRoot.decode_root ?_ (e.tube_region hx)
  by_cases off : l.Off a x
  · exact (e.single hx off).exists
  · obtain ⟨hs, hv⟩ := not_off off
    rw [← hv]
    exact ⟨(_, _), e.vertex_shot hs _ (axis_mem_shell 0)⟩

lemma decode_eq {p : Emission} (hx : x ∈ l.region h) (off : l.Off a x) (r : root g l a x p) :
    decode g l a x = p :=
  (e.single hx off).unique (e.shot hx) r

lemma emit_eq {p : Emission} (hx : x ∈ l.region h) (r : root g l a x p) :
    emit g l a x = p.1 := by
  by_cases off : l.Off a x
  · rw [emit, e.decode_eq hx off r]
  · rw [emit, e.vertex_label off r]
    exact e.vertex_label off (e.shot hx)

lemma vertex_emit (hs : l.side = .inner) (t : ℝ) : emit g l a (vertex a t) = t :=
  e.emit_eq (p := (t, _)) (e.vertex_region hs t) (e.vertex_shot hs t (axis_mem_shell 0))

lemma emit_hit (p : Target g h R l a u d t) : emit g l a (hit g l a u d t) = u :=
  e.emit_eq (p := (u, d)) p.region p.shot

lemma decode_hit (p : Target g h R l a u d t) (hf : l.Away u t) :
    decode g l a (hit g l a u d t) = (u, d) :=
  e.decode_eq p.region ((e.off_iff p).mpr hf) p.shot

lemma decode_cross (hx : x ∈ over) : decode g .outer a (cross .inner x) = decode g .future a x := by
  have r := e.cross_root (s := .inner) (p := decode g .future a x) hx
    (e.shot (l := .future) (over_subset hx))
  exact e.decode_eq (e.outer_region ⟨_, r⟩) (Or.inl rfl) r

lemma decoder_near (p : Target g h R l a u d t) (hf : l.Away u t) {b : X 4 → Emission}
    (i : Branch g l a k u d t b) :
    decode g l a =ᶠ[𝓝 (hit g l a u d t)] b := by
  apply eventually_of_follows
  intro y hy
  have cf : Cv (foot y) (hit g l a u d t) := by
    have h := Cv.post hy foot_cont.continuousAt
    rw [foot_eq p.ball] at h
    exact h
  have ac : Cv (anchor g l a y) (u, d) := by
    refine e.converges cf (region_safe p.region) (p := (u, d))
      (e.single p.region ((e.off_iff p).mpr hf)) p.shot ?_
    evt [cf.ev (i.continues p hf)] with r
    exact Classical.epsilon_spec (p := root g l a (foot y)) ⟨_, r (foot_mem y)⟩
  have i' : Branch g l a k u d (hit g l a u d t 0) b := by rw [hit_time]; exact i
  have ev : Ev (∀ q, tentative g l a y q →
      dist (anchor g l a y) q ≤ dist (anchor g l a y) (b y) → b y = q) := by
    refine Ev.forall_iff.mpr fun q => Ev.imp_iff.mpr fun s => Ev.imp_iff.mpr fun le => ?_
    have z := ac.dist (i.tendsto.comp hy)
    rw [dist_self] at z
    have cq := ac.congr_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
      (Eventually.of_forall fun _ => dist_nonneg) le)
    exact i'.select (p := (u, d)) hy cq s
  evt [ev, hy.ev i.right] with w r
  exact nearest_eq r w

lemma branch (p : Target g h R l a u d t) (hf : l.Away u t)
    (hr : CAt k (point g l a) (u, d, t)) :
    Branch g l a k u d t (decode g l a) := by
  obtain ⟨b, i⟩ := p.inverse hf hr
  have n := e.decoder_near p hf i
  refine ⟨e.decode_hit p hf, i.reg.congr_of_eventuallyEq n, ?_, ?_⟩
  · filter_upwards [i.left, p.point_diff.continuousAt.eventually n] with q h eq hq
    exact eq.trans (h hq)
  · filter_upwards [i.right, n] with x h eq
    rw [eq]; exact h

lemma chart (p : Target g h R l a u d t) (hf : l.Away u t) :
    Branch g l a 1 u d t (decode g l a) := e.branch p hf p.point_one

lemma chart_at (hx : x ∈ l.region h) (off : l.Off a x) :
    CAt 1 (decode g l a) x ∧ ∀ᶠ y in 𝓝 x, sky g l a y ∈ shell 3 ∧
      hit g l a (emit g l a y) (sky g l a y) (y 0) = y := by
  have i := e.chart (e.target (e.shot hx)) (shot_away (e.shot hx) off)
  rw [← (e.shot hx).2.2]
  exact ⟨i.reg, i.right⟩

lemma continuous_emit (hx : x ∈ l.region h) : ContinuousAt (emit g l a) x := by
  by_cases off : l.Off a x
  · exact (e.chart_at hx off).1.continuousAt.fst
  apply tendsto_of_follows
  intro y hy
  obtain ⟨p, c, r⟩ := e.proper (q := decode g l a y) hy (region_safe hx)
    ((Cv.ev hy (e.region_near off)).mono (fun h => e.shot h))
  rw [e.emit_eq hx r]
  exact c.fst_nhds

lemma optical (p : Target g h R l a u d t) (hf : l.Away u t) (v : X 4) :
    fderiv ℝ (emit g l a) (hit g l a u d t) v =
      -(conormal (g l.side) t (ride g l a u d t) ⬝ᵥ v) /
      ((g .inner (vertex a u)).skyQ d ⬝ᵥ tangent a u) :=
  Branch.optical p (e.chart p hf) v

end Charted

variable {y : X 4}

/-! ## Monotonicity with vertex exceptions

The emission coincides with coordinate time on the exceptional set
(vertex line), so ordinary monotonicity by derivative sign works by
splitting before/after.
-/
lemma compare_clock {b c : ℝ} {F T : ℝ → ℝ} {strict : Prop} (hl : b ≤ c)
    (hf : ContinuousOn F (Icc b c)) (ht : ContinuousOn T (Icc b c))
    (hm : StrictMonoOn T (Icc b c))
    (hd : ∀ t ∈ Icc b c, F t ≠ T t → DifferentiableAt ℝ F t ∧
      0 ≤ deriv F t ∧ (strict → 0 < deriv F t)) :
    F b ≤ F c ∧ (strict → b < c → F b < F c) := by
  let S := {t | t ∈ Icc b c ∧ F t = T t}
  have between {u v : ℝ} (bu : b ≤ u) (uv : u ≤ v) (vc : v ≤ c)
      (he : ∀ t ∈ Ioo u v, t ∉ S) :
      F u ≤ F v ∧ (strict → u < v → F u < F v) := by
    rcases uv.eq_or_lt with rfl|uv
    · simp
    have sub := Icc_subset_Icc bu vc
    have D (t) (h : t ∈ Ioo u v) :=
      hd t (sub (Ioo_subset_Icc_self h))
        (fun h' => he t h ⟨sub (Ioo_subset_Icc_self h), h'⟩)
    obtain ⟨t, h, eq⟩ := exists_deriv_eq_slope F uv (hf.mono sub)
      (fun t h => (D t h).1.differentiableWithinAt)
    obtain ⟨-, h₁, h₂⟩ := D t h
    simpa [eq, le_div_iff₀ (sub_pos.mpr uv),
      lt_div_iff₀ (sub_pos.mpr uv), uv] using And.intro h₁ h₂
  by_cases n : S.Nonempty
  · have hc : IsCompact S := isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_eq hf ht) (fun _ h => h.1)
    obtain ⟨u, ⟨hu, eu⟩, first⟩ := hc.exists_isLeast n
    obtain ⟨v, ⟨hv, ev⟩, last⟩ := hc.exists_isGreatest n
    obtain ⟨hbu, sbu⟩ := between le_rfl hu.1 hu.2 (fun _ h H => h.2.not_ge (first H))
    obtain ⟨hvc, svc⟩ := between hv.1 hv.2 le_rfl (fun _ h H => h.1.not_ge (last H))
    have huv : u ≤ v := first ⟨hv, ev⟩
    have mono : F u ≤ F v := by rw [eu, ev]; exact hm.monotoneOn hu hv huv
    refine ⟨hbu.trans (mono.trans hvc), fun h lt => ?_⟩
    rcases hu.1.eq_or_lt with rfl|hlt
    · rcases huv.eq_or_lt with rfl|hlt
      · exact svc h lt
      · exact lt_of_lt_of_le (by rw [eu, ev]; exact hm hu hv hlt) hvc
    · exact (sbu h hlt).trans_le (mono.trans hvc)
  · exact between le_rfl hl le_rfl fun t _ h => n ⟨t, h⟩

namespace Charted

variable (b : Charted g h R a)
include b

lemma emit_diff (hx : x ∈ l.region h) (off : l.Off a x) :
    DifferentiableAt ℝ (emit g l a) x :=
  (b.chart_at hx off).1.diff1.fst

lemma causal_diff {v : X 4} (hx : x ∈ l.region h) (off : l.Off a x)
    (hv : Future (g l.side x) dtCov v) :
    0 ≤ fderiv ℝ (emit g l a) x v ∧
      (Timelike (g l.side x) dtCov v → 0 < fderiv ℝ (emit g l a) x v) := by
  have s := b.shot hx
  have p := b.target s
  rw [← s.2.2] at hv ⊢
  rw [b.optical p (shot_away s off)]
  exact ⟨div_nonneg (neg_nonneg.mpr (Blade.dot_le p.good hv)) p.flux.le,
    fun h => div_pos (neg_pos.mpr (Blade.dot_lt p.good h)) p.flux⟩

lemma compare {F v : ℝ → X 4} {strict : Prop} (hut : u ≤ t)
    (hd : ∀ s ∈ Icc u t, HasDerivAt F (v s) s)
    (inc : StrictMonoOn (fun s => F s 0) (Icc u t))
    (mem : ∀ s ∈ Icc u t, F s ∈ l.region h)
    (fut : ∀ s ∈ Icc u t, Future (g l.side (F s)) dtCov (v s))
    (tm : strict → ∀ s ∈ Icc u t, Timelike (g l.side (F s)) dtCov (v s)) :
    emit g l a (F u) ≤ emit g l a (F t) ∧
      (strict → u < t → emit g l a (F u) < emit g l a (F t)) := by
  refine compare_clock (F := fun s => emit g l a (F s)) hut ?_ ?_ inc ?_
  · exact fun s h => ((b.continuous_emit (mem s h)).comp (hd s h).continuousAt).continuousWithinAt
  · exact fun s h => ((continuous_apply 0).continuousAt.comp
      (hd s h).continuousAt).continuousWithinAt
  intro s hs he
  have hx := mem s hs
  have off : l.Off a (F s) := by
    by_contra hn
    exact he (b.vertex_label hn (p := decode g l a _) (b.shot hx))
  have der := (b.emit_diff hx off).hasFDerivAt.comp_hasDerivAt s (hd s hs)
  obtain ⟨le, lt⟩ := b.causal_diff hx off (fut s hs)
  unfold Function.comp at der
  rw [der.deriv]
  exact ⟨der.differentiableAt, le, fun h => lt (tm h s hs)⟩

lemma step_lt (hy : y ∈ l.region h) (s : Step (g l.side) x y) :
    emit g l a x < emit g l a y := by
  have hr := (b.cone.side₁ l.side).regular
  let F (t : ℝ) := x + t • (y-x)
  have e₀ : F 0 = x := by simp [F]
  have e₁ : F 1 = y := by simp [F]
  have der (t : ℝ) : HasDerivAt F (y-x) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y-x)).const_add x
  have ch {i j : ℝ} (hi : i ∈ Icc (0:ℝ) 1) (hj : j ∈ Icc (0:ℝ) 1)
      (lt : i < j) : Ch (g l.side) (F i) (F j) := by
    have sub := Icc_subset_Icc hi.1 hj.2
    exact Ch.of_curve hr lt
      (fun _ h => (tube_convex 1).add_smul_sub_mem s.start s.stop (sub h))
      (fun t _ => (der t).hasDerivWithinAt) (fun t h => s.time _ (sub h))
  rw [← e₀, ← e₁]
  refine (b.compare zero_le_one (fun t _ => der t)
    (fun _ hi _ hj lt => (ch hi hj lt).time) ?_
    (fun t h => (s.time t h).future) (fun _ => s.time)).2 trivial zero_lt_one
  rw [← e₁] at hy
  intro t ht
  rcases ht.2.eq_or_lt with rfl|lt
  · exact hy
  · have c := ch ht (right_mem_Icc.mpr zero_le_one) lt
    exact region_before b.cone.toBiAttractor c.start (c.le hr) hy

lemma emit_lt (hy : y ∈ l.region h) (s : Ch (g l.side) x y) :
    emit g l a x < emit g l a y := by
  induction s with
  | single s => exact b.step_lt hy s
  | tail _ s ih =>
    have le := Ch.le (.single s) (b.cone.side₁ l.side).regular
    exact (ih (region_before b.cone.toBiAttractor s.start le hy)).trans (b.step_lt hy s)

lemma emit_mono {z : Phase 3}
    (s : Segment (g l.side) u t z (tube 1))
    (hy : track (g l.side) u z (max u t) ∈ l.region h) :
    MonotoneOn (fun r => emit g l a (track (g l.side) u z r)) (uIcc u t) := by
  intro i hi j hj hij
  let F := track (g l.side) u z
  have time (r : ℝ) : F r 0 = r := X.cons_zero ..
  have sub := Icc_subset_Icc hi.1 hj.2
  have seg (r) (hr : r ∈ Icc i j) := s.mono (sub hr)
  refine (b.compare (F := F) (strict := False) hij
    (fun r h => track_deriv (seg r h).flows) ?_ ?_
    (fun r h => (seg r h).flows.good.lightlike.future) (fun h => h.elim)).1
  · simp only [time]; exact strictMonoOn_id
  intro r hr
  have last := s.mono (right_mem_Icc.mpr (hi.1.trans hi.2))
  have le := le_segment (b.cone.side₁ l.side).regular (sub hr).2 ((seg r hr).change last)
  rw [(seg r hr).flows.flow_change last.flows] at le
  exact region_before b.cone.toBiAttractor (seg r hr).mem le hy

lemma emit_le {z : Phase 3} (hut : u ≤ t)
    (s : Segment (g l.side) u t z (tube 1))
    (hy : track (g l.side) u z t ∈ l.region h) :
    emit g l a (event u z) ≤ emit g l a (track (g l.side) u z t) := by
  have init : track (g l.side) u z u = event u z := by simp [track, flow_self]
  rw [← init]
  exact b.emit_mono s (by rwa [max_eq_right hut]) left_mem_uIcc right_mem_uIcc hut

-- The level sets are achronal.

lemma achronal (hx : x ∈ l.region h) (hy : y ∈ l.region h)
    (eq : emit g l a x = emit g l a y) :
    ¬ Ch (g l.side) x y ∧ ¬ Ch (g l.side) y x :=
  ⟨fun c => (b.emit_lt hy c).ne eq, fun c => (b.emit_lt hx c).ne eq.symm⟩

end Charted

lemma Lens.ch (b : Lens g h R a) (hut : u < t) :
    Ch (g .inner) (vertex a u) (vertex a t) :=
  Ch.of_curve (b.cone.side₁ .inner).regular hut
    (fun t _ => b.vertex_region (l := .future) rfl t)
    (fun t _ => (b.vertex_deriv t).hasDerivWithinAt)
    (fun t _ => b.line.time t)

lemma column_line (hc : ConeTube g h R) (p : X 3) (hp : len p ≤ R) (k : ℕ∞) :
    IsLine k g R (fun _ => p) where
  reg _ := contDiffAt_const
  bound _ := hp
  time t := by
    rw [deriv_const']
    exact (hc.pass _ (tube_mem_cons.mpr hp)).time

lemma column (hc : ConeTube g h R) (y : X 3) (hy : len y ≤ R) :
    Charted g h R (fun _ => y) := by
  have b : Lens g h R (fun _ => y) := ⟨hc, column_line hc y hy _⟩
  refine ⟨b, fun l hs t p r => ?_⟩
  have q := b.target r
  have eq := congrArg X.tail r.2.2
  rw [vertex_time] at q eq
  have w := q.window
  rw [hs] at w
  rw [hit, ride, event, hs, X.tail_cons, vertex, X.tail_cons] at eq
  by_contra h
  apply q.pass.inner t w (Ne.symm h)
  rw [eq, start_fst]

lemma Target.not_ch (p : Target g h R l a u d t) (hs : l.side = .inner) :
    ¬ Ch (g .inner) (vertex a u) (hit g l a u d t) ∧
    ¬ Ch (g .inner) (hit g l a u d t) (vertex a u) := by
  -- Regard as shot from a column.
  have b := column p.cone (a u) (p.line.bound u)
  have q : Target g h R l (fun _ => a u) u d t := ⟨b.toLens, p.unit, p.time⟩
  rw [← hs]
  exact b.achronal (b.vertex_region hs u) q.region
    ((b.vertex_emit hs u).trans (b.emit_hit q).symm)

lemma Lens.charts (b : Lens g h R a) : Charted g h R a := by
  refine ⟨b, fun l hs t p r => ?_⟩
  obtain ⟨h, h'⟩ := (b.target r).not_ch hs
  rw [r.2.2] at h h'
  exact le_antisymm (le_of_not_gt (fun ht => h' (b.ch ht)))
    (le_of_not_gt (fun ht => h (b.ch ht)))

/-- Read an inner segment from a column vertex as a target (up to scale). -/
lemma target_segment {z : Phase 3} (hc : ConeTube g h R) (hx : len z.1 ≤ R)
    (s : Segment (g .inner) u t z (tube 1))
    (hl : (l = .past ∧ t ≤ u) ∨ (l = .future ∧ u ≤ t)) :
    ∃ c > 0, ∃ d, Target g h R l (fun _ => z.1) u d t ∧
      ride g l (fun _ => z.1) u d t = dil c (flow (g .inner) 0 u t z) := by
  have b := (column hc _ hx).toLens
  let d := Sky.label (g .inner (event u z)) z.2
  have hg : Temporal (g .inner (event u z)) := b.vertex_met u
  obtain ⟨c, cp, eq⟩ := Sky.phase_label hg s.flows.start.snd_ne
  change start g (fun _ => z.1) u d = _ at eq
  have hd : d ∈ shell 3 := hg.label_mem s.flows.start.snd_ne
  refine ⟨c, cp, d, ⟨b, hd, ?_⟩, ?_⟩
  · rcases hl with ⟨rfl, ht⟩|⟨rfl, ht⟩
    · exact ht
    · exact ⟨ht, (b.start_ride u hd).inner.mp (eq ▸ s.to_dil cp)⟩
  · have h : l.side = .inner := by rcases hl with ⟨rfl, -⟩|⟨rfl, -⟩ <;> rfl
    rw [ride, h, through, eq, s.flows.flow_dil cp]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Cone
