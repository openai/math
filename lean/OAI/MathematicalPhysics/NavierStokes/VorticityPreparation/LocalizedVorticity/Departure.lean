module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Stove
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Terminal.Vapor.Steam
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lift
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDKStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PassiveMotionAndEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Stroke.GeometryAndPressureForStroke
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Pull
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Passive.Statement
import OAI.Analysis.VectorCalculus.Pullback
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Finance
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Analysis.Calculus.JetBounds.Basic

/-!
# Sharp departure in the final bath

Goal: `mist_sharp`. With the bath of `Steam` and **dark**
inlet (no actual ink), each passenger can depart sharply,
even without paying for any jets at its inlet.

1. Higher geometry in cell units.
2. The departure patch after omitting a little time at start
   (so we'll have crude high jet bounds already at patch inlet).
3. The dark passenger's trajectory; those crude bounds suffice.
4. Payment via the heater; sharp exit after trimming.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.DifferentialForms.SolenoidalCutoff
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LocalizedVorticity

open Set Metric Lens
open scoped FastVector

/-!
## Higher geometry on the heating aperture

Using the higher plume geometry: pulling the ambient as a scalar;
pulling a vector (coarse).
-/

namespace Stroke.Plume
open scoped StrokePay

variable {p : Cell} [StrokeCash p] {A : Set R3} {F : Motion} {t P : ℝ}

variable {k : ℕ} {g : VF} {M : ℝ}

omit [StrokeCash p] in
theorem ambient (h : Plume p A F t)
    (hg : JetBoundOn (k + 1) 2 (p.E ^ (-70 : ℝ)) g univ M) :
    JetBoundOn (k + 1) 2 p.h (g ∘ F t) A M := fun x hx =>
  (hg.everywhere _).comp' ((F.smooth_at t).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (h.forward k x hx)

theorem vector (h : Plume p A F t) (hg : JetBoundOn (k + 1) 1 1 g univ M) :
    JetBoundOn (k + 1) 2 p.h (pullVec (F t) g) A (p.V * M) := by
  rw [funext (F.pullVec_apply t g)]
  exact fun x hx => JetBoundAt.matrixAction (h.back _ x hx)
    (h.ambient (hg.mono le_rfl (by norm_num) (by pay)) x hx)

end Stroke.Plume

namespace Terminal.Vapor

open Stroke (Plume)
open Fares

/-!
## Departure in the heating stroke

Goal: sharp jets of a pulled passenger at the end of the stroke,
prior to cutting, with **no** assumptions on its jets at entry.
Start slightly late so that through the rest of the stroke we
can expect crude polynomial bounds on its jets. Verify a departure
patch on that interval, keeping the covariance lower bound.
Here we take those crude bounds as input.
-/

section

open LocalizedVorticity.Passive
open scoped StrokePay PocketPay CutPay

abbrev dose (p : Cell) := p.N ^ (0.001 : ℝ)

def late (p : Cell) (S : Stroke) := S.a + p.V ^ (-1000 : ℝ)

variable {p : Cell} {r : Rig} {R τ : ℝ} {S : Stroke}

theorem late_time [PocketCash p] (b : Boiler p r R τ S) :
    late p S ∈ Icc S.a S.b :=
  ⟨le_add_of_nonneg_right (by pay),
    le_sub_iff_add_le'.mp (le_trans (by pay) b.ok.duration.1)⟩

-- Keep paying on the reduced interval.
section variance

variable (k : Kit p r R) (b : Boiler p r R τ S)
include k b

private theorem early (x : R3) :
    ‖covariance p.V S.F S.a (late p S) x‖ ≤ p.V ^ (-1000 : ℝ) := by
  let := k.cash
  have t := late_time b
  refine (covariance_le t.1 (M := 1) ?_).trans (by rw [one_pow, one_mul, late, add_sub_cancel_left])
  intro s hs
  pay [(k.stroke.noise b.ok).coarse s ⟨hs.1, hs.2.trans t.2⟩ x]

private theorem variance {Q : ℝ} (low : 2 * Q ≤ τ) {x} (hx : x ∈ active R) :
    ‖covariance p.V S.F (late p S) S.b x‖ ≤ 100 * p.h ^ 2 ∧
    ∀ z, Q * p.h ^ 2 * ‖z‖ ^ 2 ≤ inner ℝ z (covariance p.V S.F (late p S) S.b x z) := by
  let := k.cash
  have small := early k b x
  rw [eq_sub_iff_add_eq'.mpr (covariance_add p.V S.F S.a (late p S) S.b x)]
  constructor
  · exact (norm_sub_le ..).trans ((add_le_add (b.covariance hx) small).trans (by pay))
  · intro z
    refine le_trans ?_ (Heat.inner_lower (m := sigma p τ ^ 2) ?_ z)
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      pay [low, temp b.temp]
    · rw [sub_right_comm]
      refine (norm_sub_le ..).trans
        ((add_le_add (b.heated.calibrated x hx) small).trans (by pay [temp b.temp]))

end variance

abbrev Weather (p : Cell) (k : ℕ) (S : Stroke) (e : Env) :=
  ∀ t ∈ S.score.I, JetBoundOn (k + 1) 2 (p.E ^ (-70 : ℝ)) (e.w t) univ (p.E ^ (-0.1 : ℝ) / p.V)

variable {k : ℕ} {e : Env} {K : ℝ} (kit : Kit p r R) (b : Boiler p r R τ S)
include kit b

theorem Boiler.plume (t) : Plume p (active R) S.F t :=
  letI := kit.cash
  Plume.frame (b.heated.play.frame t) b.ok.cost

private theorem offset_bounds (hw : Weather p k S e) {t} (ht : t ∈ S.score.I) :
    JetBoundOn (k + 1) 2 p.h (offset p.V S.F (S.score.drift e) t) (active R) (p.E ^ (-0.1 : ℝ)) := by
  let := kit.cash
  have eq : offset p.V S.F (S.score.drift e) t = fun x => p.V • (e.w t ∘ S.F t) x := by
    funext x
    unfold offset MotionSchedule.drift
    rw [Pi.add_apply, Pi.add_apply]
    dsimp only [Stroke.score]
    rw [add_sub_cancel_left]
    rfl
  rw [eq]
  exact fun x hx => (((b.plume kit t).ambient (hw t ht) x hx).const_smul _).weaken (by pay)

abbrev buffer (p : Cell) := p.h * wide p

variable {w : ℝ → VF} {ν : ℝ → ℂ}

/-- From an inexpensive passenger bound through the late part of
the stroke, a sharp exit estimate on a large ball in the aperture. -/
theorem flume (ticket : Ticket k p.N K) (hK : p.V ^ 20 ≤ K)
    (hw : Weather p k S e)
    (setup : Setup p.L p.V S.F (S.score.drift e) ν S.a S.b (Stroke.q0 p) (p.V ^ 20))
    (ev : Evolves p.L p.V S.F (S.score.drift e) ν S.a S.b w)
    (sup : SupLe (w S.a) (dose p))
    (crude : ∀ t ∈ Icc (late p S) S.b,
      JetBoundOn (k + 1) 2 p.h (w t) (active R) K) :
    JetBoundOn k 2 p.h (w S.b) (closedBall 0 (4 * R)) (p.N ^ (0.003 : ℝ)) := by
  let := kit.cash
  obtain ⟨Q, qlo, qhi, _, loss, depart⟩ := ticket.permits
  have t := late_time b
  have s := Icc_subset_Icc t.1 (le_refl S.b)
  -- At the new inlet we still have the cheap sup bound.
  have reach := kit.passive ((setup.shrink t).mono (by unfold Stroke.q0; pay)
    (by unfold Stroke.q0; pay) le_rfl) (ev.shrink t.2)

  intro x hx
  have room1 : closedBall x (buffer p) ⊆ active R :=
    closedBall_subset_closedBall' (by pay [mem_closedBall.mp hx, kit.facts])
  have ax := room1 (mem_closedBall_self (by pay))
  have cov := variance kit b (qhi.trans b.temp.1) ax
  have rest := (setup.subinterval t.1 t.2 le_rfl).mono
    (by unfold Stroke.q0; pay) (le_trans (by unfold Stroke.q0; pay) qlo) hK
  have evolves : Evolves p.L p.V S.F (S.score.drift e) ν (late p S) S.b w := by
    obtain ⟨u, reg, pde, eq⟩ := ev
    exact ⟨u, reg.mono s, HasDtR.mono pde s, fun _ ht => eq _ (s ht)⟩
  -- Use the covariance (smoothing) branch since we have
  -- no sharp inlet jets.
  refine (depart rest evolves (r := buffer p) ?_ (by pay : 0 < 2 * dose p) ?_
    (Or.inr ⟨fun y _ => (reach.sup sup y).trans (by pay), cov.2⟩)).weaken (by pay [loss])
  · refine ⟨by pay [hK], ⟨by pay [qlo], by pay⟩, ?_, ?_, cov.1⟩
    · intro u hu y hy
      refine (((b.plume kit u).frozen _ (convex_closedBall _ _) (Subset.refl (active R))
        ax (room1 hy) ?_).shrink (by pay)).weaken (by pay [qlo])
      exact le_trans (mem_closedBall_comm.mp hy) (by pay)
    · exact fun _ hu y hy => (offset_bounds kit b hw (s ⟨hu.1.le, hu.2.le⟩) y (room1 hy)).weaken
        (by pay [qlo])
  · exact fun _ hu y hy => (crude _ hu y (room1 hy)).weaken (by pay [hK])

end

/-!
## The dark passenger during the heating stroke

Stay with a single probe in physical coordinates. When **all**
active coefficients vanish, its velocity is the schedule drift.
Extract exactly the properties needed for the departure argument.
-/

section

open LocalizedVorticity.Passive
open scoped StrokePay PocketPay CutPay ContDiff

/-- One dark passenger carried from mist inlet to exit,
in physical coordinates prior to cutting. -/
structure Raft (p : Cell) (S : Stroke) (e : Env) (w : ℝ → VF) : Prop
    extends Advects p.L e.ν (S.score.drift e) w S.score.I where
  env : e.Allowed p S.score.I
  setup : Setup p.L p.V S.F (S.score.drift e)
    (viscosityRatio p.V e.ν) S.a S.b (Stroke.q0 p) (p.V ^ 20)
  bound : ∀ t ∈ S.score.I, SupLe (w t) (p.V ^ 2000)
  sup : SupLe (w S.a) (dose p)

variable {p : Cell} {r : Rig} {R τ : ℝ} {S : Stroke} {e : Env}

theorem raft [KernelTheory] [Chamber.ViscousTheory]
    (kit : Kit p r R) (b : Boiler p r R τ S)
    {ι : Type} [Fintype ι] {c : ι → R3} (seat : Seated p R c)
    {W : Wire ι} (he : e.Allowed p S.score.I) (hw : Valid p W) (dark : ∀ i, W.c i = 0)
    {i} (hi : SupLe (W.f i) (dose p)) :
    ∃ w, Raft p S e w ∧ p.received S.score e c W i = w S.b := by
  let := kit.cash
  let U := p.packWire c W
  let w := tested p.toRoom S.score e U i
  have h := success kit b seat he hw
  have law : RunPrefix p.toRoom S.score e U.total S.b := h.session.toRunPrefix
  have well (j : ι) : WellField p.L (U.f j) := (ready kit seat hw).well j
  have drift : EqOn (wind p.toRoom S.score e U.total) (S.score.drift e) S.score.I := by
    have hz : ∀ j, U.c j = 0 := dark
    intro t ht
    funext x
    unfold wind induced
    rw [law.total well ht]
    simp [hz, biotSavart_zero]
  have test := (law.test (well i)).toAdvects
  have sup : SupLe (w S.a) (dose p) := by
    have eq : w S.a = U.f i := tested_start ..
    rw [eq, p.packWire_f]
    exact (probe kit b seat he hw i).packed hi
  refine ⟨w, ⟨test.congr (fun _ _ => rfl) drift.symm (fun _ _ => rfl), he, ?_, ?_, sup⟩, rfl⟩
  · have fr : S.Framed p .heat r.pay.P (active R) :=
      ⟨⟨sub_nonneg.mpr law.time.1, b.ok.duration.2⟩,
        b.ok.per, b.ok.cost, fun t _ => b.ok.frame t⟩
    refine (kit.dark.sharp fr he ⟨law.course.reg.congr drift.symm, ?_, ?_, ?_⟩).setup
    · intro t ht
      rw [← drift ht]
      exact law.div_wind _ ht
    · intro t _ x
      rw [sub_self, Pi.zero_apply, norm_zero]
      pay
    · intro s _ t _ hlt x
      simp only [sub_self, fderiv_zero, Pi.zero_apply, norm_zero]
      unfold transient
      pay [sub_pos.mpr hlt]
  · intro t ht
    have leg := test.restrict le_rfl ht.2
    exact (h.gain.bound le_rfl ht.1 ht.2 leg sup).mono (by pay)

theorem Raft.land (kit : Kit p r R) (b : Boiler p r R τ S)
    {w : ℝ → VF} (h : Raft p S e w)
    {k K A} (ticket : Ticket k p.N K) (hK : p.V ^ 20 ≤ K)
    (hw : Weather p k S e)
    (crude : ∀ t ∈ Icc (late p S) S.b, JetBoundOn (k + 1) 1 1 (w t) univ A)
    (cost : p.V * A ≤ K) :
    JetBoundOn k 2 p.h (w S.b) (closedBall 0 (4 * R)) (p.N ^ (0.003 : ℝ)) := by
  let := kit.cash
  rw [← pullVec_id (w S.b), ← b.heated.closed]
  refine flume kit b (w := fun t => pullVec (S.F t) (w t))
    ticket hK hw h.setup (Evolves.pull (by pay) h.reg h.pde) ?_ ?_
  · rw [b.ok.start _ le_rfl, pullVec_id]
    exact h.sup
  · exact fun t ht => ((b.plume kit t).vector (crude t ht)).weaken cost

end

/-!
## Paying for departure

At fixed depth, buy the crude passenger bounds via the heater,
then depart sharply via passive theory.
-/

section

open Analysis.AsymptoticField Filter
open scoped Finance

variable {c : Caps} [c.Funds] {E R τ : ℝ} {B : Set R3}
  {S : Stroke} {k : ℕ} {e : Env}

variable (hE : c.Allows E) (grade : Grade c S.score) (hk : k + 1 ≤ c.depth)
  (hw : Weather (c.cell E B) k S e)
include hE grade hk hw

private theorem drift {t} (ht : t ∈ S.score.I) :
    SupLe (S.score.drift e t) (c.V ^ (1e8 : ℝ)) ∧
    Jets (k + 1) (reserve c k ^ (0.01 : ℝ)) (S.score.drift e t) := by
  have jets := grade.jets _ hk t ht
  constructor
  · intro x
    unfold MotionSchedule.drift
    rw [Pi.add_apply, Pi.add_apply]
    refine (norm_add_le ..).trans ?_
    rw [norm_ofRealVec]
    pay [hE, grade.speed t ht x, ((hw t ht).everywhere x).norm_le]
  · have embed : ‖ofRealVec ℂ (d := 3)‖ ≤ 1 := norm_ofRealVec_le_one
    refine ((jets.map (ofRealVec ℂ)).add (c.quote hk (by pay [hE]) (hw t ht))).weaken ?_
    pay [hE, embed]

/-- Ending at each late t we can run the heater estimate over
[a,t] and secure crude polynomial bounds. This pays for departure
on the late interval. -/
theorem sharp_exit (fare : Fare c) {r}
    (kit : Kit (c.cell E B) r R) (b : Boiler (c.cell E B) r R τ S)
    {w} (h : Raft (c.cell E B) S e w) :
    JetBoundOn k 2 (c.cell E B).h (w S.b) (closedBall 0 (4 * R)) (c.N ^ (0.003 : ℝ)) := by
  refine h.land kit b (fare.ticket k hk) (by pay) hw
    (A := (reserve c k) ^ (0.1 : ℝ)) ?_ (by pay)
  intro t ht
  have dur : t - S.a ∈ Icc (c.V ^ (-1e6 : ℝ)) 1 :=
    ⟨le_trans (by pay) (le_sub_iff_add_le'.mpr ht.1),
      (sub_le_sub_right ht.2 _).trans b.ok.duration.2⟩
  have s := Icc_subset_Icc (le_refl S.a) ht.2
  have kept : Caps.Heater.Kept c e.ν (S.score.drift e) w (Icc S.a t) (c.V ^ 2000) :=
    ⟨h.toAdvects.restrict le_rfl ht.2, fun _ hu => h.bound _ (s hu)⟩
  exact (fare.toHeater.passive hk dur h.env.ν
    (fun u => (h.env.viscosity u).trans (by unfold Cell.δ; pay [hE]))
    (h.setup.reg.mono s)
    (fun _ hu => (drift hE grade hk hw (s hu)).1) (by pay)
    (fun _ hu => (drift hE grade hk hw (s (Ico_subset_Icc_self hu))).2) kept).endpt.jetOn.weaken
      (by pay)

/-- Cell-unit jet estimate on a mist output. All actual inks dark,
but we only need the extra inlet size bound on the passenger of
interest. -/
theorem mist_sharp [KernelTheory] [Chamber.ViscousTheory] (fare : Fare c) {r}
    (kit : Kit (c.cell E B) r R) (b : Boiler (c.cell E B) r R τ S)
    {ι : Type} [Fintype ι] {x : ι → R3} (seat : Seated (c.cell E B) R x)
    {W : Wire ι} (he : e.Allowed (c.cell E B) S.score.I)
    (valid : Valid (c.cell E B) W) (dark : ∀ i, W.c i = 0)
    {i} (hi : SupLe (W.f i) (dose (c.cell E B))) :
    Jets k (c.N ^ (0.004 : ℝ)) (((cable (c.cell E B) S x).out e W).f i) := by
  let p := c.cell E B
  obtain ⟨w, h, eq⟩ := raft kit b seat he valid dark hi
  have land := sharp_exit hE grade hk hw fare kit b h
  have loc : JetBoundOn k 2 1 ((p.port (x i)).localize (w S.b))
      (closedBall 0 (cup p)) (c.N ^ (0.003 : ℝ)) := by
    intro y hy
    refine JetBoundAt.pull (p.h • ContinuousLinearMap.id ℝ R3) (land _ ?_) ?_
    · change x i + p.h • y ∈ _
      rw [mem_closedBall_zero_iff] at hy ⊢
      pay [hE, hy, seat.inside i, kit.facts]
    · rw [norm_smul, ContinuousLinearMap.norm_id]
      pay [hE]
  rw [Cell.cut_f, id_eq, eq, Port.extract_eq_trim]
  have hp : 0 < cup p := by pay
  have diff : cup p - cup p / 2 = cup p / 2 := by ring
  have full := Bog.trim_full ℂ 0 (half_pos hp) (half_lt_self hp)
  rw [diff] at full
  have trim := full.jetOn le_rfl zero_le_one (by pay [kit.cash.bog]) loc
  refine (((trim.lower 1).scale (a := (k : ℝ) + 1) (by pay)).shrink (by pay)).weaken ?_
  unfold Bog.trimCost
  rw [diff]
  pay [(fare.ticket k hk).quote, kit.cash.bog]

end

end Terminal.Vapor
end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
