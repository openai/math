module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Readout
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDKStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.StampAndShadowAlgebra
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.RadiantBasic
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra

/-!
# Tools for tile firing
-/

open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity

open Set
open scoped FastNormed FastVector Finance

/-!
## Exact passenger linearity

`T.pull` is the map from any prospective set of bus inputs, using a
*fixed* chamber input for the environment's velocity. On the nose,
`T.out .. x α` has this form with chamber input `T.inp .. x α`.
Thus the chamber input may depend only on the visible part of x
(each bus with nonzero mark), while `pull` is linear in each bus,
local to that bus.

In particular all marks zero gives an exact family of linear maps
(dark wires), as soon as layout `Ready` with `Calm` weather
and a single successful dark firing.
The actual chamber evolution is simply zero in this case.
-/

namespace Tile

variable {ι κ σ : Type}

section Params
variable (T : Tile ι κ σ) (c : Caps) (e : Env) (F : VF)

/-- Pulling the buses against a single background input. -/
def pull (x : ι → VF) (j : κ) :=
  T.B.extract 1
    (probe c.toRoom T.score e F (T.A.load c (select T.src (T.dst j)) x) T.score.b) j

structure Passenger : Prop where
  has : ∀ ⦃x⦄, T.A.Has x → T.B.Has (T.pull c e F x)
  add : ∀ ⦃x y⦄, T.A.Has x → T.A.Has y →
    T.pull c e F (x + y) = T.pull c e F x + T.pull c e F y
  smul : ∀ ⦃x⦄, T.A.Has x → ∀ z : ℂ, T.pull c e F (z • x) = z • T.pull c e F x

/-- Dark output. -/
abbrev dark (x) := T.pull c e 0 x

theorem out_pull (x α) : T.out c e x α = T.pull c e (T.inp c x α) x := rfl

theorem inp_dark (x) : T.inp c x 0 = 0 := T.A.load_zero_mark c x

theorem out_dark (x) : T.out c e x 0 = T.dark c e x := by
  rw [out_pull, inp_dark]

variable {x y : ι → VF} {α β : σ → ℂ} {j : κ}

theorem pull_bus (h : ∀ i, T.src i = T.dst j → x i = y i) :
    T.pull c e F x j = T.pull c e F y j := by
  have he : T.A.load c (select T.src (T.dst j)) x = T.A.load c (select T.src (T.dst j)) y := by
    refine tsum_congr fun i => ?_
    by_cases ha : T.src i = T.dst j
    · rw [h i ha]
    · simp [select, ha]
  rw [pull, pull, he]

theorem inp_visible (h : ∀ i, α (T.src i) • x i = β (T.src i) • y i) :
    T.inp c x α = T.inp c y β := by
  unfold inp
  rw [← T.A.weight_scale, ← T.A.weight_scale]
  exact congrArg _ (funext h)

theorem inp_lit (h : ∀ i, α (T.src i) ≠ 0 → x i = y i) :
    T.inp c x α = T.inp c y α := by
  refine T.inp_visible c fun i => ?_
  by_cases h' : α (T.src i) = 0
  · rw [h', zero_smul, zero_smul]
  · rw [h i h']

theorem emit_congr (h : T.inp c x α = T.inp c y β) :
    T.emit c e x α = T.emit c e y β := congrArg _ h

end Params

variable {T : Tile ι κ σ} {c : Caps} {e : Env} {F : VF}
variable {x y : ι → VF} {α β : σ → ℂ} {j : κ}

namespace Passenger

variable (h : T.Passenger c e F)
include h

theorem zero : T.pull c e F 0 = 0 := by simpa using h.smul .zero 0

theorem sub (hx : T.A.Has x) (hy : T.A.Has y) :
    T.pull c e F (x - y) = T.pull c e F x - T.pull c e F y := by
  rw [eq_sub_iff_add_eq, ← h.add (hx.sub hy) hy, sub_add_cancel]

theorem bus_zero (h0 : ∀ i, T.src i = T.dst j → x i = 0) :
    T.pull c e F x j = 0 := by
  rw [T.pull_bus c e F (y := 0) h0, h.zero, Pi.zero_apply]

theorem bus_smul (hy : T.A.Has y) (z : ℂ) (he : ∀ i, T.src i = T.dst j → x i = z • y i) :
    T.pull c e F x j = z • T.pull c e F y j := by
  rw [T.pull_bus c e F (y := z • y) he, h.smul hy, Pi.smul_apply]

end Passenger

variable [c.Funds] [KernelTheory] [Chamber.ViscousTheory]

theorem Ready.passenger [Finite ι] (r : T.Ready c) (s : Scene c T.score e F) :
    T.Passenger c e F := by
  have hb := s.prefix.time
  have h := s.prefix
  have HA := r.inlet.loose
  have HB := r.outlet.loose
  constructor
  · intro x hx j
    have g := HB.has_extract zero_lt_one
      (h.probe_well (HA.well hx (select T.src (T.dst j))) hb).toSol
    rw [Board.grow_one] at g
    exact g j
  · intro x y hx hy
    funext j
    have wx := HA.well hx (select T.src (T.dst j))
    have wy := HA.well hy (select T.src (T.dst j))
    rw [Pi.add_apply, pull, pull, pull, HA.load_add hx hy, h.probe_add wx wy hb]
    exact HB.extract_add zero_lt_one (h.probe_well wx hb).cont (h.probe_well wy hb).cont _
  · intro x hx z
    funext j
    have wx := HA.well hx (select T.src (T.dst j))
    rw [Pi.smul_apply, pull, pull, T.A.load_const_smul, h.probe_smul wx _ hb]
    exact HB.extract_smul zero_lt_one (h.probe_well wx hb).cont _ _

namespace Fired

variable {rate : VF → Prop}

theorem passenger [Finite ι] (h : T.Fired c e x α rate) (r : T.Ready c)
    (he : c.Calm T.score.I e) :
    T.Passenger c e (T.inp c x α) :=
  r.passenger ⟨r.grade, he, h.plays⟩

theorem dark [Finite ι] (h : T.Fired c e x 0 rate) (r : T.Ready c)
    (he : c.Calm T.score.I e) :
    T.Passenger c e 0 :=
  T.inp_dark c x ▸ h.passenger r he

theorem emit_dark (h : T.Fired c e x 0 rate) (r : T.Ready c)
    (he : c.Calm T.score.I e) (y) {t} (ht : t ∈ T.score.I) :
    T.emit c e y 0 t = 0 := by
  have s : Scene c T.score e 0 := ⟨r.grade, he, T.inp_dark c x ▸ h.plays⟩
  rw [emit, inp_dark, s.prefix.agree ht, s.prefix.probe_zero ht]

end Fired

end Tile

/-! ## Basic tile pricing helpers -/

section

variable {ι κ σ : Type}
variable {T : Tile ι κ σ} {c : Caps} {e e' : Env} {x : ι → VF} {α : σ → ℂ}
  {E : ℝ} {B : Set R3} {rate rate' : VF → Prop}

theorem Gentle.uniform {I f w g p} (h : Gentle B w g I f) (hw : w ≤ p) (hg : g ≤ p) :
    Gentle ∅ p p I f where
  speed := (h.weaken hw hg).speed
  grad := (h.weaken hw hg).grad
  far hs ht hst x _ := (h.weaken hw hg).grad hs ht hst x

theorem Env.Charged.gentle [c.Funds] {I} (he : c.Spring B E I e) (hE : c.Allows E) :
    Gentle ∅ c.V c.V I e.w :=
  he.toGentle.uniform (by pay [hE]) (by pay [])

theorem Env.Agrees.out (a : e.Agrees T.score.J e') (c : Caps) (x α)
    (le : T.score.a ≤ T.score.b) :
    T.out c e x α = T.out c e' x α := by
  unfold Tile.out Tile.test
  funext j
  rw [a.probe _ _ _ (right_mem_Icc.mpr le)]

namespace Tile

theorem Safe.scene (h : T.Safe c e x α) (r : T.Ready c) :
    Scene c T.score e (T.inp c x α) :=
  ⟨r.grade, h.calm, h.fired.plays⟩

namespace Fired

theorem weaken (h : T.Fired c e x α rate) (hr : ∀ f, rate f → rate' f) :
    T.Fired c e x α rate' :=
  { h with through := fun t ht => hr _ (h.through t ht) }

theorem transfer (h : T.Fired c e x α rate) (le : T.score.a ≤ T.score.b)
    (a : e.Agrees T.score.J e') : T.Fired c e' x α rate where
  plays := h.plays.transfer a
  through t ht := by
    rw [emit, ← a.run _ _ ht]
    exact h.through t ht
  gain := h.gain.congr_Ico a.symm.ν (a.symm.wind ..)
  close b := by
    rw [← a.out _ _ _ le, test, ← a.probe _ _ _ (right_mem_Icc.mpr le)]
    exact h.close b

variable [c.Funds]

theorem light (h : T.Fires c e x α E) (hE : c.Allows E) :
    T.Fired c e x α (c.Light E) :=
  h.weaken fun _ k => k.mono (by pay [hE]) (by pay [hE]) (by pay [hE])

theorem safe (h : T.Fired c e x α (c.Light E)) (hE : c.Allows E)
    (he : c.Spring B E T.score.I e) (hx : T.A.Has x)
    (hi : ∀ i, SupLe (x i) (c.Q ^ (4 : ℝ)))
    (hm : ∀ b, ‖α b‖ ≤ c.Q ^ (4 : ℝ)) :
    T.Safe c e x α :=
  ⟨he.calm hE, he.gentle hE, hx, hi, hm,
    h.weaken fun _ k => k.size.mono (by pay [hE])⟩

end Fired
end Tile

end

/-! ## Radiation from a tile -/

section

open Metric Shield

variable {c : Caps} [fund : c.Funds] {I : Set ℝ} {e : Env} {E : ℝ}
  {badge A : Set R3} {f : VF}

theorem Env.Charged.breeze (he : c.Spring badge E I e) (hE : c.Allows E) : Breeze c I e :=
  (he.enlarge (subset_univ _)).weaken (by pay [hE]) (by pay [hE]) (by pay [])

theorem Env.Charged.shine (he : Breeze c I e) : c.Calm I e :=
  .of_charged he (by pay []) (by pay [])

theorem Through.faint (h : c.Light E f) (hE : c.Allows E) : Faint c f :=
  h.mono (by pay [hE]) (by pay [hE]) (by pay [hE])

theorem Caps.le_gainMax : c.u 100000 ≤ gainMax c := by
  rw [u]
  exact Real.exp_le_exp.mpr (by push_cast; pay [])

theorem Caps.seat_small : c.pay.seat ⊆ closedBall 0 (c.L / 8) :=
  fund.round ▸ closedBall_subset_closedBall fund.outer.2

namespace Tile.Fired

variable {ι κ σ : Type} {T : Tile ι κ σ} {x : ι → VF} {α : σ → ℂ}

theorem solo (h : T.Fired c e x α (c.Light E)) (hE : c.Allows E)
    (he : Breeze c T.score.I e) : Solo c T.score e (T.inp c x α) where
  breeze := he
  plays := h.plays
  through t ht := (h.through t ht).faint hE
  gain := h.gain.mono (le_trans (c.u_mono (by decide)) Caps.le_gainMax)

variable [Finite ι]

theorem busy (h : T.Fired c e x α (c.Light E)) (r : T.Ready c)
    (hE : c.Allows E) (he : Breeze c T.score.I e)
    (hx : T.A.Has x) (hw : T.A.Within A) :
    Busy c T.score A e (T.inp c x α) where
  toSolo := h.solo hE he
  supp _ hz ha := r.inlet.loose.load_outside hx _ hz
    (fun i => lt_of_not_ge (fun h => ha (hw i h)))

theorem radiant (h : T.Fired c e x α (c.Light E)) (kit : Kit c) (r : T.Ready c)
    (hp : T.score.Performs c.pay) (hE : c.Allows E) (he : Breeze c T.score.I e)
    (hx : T.A.Has x) (hw : T.A.Within c.pay.seat) :
    Radiant c E T.score e (T.emit c e x α) where
  toTrajectory := .of_plays r.grade.length h.plays
  through := h.through
  tail t ht z hz hfar :=
    (kit.outer ⟨hp, Caps.seat_small, r.grade.length.2⟩ (h.busy r hE he hx hw)
      fund.round.subset ht hz (by linarith only [hfar])).trans
      (Real.exp_le_exp.mpr (neg_le_neg (by pay [])))

end Tile.Fired

end

/-!
## Silk and tests on a tile

For silk, fire a disk with the relevant bus visible on a circle.
The price inherits from the visible estimate.

Also tests on dark outputs without size cutoff, since they are
linear.
-/

namespace Tile.Ready

open SDK

variable {ι κ σ : Type} [Finite ι] [Finite κ] [Finite σ]
  {T : Tile ι κ σ} {c : Caps}

theorem disk_silk (r : T.Ready c) (kit : c.Kiln)
    {e x} {k : ℕ} (hk : k ≤ c.depth) {B} (hb : 1 ≤ B) (hp : Pace T.score.J k B e.w)
    {α : ℂ → σ → ℂ} (ht : ∀ b, Test .hol (fun z => α z b))
    (hs : ∀ z ∈ disk, T.Safe c e x (α z)) {j}
    (hv : ∀ z, ‖z‖ = 1 / 2 → c.V ^ (-1e20 : ℝ) ≤ ‖α z (T.dst j)‖ * T.B.fee j) :
    Silky k 0.75 (c.tax k * B) (T.out c e x (α 0) j) := by
  refine ((kit.tests r (x := fun _ => x) .hol_const (fun _ => .hol_const) ht hs).2 j).silky
    fun z hz => ?_
  exact (kit.receipt r (hs z (by rw [disk, Metric.mem_ball, dist_zero_right, hz]; norm_num))).silky
    hk hb hp _ (hv _ hz)

theorem test_dark [c.Funds] [KernelTheory] [Chamber.ViscousTheory]
    (r : T.Ready c) (kit : c.Kiln)
    {m e} {x : ℂ → ι → VF} {A} (he : TestEnv m T.score.I e)
    (hx : ∀ i, TestVF m (fun z => x z i))
    (hm : ∀ z ∈ disk, T.A.Has (x z))
    (hb : ∀ z ∈ disk, ∀ i, SupLe (x z i) A)
    (hs : ∀ z ∈ disk, ∀ y, T.A.Has y → (∀ i, SupLe (y i) 1) → T.Safe c (e z) y 0)
    (j) :
    TestVF m (fun z => T.dark c (e z) (x z) j) := by
  obtain ⟨M, hM, ha⟩ : ∃ M : ℝ, 0 < M ∧ A ≤ M :=
    ⟨max A 1, lt_max_of_lt_right zero_lt_one, le_max_left ..⟩
  let y := fun z => (M⁻¹ : ℝ) • x z
  have sf (z) (hz : z ∈ disk) : T.Safe c (e z) (y z) 0 := by
    refine hs z hz _ ?_ (fun i => ?_)
    · simpa only [Complex.coe_smul] using (hm z hz).smul ↑(M⁻¹)
    exact (((hb z hz i).mono ha).rsmul _).mono (by
      rw [abs_of_pos (inv_pos.mpr hM), inv_mul_cancel₀ hM.ne'])
  have hy : ∀ i, TestVF m (fun z => y z i) := fun i => (hx i).rsmul _
  have ht := (kit.tests r he hy (α := fun _ => 0) (fun _ => Test.zero) sf).2 j
  refine (ht.rsmul M).congr fun z hz => ?_
  have h := sf z hz
  have eq := (h.fired.dark r h.calm).smul h.has ↑M
  rw [Complex.coe_smul, Complex.coe_smul, show M • y z = x z from smul_inv_smul₀ hM.ne' _] at eq
  rw [out_dark]
  exact congrFun eq _

end Tile.Ready

/-!
## Solo recovery

* `Through.faint_of_near` for actual leakage.
* `Recovered.solo` from an auxiliary emission.
* `Shield.Solo.left`: restrict to the first score of a concatenation,
  useful for applying the seat estimates at smaller seat.
-/

section

open Metric Shield
open scoped ContDiff Topology

variable {c : Caps}

section Emissions
variable [c.Funds] [KernelTheory]

theorem Through.faint_of_near {E : ℝ} {J f : VF}
    (h : c.Light E J) (hE : c.E0 ≤ E)
    (hc : Continuous J) (hf : Continuous f)
    (near : SupLe (f - J) c.high⁻¹) : Faint c f := by
  have l : 0 < c.L := by pay []
  apply (h.perturb l hf hc near).mono
  · finance [hE]
  · finance [hE, c.kernel_fee]
  · finance [hE]

theorem Recovered.solo {κ : Type} {S : MotionSchedule} {B : Board κ} {e e₀ : Env}
    {F : VF} {y J} {g δ E : ℝ}
    (h : Recovered c S B e F y J g δ)
    (hg : g ≤ c.u 100000) (hd : δ ≤ c.high⁻¹)
    (he : Breeze c S.I e)
    (hr : Radiant c E S e₀ J) (hE : c.E0 ≤ E) : Solo c S e F where
  breeze := he
  plays := h.plays
  through t ht := (hr.through t ht).faint_of_near hE
    (hr.reg.slice t ht).smooth.continuous (h.plays.reg.slice t ht).smooth.continuous
    ((h.emits t ht).mono hd)
  gain := h.gain.mono (hg.trans Caps.le_gainMax)

end Emissions

namespace MotionSchedule
variable (r : Room) (S T : MotionSchedule) (e : Env) (F : VF)

theorem drift_left : EqOn ((S.seq T).drift e) (S.drift e) S.J :=
  fun _ ht => by simp [drift, seq, ht.2]

theorem run_left : EqOn (run r (S.seq T) e F) (run r S e F) S.I :=
  chamber_congr_Ico (eqOn_refl ..) (drift_left ..) (eqOn_refl ..)

theorem wind_left : EqOn (wind r (S.seq T) e F) (wind r S e F) S.J :=
  induced_congr _ (drift_left ..) ((run_left ..).mono Ico_subset_Icc_self)

theorem probe_left (G : VF) : EqOn (probe r (S.seq T) e F G) (probe r S e F G) S.I :=
  vorts_congr_Ico (eqOn_refl ..) (wind_left ..) (eqOn_refl ..)

end MotionSchedule

theorem Plays.left {r : Room} {S T : MotionSchedule} {e F}
    (h : Plays r (S.seq T) e F) (he : S.b = T.a) (le : T.a ≤ T.b) :
    Plays r S e F :=
  (h.mono (MotionSchedule.left_subset he le)).congr_Ico
    (eqOn_refl ..)
    (MotionSchedule.wind_left ..).symm (MotionSchedule.run_left ..).symm

theorem Shield.Solo.left {S T : MotionSchedule} {e F}
    (h : Solo c (S.seq T) e F) (he : S.b = T.a) (le : T.a ≤ T.b) :
    Solo c S e F where
  breeze := h.breeze.mono (MotionSchedule.left_subset he le)
  plays := h.plays.left he le
  through t ht := by
    rw [← MotionSchedule.run_left _ _ T _ _ ht]
    exact h.through t (MotionSchedule.left_subset he le ht)
  gain := (h.gain.restrict le_rfl (he.le.trans le)).congr_Ico
    (eqOn_refl ..) (MotionSchedule.wind_left ..).symm

end

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
