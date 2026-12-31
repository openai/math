module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEBall
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOptic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveRecipeEBlock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRMonoDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOpticAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveRecipeEBlockAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.CylValid.FIRPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

-- internal

/-!
# Applying the wave period principle in Einstein settings

The packaging is common to the three systems. See Second.E.WaveAPI for
the other two instances of `Compiled` (X/C) and wrappers. This file (including the compiled E-system) also serves on its own,
notably for exterior persistence, V E5.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Cyl ER

/-- Setting and metric on one periodic cylinder. Channels belong to a
single block [a,b] before repetition (allowing scale actuators that
end at a constant, in the interior system). The ball of radius R has the
appropriate outflow or inflow rim for the wave evolution. No equation assumed. -/
structure ER.Piece (k : ℕ∞) (bc : Wave.Boundary) (R a b P : ℝ) (p : Settings) (g : TenF) : Prop where
  end_eq : a + P = b
  pos : 0 < P
  periodic : p.Periodic P
  ends : p.ScaleEnds a b
  base : p.RegBase k (tube R)
  channels : ∃ d > 0, p.Channels ⊤ (interior (Wave.cyl (ball R) a b)) d
  radius : R ∈ Ioo 0 Real.pi
  rim : E5.Rim bc R g
  exterior : bc = .supp → p.scale = []
  field : COn k g (tube R)
  temporal : ∀ x ∈ tube R, Temporal (unpack (g x))
  periodic_g : Periodic g P

namespace Wave

variable {ι : Type} [Fintype ι]

/-- Connection between a periodically acting wave operator and
the FIR evolution on the base block:
`F` full repeated operator (e.g. linearized reduction);
`L` local coefficients, also repeated (these matter for transport);
`w` base block, including memory channels. -/
structure Compiled (k : ℕ∞) (bc : Boundary) (R a b : ℝ) (w : LinearBlock ι)
    (L : LinearEq ι) (F : (X 4 → ι → ℝ) → X 4 → ι → ℝ) : Prop where
  valid : w.CylValid k bc (ball R) a b
  seam : w.Seam k (ball R) a b
  eqn : EqOn w.eqn L (cyl (ball R) a b)
  periodic : Periodic L (b-a)
  reg : COn k L (Cyl.tube R)
  resid {u : X 4 → ι → ℝ} : COn 2 u (cyl (ball R) a b) →
    EqOn (w.resid u) (F u) (cyl (ball R) a b)
  comm (m : ℤ) (u : X 4 → ι → ℝ) : shift (m*(b-a)) (F u) = F (shift (m*(b-a)) u)

namespace Compiled
variable {bc : Boundary} {R a b : ℝ} {w : LinearBlock ι} {L : LinearEq ι}
variable {F : (X 4 → ι → ℝ) → X 4 → ι → ℝ}

section
variable {k l : ℕ∞} (h : Compiled k bc R a b w L F)
include h

theorem sol_iff (hl : 2 ≤ l) {u} :
    ClassicalSol w.resid l bc (ball R) a b u ↔
    ClassicalSol F l bc (ball R) a b u :=
  ⟨fun hu => ⟨hu.reg, hu.supported, fun x hx =>
    (h.resid (hu.reg.lower hl) hx).symm.trans (hu.solves x hx)⟩,
   fun hu => ⟨hu.reg, hu.supported, fun x hx =>
    (h.resid (hu.reg.lower hl) hx).trans (hu.solves x hx)⟩⟩

theorem dies_iff (hl : 2 ≤ l) :
    Dies w.resid l bc (ball R) a b ↔ Dies F l bc (ball R) a b :=
  ⟨fun hd u hu =>
    hd u ⟨fun n => (h.sol_iff hl).mpr (hu.sol n), hu.seam, hu.seam_vel⟩,
   fun hd u hu =>
    hd u ⟨fun n => (h.sol_iff hl).mp (hu.sol n), hu.seam, hu.seam_vel⟩⟩

end

theorem decay [DecidableEq ι] {k : ℕ∞} (h : Compiled k bc 1 a b w L F)
    {j : ℝ} (hk : 100 ≤ k) (hr : UpperRate L j 0) :
    w.CylDecay 100 (ball 1) a b j := /-impl-/
  hr.cylDecay h.valid.lt (h.reg.lower hk) h.periodic h.eqn

variable [DecidableEq ι] {k : ℕ}

theorem stable_iff (h : Compiled k bc R a b w L F) (hk : 200 ≤ k)
    (hd : w.CylDecay 100 (ball R) a b 1)
    (hd' : w.CylDecay 100 (ball R) a b 10) :
    w.Stable 1 bc (ball R) a b ↔ Dies F 30 bc (ball R) a b := /-impl-/
  (h.valid.dies_iff hk hd hd').symm.trans (h.dies_iff (by norm_num))

theorem stable (h : Compiled k bc 1 a b w L F) (hk : 200 ≤ k)
    (hr : UpperRate L 1 0) (hr' : UpperRate L 10 0)
    (hd : Dies F 30 bc (ball 1) a b) {j : ℝ}
    (hj : 1 ≤ j) (hj' : j+10 ≤ k) (hj'' : UpperRate L j 0) :
    w.Stable j bc (ball 1) a b := /-impl-/ by
  have hk' : 100 ≤ (k:ℕ∞) := by exact_mod_cast (show 100 ≤ k by omega)
  have hs := (h.stable_iff hk (h.decay hk' hr) (h.decay hk' hr')).mpr hd
  exact h.valid.stable_of_stable hk hj hj' (h.decay hk' hj'') le_rfl ((add_le_add_left hj _).trans hj') hs

end Compiled
end Wave

theorem Wave.clock_deriv {A : Mat 4} {f : X 4 → ℝ} {x : X 4}
    (ht : Temporal A) (hf : CAt 1 f x) :
    ClockAt A f x ↔ ∀ v, Future A dtCov v → v ≠ 0 → 0 < fderiv ℝ f x v := /-impl-/ by
  have he (v : X 4) : (fun i => pd i f x) ⬝ᵥ v = fderiv ℝ f x v := by
    rw [dotProduct_comm, fderiv_eq_sum]
    rfl
  simp only [ClockAt, hf, ht.isTime_iff, he, true_and]

theorem Cyl.Side.rad_clock (s : Side) {A : Mat 4} {x : X 4}
    (ht : Temporal A) (hx : 0 < rad x) :
    Wave.ClockAt A (if s.boundary = .out then rad else -rad) x ↔
      ∀ v, Future A dtCov v → v ≠ 0 → s.sign * fderiv ℝ rad x v < 0 := /-impl-/ by
  have hr : CAt 1 rad x := rad_cAt hx
  cases s <;> simp [sign, boundary, Wave.clock_deriv ht hr,
    Wave.clock_deriv ht (show CAt 1 (-rad) x from hr.neg), fderiv_neg]

variable {k l : ℕ∞} {bc : Wave.Boundary} {R a b P : ℝ} {p : Settings} {g : TenF}

theorem E5.Rim.barrier {q : X 4 → Wave.WP} (hr : 0 < R) (h : Rim bc R g)
    (hg : ∀ x ∈ Wave.cyl (ball R) a b, Temporal (unpack (g x)))
    (hq : ∀ x ∈ Wave.cyl (ball R) a b, q x = wp (g x)) :
    bc.Barrier q (ball R) a b := /-impl-/ by
  obtain ⟨s, rfl⟩ : ∃ s : Side, bc = s.boundary := by
    cases bc
    · exact ⟨.inner, rfl⟩
    · exact ⟨.outer, rfl⟩
  refine ball_barrier hr fun x ht hx v hv => ?_
  rw [hq x ⟨ht, hx.le⟩] at hv
  have hg' := hg x ⟨ht, hx.le⟩
  have hv' := hg'.wpOf_timelike.mp hv
  exact (s.rad_clock hg' (hx.symm ▸ hr)).mp (h x hx) v hv'.future hv'.ne

theorem Cyl.GoodSide.rim_clock {s : Side} (h : GoodSide k s (tensor g)) :
    E5.Rim s.boundary 1 g := /-impl-/
  fun x hx =>
    (s.rad_clock (h.good x hx.le).eventually_temporal.self_of_nhds
      (hx.symm ▸ zero_lt_one)).mpr fun _ => h.rim_nonzero hx

namespace ER.Piece
variable (h : Piece k bc R a b P p g)
include h

theorem lower (hl : l ≤ k) : Piece l bc R a b P p g := /-impl-/
  { h with field := h.field.lower hl, base := h.base.lower hl }

theorem block : BlockOK k (Wave.cyl (ball R) a b) p g := /-impl-/ by
  obtain ⟨d, hd, hc⟩ := h.channels
  exact ⟨h.base.mono (fun _ hx => hx.2), ⟨d, hd, hc.lower le_top⟩,
    fun x hx => h.field x hx.2, fun x hx => h.temporal x hx.2⟩

theorem lt : a < b := h.end_eq ▸ lt_add_of_pos_right a h.pos

theorem diff : b-a = P := h.end_eq ▸ add_sub_cancel_left ..

theorem seamed :
    ∃ d > 0, p.Seamed ⊤ (interior (Wave.cyl (ball R) a b)) d a P := /-impl-/ by
  obtain ⟨d, hd, hc⟩ := h.channels
  refine ⟨d, hd, h.pos, ?_, hc, h.end_eq.symm ▸ h.ends⟩
  intro x hx
  rw [h.end_eq, ← interior_Icc]
  have hi : (fun y => y 0) '' Wave.cyl (ball R) a b ⊆ Icc a b :=
    image_subset_iff.mpr fun _ hy => hy.1
  exact interior_mono hi
    ((isOpenMap_eval 0).image_interior_subset _ ⟨x, hx, rfl⟩)

theorem single :
    LawLink {x | x 0 ∈ Icc a b} 0 (p.repeated a P) p.law := /-impl-/ by
  obtain ⟨_, _, hs⟩ := h.seamed
  exact h.end_eq ▸ hs.start h.periodic.Lambda

theorem move_g (m : ℤ) : Match univ (m*P) g g :=
  Match.of_eq (shift_periods (funext h.periodic_g) m)

theorem valid {ι : Type} [Fintype ι] {w : Wave.LinearBlock ι}
    (hv : w.Valid l (Wave.cyl (ball R) a b))
    (hp : w.eqn.prin = fun x => wp (g x))
    (hi : p.scale = [] → w.Internal (Wave.cyl (ball R) a b)) :
    w.CylValid l bc (ball R) a b :=
  ⟨hv, ball_cylDomain_pi h.radius.1 h.radius.2, h.lt,
    h.rim.barrier h.radius.1 h.block.temporal (fun x _ => congrFun hp x),
    fun he => hi (h.exterior he)⟩

/-- Compiled metric linearization. -/
theorem e (hl : l + 2 ≤ k) :
    Wave.Compiled l bc R a b (p.eBlock g)
      (((p.repeated a P).freeze g).eWave g) ((p.repeated a P).linF g) := /-impl-/ by
  obtain rfl := h.end_eq
  have hk : 2 ≤ k := le_add_self.trans hl
  obtain ⟨hr, hp, he⟩ := h.block.e_periodic hl h.pos h.periodic h.ends h.periodic_g
  refine {
    valid := h.valid (h.block.e_valid hl) (p.eBlock_prin g) (h.block.e_internal hk)
    seam := h.block.e_seam hl h.pos h.periodic h.ends h.periodic_g
    eqn := he
    periodic := h.diff.symm ▸ hp
    reg := hr
    resid := fun hu => (h.block.e_resid hk hu).trans
      ((h.single.linF (.refl _) (.refl _)).eqOn.mono (fun _ hx => hx.1)).symm
    comm := fun m u => ?_
  }
  rw [h.diff]
  exact ((h.periodic.move a h.pos m).linF (h.move_g m) (.shifted u)).shift_eq

end ER.Piece

theorem E5.Cycle.piece (h : Cycle k bc R a P p g) :
    Piece k bc R a (a+P) P p g where
  end_eq := rfl
  pos := h.period
  periodic := h.periodic
  ends := h.ends
  base := h.base
  channels := h.channels
  radius := h.radius
  rim := h.rim
  exterior := fun he => (h.cap he).scale
  field := h.field
  temporal := h.temporal
  periodic_g := h.periodic_g

theorem ER.Piece.cycle (h : Piece k bc R a b P p g)
    (hc : bc = .supp → E5.CapOnly p)
    (hs : ∀ x ∈ tube R, (p.repeated a P).F g x = 0) :
    E5.Cycle k bc R a P p g where
  period := h.pos
  periodic := h.periodic
  ends := h.end_eq.symm ▸ h.ends
  base := h.base
  channels := by simpa only [E5.box, h.end_eq] using h.channels
  radius := h.radius
  rim := h.rim
  cap := hc
  field := h.field
  temporal := h.temporal
  periodic_g := h.periodic_g
  solves := hs

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
