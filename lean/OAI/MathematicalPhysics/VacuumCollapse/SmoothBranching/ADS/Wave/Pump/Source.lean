module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.StampJoin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Span
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachinePumpBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TidyTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseDetuneRealize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Trim

/-!
# Building the regular pump

Cf. ADS, regular-center solution and comparison
of the separately chosen solutions. Here we take one starting
phase (zero).

Input here is that we have cleared the regular station equations,
specifically that we have admissible data for the filling problem
for which the filling has vanishing drive.

We build the pump by sampling the filling and using realization.
We verify the raw bounds in `PufferOK`, in particular the very accurate
periodicity estimates. The latter are sharper still at center:
here the lack of phase dependence implies (block) exact periodicity
with period π. We also take the proper-time length for a
period. (Further conclusions about the pump, for instance the
optical properties, are separate topics.)

We include bounds for comparing with another admissible regular
filling; we prepare to apply this after rounding.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pump

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Lab Screen Echo

variable [Request] [Design] [Block] [Loom] [Tidy]

local notation "k₀" => (c 114 : ℝ)

/-- A regular fill at station scales. -/
@[expose] def Stint (σ : Speed) (g : LabTen) : Prop :=
  ∃ P f, BaseDoor k₀ P σ f ∧ g = Screen.regular P.s σ f

/-- Clearing the station, pump inputs. -/
class Source [Vapor] [Loft] [OptNorm] [Cleared] : Prop where
  stint : Stint Cleared.speed Cleared.g
  wall : Lab.drive Cleared.speed Cleared.g = 0

namespace Stint

variable {σ : Speed} {g : LabTen}

theorem speed (h : Stint σ g) : Price (lumen - PredMeter) σ :=
  let ⟨_, _, hd, _⟩ := h
  hd.speed

omit [Tidy] in
private theorem collar {P : Plan} (h : P.Valid k₀)
    {x} (hx : x ∈ shell (1 - mon (c 150)) 1) : P.s.Collar x := by
  apply h.strip.collar_of_high
  let r := krad (space x)
  have e : kZ x = ((1 - r) * (1 + r)) / (1 + r ^ 2) := by
    rw [kZ, KSph.factor, ← krad_sq]
    field_simp
    ring
  have hr : Price 0 r := Price.one.of_le (krad_nonneg _) hx.2
  have hd : Price (c 150) (1 - r) :=
    (Price.mon _).of_le (sub_nonneg.mpr hx.2) (sub_le_comm.mp hx.1)
  have hl : Low 0 (1 + r ^ 2) := ExactPrice.one.low.of_abs_le (by
    rw [abs_one]
    exact (le_add_of_nonneg_right (sq_nonneg r)).trans (le_abs_self _))
  rw [e]
  exact ((hd.mul (Price.one.add hr)).div hl).high (by price [])

variable [TidyTheory]

/-! ## The clock and its stability -/

theorem centered (h : Stint σ g) : Centered g :=
  let ⟨_, _, hd, he⟩ := h
  he.symm ▸ (TidyTheory.fill hd.openDoor).centered

theorem lapse_one (h : Stint σ g) : Price 1 (lapse g - 1) := by
  obtain ⟨_, _, hd, rfl⟩ := h
  exact (TidyTheory.response hd).lapse_diff.mono (by price [])

theorem zero (h : Stint σ g) : g 0 0 0 0 = -(lapse g ^ 2) := by
  have hz : kZ (0 : KV 4) = 1 := by
    norm_num [kZ, KSph.factor, show space (0 : KV 4) = 0 from rfl]
  have he := h.centered.value 0
  rw [ktx_zero_zero, centerMetric, hz, one_pow, inv_one, one_smul] at he
  rw [he, Matrix.diagonal_apply_eq]
  rfl

theorem lapse_gap (h : Stint σ g) {σ' g'} (h' : Stint σ' g') {q : ℝ}
    (hd : Price q (g 0 0 - g' 0 0)) : Price q (lapse g' - lapse g) := by
  have hl : Low 0 (lapse g' + lapse g) :=
    (ExactPrice.one.via (h.lapse_one.high zero_lt_one)).low.of_abs_le (by
      rw [abs_of_pos h.centered.lapse_pos]
      exact (le_add_of_nonneg_left h'.centered.lapse_pos.le).trans (le_abs_self _))
  have he : -(lapse g ^ 2) - -(lapse g' ^ 2) = (lapse g' - lapse g) * (lapse g' + lapse g) := by
    ring
  have hp := (hd.entry 0 0).div hl
  rwa [sub_zero, Matrix.sub_apply, h.zero, h'.zero, he, mul_div_cancel_right₀ _ hl.ne_zero] at hp

/-! ## Filling estimates and vacuum -/

theorem fit (h : Stint σ g) : FitG σ 0 g := by
  obtain ⟨_, _, hd, rfl⟩ := h
  exact (TidyTheory.fill hd.openDoor).metric.ready.toFitG

theorem vac (h : Stint σ g) : Vac σ g := by
  obtain ⟨_, _, hd, rfl⟩ := h
  exact (TidyTheory.fill hd.openDoor).vac

theorem radial (h : Stint σ g) : Lab.radial g (1 - mon (c 150)) := by
  obtain ⟨_, _, hd, rfl⟩ := h
  exact fun θ x hx => (TidyTheory.fill hd.openDoor).metric.ready.radialCollar θ x
    (mem_kTube.mpr hx.2) (collar hd.valid hx)

theorem small (h : Stint σ g) (θ x) (hx : x ∈ kTube) :
    Price (lumen / 2 - c 150) (g θ x - kBg x) := by
  obtain ⟨_, _, hd, rfl⟩ := h
  have h₁ := (TidyTheory.fill hd.openDoor).metric.price θ x hx
  have h₂ := Trim.bg_price hd.speed (by price []) θ (Trim.space_tube hx)
  apply (h₂.mono (by price [])).via
  rw [sub_sub_sub_cancel_right]
  exact h₁.mono (by price [])

theorem core [PaletteTheory] (h : Stint σ g) (x : KV 4) (hx : High (c 156) (ksp x)) (θ θ') :
    g θ x = g θ' x := by
  obtain ⟨_, _, hd, rfl⟩ := h
  have hn := (TidyTheory.fill hd.openDoor).metric.bulk.neutral_core hd.valid
    (hd.valid.central (hx.mono (by price [])))
  exact sub_left_injective (b := bgT σ θ x) ((hn θ).trans (hn θ').symm)

variable [SecNorm] [SolverOps] [SolverTheory]

theorem regular (h : Stint σ g) :
    RegularZ (c 150) (Function.uncurry g) (Set.univ ×ˢ kTube) := by
  obtain ⟨P, _, hd, rfl⟩ := h
  have hr : P.Run k₀ σ := ⟨hd.valid, hd.speed.mono (by price [])⟩
  have hg := (TidyTheory.fill hd.openDoor).metric.bulk.regularZ
  apply RegularZ.weaken _ (show 2 * k₀ ≤ _ by price [])
  rw [← sub_add_cancel (Screen.regular _ _ _) (bgT σ)]
  exact hg.add hr.solver.bg_bulk.regularZ

theorem run [PaletteTheory] (h : Stint σ g) : Run σ g :=
  ⟨h.regular.weaken (by price []), h.small, h.speed.mono (by price []),
    by rw [tube_eq]; exact h.fit.toPerT, by rw [tube_eq]; exact h.fit.deck, h.core⟩

end Stint

/-! ## The pump travel time -/

variable [Vapor] [Loft] [OptNorm] [Cleared] [Source] [TidyTheory]

@[expose, instance_reducible] def makeSeat : Seat where
  t := lapse Cleared.g * K.pi
  t_pos := mul_pos Source.stint.centered.lapse_pos K.pi_pos
  t_price := by
    simpa only [add_zero, sub_mul, one_mul] using! Source.stint.lapse_one.mul Price.pi_const

theorem makeSeatJoin : letI := makeSeat; SeatJoin :=
  letI := makeSeat
  ⟨rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pump.makeSeat SmoothBranching.ADS.Wave.Pump.makeSeatJoin

/-! ## For comparison after rounding -/

variable [Stamp] [StampJoin] [SecNorm] [SolverOps] [SolverTheory]
variable [PaletteTheory] [KmanTheory] [ArcTheory]

open Pr

theorem span [Seat] [SeatJoin] [Dress] [Draw]
    (h' : Stint Dress.speed (Draw.reg Dress.z₀))
    (hs : Price (life - c 160 * lumen) (Cleared.speed - Dress.speed))
    (hg : PriceT (life - c 160 * lumen) (Cleared.g - Draw.reg Dress.z₀)) :
    SpanTheory := by
  obtain ⟨ht, hΩ, _⟩ := Speed.price_iff.mp hs
  refine ⟨?_, fun x hx h₅ => ?_, StampJoin.d0.symm ▸ ht, StampJoin.omega.symm ▸ hΩ⟩
  · have h0 : (0 : KV 4) ∈ kTube := by rw [mem_kTube, ksp_zero, krad_zero]; exact zero_le_one
    rw [SeatJoin.eq, ← sub_mul]
    exact ((Source.stint.lapse_gap h' (hg 0 0 h0)).mul Price.pi_const).mono (by price [])
  · have hp : Price 0 (x 0) := (Price.ofNat 5).of_abs_le (h₅.trans (le_abs_self _))
    rw [StampJoin.eq]
    exact Source.stint.run.span h'.run hs hg x hx hp

/-! ## Building representatives -/

variable [TransferTheory] [RealizeTheory]

theorem existence : ∃ _ : Puffer, StampReads ∧ PufferOK := by
  obtain ⟨d, hd⟩ := exists_reads Cleared.speed.d0
  obtain ⟨w, hw⟩ := exists_reads Cleared.speed.Ω
  have h := Source.stint
  have hres (θ x) (hx : x ∈ shell 0 1) : Lab.res Cleared.speed.ν Cleared.g θ x = 0 :=
    h.vac.res θ x (by rwa [tube_eq])
  have hp : 0 < lumen - PredMeter := by price []
  have hr := h.regular
  rw [tube_eq] at hr
  obtain ⟨hr, G, hm, ht, hg, he⟩ := RealizeTheory.realize (h.speed.high hp) h.fit h.vac.clean
    hres hr h.radial Source.wall hd hw
  let : Puffer := ⟨G, d, w⟩
  obtain ⟨hd', hw', _⟩ := Speed.price_iff.mp h.speed
  refine ⟨inferInstance, ?_, puffer_ok h.run hd hw hm ht hg he⟩
  exact ⟨StampJoin.eq.symm ▸ hr, StampJoin.eq.symm ▸ hm, ht,
    StampJoin.d0.symm ▸ hd, StampJoin.omega.symm ▸ hw,
    StampJoin.d0.symm ▸ hd'.high hp, StampJoin.omega.symm ▸ hw'.high hp⟩

@[expose, instance_reducible] def makePuffer : Puffer :=
  existence.choose

theorem makeStampReads : letI := makePuffer; StampReads :=
  existence.choose_spec.1

theorem makePufferOK : letI := makePuffer; PufferOK :=
  existence.choose_spec.2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Wave.Pump.makePuffer SmoothBranching.ADS.Wave.Pump.makeStampReads SmoothBranching.ADS.Wave.Pump.makePufferOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pump
