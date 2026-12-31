module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Pulse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OFocusCore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerKeyPrice

/-!
# Pipes of the pen compiler

Each ordinary pen has three axes: hard, mask, tile. Here we wire up
an individual, clock-focused axis, equipped with both a horn for
vacuum operations and an optical focus mechanism. We study **static**
properties at a snapshot and give a criterion on an expansion
grammar.

* `Hornet` is the raw equipment; `pilot` projects to the score.
* `Primed`: common requirements for oscillator calibration,
  including its compatibility with the geometry of reading, weather,
  fee budgets, etc.
* Thus we get coefficient-independent contraction, including on
  protected regions. We also set up density-recovery tests with data,
  through the oscillator windows.
* For grammar closure we use **spores** (single-entry operations).
  See `Hornet.Open` and `Hornet.Open.closure`.

See ADS bchirp and breact.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Raw

variable [Zoom] {i : Type} [Finite i]

/-! ## Some helpers -/

namespace Clock

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable {X B : Type}
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Module KC B]
variable {f g : Clock i × X → B} {x : X}

theorem mode_eq_zero_here (h : ∀ t, f (t, x) = 0) (k : Clock i) :
    mode f k x = 0 := by
  unfold mode
  rw [show (fun t => f (t, x)) = (fun _ => 0) from funext h, fourierCoeffZ_zero]

variable [IsScalarTower K KC B] {R S : Type} [Reps X R] [Reps B S]
    [AddCommGroup S] [Module ℝ S] [RepsCart B S] [ClockTheory]

theorem ext_mode_here (hf : Lifts f) (pf : Periodic f)
    (hg : Lifts g) (pg : Periodic g)
    (h : ∀ k, CartInt k → mode f k x = mode g k x) (t : Clock i) :
    f (t, x) = g (t, x) := by
  have e : (fun z : Clock i × X => f (z.1, x)) = (fun z => g (z.1, x)) :=
    ClockTheory.ext_mode
      (hf.comp (.pair (.fst .id) (.const x)) fun _ _ => Set.mem_univ _)
      (fun _ => pf x)
      (hg.comp (.pair (.fst .id) (.const x)) fun _ _ => Set.mem_univ _)
      (fun _ => pg x)
      (fun k hk => funext fun _ => h k hk)
  exact congrFun e (t, x)

theorem vanish_here (hf : Lifts f) (pf : Periodic f)
    (h : ∀ k, CartInt k → mode f k x = 0) (t : Clock i) :
    f (t, x) = 0 :=
  ext_mode_here (g := 0) hf pf (.const 0) periodic_zero
    (fun k hk => (h k hk).trans (mode_eq_zero_here (fun _ => rfl) k).symm) t

end Clock

namespace Raw.Ops.ContractsAt

/-- Strengthen the predicate on backgrounds. -/
theorem restrict_gw {Θ : Type} {u : Ops Θ} {z : Zone Θ} {Λ c ε P wt}
    (h : u.ContractsAt z Λ c ε P wt) {gw} (hs : ∀ g, gw g → z.gw g) :
    u.ContractsAt { z with gw } Λ c ε P wt :=
  { h with
    linear := { h.linear with }
    sane hg := h.sane (hs _ hg)
    contract hg := h.contract (hs _ hg) }

end Raw.Ops.ContractsAt

namespace Axis

theorem Plan.Calibrated.scaled [Theory] {m : Plan i} {h : Horn i} (hc : m.Calibrated h)
    (he : ∀ f, m.Fine f → ∀ c : KC, m.extra (c • f)) :
    Score.IsScaled h.ops m.zone where
  smulY c hy := Plan.sane_smul he hy c
  smulF c hf := Theory.basic_smul hf c
  C_smul c _ := (Kernel.play_linear hc.C_safe.linear).map_smul c _
  T_smul c _ := (Kernel.play_linear hc.T_safe.linear).map_smul c _

theorem Plan.Calibrated.fineM_coadd [Theory] {m : Plan i} {h : Horn i} (hc : m.Calibrated h)
    {f g} (hf : m.FineM f) (hg : m.FineM g) : m.FineM (f + g) := by
  simpa only [zero_sub, sub_neg_eq_add] using hc.fineM_sub hf (hc.fineM_sub hc.fineM_zero hg)

theorem Plan.Basic.off [ClockTheory] {m : Plan i} {y : MP i} (h : m.Basic y)
    {x : K4} (hn : ∀ κ, m.Has κ → x ∉ m.face κ) (t : Clock i) :
    y (t,x) = 0 :=
  Clock.vanish_here h.lifts h.periodic
    (fun _ hκ => h.away hκ fun hh => hn _ hh.1 hh.2) t

namespace Window

variable {w : Window} {z : K4} {s s' : MF}

theorem Chroma.coadd {d d'} (h : w.Chroma z s d) (h' : w.Chroma z s' d') :
    w.Chroma z (s + s') (d + d') where
  taper := h.taper
  rest := by rw [w.lin_rest.map_add, Pi.add_apply, h.rest, h'.rest, add_zero]
  socket hw hr := by
    rw [w.lin_label.map_add, Pi.add_apply, h.socket hw hr, h'.socket hw hr, add_zero]
  along hw _ hr := by
    rw [w.lin_label.map_add]
    exact ⟨(h.along hw _ hr).1, (h.along hw _ hr).2.add (h'.along hw _ hr).2⟩

theorem Pale.coadd {p} (h : w.Pale z s p) (h' : w.Pale z s' p) :
    w.Pale z (s + s') p := by
  obtain ⟨_, hc, hp⟩ := h
  obtain ⟨_, hc', hp'⟩ := h'
  exact ⟨_, hc.coadd hc', by rw [smul_add]; exact hp.add hp'⟩

end Window

end Axis

namespace Pen

open Axis

/-- Axis equipment. -/
structure Hornet (i : Type) extends Focus i where
  horn : Horn i

namespace Hornet
variable {s : Staff}
variable (k : Key) (p : Snap s K) (kind : Which) (ct : K) (H : Hornet i)

/-- Include weather in the admissibility requirements on backgrounds. -/
def zone : Zone (Clock i) :=
  { H.plan.zone with gw := fun g => H.plan.Background g ∧ p.Weather k g }

/-- Projection to the score. -/
def pilot : Score.Pilot i where
  ops := H.horn.ops
  zone := H.zone k p
  wt := H.plan.wt (k.w 800000)
  strict := H.plan.FineM
  device := H.device k p kind
  guard := H.guard k p kind

theorem pilot_free :
    H.pilot k p.free kind = H.pilot k p kind := by
  unfold pilot zone Snap.Weather
  rw [p.mild_free]
  rfl

/-- Key requirement that movement along pen-read edges from inside
`U` stays inside. Trivial for tile, where we will have a purely local
operator. -/
def Stays (U : Set K4) : Prop :=
  kind ≠ .tile → ∀ x x', p.Read ct x x' → x ∈ U → x' ∈ U

/-- Calibration and static compatibility at a snapshot.
`ct` is the tile clock for hard and mask; use zero at tile. -/
structure Primed : Prop where
  align : H.Align k p kind ct
  cal : H.plan.Calibrated H.horn
  lam : ∀ Λ, Price (-k.w 0) Λ → Λ ∈ H.plan.Λ
  extra_smul : ∀ f, H.plan.Fine f → ∀ c : KC, H.plan.extra (c • f)
  weather : ∀ g : MF, (∃ t, UniformZ t g) → (∀ x, (g x).IsSymm) →
    (∀ x, (g x).det.re < 0) → p.Weather k g → H.plan.Background g
  range : ∀ κ, H.plan.Has κ → κ ≠ 0 ∧ Price (-k.w 101000) κ
  in_area : ∀ κ, H.plan.Has κ → H.plan.face κ ⊆ p.area
  maps : ∀ κ, H.plan.Has κ → ∀ w ∈ H.plan.windows κ, Set.MapsTo w.chart w.S (H.plan.face κ)
  read : ∀ κ, H.plan.Has κ → ∀ y : MF, H.plan.OnFace κ y → Lifts y →
    ∀ x ∈ H.plan.face κ, y x = 0 → (kind ≠ .tile → ∀ x', p.Read ct x x' → y x' = 0) →
      H.horn.C κ y x = 0 ∧ H.horn.T κ y x = 0
  bounds : ∀ κ, H.plan.Has κ → ∀ w ∈ H.plan.windows κ, w.Bounds (k.w 800000) ∧ k.w 0 ≤ w.fee
  wide : ∀ U, Avg.Wide (k.w 0) U → ∀ κ, H.plan.Has κ → ∀ w ∈ H.plan.windows κ,
    w.Wide (w.S ∩ w.chart ⁻¹' U)
  closed : ∀ U, Avg.Wide (k.w 0) U → Stays p kind ct U →
    ∀ κ, H.plan.Has κ → ∀ w ∈ H.plan.windows κ,
      w.Closed (w.S ∩ w.chart ⁻¹' U)
  driver : ∀ U, Avg.Wide (k.w 0) U → Stays p kind ct U → H.plan.Driver U
  clean : ∀ κ, H.plan.Has κ → ∀ w ∈ H.plan.windows κ, ∀ z ∈ w.S,
    (kind ≠ .tile → p.Clean (w.chart z)) → w.Clear z 0

/-- Sufficient entropy by range and dimension. -/
theorem entropy_of_range [ClockTheory] {plan : Plan i} (h : Nat.card i ≤ 23)
    (hr : ∀ κ, plan.Has κ → κ ≠ 0 ∧ Price (-k.w 101000) κ) :
    Clock.Weight {κ | plan.Has κ} (k.w 800000) := by
  have h' : (Nat.card i : ℝ) ≤ 23 := by exact_mod_cast h
  refine ((Clock.weight_price (k.w 101000)).mono ?_).of_subset fun κ hκ => (hr κ hκ).2
  rw [max_eq_left (k.pos _).le]
  exact (mul_le_mul_of_nonneg_right h' (k.pos _).le).trans (by penfee [])

variable {k p kind ct H}

namespace Primed

variable (h : H.Primed k p kind ct)
include h

theorem entropy_here (x : K4) : Clock.Weight (H.plan.here x) (k.w 800000) :=
  h.align.entropy.of_subset fun _ hk => hk.1

theorem stable {U : Set K4} (hw : Avg.Wide (k.w 0) U) (hs : Stays p kind ct U) :
    H.plan.Stable U (H.plan.above U) (k.w 800000) (k.w 0) :=
  h.cal.stable_above (k.pos _).le (k.pos _) (fun x _ => h.entropy_here x)
    (fun κ hκ w hm => ⟨(h.bounds κ hκ w hm).1, (h.bounds κ hκ w hm).2,
      h.wide U hw κ hκ w hm, h.closed U hw hs κ hκ w hm⟩)
    (h.driver _ hw hs)

theorem stable_all : H.plan.Stable Set.univ H.plan.all (k.w 800000) (k.w 0) := by
  rw [← Plan.above_univ]
  exact h.stable (fun _ _ => Set.subset_univ _) fun _ _ _ _ _ => Set.mem_univ _

/-! ## Raw contraction with allowed fees -/

omit h [Zoom] in
theorem fee (k : Key) : 300 * k.w 800000 ≤ k.w 900000 := by penfee []

theorem contracts [Axis.Theory] {Λ : KC} (hΛ : Price (-k.w 0) Λ) :
    H.horn.ops.Contracts (H.zone k p) Λ (k.w 900000) (k.w 0) (H.plan.wt (k.w 800000)) :=
  ((h.cal.contracts h.stable_all Λ (h.lam _ hΛ)).weaken (fee k) le_rfl (k.pos _)).restrict_gw
    (fun _ => And.left)

theorem contractsOn [Axis.Theory] {Λ : KC} (hΛ : Price (-k.w 0) Λ)
    {U : Set K4} (hw : Avg.Wide (k.w 0) U) (hs : Stays p kind ct U) :
    H.horn.ops.ContractsOn (H.zone k p) Λ U (k.w 900000) (k.w 0)
      (H.plan.wtOn U (H.plan.above U) (k.w 800000)) :=
  ((h.cal.contractsOn (h.stable hw hs) Λ (h.lam _ hΛ)).weaken (fee k) le_rfl (k.pos _)).restrict_gw
    (fun _ => And.left)

theorem pilotOK [Axis.Theory] {Λ : KC} (hΛ : Price (-k.w 0) Λ)
    (hs : (H.pilot k p kind).Shrinks)
    {w gain} (hw : k.w 900000 ≤ w) (hp : 0 < gain) (hg : gain ≤ k.w 0) :
    (H.pilot k p kind).OK Λ w gain where
  contracts := (h.contracts hΛ).weaken hw hg hp
  scaled := { h.cal.scaled h.extra_smul with }
  strict_zero := h.cal.fineM_zero
  strict_add := h.cal.fineM_coadd
  symm := h.cal.sane_symm
  shrinks := hs

/-! ## Locality and footprints -/

theorem off_area [ClockTheory] {y : MP i} (hy : H.plan.Basic y)
    {x : K4} (hx : x ∉ p.area) (t) : y (t, x) = 0 :=
  hy.off (fun κ hκ hxf => hx (h.in_area κ hκ hxf)) t

/-- Lift the locality test to ops on the full waveforms. -/
theorem reads [ClockTheory] [Axis.Theory] {y : MP i} (hy : H.plan.Basic y) {x : K4}
    (hz : ∀ t, y (t, x) = 0)
    (hr : kind ≠ .tile → ∀ x', p.Read ct x x' → ∀ t, y (t, x') = 0)
    (t) :
    H.horn.ops.C y (t, x) = 0 ∧ H.horn.ops.T y (t, x) = 0 := by
  have hC := (h.cal.C_response hy).1
  have hT := (h.cal.T_response hy).1
  have key : ∀ κ, CartInt κ →
      Clock.mode (H.horn.ops.C y) κ x = 0 ∧ Clock.mode (H.horn.ops.T y) κ x = 0 := by
    intro κ hκ
    by_cases hh : κ ∈ H.plan.here x
    · rw [h.cal.mode_C hy hκ, h.cal.mode_T hy hκ]
      exact h.read κ hh.1 _ (hy.face κ hh.1) (ClockTheory.lifts_mode hy.lifts κ) x hh.2
        (Clock.mode_eq_zero_here hz κ)
        (fun ht x' hx' => Clock.mode_eq_zero_here (hr ht x' hx') κ)
    · exact ⟨hC.away hκ hh, hT.away hκ hh⟩
  exact ⟨Clock.vanish_here hC.lifts hC.periodic (fun κ hκ => (key κ hκ).1) t,
    Clock.vanish_here hT.lifts hT.periodic (fun κ hκ => (key κ hκ).2) t⟩

end Primed

/-! ## Density recovery

For general seed data we formulate the aperture-cleanliness and driver
test `Pale` at the accuracy requested. `Primed.recover` then yields
density recovery from a divergence error.
-/

/-- Driver test throughout `U` in its corresponding windows.
Input `s` is the exact seed. -/
def Pale (H : Hornet i) (U : Set K4) (s : MP i) (q : ℝ) : Prop :=
  ∀ κ, H.plan.Has κ → ∀ w ∈ H.plan.windows κ, ∀ z ∈ w.S, w.chart z ∈ U →
    w.Pale z (Clock.mode s κ) q

variable {U : Set K4} {seed seed' : MP i} {q : ℝ}

theorem Pale.add (h : H.Pale U seed q) (h' : H.Pale U seed' q) :
    H.Pale U (seed + seed') q := by
  intro κ hκ w hw z hz hU
  rw [Clock.mode_add]
  exact (h κ hκ w hw z hz hU).coadd (h' κ hκ w hw z hz hU)

namespace Primed

variable (h : H.Primed k p kind ct)
include h

theorem pale_zero (hc : kind ≠ .tile → ∀ x ∈ U, p.Clean x) : H.Pale U 0 q := by
  intro κ hκ w hw z hz hU
  rw [Clock.mode_zero]
  exact (h.clean κ hκ w hw z hz fun hk => hc hk _ hU).pale _

theorem checked (hu : Avg.Wide (k.w 0) U) (hp : H.Pale U seed q)
    (f : MP i) : H.plan.Pale U (k.w 800000) seed f q where
  cost := (k.pos _).le
  entropy x _ := h.entropy_here x
  cover x hx κ hκ _ := by
    obtain ⟨w, hw, z, hz, hz'⟩ := h.cal.cover κ hκ.1 x hκ.2
    exact ⟨w, hw, (h.bounds κ hκ.1 w hw).1, w.S ∩ w.chart ⁻¹' U,
      Set.inter_subset_left, fun _ hy => hy.2,
      h.wide U hu κ hκ.1 w hw, ⟨z, ⟨hz, Set.mem_preimage.mpr (hz' ▸ hx)⟩, hz'⟩,
      fun y hy _ => hp κ hκ.1 w hw y hy.1 hy.2⟩

theorem recover [Axis.Theory] (hu : Avg.Wide (k.w 0) U)
    {g : MF} (hg : H.plan.zone.gw g) {y f : MP i}
    (hy : H.plan.zone.saneY y) (hf : H.plan.FineM f)
    (hs : ∀ z, (f z).IsSymm) (hb : ∃ r, Above U r f)
    (he : y = seed + H.horn.ops.C y - H.horn.ops.T f)
    (hp : H.Pale U seed q)
    {r : ℝ} (hr : r ≤ q) (hd : Above U r (divergence g f)) :
    Above U (r - k.w 900000) f :=
  (h.cal.recover_pale hg (Axis.Theory.fineM_basic hy.1) hf hy.2 hs hb he
    ((h.checked hu hp f).mono hr) hd).mono (by gcongr; exact fee k)

end Primed
end Hornet

/-! ## Spore: scalar operations

For grammar verifications we break both types of operations
(vacuum and optical) into scalar operations.
-/

/-- Scalar operation of a pen hornet. -/
inductive Spore where
  | op (o : Use) (a b c d : Fin 4)
  | μ (e : Bool)

def Hornet.op (H : Hornet i) : Use → Kernel i
  | .C => H.horn.C
  | .T => H.horn.T

namespace Spore

/-- Single-entry packet. -/
def cell {X : Type} (c d : Fin 4) (f : X → KC) : X → KM :=
  fun x => Matrix.single c d (f x)

section
variable {X : Type} (c d : Fin 4)

theorem cell_lifts {R : Type} [Reps X R] {f : X → KC} (hf : Lifts f) :
    Lifts (cell c d f) := hf.linear (Matrix.singleLinearMap K c d)

theorem cell_zero : cell c d (0 : X → KC) = 0 :=
  funext fun _ => Matrix.single_zero ..

theorem cell_add (f g : X → KC) :
    cell c d (f + g) = cell c d f + cell c d g :=
  funext fun _ => (Matrix.singleLinearMap KC c d).map_add ..

theorem cell_smul (z : KC) (f : X → KC) :
    cell c d (z • f) = z • cell c d f :=
  funext fun _ => (Matrix.singleLinearMap KC c d).map_smul ..

theorem mode_cell (f : Clock i × X → KC) (κ : Clock i) :
    Clock.mode (cell c d f) κ = cell c d (Clock.mode f κ) :=
  funext fun x => (Clock.map_mode (Matrix.singleLinearMap KC c d) f κ x).symm

omit [Finite i] in
theorem cell_onFace {m : Plan i} {κ} {f} (h : m.OnFace κ f) :
    m.OnFace κ (cell c d f) :=
  fun _ hx => (h _ hx).mono fun z hz => by
    show Matrix.single c d (f z) = 0
    rw [show f z = 0 from hz, Matrix.single_zero]

theorem cell_basic {m : Plan i} {f} (h : m.Fine f) :
    m.Basic (cell c d f) where
  toBand := Clock.band_matrix.mpr fun a b => by
    simp only [cell, Matrix.single, Matrix.of_apply]
    split
    · exact h.band
    · exact Clock.band_zero
  face κ hκ := by
    rw [mode_cell]
    exact cell_onFace c d (h.face κ hκ)

theorem cell_sum (F : X → KM) : F = ∑ c, ∑ d, cell c d (fun x => F x c d) := by
  funext x
  simp only [Finset.sum_apply]
  exact Matrix.matrix_eq_sum_single _

end

/-- Mode kernel of a spore. -/
def kernel (S : Spore) (H : Hornet i) (κ : Clock i) (f : K4 → KC) (x : K4) : KC :=
  match S with
  | .op o a b c d => H.op o κ (cell c d f) x a b
  | .μ e => H.μ e κ x * f x

def play (S : Spore) (H : Hornet i) (f : Clock i × K4 → KC) : Clock i × K4 → KC :=
  Clock.paint (fun κ => S.kernel H κ (Clock.mode f κ))

theorem play_op (o : Use) (a b c d : Fin 4) (H : Hornet i) (f : Clock i × K4 → KC) (z) :
    play (.op o a b c d) H f z = (H.op o).play (cell c d f) z a b := by
  simp only [Kernel.play, Clock.paint_entry, mode_cell, play]
  rfl

end Spore

/-- A minimal Equipment hypothesis for scalar play. -/
structure Hornet.Armed (H : Hornet i) : Prop where
  cal : H.plan.Calibrated H.horn
  μ_lifts (e) : Clock.LiftsSeq (H.μ e)
  nz : 0 ∉ H.plan.range

theorem Hornet.Primed.armed {s k} {p : Snap s K} {kind ct} {H : Hornet i}
    (h : H.Primed k p kind ct) :
    H.Armed :=
  ⟨h.cal, h.align.lifts, fun he => (h.range 0 ⟨.zero, he⟩).1 rfl⟩

namespace Hornet.Armed

variable {H : Hornet i} (h : H.Armed)
include h

theorem op_safe (o) : H.plan.Safe (H.op o) := by
  cases o
  · exact h.cal.C_safe
  · exact h.cal.T_safe

theorem op_linear (o) : IsLinearMap KC (H.op o).play :=
  Kernel.play_linear (h.op_safe o).linear

/-- The vacuum operations follow from spore operations. -/
theorem op_entry (o) (a b) (F : MP i) (z) :
    (H.op o).play F z a b =
      ∑ c, ∑ d, Spore.play (.op o a b c d) H (fun w => F w c d) z := by
  simp only [Spore.play_op]
  let L := (h.op_linear o).mk' _
  change L F z a b = _
  nth_rw 1 [Spore.cell_sum F]
  simp only [map_sum, Finset.sum_apply, Matrix.sum_apply]
  rfl

variable (S : Spore) {κ : Clock i}

theorem kernel_linear (hκ : CartInt κ) : IsLinearMap KC (S.kernel H κ) := by
  cases S with
  | op o a b c d =>
    have hl := (h.op_safe o).linear κ hκ
    constructor
    · intro f g
      funext
      simp only [Spore.kernel, Spore.cell_add, hl.map_add]
      rfl
    · intro u f
      funext
      simp only [Spore.kernel, Spore.cell_smul, hl.map_smul]
      rfl
  | μ e => exact ⟨fun _ _ => funext fun _ => mul_add .., fun _ _ => funext fun _ => mul_left_comm ..⟩

theorem play_linear : IsLinearMap KC (S.play H) where
  map_add f g := by
    rw [Spore.play, Spore.play, Spore.play, ← Clock.paint_add, Clock.mode_add]
    exact Clock.paint_congr fun _ hκ => (h.kernel_linear S hκ).map_add ..
  map_smul z f := by
    rw [Spore.play, Spore.play, ← Clock.paint_smul, Clock.mode_smul]
    exact Clock.paint_congr fun _ hκ => (h.kernel_linear S hκ).map_smul ..

theorem kernel_face (hκ : H.plan.Has κ) {f}
    (hf : H.plan.OnFace κ f) (lf : Lifts f) :
    H.plan.OnFace κ (S.kernel H κ f) := by
  cases S with
  | op o a b c d =>
    have ha := h.cal.respects κ hκ (Spore.cell_onFace c d hf) (Spore.cell_lifts c d lf)
    have ha' : H.plan.OnFace κ (H.op o κ (Spore.cell c d f)) := by
      cases o
      · exact ha.1
      · exact ha.2
    exact fun _ hx => (ha' _ hx).mono fun _ he => congrArg (fun m : KM => m a b) he
  | μ e =>
    intro x hx
    refine (hf x hx).mono fun z hz => ?_
    show H.μ e κ z * f z = 0
    rw [show f z = 0 from hz, mul_zero]

variable {f : Clock i × K4 → KC} (hf : H.plan.Fine f)
include hf

theorem kernel_supported :
    Clock.Supported H.plan.range (fun κ => S.kernel H κ (Clock.mode f κ)) :=
  fun κ hκ hnr => by
    beta_reduce
    rw [hf.band.spectrum κ hκ hnr]
    exact (h.kernel_linear S hκ).map_zero

variable [ClockTheory]

theorem kernel_lifts : Clock.LiftsSeq (fun κ => S.kernel H κ (Clock.mode f κ)) := by
  cases S with
  | μ e =>
    exact (h.μ_lifts e).mul (ClockTheory.lifts_mode_seq hf.band.lifts)
  | op o a b c d =>
    have hl := ((h.op_safe o).lifts (Spore.cell_basic c d hf)).entry a b
    simp only [Function.uncurry, Spore.mode_cell] at hl
    exact hl

theorem play_band : Clock.Band H.plan.range (S.play H f) :=
  ClockTheory.band_paint (h.kernel_lifts S hf) h.cal.bounded (h.kernel_supported S hf)

theorem mode_play (hκ : CartInt κ) :
    Clock.mode (S.play H f) κ = S.kernel H κ (Clock.mode f κ) :=
  ClockTheory.mode_paint (h.kernel_lifts S hf) h.cal.bounded (h.kernel_supported S hf) hκ

theorem play_face (hκ : H.plan.Has κ) :
    H.plan.OnFace κ (Clock.mode (S.play H f) κ) := by
  rw [h.mode_play S hf hκ.1]
  exact h.kernel_face S hκ (hf.face κ hκ) (ClockTheory.lifts_mode hf.band.lifts κ)

theorem mean_play : Clock.mean (S.play H f) = 0 := by
  rw [← Clock.mode_DC]
  exact (h.play_band S hf).spectrum 0 .zero h.nz

end Hornet.Armed

end Pen

/-! ## A family over all cases and clocks -/

open DSL in
theorem UniformZ.focus_slice {t : Tune} {β ρ : Type} [Finite ρ]
    {w : ℝ} {f : Sheet β t.key ρ} {b : Score.Cases β ρ}
    (hf : UniformZ w (f b.1)) (a : t.Note) (θ) :
    UniformZ w (Clocks.focus a (f.slice b) θ) := by
  let v (z : Clock (t.key a) × K4) := (Function.update θ a z.1, b.2, z.2)
  change UniformZ w (fun z => f _ (v z))
  constructor
  · refine LiftsOn.post (.pair (.pi ?_) (.pair (.const _) (.snd .id))) hf.lifts
    intro i
    by_cases h : i = a
    · subst i; simp only [Function.update_self]; exact .fst .id
    · simp only [Function.update_of_ne h]
      exact .const _
  · intro z
    refine (hf.hol (v z)).comp
      (.pair (hol_pi_iff.mpr ?_) (.pair (.const _) (.snd .id))) ?_
    · intro i
      by_cases h : i = a
      · subst i; simp only [Function.update_self]; exact .fst .id
      · simp only [Function.update_of_ne h]; exact .const _
    · intro x hx
      have hb : High w (b.2 - b.2) := by rw [sub_self]; exact .zero
      refine High.pair (high_pi_iff.mpr fun i => ?_) (hb.pair (High.snd hx))
      simp only [v, Pi.sub_apply]
      by_cases h : i = a
      · subst i; simp only [Function.update_self]; exact High.fst hx
      · simp only [Function.update_of_ne h, sub_self]; exact .zero

namespace DSL

theorem only_slice_iff {α β ρ : Type} {ι : α → Type} [LinearOrder α] [∀ a, Finite (ι a)]
    {a : α} {f : Sheet β ι ρ} :
    (∀ b, Clocks.Only a (f.slice b)) ↔ ∀ b, Clocks.Only a (f b) := by
  constructor
  · intro h b
    exact ⟨fun _ hc θ t x => (h (b, x.1)).free _ hc θ t x.2,
      funext fun z => congrFun (h (b, z.2.1)).mean_zero (z.1, z.2.2)⟩
  · intro h b
    exact ⟨fun _ hc θ t x => (h b.1).free _ hc θ t (b.2, x),
      funext fun z => congrFun (h b.1).mean_zero (z.1, b.2, z.2)⟩

end DSL

namespace Pen

open DSL Score Axis
variable {t : Tune} {σ β ρ : Type} {a : t.Note} {s : Staff}

abbrev Hornet.Family (a : t.Note) (β ρ : Type) :=
  Cases β ρ → Clocks t.key → Hornet (t.key a)

def Spore.cast (S : Spore) (a : t.Note) (h : Hornet.Family a β ρ)
    (f : Sheet β t.key ρ) : Sheet β t.key ρ :=
  Sheet.gather (fun b => Clocks.act a (fun θ => S.play (h b θ)) (f.slice b))

theorem Spore.cast_apply (S : Spore) (a : t.Note) (h : Hornet.Family a β ρ)
    (f : Sheet β t.key ρ) (b) (θ) (x) :
    (S.cast a h f).slice b (θ, x) =
      S.play (h b θ) (Clocks.focus a (f.slice b) θ) (θ a, x) :=
  rfl

namespace Hornet

/-- Grammar interface. We shall also require stable clock dependency and
pointwise priming, separately.
-/
structure Open (a : t.Note) (h : Family a β ρ) (D : Set (MI σ)) (G : Gr t σ β ρ) : Prop where
  μ_lifts (b e) : Clock.LiftsSeq (fun κ (z : Clocks t.key × (ρ → K) × K4) =>
    (h (b, z.2.1) z.1).μ e κ z.2.2)
  fine {n f} : n ∈ D → G n f → (∀ b, Clocks.Only a (f b)) →
    ∀ b θ, (h b θ).plan.Fine (Clocks.focus a (f.slice b) θ)
  spore {n f} : n ∈ D → G n f → (∀ b, Clocks.Only a (f b)) →
    ∀ S : Spore, G n (S.cast a h f)

/-- Through the family: arming and clock dependency. -/
structure Awake (a : t.Note) (h : Family a β ρ) : Prop where
  armed (b θ) : (h b θ).Armed
  stable (b θ θ') : (∀ c, a < c → θ c = θ' c) → h b θ = h b θ'

namespace Awake

variable {h : Family a β ρ} (A : Awake a h)
include A

theorem update {c} (hc : c ≤ a) (b θ t) : h b (Function.update θ c t) = h b θ :=
  A.stable _ _ _ (fun _ h' => Function.update_of_ne (ne_of_gt (hc.trans_lt h')) ..)

theorem focus_cast (S : Spore) (f b θ) :
    Clocks.focus a ((S.cast a h f).slice b) θ =
      S.play (h b θ) (Clocks.focus a (f.slice b) θ) :=
  Clocks.focus_act (op := fun θ => S.play (h b θ))
    (fun _ _ => congrArg S.play (A.update le_rfl ..)) (f.slice b) θ

theorem cast_linear (S : Spore) : IsLinearMap KC (S.cast a h) where
  map_add f g := by
    funext b z
    have hp := A.armed (b, z.2.1) z.1
    exact congrFun ((hp.play_linear S).map_add
      (Clocks.focus a (f.slice (b, z.2.1)) z.1)
      (Clocks.focus a (g.slice (b, z.2.1)) z.1)) (z.1 a, z.2.2)
  map_smul k f := by
    funext b z
    have hp := A.armed (b, z.2.1) z.1
    exact congrFun ((hp.play_linear S).map_smul k
      (Clocks.focus a (f.slice (b, z.2.1)) z.1)) (z.1 a, z.2.2)

theorem cast_only [ClockTheory] (S : Spore) {f : Sheet β t.key ρ}
    (ho : ∀ b, Clocks.Only a (f b))
    (hf : ∀ b θ, (h b θ).plan.Fine (Clocks.focus a (f.slice b) θ)) :
    ∀ b, Clocks.Only a (S.cast a h f b) := by
  refine only_slice_iff.mp (fun b => Clocks.only_iff.mpr ⟨?_, fun θ => ?_⟩)
  · intro c hc
    have hl : c < a := hc
    exact ((only_slice_iff.mpr ho b).free c hc).act (op := fun θ => S.play (h b θ))
      hl.ne (fun _ _ => congrArg S.play (A.update hl.le ..))
  · have hp := A.armed b θ
    rw [A.focus_cast]
    exact hp.mean_play S (hf b θ)

end Awake

/-! ## Reactions and strict admission -/

/-- Extract an entry as a scalar sheet. -/
def portion (y : Cases β ρ → GM t.key) (i j : Fin 4) : Sheet β t.key ρ :=
  Sheet.gather (fun b z => y b z i j)

theorem portion_only {y : Cases β ρ → GM t.key} :
    (∀ i j b, Clocks.Only a (portion y i j b)) ↔ ∀ b, Clocks.Only a (y b) :=
  ⟨fun h b => Clocks.only_matrix.mpr fun i j => only_slice_iff.mpr (h i j) b,
    fun h i j => only_slice_iff.mp fun b => Clocks.only_matrix.mp (h b) i j⟩

def react (a : t.Note) (h : Family a β ρ) (o : Use) (y : Cases β ρ → GM t.key)
    (b : Cases β ρ) : GM t.key :=
  Clocks.act a (fun θ => ((h b θ).op o).play) (y b)

variable {h : Family a β ρ} (A : Awake a h)

include A in
theorem Awake.focus_react (o y b θ) :
    Clocks.focus a (react a h o y b) θ = ((h b θ).op o).play (Clocks.focus a (y b) θ) :=
  Clocks.focus_act (op := fun θ => ((h b θ).op o).play)
    (fun θ t => congrArg (fun H => (op H o).play) (A.update le_rfl b θ t)) (y b) θ

include A in
theorem Awake.react_entry (o y i j) :
    portion (react a h o y) i j =
      ∑ c, ∑ d, Spore.cast (.op o i j c d) a h (portion y c d) := by
  funext b z
  simp only [Finset.sum_apply]
  have hp := A.armed (b, z.2.1) z.1
  exact hp.op_entry o i j (Clocks.focus a (y (b, z.2.1)) z.1) (z.1 a, z.2.2)

variable {D : Set (MI σ)} {G : Gr t σ β ρ}

namespace Open

variable (B : Open a h D G) {n} (hn : n ∈ D)
variable {y : Cases β ρ → GM t.key} (hy : Logic.OK G.sliced n y) (ho : ∀ b, Clocks.Only a (y b))
include B hn hy ho

theorem fineM (b θ) : (h b θ).plan.FineM (Clocks.focus a (y b) θ) :=
  fun i j => B.fine hn (f := portion y i j) (hy i j) (portion_only.mpr ho i j) b θ

include A

theorem react_ok (hs : Hull.Stable (G n)) (o) :
    Logic.OK G.sliced n (react a h o y) := by
  intro i j
  change G n (portion (react a h o y) i j)
  rw [A.react_entry]
  exact hs.sum fun c _ => hs.sum fun d _ =>
    B.spore hn (hy c d) (portion_only.mpr ho c d) _

variable [ClockTheory]

theorem react_only (o) : ∀ b, Clocks.Only a (react a h o y b) := by
  refine portion_only.mp (fun i j b => ?_)
  rw [A.react_entry]
  simp only [Finset.sum_apply]
  refine Clocks.Only.sum fun c _ => Clocks.Only.sum fun d _ => ?_
  have hoo := portion_only.mpr ho c d
  exact A.cast_only _ hoo (B.fine hn (hy c d) hoo) b

theorem response [Axis.Theory] (hs : Hull.Stable (G n)) (o) :
    Logic.OK G.sliced n (react a h o y) ∧
    (∀ b, Clocks.Only a (react a h o y b)) ∧
    (∀ b θ, (h b θ).plan.zone.saneY (Clocks.focus a (react a h o y b) θ)) := by
  have h₁ := B.react_ok A hn hy ho hs o
  have h₂ := B.react_only A hn hy ho o
  refine ⟨h₁, h₂, fun b θ => ?_⟩
  have hi := B.fineM hn hy ho b θ
  have hr := B.fineM hn h₁ h₂ b θ
  rw [A.focus_react] at hr ⊢
  have hp := A.armed b θ
  cases o
  · exact hp.cal.C_sane hi hr
  · exact hp.cal.T_sane hi hr

end Open

/-! ## Vacuum closure on a line -/

/-- Seed requirements. -/
structure Stock (a : t.Note) (h : Family a β ρ)
    (D : Set (MI σ)) (G : Gr t σ β ρ) (m : Cases β ρ → Logic.Meter σ t.key) : Prop where
  zero : ∀ b, m b 0 = 0
  ok {n} : n ∈ D → Logic.OK G.sliced n (fun b => m b n)
  only {n} : n ∈ D → ∀ b, Clocks.Only a (m b n)
  sliced {n} : n ∈ D → ∀ b θ, (h b θ).plan.Sliced (Clocks.focus a (m b n) θ)

theorem stock_zero (hs : ∀ n ∈ D, Hull.Stable (G n)) :
    Stock a h D G (fun _ => 0) where
  zero _ := rfl
  ok hn _ _ := (hs _ hn).zero
  only _ _ := Clocks.Only.zero
  sliced _ _ _ := Plan.Sliced.zero

/-- Agreement of a line with the vacuum part of the hornet family. -/
structure Realized (a : t.Note) (h : Family a β ρ) (l : Line σ β ρ a) : Prop where
  ops (b θ) : (l.pilot b θ).ops = (h b θ).horn.ops
  saneF (b θ) : (l.pilot b θ).zone.saneF = (h b θ).plan.zone.saneF
  saneY (b θ) : (l.pilot b θ).zone.saneY = (h b θ).plan.zone.saneY
  strict (b θ) : (l.pilot b θ).strict = (h b θ).plan.FineM

variable {l : Line σ β ρ a} {H : Hall σ β ρ}

theorem Realized.toY (e : Realized a h l) (b y) :
    (l.zone b).saneY y ↔ ∀ θ, (h b θ).plan.zone.saneY (Clocks.focus a y θ) := by
  simp only [Line.zone, Zone.act, e.saneY]

include A in
theorem Open.tint (B : Open a h D G) :
    Focus.Tint D G a (fun b θ => (h b θ).toFocus) where
  stable b θ θ' e := congrArg toFocus (A.stable b θ θ' e)
  lifts := B.μ_lifts
  fine := B.fine
  paint hn hy ho e := B.spore hn hy ho (.μ e)

include A in
theorem Open.closure [Axis.Theory] [ClockTheory] (B : Open a h H.D G)
    (hs : ∀ n ∈ H.D, Hull.Stable (G n))
    (e : Realized a h l)
    (seed : ∀ m, l.takes m → Stock a h H.D G m) :
    l.Closure H G where
  sane hn hy ho b := by
    simp only [Line.zone, Line.strict, Zone.act, e.saneF, e.strict]
    have h := B.fineM hn hy ho b
    exact ⟨fun θ => Plan.fine_saneF (h θ), h⟩
  T hn hy ho := by
    simp only [Line.ops, e.ops]
    obtain ⟨hok, hoo, hsan⟩ := B.response A hn hy ho (hs _ hn) .T
    exact ⟨hok, hoo, fun b => (e.toY ..).mpr (hsan b)⟩
  C hn hy := by
    simp only [Line.ops, e.ops]
    obtain ⟨hok, hoo, hsan⟩ := B.response A hn hy.ok hy.only (hs _ hn) .C
    exact ⟨hok, hoo, fun b => (e.toY ..).mpr (hsan b)⟩
  lim hn hv hc hy ho b := by
    refine (e.toY ..).mpr fun θ =>
      Plan.sane_of_convs (fun k => (e.toY ..).mp ((hv k).sane b) θ)
        (B.fineM hn hy ho b θ) ?_
    exact fun p => (hc p).mono (fun _ h z => h b _)
  seed_zero ht := (seed _ ht).zero
  seed ht n hn :=
    let hm := seed _ ht
    ⟨hm.ok hn, hm.only hn, fun b => (e.toY ..).mpr fun θ =>
      ⟨B.fineM hn (hm.ok hn) (hm.only hn) b θ, hm.sliced hn b θ⟩⟩

end Hornet
end Pen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
