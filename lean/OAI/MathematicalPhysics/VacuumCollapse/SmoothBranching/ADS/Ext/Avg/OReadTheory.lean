module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OReadBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageSolver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Correctness of rendering optical averaging

Here we prove `ReadTheory`. The argument runs directly through the
construction (using sessions and tariffs from `SolverTheory`, and
common machinery with the vacuum renderer). It includes:

* the Fourier multiplier primitive;
* brackets, trace, series operations;
* update, using the guard guarantee from the session that allows us
  to invoke primitive rendering;
* the limit step, matched to a tariff;
* iterating along the stack.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg

set_option autoImplicit false

noncomputable section

open Ultra ZoomCalc

namespace Correct

variable [Zoom] {i : Type} [Finite i]

/-! ## The primitive -/

open Lucid Lucid.Scope in
theorem runs_device [Axis.RenderTheory] {S : Scope i} {Z Ω : Port}
    {scale : Hy ℝ} {w : ℝ}
    {R : Clock i → OH} {r : Hy (ClockR i → OHR)}
    {χ : OH} {χr : Hy OHR}
    {M : MatrixField} {Mr : Hy (Fin 4 → Fin 4 → OHR)}
    (hs : RenderCost.Scale scale w)
    (hw : ∀ k ∈ S.freq, CartInt k → Price (-w) k)
    (hr : ∀ ⦃k⦄ ⦃n : Hy (i → ℤ)⦄, Clock.LatticeReads k n →
      ModelsOn (R k) (r (Clock.freqR n)) Ω)
    (hχ : ModelsOn χ χr Ω)
    (hM : ∀ j l, ModelsOn (M j l) (Mr j l) Ω) :
    (device R χ M).Runs (S.guardOn Z Ω) Ω (deviceR scale r χr Mr) where
  χ := hχ
  M := hM
  J := by
    intro f g ha hm
    apply Clock.models_paintR hs
    · intro k hk hp z hz
      have good : S.Good Ω f := ha.good
      have ne : k ≠ 0 := fun h => hp (h ▸ Price.zero)
      have hn : k ∉ S.freq := fun h => hp (hw k h hk)
      change R k z * Clock.mode f k z = _
      rw [good.pass.vanish hz hk ne (.inl hn), mul_zero]
    · exact fun _ _ hk _ hz _ hx => (hr hk hz hx).mul (Clock.models_modeR hm hk.reads hz hx)

/-! ## Spatial derivatives

Here and in passing to brackets it suffices to track disc-holomorphy
in phase space, pointwise in shifts.
-/

def Spatial (v : ℝ) (Ω : Port) (f : OH) : Prop :=
  ∀ z ∈ Ω, Hol f (disc v z)

def Slices {Θ : Type} (v : ℝ) (Ω : Port) (f : Wave Θ) : Prop :=
  ∀ θ, Spatial v Ω (freeze f θ)

variable {Ω : Port} {v : ℝ}

theorem to_slices {Θ R : Type} [AddCommGroup Θ] [Prices Θ] [PriceGroup Θ]
    [Arcs Θ] [Reps Θ R] {f : Wave Θ} (h : Well v (over Ω) f) :
    Slices v Ω f := by
  intro θ z hz
  exact (h.hol (θ, z) hz).comp ((Hol.const θ).pair .id) (by
    intro x hx; rw [disc_prod]; exact ⟨mem_disc_self, hx⟩)

theorem reads_basis (j : Fin 4) :
    Reads (Pi.single j 1 : Fin 4 → K) (Pi.single j 1) := by
  intro l
  by_cases h : l = j
  · subst l
    simp only [Pi.single_eq_same]
    exact Reads.one
  · simp only [Pi.single_eq_of_ne h]
    exact Reads.zero

variable {s : Hy ℝ}

section Derivatives

variable [TransferTheory] [FilterTheory]

variable (hs : RenderCost.Scale s v) (hw : Wide v Ω)
include hs hw

theorem models_dp (j : Fin 4) {f : OH} {f' : Hy OHR} (hf : ModelsOn f f' Ω)
    (sf : Spatial v Ω f) :
    ModelsOn (fun z => OpticK.dp f z j)
      (fun x => Render.difZ s f' x (0, Pi.single j 1)) Ω :=
  fun z hz _ hx => hs.reads_difZ (hf.mono (hw z hz)) (sf z hz) hx (.pair .zero (reads_basis j))

theorem models_dx (j : Fin 4) {f : OH} {f' : Hy OHR} (hf : ModelsOn f f' Ω)
    (sf : Spatial v Ω f) :
    ModelsOn (fun z => OpticK.dx f z j)
      (fun x => Render.difZ s f' x (Pi.single j 1, 0)) Ω :=
  fun z hz _ hx => hs.reads_difZ (hf.mono (hw z hz)) (sf z hz) hx (.pair (reads_basis j) .zero)

omit [Finite i] in
theorem models_br {f g : OP i} {f' g' : Hy (OPR i)}
    (hf : ModelsOn f f' (over Ω)) (hg : ModelsOn g g' (over Ω))
    (sf : Slices v Ω f) (sg : Slices v Ω g) :
    ModelsOn (br f g) (brR s f' g') (over Ω) := by
  intro z hz x hx
  simp only [br, brR, OpticK.brC]
  refine Reads.sum fun j _ => ?_
  have mf := hf.freeze hx.fst
  have mg := hg.freeze hx.fst
  exact ((models_dp hs hw j mf (sf _) hz hx.snd).mul
    (models_dx hs hw j mg (sg _) hz hx.snd)).sub
    ((models_dx hs hw j mf (sf _) hz hx.snd).mul
      (models_dp hs hw j mg (sg _) hz hx.snd))

theorem models_trace [ArcTheory] {M : Fin 4 → Fin 4 → OH} {M' : Hy (Fin 4 → Fin 4 → OHR)}
    {f : OH} {f' : Hy OHR} (hm : ∀ j l, ModelsOn (M j l) (M' j l) Ω)
    (hf : ModelsOn f f' Ω) (sf : Spatial v Ω f) :
    ModelsOn (trace M f) (traceR M' s f') Ω := by
  intro z hz x hx
  refine ((Reads.ofNat 8).inv (by norm_num)).mul (Reads.sum fun j _ =>
    Reads.sum fun l _ => (hm j l hz hx).mul ?_)
  exact models_dp hs hw j (models_dp hs hw l hf sf) (fun y hy =>
    (sf y hy).hol_difZ_const (.disc _ _) _) hz hx

end Derivatives

/-! ## Formal operations -/

variable {σ : Type} {D : Set (MI σ)}
open Series (RendersOn)

section

variable {f : Series σ (OP i)} {f' : Hy (Series σ (OPR i))}

theorem reads_mean [RenderIntegrationTheory] (hf : RendersOn D f f' (over Ω)) :
    RendersOn D (meanS f) (meanSR f') Ω :=
  fun _ hn => (hf hn).clock_meanR

theorem reads_osc [RenderIntegrationTheory] (hf : RendersOn D f f' (over Ω)) :
    RendersOn D (oscS f) (oscSR f') (over Ω) :=
  fun _ hn => (hf hn).oscR

omit [Finite i] in
theorem reads_inert {g : Series σ OH} {g' : Hy (Series σ OHR)} (hg : RendersOn D g g' Ω) :
    RendersOn D (g.map inert : Series σ (OP i)) (g'.map inert) (over Ω) :=
  fun _ hn => (hg hn).inert

omit [Finite i] in
theorem reads_gate {χ : OH} {χ' : Hy OHR} (hχ : ModelsOn χ χ' Ω)
    (hf : RendersOn D f f' (over Ω)) :
    RendersOn D (f.map (inert χ * ·)) (f'.map (inert χ' * ·)) (over Ω) :=
  fun _ hn _ hz _ hx => (hχ hz hx.snd).mul (hf hn hz hx)

omit [Finite i] in
theorem reads_br [TransferTheory] [FilterTheory] [Finite σ]
    (hs : RenderCost.Scale s v) (hw : Wide v Ω) (hd : MI.Down D)
    {g : Series σ (OP i)} {g' : Hy (Series σ (OPR i))}
    (hf : RendersOn D f f' (over Ω)) (hg : RendersOn D g g' (over Ω))
    (sf : ∀ n ∈ D, Slices v Ω (f n)) (sg : ∀ n ∈ D, Slices v Ω (g n)) :
    RendersOn D (brS f g) (brSR s f' g') (over Ω) := by
  intro n hn z hz x hx
  simp only [brS, brSR, Finset.sum_apply]
  refine Reads.sum fun e he => ?_
  have ha := hd.mem hn (MI.fst_le he)
  have hb := hd.mem hn (MI.snd_le he)
  exact models_br hs hw (hf ha) (hg hb) (sf _ ha) (sg _ hb) hz hx

end

/-! ## Picard iteration -/

variable [Finite σ] {d : Device i} {B : Guard i} {r : Hy (DeviceR i)}
variable {H : Series σ (OP i)} {h : Hy (Series σ (OPR i))}
variable {D₀ : Set (MI σ)} {ε : ℝ} {Q : OH}

/-- Hypotheses going into a turn. The only regularity extra to the
session is for the mean; in the framed setting it comes free (by
grammar), avoiding need to appeal to holomorphy of integrals here. -/
structure Ready (D D₀ : Set (MI σ)) (Ω : Port) (d : Device i) (B : Guard i)
    (v ε : ℝ) (Q : OH) (H : Series σ (OP i))
    (s : Hy ℝ) (r : Hy (DeviceR i)) (h : Hy (Series σ (OPR i))) : Prop where
  sol : d.Session D₀ Ω v ε B Q H
  scale : RenderCost.Scale s v
  runs : d.Runs B Ω r
  down : MI.Down D
  sub : D ⊆ D₀
  spatial : ∀ n ∈ D, Spatial v Ω (meanS H n)
  input : RendersOn D H h (over Ω)

namespace Ready

variable (a : Ready D D₀ Ω d B v ε Q H s r h)
variable {G : ℕ → Series σ (OP i)} {g : Hy (ℕ → Series σ (OPR i))}
variable (valid : d.Valid D₀ Ω v B H G)
variable (hg : ∀ ℓ, RendersOn D (G ℓ) (g ℓ) (over Ω))

include a

theorem osc_slices (n) (hn : n ∈ D) : Slices v Ω (oscS H n) :=
  fun θ z hz => (to_slices (a.sol.well n (a.sub hn)) θ z hz).sub (a.spatial n hn z hz)

include valid

theorem gen_slices (ℓ) (n) (hn : n ∈ D) : Slices v Ω (G ℓ n) :=
  to_slices (valid.wellG ℓ n (a.sub hn))

theorem gain_spatial (n) (hn : n ∈ D) : Spatial v Ω (gain H G n) := by
  intro z hz
  change Hol (fun x => gain H G n x) _
  simp only [gain, Finset.sum_apply]
  exact .sum (fun ℓ _ => (valid.well_flux ℓ n (a.sub hn)).hol z hz)

variable [RenderIntegrationTheory] [TransferTheory] [FilterTheory]
include hg

/-- The bracket built from the oscillatory input and a difference;
it enters both flux and fault. -/
theorem reads_inner (ℓ) :
    RendersOn D (brS (oscS H) (diff G ℓ)) (brSR s (oscSR h) (diff g ℓ)) (over Ω) := by
  refine reads_br a.scale a.sol.wide a.down (reads_osc a.input) ?_ a.osc_slices ?_
  · cases ℓ with
    | zero => exact hg _
    | succ _ => exact (hg _).sub (hg _)
  · cases ℓ with
    | zero => exact a.gen_slices valid _
    | succ _ =>
      intro n hn θ z hz
      exact (a.gen_slices valid _ n hn θ z hz).sub (a.gen_slices valid _ n hn θ z hz)

theorem reads_flux (ℓ) :
    RendersOn D (flux H G ℓ) (fluxR s h g ℓ) Ω := by
  intro n hn z hz x hx
  have inv : Reads ((ℓ : KC) + 1)⁻¹ ((ℓ : ℂ) + 1)⁻¹ :=
    ((Reads.natCast ℓ).add .one).inv (Nat.cast_add_one_ne_zero ℓ)
  exact inv.smul (reads_mean (a.reads_inner valid hg ℓ) hn hz hx)

theorem reads_gain :
    RendersOn D (gain H G) (gainR s h g) Ω := by
  intro n hn z hz x hx
  simp only [gain, gainR, Finset.sum_apply]
  exact Reads.sum (fun ℓ _ => a.reads_flux valid hg ℓ hn hz hx)

theorem reads_fault (ℓ) :
    RendersOn D (d.fault H G ℓ) (r.fault s h g ℓ) (over Ω) := by
  unfold Device.fault DeviceR.fault
  refine .add (.add ?_ (.sum fun j _ => ?_)) (reads_gate a.runs.χ (.add ?_ ?_))
  · exact reads_br a.scale a.sol.wide a.down (reads_inert (reads_mean a.input)) (hg _)
      (fun n hn _ => a.spatial n hn) (a.gen_slices valid ℓ)
  · exact reads_br a.scale a.sol.wide a.down (reads_inert (a.reads_flux valid hg j)) (hg _)
      (fun n hn _ => (valid.well_flux j n (a.sub hn)).hol) (a.gen_slices valid _)
  · by_cases hℓ : ℓ = 0
    · simp only [ite_eq_left hℓ]
      exact reads_osc a.input
    · simp only [ite_eq_right hℓ]
      exact .zero
  · exact reads_osc (a.reads_inner valid hg ℓ)

theorem reads_update (ℓ) :
    RendersOn D (d.update H G ℓ) (r.update s h g ℓ) (over Ω) :=
  .sub (hg ℓ) (fun n hn =>
    a.runs.J (valid.admit_fault ℓ n (a.sub hn)) (a.reads_fault valid hg ℓ hn))

theorem reads_result [ArcTheory] : RendersOn D (d.result H G) (r.result s h g) Ω := by
  have b := a.reads_gain valid hg
  unfold Device.result DeviceR.result
  refine .mul (.sub .one ?_) (.add (reads_mean a.input) b) a.down
  exact fun n hn => models_trace a.scale a.sol.wide a.runs.M (b hn) (a.gain_spatial valid n hn)

omit valid hg

/-- Rendering a finite number of Picard iterations. -/
theorem reads_trial (k : ℕ) :
    ∀ ℓ, RendersOn D (d.trial H k ℓ) (r.trial s h k ℓ) (over Ω) := by
  induction k with
  | zero =>
    simp only [Device.trial_zero, DeviceR.trial_zero]
    exact fun _ => .zero
  | succ k ih =>
    simp only [Device.trial_succ, DeviceR.trial_succ]
    exact a.reads_update (a.sol.trial k) ih

end Ready

/-! ## Passing to the limit

Use a linear tariff with a large negative slope. With the chosen
constants the generator starting prices of `Paid.rate` are at least
`-budget * w` where budget is the parameter used in `DeviceR.gen`.
-/

def tariff (D : Set (MI σ)) (w : ℝ) : PayScale σ where
  degrees := D
  fee n := (10^6 - n.size * 10^9) * w
  reserve := 10^6 * w
  w := w

variable {w : ℝ}

omit [Zoom] in
theorem tariff_fits (hd : MI.Down D) (hd' : D ⊆ D₀) (hw : v ≤ w) (hw' : 0 ≤ w) :
    (tariff D w).Fits D₀ v where
  down := hd
  subset := hd'
  cost := hw
  reserve := mul_le_mul_of_nonneg_right (by norm_num) hw'
  split := by
    intros
    simp only [tariff, MI.size_add, Nat.cast_add]
    apply le_of_eq
    ring

omit [Zoom] in
theorem budget_le (hw : 0 ≤ w) (n : MI σ) (x : ℝ) :
    x - ((10^10 * n.size : ℕ) : ℝ) * w ≤ (tariff D w).fee n - 100 * w + x := by
  simp only [tariff]
  push_cast
  have h : 0 ≤ (n.size : ℝ) * w := mul_nonneg (Nat.cast_nonneg _) hw
  linarith only [h, hw]

variable [RenderIntegrationTheory] [TransferTheory] [FilterTheory] [ArcTheory]

theorem Ready.reads_turn {c : Hy RenderCost}
    (a : Ready D D₀ Ω d B v ε Q H c.scale r h)
    (hc : RenderCost.Clean c w ε) (hw : 0 ≤ w) (hp : d.Paid Ω (tariff D w) ε H) :
    RendersOn D (d.turn H) (r.turn c h) Ω := by
  simp only [Device.turn_eq, DeviceR.turn_eq]
  refine a.reads_result a.sol.gen ?_
  intro ℓ n hn
  refine hc.limit_models (budget := 10^10 * n.size) (fun k => a.reads_trial k ℓ hn) ?_
  intro k z hz
  by_cases hzero : n = 0
  · subst n
    have tail : (0 : MI σ).size ≤ ℓ := by simp
    rw [(a.sol.trial k).tailG ℓ 0 (a.sub hn) tail hz, a.sol.gen.tailG ℓ 0 (a.sub hn) tail hz,
      sub_self]
    exact Price.zero
  · exact (hp.rate k ℓ n hn hzero z hz).mono (budget_le hw n _)

end Correct

/-! ## Along the stack -/

namespace Correct

open Series (RendersOn)

variable {α : Type} [LinearOrder α] [Finite α] {ι : α → Type} [∀ a, Finite (ι a)]
variable {σ : Type} [Finite σ]

theorem cutR_empty (r : RigR ι) (c : RenderCost) (h : Series σ (GOR ι)) :
    r.cut c h ∅ = h := by
  rw [RigR.cut, Clocks.fold_empty]

theorem cutR_step (r : RigR ι) (c : RenderCost) (h : Series σ (GOR ι)) (a : α) :
    r.cut c h (Set.Iic a) = r.step c a (r.cut c h (Set.Iio a)) := by
  rw [RigR.cut, RigR.cut, Clocks.fold_Iic]

variable [Zoom] {β : Type} {A : Frame β σ (Clocks ι)}
variable {L : β → Rig ι} {B : β → Guards ι} {Q : β → OH} {H : β → Series σ (GO ι)}

/-- The mean at the axis has the expected holomorphy by grammatical closure. -/
theorem mean_spatial (armed : A.Armed L B Q) (av : A.Averaged L B Q H)
    (b : β) (a : α) (θ : Clocks ι) (n : MI σ) (hn : n ∈ A.degrees) :
    Spatial A.w (A.Ω b) (meanS ((L b).input (H b) a θ) n) := by
  have low := isLowerSet_Iio a
  have ok := (armed.axis a).mean hn ((av.cut low).ok n hn) (fun b => av.free low b n)
  exact to_slices (armed.master.well hn ok b) θ

variable [SolverTheory] [ArcTheory] [RenderIntegrationTheory] [TransferTheory] [FilterTheory]

theorem renders_cut {b : β} {w : ℝ} {D : Set (MI σ)}
    {r : Hy (RigR ι)} {c : Hy RenderCost} {h : Hy (Series σ (GOR ι))} {s : Set α}
    (armed : A.Armed L B Q) (start : A.Start Q H)
    (hw : A.w ≤ w) (hc : RenderCost.Clean c w A.ε)
    (runs : (L b).Runs (B b) (A.Ω b) r)
    (hd : MI.Down D) (sub : D ⊆ A.degrees)
    (pays : (tariff D w).Pays (over (A.Ω b)) (H b))
    (hr : RendersOn D (H b) h (over (A.Ω b))) (low : IsLowerSet s) :
    RendersOn D ((L b).cut (H b) s) (r.cut c h s) (over (A.Ω b)) := by
  have av := armed.average start
  have pos := armed.master.ε_pos.le.trans (armed.master.ε_le.trans hw)
  have paid := av.pay b (tariff_fits hd sub hw pos) pays
  induction s, low using Clocks.cutInduction with
  | empty => simpa only [Rig.cut_empty, cutR_empty] using hr
  | step a ih =>
    simp only [Rig.cut_Iic, cutR_step]
    intro n hn z hz x hx
    have rd : Ready D A.degrees (A.Ω b) ((L b).dev a z.1) (B b a z.1) A.w A.ε (Q b)
        ((L b).input (H b) a z.1) c.scale (r.dev a x.1)
        (focusSR a (r.cut c h (Set.Iio a)) x.1) :=
      ⟨av.session b a z.1, hc.scale.mono hw, runs a hx.fst, hd, sub,
        fun m hm => mean_spatial armed av b a z.1 m (sub hm),
        fun _ hm => (ih hm).focusR a hx.fst⟩
    exact rd.reads_turn hc pos (paid a z.1) hn hz hx.snd

end Correct

public section

theorem makeReadTheory [SolverTheory] [ArcTheory] [RenderIntegrationTheory]
    [TransferTheory] [FilterTheory] [Axis.RenderTheory] : ReadTheory where
  renders_cut := Correct.renders_cut
  runs_device := Correct.runs_device

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Avg.makeReadTheory

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg
