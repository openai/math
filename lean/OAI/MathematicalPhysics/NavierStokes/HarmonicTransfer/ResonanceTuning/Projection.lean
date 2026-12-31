module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wave
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Time.Division
import OAI.Analysis.AsymptoticField.Ultrametric


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ResonanceTuning

open Analysis.AsymptoticField Binding Time Filter
open scoped FastPack

/-! ## Selected-mode channels -/

section
variable [Capacity]

/-- The two-sector channel indices (positive temporal generator only,
negative side handled by reality). -/
structure Slot where
  i : trios.Idx
  n : ℤ
  spin : trios.Spin i
  angle : |n| = |trios.m i.1|

namespace Slot

def make (p : trios.Yoke × Bool) : Slot where
  i := p.1.val
  n := if p.2 then trios.m p.1.val.1 else -trios.m p.1.val.1
  spin := p.1.property
  angle := by split; rfl; exact abs_neg _

instance : Fintype Slot := by
  classical
  -- Hide the exact enumeration, as unfolding it in defeq is expensive.
  refine Classical.choice ⟨Fintype.ofSurjective make ?_⟩
  rintro ⟨i, n, hi, hn⟩
  rcases abs_eq_abs.mp hn with rfl | rfl
  · exact ⟨(⟨i, hi⟩, true), rfl⟩
  · exact ⟨(⟨i, hi⟩, false), rfl⟩

def base (a : Slot) : BL := (trios.line a.i, a.n)

/-- A positive-side selected label. -/
def key (p : Slot × ℚ) : Label := (p.1.base, p.2)

lemma key_eq (a : Slot) (s) : key (a, s) = trios.atLabel a.i a.n s := rfl

lemma selected (p) : trios.Selected (key p) :=
  (trios.selected_at ..).mpr ⟨p.1.spin, p.1.angle⟩

lemma base_injective : Function.Injective base := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
  simp only [base, Prod.mk.injEq, trios.line_injective.eq_iff] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

lemma base_ne_neg (a b : Slot) : a.base ≠ -b.base :=
  fun e => trios.line_ne_neg _ _ (congrArg Prod.fst e)

end Slot
end

variable [Scale]

section

/-- Collect one shift family. -/
def gather (j : BL) : Skt →L[𝓒] Pack ℚ (TrigonometricField slab) :=
  LinearMap.mkContinuous
    { toFun p := ⟨fun s => p (j, s), p.tendsto.comp
        (show Tendsto (Prod.mk j) cofinite cofinite from
          (Prod.mk_right_injective _).tendsto_cofinite)⟩
      map_add' _ _ := Pack.ext fun _ => rfl
      map_smul' _ _ := Pack.ext fun _ => rfl }
    1 (fun p => Pack.norm_le (fun s => (p.norm_apply_le (j, s)).trans (one_mul _).symm.le))

open Classical

/-- Extend by zero. -/
def pad (j : BL) : Pack ℚ (TrigonometricField slab) →L[𝓒] Skt :=
  (Pack.totalL 𝓒).comp (Pack.diag (fun s => Pack.singleL 𝓒 (j, s))
    zero_le_one (fun _ _ => by rw [Pack.singleL_apply, Pack.norm_single, one_mul]))

lemma pad_apply (j) (p) (l) : pad j p l = if l.1 = j then p l.2 else 0 := by
  rw [pad, ContinuousLinearMap.comp_apply, Pack.totalL_apply, Pack.total,
    Pack.tsum_apply, tsum_eq_single l.2]
  · rw [Pack.diag_apply, Pack.singleL_apply, Pack.single_apply]
    simp [Prod.ext_iff, eq_comm]
  · intro s hs
    rw [Pack.diag_apply, Pack.singleL_apply, Pack.single_of_ne]
    exact ne_of_apply_ne Prod.snd hs.symm
  · exact Pack.summable _

variable [Capacity]

/-- Route a table of positive-side selected coefficients. -/
def route (table : Slot → Pack ℚ (TrigonometricField slab)) : Skt :=
  Rectification.both (∑ a : Slot, pad a.base (table a))

variable (table : Slot → Pack ℚ (TrigonometricField slab))

lemma route_foot : Foot Slot.key (route table) := by
  apply foot_both
  intro l hl
  rw [Pack.sum_apply]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  rw [pad_apply, ite_eq_right]
  exact fun h => hl (a, l.2) (Prod.ext h rfl)

lemma route_at (a : Slot) (s : ℚ) : route table (Slot.key (a, s)) = table a s := by
  unfold route
  rw [both_eq]
  · rw [Pack.sum_apply, Finset.sum_eq_single a]
    · simp only [pad_apply, Slot.key, ite_eq_left]
    · intro b _ h
      rw [pad_apply, ite_eq_right]; exact fun e => h (Slot.base_injective e.symm)
    · simp
  · rw [Pack.sum_apply]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [pad_apply, ite_eq_right]
    exact (b.base_ne_neg a).symm

lemma selected_off {p : Skt} (hp : Foot Slot.key p) {l}
    (h : ¬trios.Selected l) : p l = 0 := by
  apply hp.off
  intro k
  constructor <;> rintro rfl
  · exact h (Slot.selected k)
  · exact h (Slot.selected k).neg

lemma vanish_shift {p : Skt} (hp : Foot Slot.key p)
    (h : ∀ a : Slot, ∑' s, p (Slot.key (a, s)) = 0) (j : BL) :
    ∑' s, p (j, s) = 0 := by
  by_cases hb : ∃ a : Slot, j = a.base ∨ j = -a.base
  · obtain ⟨a, rfl | rfl⟩ := hb
    · exact h a
    · rw [← (Equiv.neg ℚ).tsum_eq]
      change ∑' s, p (-(Slot.key (a, s))) = 0
      simp_rw [mirror hp.real]
      rw [← tsum_star, h a, star_zero]
  · push Not at hb
    refine (tsum_congr (g := fun _ => 0) (fun s => hp.off ?_)).trans tsum_zero
    exact fun ⟨a, _⟩ => ⟨fun e => (hb a).1 (congrArg Prod.fst e),
      fun e => (hb a).2 (congrArg Prod.fst e)⟩

end

/-!
## Emitting at selected frequencies

In A.9 both the designed resonant waves and the gauge projection can
use the same profiles (`g` here). We encode a packet of such waves by
a table of its selected-channel emission coefficients, in pressure
units. In narrow class they must vanish except on assigned slots.
-/

section

lemma retune {w : Width} {i j : Label} {u : TrigonometricField slab}
    (h : Pulse w (demod i u)) (e : Label.tl i = Label.tl j)
    (off : w = .narrow → j ≠ i → u = 0) : Pulse w (demod j u) := by
  cases w with
  | wide => exact h.recenter e
  | narrow =>
    by_cases he : j = i
    · exact he ▸ h
    · rw [off rfl he, map_zero]
      exact .zero

lemma time_value {t} (ht : t ∈ timeTile.dom) (z : 𝓡) (a : TrigonometricField timeTile) :
    (TrigonometricField.fst a : TrigonometricField slab) (t, z) = a t := by
  have h : (t, z) ∈ slab.dom := ⟨ht, trivial⟩
  exact TrigonometricField.fst_apply a h

variable [Capacity]

/-- Time coefficients in each channel, including all shifts. -/
abbrev Table := Slot → Pack ℚ (TrigonometricField timeTile)

/-- Admissible coefficients. The pressure bound `m` carries an extra
factor of the startup `alpha` (these lines are all charged). -/
structure Voices (w : Width) (m : ℝ) (c : Table) : Prop where
  nonneg : 0 ≤ m
  charged : ∀ a s, Charged w m (c a s)
  narrow : w = .narrow → ∀ a s, Slot.key (a, s) ≠ trios.primary a.i → c a s = 0

variable [Binding.Data]

/-- Selected frequency note with a given emission coefficient. -/
def tone (i : trios.Idx) : TrigonometricField timeTile →L[𝓒] TrigonometricField slab :=
  (demod (-(trios.primary i))).comp
    (((ContinuousLinearMap.mul 𝓒 _).flip (g i)).comp TrigonometricField.fst)

lemma tone_eq (i) (a) : tone i a = demod (-(trios.primary i)) (TrigonometricField.fst a * g i) := rfl

/-- Pick out its coefficient again. -/
def readout (i : trios.Idx) : TrigonometricField slab →L[𝓒] TrigonometricField timeTile :=
  (ν i).comp (demod (trios.primary i))

lemma readout_eq (i) (u) : readout i u = ν i (demod (trios.primary i) u) := rfl

/-- Emit the given amplitudes in the bound profiles. -/
def sing (c : Table) : Skt :=
  route (fun a => Pack.map (tone a.i) (c a))

variable {w : Width} {i : trios.Idx} {t : 𝓡}

lemma foot_sing (c : Table) : Foot Slot.key (sing c) :=
  route_foot _

lemma sing_key (c : Table) (a : Slot) (s) :
    sing c (Slot.key (a, s)) = tone a.i (c a s) := by
  rw [sing, route_at, Pack.map_apply]

lemma rig_sing {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {s : Set E} {f : E → Table} (h : ∀ a, RigOn (fun x => f x a) s) :
    RigOn (fun x => sing (f x)) s := by
  have hq : RigOn (fun x => ∑ a : Slot, pad a.base (Pack.map (tone a.i) (f x a))) s :=
    RigOn.sum _ (fun a _ => ((h a).cmap (Pack.map (tone a.i))).cmap (pad a.base))
  unfold sing route Rectification.both
  exact hq.add hq.star

variable [Binding.Law]

lemma readout_tone (hi : trios.Spin i) (a) : readout i (tone i a) = a := by
  rw [readout_eq, tone_eq, demod_neg', (Law.wave hi).ν_time_mul, (Law.wave hi).ν_g, mul_one]

lemma push_tone (hi : trios.Spin i) (a) :
    push (trios.primary i) (tone i a) =
      trios.diag i • jump •
      demod (-(trios.primary i)) (TrigonometricField.fst a * θ i) := by
  rw [tone_eq, demod_mul_right, Law.moves_push.time_mul,
    (Law.wave hi).push_g, mul_smul_comm, mul_smul_comm, demod_mul_right]
  rfl

lemma norm_tone (hi : trios.Spin i) (a) (ht : t ∈ timeTile.dom) (z) :
    ‖tone i a (t, z)‖ ≤ ‖a t‖ := by
  rw [tone_eq, norm_demod_apply, TrigonometricField.mul_apply, time_value ht]
  exact um_mul_right le_rfl ((TrigonometricField.norm_apply_le ..).trans (Law.wave hi).bound_g)

lemma norm_push_tone (hi : trios.Spin i) (a) (ht : t ∈ timeTile.dom) (z) :
    ‖push (trios.primary i) (tone i a) (t, z)‖ ≤ ‖jump‖ * ‖a t‖ := by
  rw [push_tone hi, TrigonometricField.smul_apply, TrigonometricField.smul_apply, norm_smul,
    trios.norm_diag, one_mul, norm_smul, norm_demod_apply, TrigonometricField.mul_apply,
    time_value ht]
  exact mul_le_mul_of_nonneg_left
    (um_mul_right le_rfl ((TrigonometricField.norm_apply_le ..).trans (Law.wave hi).bound_θ))
      (norm_nonneg _)

lemma short_sing (c : Table) (ht : t ∈ timeTile.dom) {z : 𝓡} (hz : ‖X‖ < ‖z‖) :
    ∀ l, sing c l (t, z) = 0 := by
  refine (foot_sing c).at_zero (fun ⟨a, s⟩ => ?_)
  rw [sing_key c a s, tone_eq, demod_eq_zero, TrigonometricField.mul_apply,
    (Law.wave a.spin).g_short ht hz, mul_zero]

namespace Voices

variable {m : ℝ} {c : Table} (h : Voices w m c)
include h

lemma beam : Beam w (sing c) := by
  refine (foot_sing c).beam (fun p => (Slot.selected p).critical.active.isK) ?_ ?_
  · rintro ⟨a, s⟩
    rw [sing_key c a s]
    have main : Pulse w (demod (trios.primary a.i) (tone a.i (c a s))) := by
      rw [tone_eq, demod_neg']
      exact ((Law.wave a.spin).pulse_g.widen w).mul_time (h.charged a s).rate
    refine retune main rfl (fun hw he => ?_)
    rw [h.narrow hw a s he, map_zero]
  · rintro ⟨a, s⟩ t ht he z
    rw [sing_key c a s, ← norm_le_zero_iff]
    refine (norm_tone a.spin _ ht _).trans (((h.charged _ _).bound _ ht).trans ?_)
    rw [alpha_wait ht he, norm_zero, mul_zero]

omit [Binding.Data] [Binding.Law] in
private lemma paid {t} (ht : t ∈ timeTile.dom) (a s l) :
    ‖c a s t‖ ≤ (rampWeight t).eval l * m := by
  refine ((h.charged _ _).bound _ ht).trans ?_
  rw [norm_alpha_eq ht, mul_comm]
  exact mul_le_mul_of_nonneg_right (Wt.le_eval ..) h.nonneg

lemma fee : Fee (sing c) m := by
  refine (foot_sing c).fee h.nonneg ?_
  rintro ⟨a, s⟩ t ht z
  rw [sing_key c a s]
  exact (norm_tone a.spin _ ht _).trans (h.paid ht ..)

variable [Frozen.Data] [Frozen.Moves] [Binding.Inverse]

omit [Frozen.Moves] in
private lemma disp_key (a : Slot) (s : ℚ) :
    Frozen.disp (sing c) (Slot.key (a, s)) = push (trios.primary a.i) (tone a.i (c a s)) := by
  have e : push (Slot.key (a, s)) = push (trios.primary a.i) :=
    Law.moves_push.same rfl a.angle
  rw [h.beam.disp_coeff, e, sing_key]

lemma fee_disp : Fee (Frozen.disp (sing c)) (‖jump‖ * m) := by
  refine ((foot_sing c).dispersed h.beam).fee (mul_nonneg (norm_nonneg _) h.nonneg) ?_
  rintro ⟨a, s⟩ t ht z
  rw [h.disp_key, mul_left_comm _ ‖jump‖]
  exact (norm_push_tone a.spin _ ht _).trans
    (mul_le_mul_of_nonneg_left (h.paid ht ..) (norm_nonneg _))

/-- Cancellation after summing in shift. The actual dispersion of any gauge
correction thus vanishes after collapsing. -/
lemma shift_disp (h0 : ∀ a, (c a).total = 0) (j : BL) :
    ∑' s, Frozen.disp (sing c) (j, s) = 0 := by
  refine vanish_shift ((foot_sing c).dispersed h.beam) (fun a => ?_) j
  let L := (push (trios.primary a.i)).comp (tone a.i)
  have f (s) : Frozen.disp (sing c) (Slot.key (a, s)) = L (c a s) := h.disp_key ..
  rw [tsum_congr f, ← L.map_tsum (c a).summable, ← Pack.total, h0, map_zero]

end Voices
end


/-- Keep the off-center entries, but subtract the total in slot 0. -/
def spill : Pack ℚ (TrigonometricField timeTile) →L[𝓒] Pack ℚ (TrigonometricField timeTile) :=
  ContinuousLinearMap.id _ _ - (Pack.singleL 𝓒 0).comp (Pack.totalL 𝓒)

lemma spill_nonzero (v : Pack ℚ (TrigonometricField timeTile))
    {s} (hs : s ≠ 0) : spill v s = v s := by
  change v s - Pack.single 0 v.total s = v s
  rw [Pack.single_apply, ite_eq_right (Ne.symm hs), sub_zero]

lemma spill_total (v : Pack ℚ (TrigonometricField timeTile)) : (spill v).total = 0 := by
  change Pack.totalL 𝓒 (v - Pack.single 0 v.total) = 0
  rw [map_sub]
  change v.total - (Pack.single 0 v.total : Pack ℚ (TrigonometricField timeTile)).total = 0
  rw [Pack.total_single, sub_self]

lemma spill_zero {v : Pack ℚ (TrigonometricField timeTile)}
    (h : ∀ s, s ≠ 0 → v s = 0) : spill v = 0 := by
  have e : v = Pack.single 0 (v 0) := by
    refine Pack.ext (fun s => ?_)
    rw [Pack.single_apply]
    split
    · rw [‹(0 : ℚ) = s›]
    · exact h _ (Ne.symm ‹_›)
  change v - Pack.single 0 v.total = 0
  rw [e, Pack.total_single, sub_self]

variable {w : Width} {r : ℝ}

lemma spill_charged {v : Pack ℚ (TrigonometricField timeTile)} (h : ∀ s, Charged w r (v s)) (s) :
    Charged w r (spill v s) := by
  by_cases hs : s = 0
  swap
  · rw [spill_nonzero v hs]
    exact h _
  subst s
  change Charged _ _ (v 0 - (Pack.single 0 v.total : Pack ℚ (TrigonometricField timeTile)) 0)
  rw [Pack.single_apply, ite_eq_left rfl]
  have disk := Charged.disk w (h 0).nonneg
  have sum : HasSum v v.total := v.summable.hasSum
  exact disk.sub (h 0) ((Charged.closed w r).mem_of_tendsto sum
    (Eventually.of_forall fun _ => disk.sum (fun i _ => h i)))

variable [Capacity] [Binding.Data]

/-- Moment table of an arbitrary K pressure on the selected modes,
including shifts; in pressure units. -/
def sampleL (a : Slot) : Skt →L[𝓒] Pack ℚ (TrigonometricField timeTile) :=
  (Pack.map (readout a.i)).comp (gather a.base)

/-- Read all selected moments. -/
def sample (p : Skt) : Table := fun a => sampleL a p

lemma sample_apply (p : Skt) (a : Slot) (s) :
    sample p a s = readout a.i (p (Slot.key (a, s))) := rfl

def spillover (p : Skt) : Table :=
  fun a => spill (sample p a)

/-- Gauge emission with zero total over shifts. -/
def gauge (p : Skt) : Skt :=
  sing (spillover p)

/-- The gauge projection. -/
def project (p : Skt) : Skt := p - gauge p

/-- Projected packet condition. -/
def Tunable (p : Skt) : Prop := ∀ a s, s ≠ 0 → sample p a s = 0

lemma rig_project {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {f : E → Skt} {s : Set E} (hf : RigOn f s) :
    RigOn (fun x => project (f x)) s := by
  unfold project gauge
  exact hf.sub (rig_sing (fun a => (hf.cmap (sampleL a)).cmap spill))

lemma spillover_total (p : Skt) (a) : (spillover p a).total = 0 :=
  spill_total _

variable [Binding.Law]

lemma sample_sing (c : Table) (a : Slot) (s) :
    sample (sing c) a s = c a s := by
  rw [sample_apply, sing_key, readout_tone a.spin]

lemma project_tunable (p : Skt) : Tunable (project p) := by
  intro a s hs
  change sampleL a (p - sing (spillover p)) s = 0
  rw [map_sub, Pack.sub_apply]
  change sample p a s - sample (sing (spillover p)) a s = 0
  rw [sample_sing, spillover, spill_nonzero _ hs, sub_self]

variable {p : Skt}

/-- With narrow packets, moments are inaccessible at non-primary labels. -/
lemma sample_narrow (hp : Beam .narrow p) (a : Slot) (s : ℚ)
    (hs : Slot.key (a, s) ≠ trios.primary a.i) :
    sample p a s = 0 :=
  (Law.wave a.spin).ν_shift rfl hs
    (hp.pulse ((Slot.selected (a, s)).critical.active.isK))

lemma spillover_narrow (hp : Beam .narrow p) (a : Slot) :
    spillover p a = 0 :=
  spill_zero (fun s hs => sample_narrow hp a s (fun e => hs (congrArg Prod.snd e)))

lemma gauge_narrow (hp : Beam .narrow p) : gauge p = 0 := by
  unfold gauge
  refine Pack.ext ((foot_sing (spillover p)).check ?_ ?_ ?_)
  · intro _ h; exact h
  · intro l e h
    rw [e, h, Pack.zero_apply, Pack.zero_apply, star_zero]
  · rintro ⟨a, s⟩
    rw [sing_key, spillover_narrow hp, Pack.zero_apply, map_zero]
    rfl

lemma sample_voices (hp : Beam w p) (hr : Fee p r) :
    Voices w r (sample p) where
  nonneg := (norm_nonneg _).trans hr.norm_const
  narrow hw := by subst w; exact sample_narrow hp
  charged a s := by
    rw [sample_apply, readout_eq]
    have tslow : TrigonometricField.TSlow w (trios.primary a.i) (p (Slot.key (a, s))) :=
      hp.good.macro.t (Slot.key (a, s))
    refine ⟨((demod_t_iff _).mpr tslow).map_const _ 1 (Law.wave a.spin).dt_ν, fun t ht => ?_⟩
    refine (Law.wave a.spin).bound_ν ht (fun z => ?_)
    rw [norm_demod_apply, mul_comm]
    refine (fair hr _ ht).charge ht ?_ z
    rw [Slot.key_eq, trios.charge_at]
    exact one_ne_zero

/-- Admissibility of the gauge emission coefficients. -/
lemma spillover_voices (hp : Beam w p) (hr : Fee p r) :
    Voices w r (spillover p) := by
  have hs := sample_voices hp hr
  refine ⟨hs.nonneg, fun a => spill_charged (hs.charged a), ?_⟩
  rintro rfl a s _
  rw [spillover_narrow hp, Pack.zero_apply]

end HarmonicTransfer.ResonanceTuning

end

end OAI.MathematicalPhysics.NavierStokes
