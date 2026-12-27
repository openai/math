module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolBan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.SliceR
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Operator cost of a sliced map

We do not impose any hypotheses on the map (beyond additive) at
first, so it is convenient to ask for *all* scales in the definition.
This guarantees the expected inequalities without further hypotheses.
In the linear case it is of course equivalent to use one scale, say 1.

Also defines the wrapper `BanSlice`, with category instance coming
in `BanSlice`.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

variable {U V W : P.C}

/-- Banach objects, for use over a slice. -/
structure BanSlice (𝕜 : Type) [RCLike 𝕜] (U : P.C) where
  base : Ban 𝕜 P

abbrev Ban.over (X : Ban 𝕜 P) (U : P.C) : BanSlice 𝕜 U := ⟨X⟩

namespace BanSlice

abbrev obj (X : BanSlice 𝕜 U) : SliceR U := X.base.obj.over U
abbrev ball (X : BanSlice 𝕜 U) := X.base.ball
abbrev scalar (X : BanSlice 𝕜 U) : Scalars 𝕜 X.obj := X.base.scalar.map (P.over U)

/-- Cost before imposing linearity or continuity. -/
def raw (X Y : BanSlice 𝕜 U) (f : X.obj ⟶ Y.obj) (t : ℝ) : ℝ≥0∞ :=
  ⨆ r > 0, ⨆ V, ⨆ a : V ⟶ U, ⨆ x, ⨆ _ : X.ball r x, (Y.ball (Real.exp t*r)).cost (f a x)

def Cont (X Y : BanSlice 𝕜 U) (f : X.obj ⟶ Y.obj) : Prop :=
  Tendsto (raw X Y f) atTop (𝓝 0)

section Helper
variable {A B : P.RAb} {S : A.Part} {x : A U}

private theorem part_mem (h : ∀ {V} (a : V ⟶ U), S.cost (A.res a x) = 0) : S x :=
  S.of_loc
    { silent := fun a ha => by rw [A.res_silent a ha]; exact S.zero
      zero := fun a => nonpos_iff_eq_zero.mp <| by
        rw [← h a]
        refine cost_mono fun {_} b hb {_} c => ?_
        simpa using S.res c hb }

private theorem via (T : B.Part) (y : B U) {c : ℝ≥0∞}
    (h : ∀ {V} (a : V ⟶ U), T (B.res a y) → S.cost (A.res a x) ≤ c) :
    S.cost x ≤ T.cost y + c :=
  cost_bind _ fun a ha => le_trans (cost_mono fun b hb => by simpa using hb) (h a ha)

end Helper

variable {X Y Z : BanSlice 𝕜 U}
variable {f : X.obj ⟶ Y.obj} {t : ℝ}

theorem raw_le_iff {c : ℝ≥0∞} :
    raw X Y f t ≤ c ↔ ∀ r > 0, ∀ ⦃V⦄ (a : V ⟶ U) (x : X.base.obj V), X.ball r x →
      (Y.ball (Real.exp t*r)).cost (f a x) ≤ c := by
  simp [raw]

theorem cost_le_raw (f : X.obj ⟶ Y.obj) (t : ℝ) {r : ℝ} (hr : 0 < r) (a : V ⟶ U) {x}
    (hx : X.ball r x) : (Y.ball (Real.exp t*r)).cost (f a x) ≤ raw X Y f t :=
  raw_le_iff.mp le_rfl r hr a x hx

theorem raw_eq_zero_iff :
    raw X Y f t = 0 ↔ ∀ r > 0, ∀ ⦃V⦄ (a : V ⟶ U) (x : X.base.obj V), X.ball r x →
      Y.ball (Real.exp t*r) (f a x) := by
  rw [← nonpos_iff_eq_zero, raw_le_iff]
  constructor <;> intro h r hr V a x hx
  · refine part_mem fun b => nonpos_iff_eq_zero.mp ?_
    rw [f.natural]
    exact h r hr _ _ ((X.ball _).res b hx)
  · refine le_trans (cost_le (𝟙 V) ?_) (by simp)
    rw [Pre.res_id]
    exact h r hr a x hx

theorem raw_sep (hf : ∀ t, raw X Y f t = 0) : f = 0 := by
  refine SliceR.hom_ext _ _ fun a x => ?_
  apply Y.base.obj.sheaf.sep
  refine (X.base.gauge.loc x).mono ?_
  rintro W b ⟨r, hr, hx⟩
  rw [SliceR.zero_apply, PreAb.res_zero, f.natural]
  apply Y.base.gauge.eq_zero
  intro s hs
  have := raw_eq_zero_iff.mp (hf (Real.log (s/r))) r hr (b ≫ a) _ hx
  rwa [Real.exp_log (by positivity), div_mul_cancel₀ _ hr.ne'] at this

theorem raw_mono (f : X.obj ⟶ Y.obj) {s : ℝ} (h : s ≤ t) :
    raw X Y f t ≤ raw X Y f s := by
  rw [raw_le_iff]
  intro r hr V a x hx
  refine le_trans (cost_mono fun b hb => ?_) (cost_le_raw f s hr a hx)
  exact Y.base.gauge.mono_mem (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) hr.le) hb

@[simp] theorem raw_zero (X Y : BanSlice 𝕜 U) (t : ℝ) : raw X Y 0 t = 0 :=
  raw_eq_zero_iff.mpr fun _ _ _ _ _ _ => Part.zero _

theorem raw_id (X : BanSlice 𝕜 U) (ht : 0 ≤ t) : raw X X (𝟙 _) t = 0 := by
  rw [raw_eq_zero_iff]
  intro r hr V a x hx
  exact X.base.gauge.mono_mem (le_mul_of_one_le_left hr.le (Real.one_le_exp ht)) hx

theorem raw_comp (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) (s t : ℝ) :
    raw X Z (f ≫ g) (s + t) ≤ raw X Y f s + raw Y Z g t := by
  rw [raw_le_iff]
  intro r hr V a x hx
  refine le_trans (via _ _ ?_) (add_le_add (cost_le_raw f s hr a hx) le_rfl)
  intro W b hb
  rw [add_comm, Real.exp_add, mul_assoc, SliceR.comp_apply, g.natural]
  exact cost_le_raw g t (by positivity) (b ≫ a) hb

@[simp] theorem raw_neg (f : X.obj ⟶ Y.obj) (t : ℝ) :
    raw X Y (-f) t = raw X Y f t := by
  suffices ∀ g : X.obj ⟶ Y.obj, raw X Y (-g) t ≤ raw X Y g t from
    le_antisymm (this f) (by simpa using this (-f))
  intro g
  rw [raw_le_iff]
  intro r hr V a x hx
  refine le_trans (cost_mono fun b hb => ?_) (cost_le_raw g t hr a hx)
  rw [SliceR.neg_apply, PreAb.res_neg]
  exact Y.base.gauge.neg_mem hb

theorem raw_add (f g : X.obj ⟶ Y.obj) {s t u : ℝ}
    (h : Real.exp s + Real.exp t ≤ Real.exp u) :
    raw X Y (f + g) u ≤ raw X Y f s + raw X Y g t := by
  rw [raw_le_iff]
  intro r hr V a x hx
  refine le_trans (via _ _ ?_) (add_le_add (cost_le_raw f s hr a hx) le_rfl)
  intro W b hb
  refine le_trans (cost_mono fun c hc => ?_) (cost_le_raw g t hr (b ≫ a) ((X.ball r).res b hx))
  rw [SliceR.add_apply, PreAb.res_add, PreAb.res_add, g.natural a]
  apply Y.base.gauge.mono_mem (mul_le_mul_of_nonneg_right h hr.le)
  rw [add_mul]
  exact Y.base.gauge.add_mem (by positivity) (by positivity) ((Y.ball _).res c hb) hc

@[simp] theorem scalar_apply (X : BanSlice 𝕜 U) (z : 𝕜) (a : V ⟶ U) (x : X.base.obj V) :
    X.scalar z a x = X.base.scalar z x := rfl

theorem raw_comp_scalar (f : X.obj ⟶ Y.obj) (z : 𝕜) {s t : ℝ}
    (h : ‖z‖ * Real.exp s ≤ Real.exp t) :
    raw X Y (f ≫ Y.scalar z) t ≤ raw X Y f s := by
  rw [raw_le_iff]
  intro r hr V a x hx
  refine le_trans (cost_mono fun b hb => ?_) (cost_le_raw f s hr a hx)
  rw [SliceR.comp_apply, (Y.scalar z).natural]
  apply Y.base.gauge.mono_mem (mul_le_mul_of_nonneg_right h hr.le)
  rw [mul_assoc]
  exact Y.base.gauge.scalar_mem z hb

theorem cont_of_le {g : ℝ → ℝ≥0∞} (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ t, raw X Y f t ≤ g t) : Cont X Y f :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => bot_le) h

private theorem cont_of_le_add {g h : ℝ → ℝ≥0∞} (hg : Tendsto g atTop (𝓝 0))
    (hh : Tendsto h atTop (𝓝 0)) {a : ℝ → ℝ} (ha : Tendsto a atTop atTop)
    (hf : ∀ t, raw X Y f t ≤ g (a t) + h (a t)) : Cont X Y f := by
  refine cont_of_le ?_ hf
  simpa only [add_zero, Function.comp_def] using (hg.add hh).comp ha

theorem cont_of_zero (h : raw X Y f t = 0) : Cont X Y f := by
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop t).mono fun s hs => ?_)
  exact (nonpos_iff_eq_zero.mp ((raw_mono f hs).trans h.le)).symm

theorem cont_zero (X Y : BanSlice 𝕜 U) : Cont X Y 0 :=
  cont_of_zero (raw_zero _ _ 0)

theorem cont_id (X : BanSlice 𝕜 U) : Cont X X (𝟙 _) :=
  cont_of_zero (raw_id _ le_rfl)

theorem cont_scalar (X : BanSlice 𝕜 U) (z : 𝕜) : Cont X X (X.scalar z) := by
  obtain ⟨t, ht⟩ := (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop ‖z‖)).exists
  have h := raw_comp_scalar (X := X) (Y := X) (𝟙 _) z (s := 0) (t := t) (by simpa using ht)
  rw [Category.id_comp, raw_id _ le_rfl] at h
  exact cont_of_zero (nonpos_iff_eq_zero.mp h)

theorem Cont.neg (hf : Cont X Y f) : Cont X Y (-f) :=
  cont_of_le hf fun _ => (raw_neg ..).le

theorem Cont.add {g : X.obj ⟶ Y.obj} (hf : Cont X Y f) (hg : Cont X Y g) :
    Cont X Y (f + g) := by
  have ha : Tendsto (fun t : ℝ => t - Real.log 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  refine cont_of_le_add hf hg ha fun t => raw_add f g ?_
  rw [Real.exp_sub, Real.exp_log (by norm_num), add_halves]

theorem Cont.comp {g : Y.obj ⟶ Z.obj} (hf : Cont X Y f) (hg : Cont Y Z g) :
    Cont X Z (f ≫ g) := by
  have ha : Tendsto (fun t : ℝ => t/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  refine cont_of_le_add hf hg ha fun t => ?_
  simpa only [add_halves] using raw_comp f g (t/2) (t/2)

/-- Restriction doesn't increase cost. -/
theorem raw_restrict (X Y : BanSlice 𝕜 U) (f : X.obj ⟶ Y.obj) (a : V ⟶ U) (t : ℝ) :
    raw (X.base.over V) (Y.base.over V) ((overMap a).map f) t ≤ raw X Y f t :=
  raw_le_iff.mpr fun _ hr _ b _ hx => cost_le_raw f t hr (b ≫ a) hx

theorem Cont.restrict (hf : Cont X Y f) (a : V ⟶ U) :
    Cont (X.base.over V) (Y.base.over V) ((overMap a).map f) :=
  cont_of_le hf (raw_restrict _ _ _ _)

theorem linear_iff :
    X.scalar.Inter Y.scalar f ↔
      ∀ z, ∀ ⦃V⦄ (a : V ⟶ U) (x : X.base.obj V),
        f a (X.base.scalar z x) = Y.base.scalar z (f a x) :=
  ⟨fun hf z _ a x => SliceR.congr_apply (hf z) a x,
    fun hf z => SliceR.hom_ext _ _ fun a => hf z a⟩

private theorem of_scalar (X : BanSlice 𝕜 U) {z : 𝕜} (hz : z ≠ 0)
    {r : ℝ} {x : X.base.obj V}
    (hx : X.ball (‖z‖*r) (X.base.scalar z x)) : X.ball r x := by
  have := X.base.gauge.scalar_mem z⁻¹ hx
  rwa [norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hz), ← RAb.comp_apply,
    ← X.base.scalar.mul, inv_mul_cancel₀ hz, X.base.scalar.one] at this

/-- For linear sliced maps it suffices to use one scale. -/
theorem raw_scaled_le_iff (hf : X.scalar.Inter Y.scalar f) {r : ℝ} (hr : 0 < r) {c : ℝ≥0∞} :
    raw X Y f t ≤ c ↔ ∀ ⦃V⦄ (a : V ⟶ U) (x : X.base.obj V), X.ball r x →
      (Y.ball (Real.exp t*r)).cost (f a x) ≤ c := by
  rw [raw_le_iff]
  refine ⟨fun h => h r hr, fun h s hs V a x hx => ?_⟩
  let z : 𝕜 := ((r/s:ℝ) : 𝕜)
  have hz : z ≠ 0 := RCLike.ofReal_ne_zero.mpr (by positivity)
  have e : ‖z‖ * s = r := by
    rw [RCLike.norm_ofReal, abs_of_pos (by positivity), div_mul_cancel₀ _ hs.ne']
  have hx' := X.base.gauge.scalar_mem z hx
  rw [e] at hx'
  refine le_trans (cost_mono fun b hb => of_scalar Y hz ?_) (h a _ hx')
  rw [mul_left_comm, e, ← (Y.base.scalar z).natural, ← linear_iff.mp hf]
  exact hb

theorem raw_scaled_eq_zero_iff (hf : X.scalar.Inter Y.scalar f) {r : ℝ} (hr : 0 < r) :
    raw X Y f t = 0 ↔ ∀ ⦃V⦄ (a : V ⟶ U) (x : X.base.obj V), X.ball r x →
      Y.ball (Real.exp t*r) (f a x) := by
  refine ⟨fun h => raw_eq_zero_iff.mp h r hr, fun h => ?_⟩
  rw [← nonpos_iff_eq_zero, raw_scaled_le_iff hf hr]
  intro V a x hx
  refine le_trans (cost_le (𝟙 V) ?_) (by simp)
  rw [Pre.res_id]
  exact h a x hx

end BanSlice
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
