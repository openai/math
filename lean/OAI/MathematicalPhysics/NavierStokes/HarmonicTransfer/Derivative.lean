module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CostPatch
public import OAI.Analysis.AsymptoticField.Taylor
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalReduction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family

/-!
# Patch-wise costs of horizontal differentiation

For fields with carrier-relative symbol rates as in `Packet.TSlow` and
`Packet.ZSlow`, amplitude bounds on a patch imply derivative bounds there
at the cost of the appropriate frequency, or of the underlying symbol
rate for unmodulated labels. The latter refinement is especially useful
away from the interaction (`dt_far`, `dz_far`).

Includes rules letting us pay with the appropriate startup weight,
and also a cruder derivative rule, just using the cap.
Also some pointwise and K-projection rules used in concert with the
derivative costs.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set HarmonicTransfer.Frame
open scoped FastPack

variable [Scale]

/-! ## Earning startup weights -/

section
variable {t z q : 𝓡} {w : Width} {i : Label}

/-- In a compact beam, to earn the startup weight we only have to check
charged labels. There the speed is so close to one that both clocks
give the same ramp despite their different definitions. -/
lemma ramp_early_charge (hz : ‖z‖ ≤ ‖emissionTimescale‖) (hq : ‖q‖ = 1)
    (hd : ‖w.κ i * q - Label.ω i‖ ≤ ‖D‖) :
    (rampWeight (t - z / q)).eval i ≤ (beamWeight t z).eval i := by
  by_cases hi : i.isK
  · have hs : ‖z / q‖ ≤ ‖emissionTimescale‖ := by rwa [norm_div, hq, div_one]
    have m := rampWeight_move (t := t) (z := z) hs ((Width.closeK hi hd).trans_lt (by tfast))
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mp (hq ▸ one_ne_zero)), sub_self, sub_zero] at m
    rw [m, beamWeight]
    split
    · rw [Wt.one_eval]; exact Wt.eval_le ..
    · exact le_rfl
  · have h := Label.charge_eq_zero hi
    rw [Wt.neutral _ h, Wt.neutral _ h]

end

section
namespace Packet

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E] [Frame E] {b : Tile E} {f : Packet b} {x : E} {a : Cost} {w : Width}

lemma WAt.toP (hf : WAt f (tWeight x) x a) : WAt f (pWeight x) x a :=
  hf.mono_weight (tWeight_le _)

lemma WAt.toT (hf : WAt f (pWeight x) x a) (hc : Core w f) (hx : x ∈ b.dom) :
    WAt f (tWeight x) x a := by
  refine WAt.of_K hf.plain fun i hi he => ?_
  rw [← pWeight_small]
  · exact hf i
  · exact le_of_not_gt fun hz => he (hc.short hi hx ((by tfast : ‖B‖ / ‖K‖ < ‖B‖).trans hz))

lemma WOver.toP {R} (hf : WOver f tWeight R a) : WOver f pWeight R a :=
  fun x hx hr => (hf x hx hr).toP

lemma WOver.toT {R} (hf : WOver f pWeight R a) (hc : Core w f) :
    WOver f tWeight R a :=
  fun x hx hr => (hf x hx hr).toT hc hx

end Packet
end

/-!
## Crude derivatives with time weights

Refined estimates can use actual frequency rates and macro support.
Here record the cost just using the cap, for weights constant on
short time intervals. Compare the macro derivative rules for axially
dependent weights: here no macro support required.
-/

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]

/-- Weight depending only on time and not changing on cap scales. -/
def TimeWeight (u : X → Wt) : Prop :=
  ∀ x y, ‖Frame.t y - Frame.t x‖ ≤ ‖K‖⁻¹ → u y = u x

theorem tWeight_ok : TimeWeight (tWeight : X → Wt) :=
  fun _ _ h => rampWeight_eq (h.trans_lt (by tfast))

variable {X₀ : ℕ → Type} [Model X X₀] {b : Tile X} [Panel b]

theorem tWeight_cap (x : X) {v} (hv : v ∈ b.cap) {t : 𝓡} (ht : ‖t‖ < 1) :
    tWeight (x + t • v) = tWeight x :=
  tWeight_ok _ _ (Panel.step_t_cap x hv ht.le)

namespace Packet.WOver

variable {p : Packet b} {u : X → Wt} {R : Set X} {A : Cost}

/-- Pointwise cost gives jets by field interpolation
on the thick region, intersected with a weight level. -/
theorem cap_jet (hp : WOver p u R A) (hu : TimeWeight u) (hR : JetThick R b.cap)
    {x} (hx : x ∈ b.dom) (hr : x ∈ R) (i) :
    JetBound b.cap (p i) x ((u x).eval i * A.eval i) := by
  let := b.model
  let S := {y ∈ b.dom | y ∈ R ∧ u y = u x}
  have hs : JetThick S b.cap := fun y hy v hv t ht =>
    ⟨b.step hy.1 hv ht.le, hR _ hy.2.1 _ hv _ ht,
      (hu _ _ (Panel.step_t_cap y hv ht.le)).trans hy.2.2⟩
  refine (p i).reg.interp b.isOpen (T := S) (fun _ hy => hy.1) hs.step
    (fun _ hy => (p i).jet hy.1) (fun y hy => ?_) x ⟨hx, hr, rfl⟩
  rw [← hy.2.2]
  exact hp y hy.1 hy.2.1 i

theorem pd_cap (hp : WOver p u R A) (hu : TimeWeight u) (hR : JetThick R b.cap)
    {v} (hv : v ∈ b.cap) : WOver (pd v p) u R A := by
  intro x hx hr i
  rw [pd_apply, TrigonometricField.pd_apply _ _ hx]
  exact (hp.cap_jet hu hR hx hr i).bound [v] (by simpa)

theorem pd_t (hp : WOver p u R A) (hu : TimeWeight u) (hR : JetThick R b.cap)
    {a : 𝓡} (ha : a ≠ 0) {v} (hv : a⁻¹ • v ∈ b.cap) :
    WOver (pd v p) u R (‖a‖ • A) := by
  simpa only [pd_smul_dir, smul_inv_smul₀ ha] using (hp.pd_cap hu hR hv).smul a

end Packet.WOver
end

/-! ## Macro derivative rules -/

section Patch
variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E] [Frame E]

/-- Region respecting local spacetime shifts. -/
class PatchSet (R : Set E) : Prop where
  time {x s} : x ∈ R → ‖s - t x‖ < ‖sig‖⁻¹ → setT x s ∈ R
  axial {x s} : x ∈ R → ZNear .narrow (z x) s → setZ x s ∈ R

instance : PatchSet (univ : Set E) := ⟨fun _ _ => trivial, fun _ _ => trivial⟩

instance (R S : Set E) [PatchSet R] [PatchSet S] : PatchSet (R ∩ S) where
  time h hs := ⟨PatchSet.time h.1 hs, PatchSet.time h.2 hs⟩
  axial h hs := ⟨PatchSet.axial h.1 hs, PatchSet.axial h.2 hs⟩

instance (z₀) : PatchSet (ZPatch z₀ : Set E) where
  time h _ := by simpa only [ZPatch, mem_ofPred_eq, z_setT]
  axial h hs := by
    change ZNear _ z₀ _
    rw [z_setZ]
    exact ZNear.trans h hs

instance (z₀ q₀) : PatchSet (QPatch z₀ q₀) where
  time h hs := ⟨PatchSet.time h.1 hs, by simpa only [mem_ofPred_eq, setT_prod] using h.2⟩
  axial h hs := ⟨PatchSet.axial h.1 hs, by simpa only [mem_ofPred_eq, setZ_prod] using h.2⟩

/-- Weight stable under local spacetime shifts. -/
class PatchWeight (u : E → Wt) : Prop where
  time {x s} : ‖s - t x‖ < ‖sig‖⁻¹ → u (setT x s) = u x
  axial {x s} : t x ∈ timeTile.dom → ZNear .narrow (z x) s → u (setZ x s) = u x

instance : PatchWeight (1 : E → Wt) := ⟨fun _ => rfl, fun _ _ => rfl⟩

instance : PatchWeight (tWeight : E → Wt) where
  time h := by
    rw [tWeight, t_setT]
    exact rampWeight_eq (h.trans_le (by tfast))
  axial _ _ := by rw [tWeight, t_setZ]; rfl

instance : PatchWeight (pWeight : E → Wt) where
  time h := by
    rw [pWeight, t_setT, z_setT]
    exact beamWeight_eq_t (h.trans_le (by tfast)) _
  axial ht h := by
    rw [pWeight, t_setZ, z_setZ]
    exact (beamWeight_eq_z ht h).symm

end Patch

/-! ### Frequency budgets -/

abbrev tCost (w : Width) : Cost := ⟨w.tRate, ‖kd‖, ‖K‖⟩
abbrev zCost : Cost := ⟨1, ‖kd‖, ‖K‖⟩

lemma tCost_eval (w) (i : Label) :
    (tCost w).eval i = max w.tRate ‖Label.ω i‖ := by
  rcases Label.cases i with h | h | h
  · rw [Cost.eval_k _ h, h.norm_ω, max_eq_right (w.tRate_lt_one.le.trans (by tfast))]
  · rw [Cost.eval_d _ h, h.norm_ω, max_eq_right (w.tRate_lt_one.le.trans (by tfast))]
  · rw [Cost.eval_low _ h, h.ω_eq, norm_zero, max_eq_left w.tRate_pos.le]

lemma zCost_eval (w : Width) (i : Label) :
    zCost.eval i = max 1 ‖w.κ i‖ := by
  rcases Label.cases i with h | h | h
  · rw [Cost.eval_k _ h, w.norm_κ_eq h.not_low, h.norm_k, max_eq_right (by tfast)]
  · rw [Cost.eval_d _ h, w.norm_κ_eq h.not_low, h.norm_k, max_eq_right (by tfast)]
  · rw [Cost.eval_low _ h]
    refine (max_eq_left ((w.norm_κ_le_k i).trans ?_)).symm
    obtain rfl | hne := eq_or_ne i 0
    · simp
    · exact (h.norm_k hne).le

lemma one_le_zCost_eval (i : Label) : 1 ≤ zCost.eval i := by
  rw [zCost_eval .narrow]; exact le_max_left ..

lemma norm_cr_mean {i : Label} (hm : Label.m i = 0) :
    ‖Label.cr i‖ = zCost.eval i := by
  rcases Label.cases i with h | h | h
  · rw [Cost.eval_k _ h]; simp [Label.cr, h, hm]
  · rw [Cost.eval_d _ h]; simp [Label.cr, h.not_isK, h, hm]
  · rw [Cost.eval_low _ h]; simp [Label.cr, h.not_isK, h.not_isD]

lemma norm_cr_le_zCost (i : Label) : ‖Label.cr i‖ ≤ zCost.eval i := by
  by_cases hm : Label.m i = 0
  · exact (norm_cr_mean hm).le
  simpa [Label.cr, hm] using one_le_zCost_eval i

private lemma carrier_vanish {a : 𝓒} {k : 𝓡} (h : a ≠ 0 → k = 0) :
    (cI * k) • a = 0 := by
  by_cases hz : a = 0
  · rw [hz, smul_zero]
  · rw [h hz, map_zero, mul_zero, zero_smul]

private lemma carrier_term {a : 𝓒} {c m : ℝ} {k : 𝓡}
    (hk : ‖k‖ ≤ c) (ha : ‖a‖ ≤ m) : ‖(cI * k) • a‖ ≤ c * m := by
  refine norm_smul_le_of_le ?_ ha
  simpa only [norm_mul, norm_cI, norm_algebraMap', one_mul] using hk

namespace Packet

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E] {b : Tile E} {f : Packet b} {x : E} {v : Wt} {u : E → Wt} {R : Set E} {C : Cost}

/-! ### Pointwise operations -/

lemma WAt.mean (hf : WAt f v x C) : WAt (mean f) v x C := hf.part _
lemma WAt.pane (hf : WAt f v x C) : WAt (pane f) v x C := hf.part _
lemma WAt.kp (hf : WAt f v x C) : WAt (kp f) v x C := hf.part _

lemma WAt.boost (hf : WAt f v x C) : WAt (boost f) v x (zCost.had C) := by
  intro i
  rw [boost_apply, TrigonometricField.smul_apply, Cost.eval_had, mul_left_comm (v.eval i)]
  exact norm_smul_le_of_le (norm_cr_le_zCost i) (hf i)

lemma WAt.relax (hf : WAt f v x C) : WAt (relax f) v x C := by
  intro i
  rw [relax_apply, TrigonometricField.smul_apply]
  exact um_smul_left (Label.norm_inv_cr_le i) (hf i)

namespace WOver

lemma mean (hf : WOver f u R C) : WOver (mean f) u R C :=
  fun x hx hr => (hf x hx hr).mean

lemma pane (hf : WOver f u R C) : WOver (pane f) u R C :=
  fun x hx hr => (hf x hx hr).pane

lemma kp (hf : WOver f u R C) : WOver (kp f) u R C :=
  fun x hx hr => (hf x hx hr).kp

lemma boost (hf : WOver f u R C) : WOver (boost f) u R (zCost.had C) :=
  fun x hx hr => (hf x hx hr).boost

lemma relax (hf : WOver f u R C) : WOver (relax f) u R C :=
  fun x hx hr => (hf x hx hr).relax

lemma inverse (hf : WOver f u R C) (hn : ‖f - 1‖ < 1) (hu : 1 ≤ C) (hm : C * C ≤ C) :
    WOver (Ring.inverse f) u R C :=
  inverse_induction (P := fun g => WOver g u R C)
    hn hf (isClosed_wOver ..) (one.mono hu)
    (fun _ _ h k => h.sub_same k)
    (fun _ _ h k => (h.mul k).mono hm)

/-! ### Derivatives -/

variable [Frame E] [Panel b] {w : Width}

section
variable [PatchWeight u] [PatchSet R]

lemma dt_add (hf : WOver f u R C) (hs : TSlow w f) (hx : x ∈ b.dom) (hr : x ∈ R)
    (i : Label) :
    ‖(TrigonometricField.dt (f i) + (cI * Label.ω i) • f i) x‖ ≤
      w.tRate * ((u x).eval i * C.eval i) := by
  refine (hs i).dt_add hx ?_
  intro s h hs
  have h' := h.trans_le ((inv_le_inv₀ w.tRate_pos (by tfast)).mpr w.sig_le_tRate)
  rw [← PatchWeight.time (u := u) h']
  exact hf _ (Panel.setT_dom hx hs) (PatchSet.time hr h') i

lemma dz_sub (hf : WOver f u R C) (hs : ZSlow w f) (hx : x ∈ b.dom) (hr : x ∈ R)
    (i : Label) :
    ‖(TrigonometricField.dz (f i) - (cI * w.κ i) • f i) x‖ ≤
      zRate w (z x) * ((u x).eval i * C.eval i) := by
  refine (hs i).dz_sub hx ?_
  intro s h
  rw [← PatchWeight.axial (u := u) (Panel.t_dom hx) h.narrow]
  exact hf _ (Panel.setZ_dom hx) (PatchSet.axial hr h.narrow) i

lemma dt (hf : WOver f u R C) (hs : TSlow w f) :
    WOver (dt f) u R ((tCost w).had C) := by
  intro x hx hr i
  rw [Cost.eval_had, tCost_eval, mul_left_comm]
  change ‖TrigonometricField.dt (f i) x‖ ≤ _
  have ha := hf x hx hr i
  rw [← add_sub_cancel_right (TrigonometricField.dt (f i) x) ((cI * Label.ω i) • f i x)]
  refine um_sub ?_ (carrier_term (le_max_right ..) ha)
  exact (hf.dt_add hs hx hr i).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) ((norm_nonneg _).trans ha))

lemma dz (hf : WOver f u R C) (hs : ZSlow w f) :
    WOver (dz f) u R (zCost.had C) := by
  intro x hx hr i
  rw [Cost.eval_had, zCost_eval w, mul_left_comm]
  change ‖TrigonometricField.dz (f i) x‖ ≤ _
  have ha := hf x hx hr i
  refine um_pass ?_ (carrier_term (le_max_right ..) ha)
  exact (hf.dz_sub hs hx hr i).trans (mul_le_mul_of_nonneg_right
    (le_max_of_le_left ((zRate_le ..).trans w.zMax_le)) ((norm_nonneg _).trans ha))

lemma red (hf : WOver f u R C) (hs : ZSlow w f) : WOver (red f) u R C := by
  intro x hx hr i
  rw [red_apply]
  split
  · rename_i hm
    rw [TrigonometricField.smul_apply, norm_smul, norm_inv, inv_mul_le_iff₀
      (norm_pos_iff.mpr (Label.cr_ne i)), norm_cr_mean hm, mul_left_comm, ← Cost.eval_had]
    exact hf.dz hs x hx hr i
  · exact hf x hx hr i

lemma gz (hf : WOver f u R C) (hs : ZSlow w f) : WOver (gz f) u R (zCost.had C) := by
  intro x hx hr i
  rw [gz_apply]
  split
  · exact hf.boost x hx hr i
  · exact hf.dz hs x hx hr i

end

end WOver

/-! ### Off-core -/

variable [Frame E] {w : Width} {z₀ : 𝓡}

lemma far_lt (hr : x ∈ ZPatch z₀) (h : ‖B‖ < ‖z₀‖) : ‖B‖ < ‖z x‖ := by
  rw [(mem_zPatch.mp hr).norm (Width.narrow.inv_zMax_lt.trans h)]
  exact h

namespace WOver

lemma core_far (hf : WOver f u (ZPatch z₀) C) (hc : Core w f) (h : ‖B‖ < ‖z₀‖) :
    WOver f u (ZPatch z₀) (.onlyLow C.lo) := by
  intro x hx hr i
  by_cases he : f i x = 0
  · have hp := Cost.onlyLow_nonneg (hf x hx hr).nonneg.1
    rw [he, norm_zero]
    exact mul_nonneg ((u x).nonneg_eval i) (Cost.eval_nonneg hp i)
  · have hi := hc.low_far hx (far_lt hr h) he
    rw [Cost.eval_low _ hi]
    change _ ≤ _ * C.lo
    rw [← Cost.eval_low _ hi]
    exact hf x hx hr i

variable [Panel b] [PatchWeight u]

lemma dt_far (hf : WOver f u (ZPatch z₀) C) (hs : Macro w f) (h : ‖B‖ < ‖z₀‖) :
    WOver (Packet.dt f) u (ZPatch z₀) (w.tRate • C) := by
  intro x hx hr i
  rw [Cost.eval_smul, mul_left_comm]
  have ha := hf.dt_add hs.t hx hr i
  rw [TrigonometricField.add_apply, TrigonometricField.smul_apply,
    carrier_vanish (fun he => (hs.core.low_far hx (far_lt hr h) he).ω_eq), add_zero] at ha
  exact ha

lemma dz_rate_far (hf : WOver f u (ZPatch z₀) C) (hs : Macro w f)
    (h : ‖B‖ < ‖z₀‖) {r} (hrate : zRate w z₀ ≤ r) :
    WOver (Packet.dz f) u (ZPatch z₀) (r • C) := by
  intro x hx hr i
  rw [Cost.eval_smul, mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hrate
    ((norm_nonneg _).trans (hf x hx hr i)))
  have ha := hf.dz_sub hs.z hx hr i
  rw [TrigonometricField.sub_apply, TrigonometricField.smul_apply, (mem_zPatch.mp hr).rateAll,
    carrier_vanish (hs.core.κ_far hx (far_lt hr h)), sub_zero] at ha
  exact ha

lemma dz_far (hf : WOver f u (ZPatch z₀) C) (hs : Macro w f)
    (h : ‖B‖ < ‖z₀‖) (hw : w = .narrow ∨ ¬ ZRight ‖B‖ z₀) :
    WOver (Packet.dz f) u (ZPatch z₀) (zGain z₀ • C) :=
  hf.dz_rate_far hs h (zRate_le_zGain hw)

lemma red_far (hf : WOver f u (ZPatch z₀) C) (hs : Macro .narrow f) (h : ‖B‖ < ‖z₀‖) :
    WOver (Packet.red f) u (ZPatch z₀) (zGain z₀ • C) := by
  have hd := (hf.dz_far hs h (.inl rfl)).relax
  intro x hx hr i
  rw [red_apply]
  split
  · exact hd x hx hr i
  · rename_i hm
    rw [hs.core.outer (fun hi => hm (by rw [hi, map_zero])) hx (far_lt hr h), norm_zero]
    exact (norm_nonneg _).trans (hd x hx hr i)

end Packet.WOver

/-! ## K and non-K costs -/

open Packet

namespace Cost

omit [Scale]

abbrev sansK (c : Cost) : Cost := ⟨c.lo, c.d, 0⟩

lemma eval_sansK (c : Cost) {l : Label} (hl : ¬l.isK) : c.sansK.eval l = c.eval l := by
  have hl : (Label.tl l).1 = 0 := not_not.mp hl
  rw [eval, eval, ite_eq_left hl, ite_eq_left hl]

lemma eval_onlyK_zero (a) {l : Label} (hl : ¬l.isK) : (onlyK a).eval l = 0 := by
  have h := (onlyK a).eval_sansK hl
  rw [← h]; exact eval_zero l

end Cost

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {a : Tile X} {f : Packet a} {u : X → Wt} {R : Set X} {c : Cost}

namespace Packet.WOver

lemma kp_only (h : WOver f u R c) : WOver (Packet.kp f) u R (.onlyK c.k) := by
  intro x hx hr l
  rw [kp_apply]
  split
  · rename_i hl
    have hx := h x hx hr l
    rw [Cost.eval_k _ hl] at hx ⊢
    exact hx
  · rename_i hl
    rw [TrigonometricField.zero_apply, norm_zero, Cost.eval_onlyK_zero _ hl, mul_zero]

lemma sub_kp (h : WOver f u R c) : WOver (f - Packet.kp f) u R c.sansK := by
  intro x hx hr l
  rw [Pack.sub_apply, kp_apply]
  split
  · rename_i hl
    rw [sub_self, TrigonometricField.zero_apply, norm_zero, Cost.eval_k _ hl]
    exact (mul_zero _).ge
  · rename_i hl
    rw [sub_zero, Cost.eval_sansK _ hl]
    exact h x hx hr l

variable [Frame X] {w : Width} {z : 𝓡}

lemma core_sansK (h : WOver f u (ZPatch z) c) (hc : Core w f)
    (hz : ‖B‖ / ‖K‖ < ‖z‖) :
    WOver f u (ZPatch z) c.sansK := by
  intro x hx hr l
  by_cases hl : l.isK
  · have hz' : ‖B‖ / ‖K‖ < ‖Frame.z x‖ :=
      lt_of_not_ge fun hh => hz.not_ge
        (((mem_zPatch.mp hr).symm).norm_le (by tfast) hh)
    rw [hc.short hl hx hz', norm_zero, Cost.eval_k _ hl]
    exact (mul_zero _).ge
  · rw [Cost.eval_sansK _ hl]
    exact h x hx hr l

end HarmonicTransfer.Packet.WOver

end

end OAI.MathematicalPhysics.NavierStokes
