module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Strip
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# First-axis Hilbert functions

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal

/-- Add two extended limits (not positive infinity). -/
theorem add_limit {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {x y : EReal}
    (hf : Tendsto (fun i => (f i : EReal)) l (𝓝 x))
    (hg : Tendsto (fun i => (g i : EReal)) l (𝓝 y))
    (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    Tendsto (fun i => ((f i + g i : ℝ) : EReal)) l (𝓝 (x + y)) := by
  simp only [EReal.coe_add]
  exact (EReal.continuousAt_add (p := (x,y)) (.inl hx) (.inr hy)).tendsto.comp
    (hf.prodMk_nhds hg)

namespace Fam

variable {D : DivSys} {F : Fam D} [F.Sound]

attribute [local instance] basicAPI

namespace Model

variable {M N : F.Model} {x : F.Generic}

/-- First-axis Hilbert function on a prefix (real-valued). -/
def ribbon (M : F.Model) (i : Bool) (x : F.Generic) (a : ℝ) :=
  (F.band i a (M.val ⊓ F.rep x) ⊥).toReal

omit [F.Sound] in
theorem band_fin (M : F.Model) (i a x y) :
    F.band i a (M.val ⊓ F.rep x) y ≠ ⊤ :=
  (F.band_finite i a (M.small.mono inf_le_left) y).ne

omit [F.Sound] in
theorem ribbon_add (h : M ≤ N) (i x a) :
    (F.band i a (N.val ⊓ F.rep x) M.val).toReal + M.ribbon i x a = N.ribbon i x a := by
  change M.val ≤ N.val at h
  rw [ribbon, ribbon, ← ENNReal.toReal_add (N.band_fin i a x _) (M.band_fin i a x _),
     ← Gap.trim_inf _ inf_le_right M.val, Gap.add _ (inf_le_inf h le_rfl) bot_le]

theorem ribbon_twist (p : D.pr) (M : F.Model) (i x a) :
    (twist (p:D) M).ribbon i x a = M.ribbon i x (a + D.deg p i) := by
  unfold ribbon
  rw [F.basic.twist_pr, ← F.cut_rep (-p) x, ← OrderIso.map_inf]
  nth_rw 1 [← (F.cut (-p)).map_bot]
  rw [F.band_cut, F.cut_rep]
  simp

/-- Ribbon less its rank term is decreasing on actual prefixes. -/
theorem ribbon_anti (M : F.Model) (i) (hx : F.Actual x) :
    Antitone (fun a => M.ribbon i x a - rk x * a) := by
  intro a b hab
  obtain ⟨p,hp,e⟩ := D.axis i (sub_nonneg.mpr hab)
  change 0 ≤ (p:D) at hp
  have s := ribbon_add (twist_ge hp M) i x a
  rw [ribbon_twist, e, wp_self, add_sub_cancel] at s
  have l := band_le_beta ((twist (p:D) M).small.mono
    (inf_le_left (b := F.rep x))) M.large M.closed i a
  rw [F.basic.beta_spec i hp M hx] at l
  have l := ENNReal.toReal_mono ENNReal.ofReal_ne_top l
  rw [ENNReal.toReal_ofReal (mul_nonneg (D.deg_nonneg hp i) (rk_nonneg _)),
      e, wp_self] at l
  linarith

omit [F.Sound] in
theorem coe_ribbon (M : F.Model) (i x a) :
    (M.ribbon i x a : EReal) = (F.band i a (M.val ⊓ F.rep x) ⊥ : EReal) :=
  EReal.coe_ennreal_toReal (M.band_fin i a x _)

omit [F.Sound] in
theorem charge_def (M : F.Model) (i x) :
    M.charge i x = ⨅ a, ((M.ribbon i x a - rk x * a : ℝ) : EReal) := by
  simp only [charge, EReal.coe_sub, coe_ribbon]

omit [F.Sound] in
theorem charge_le (M : F.Model) (i x a) :
    M.charge i x ≤ ↑(M.ribbon i x a - rk x * a) :=
  (M.charge_def i x).trans_le (iInf_le _ a)

omit [F.Sound] in
theorem charge_ne_top (M : F.Model) (i x) : M.charge i x ≠ ⊤ :=
  ((M.charge_le i x 0).trans_lt (EReal.coe_lt_top _)).ne

theorem tendsto_charge (M : F.Model) (i) (hx : F.Actual x) :
    Tendsto (fun a => ((M.ribbon i x a - rk x * a : ℝ) : EReal))
      atTop (𝓝 (M.charge i x)) := by
  rw [charge_def]
  exact tendsto_atTop_iInf (fun _ _ h => EReal.coe_le_coe_iff.mpr (M.ribbon_anti i hx h))

theorem charge_limit (M : F.Model) (i) (hx : F.Actual x) :
    Tendsto (fun a => (F.band i a (M.val ⊓ F.rep x) ⊥ : EReal) - ↑(rk x * a))
      atTop (𝓝 (M.charge i x)) := by
  simpa only [EReal.coe_sub, coe_ribbon] using M.tendsto_charge i hx

omit [F.Sound] in
theorem charge_mono (h : M ≤ N) (i x) : M.charge i x ≤ N.charge i x := by
  rw [charge_def, charge_def]
  refine iInf_mono fun a => EReal.coe_le_coe_iff.mpr (sub_le_sub_right ?_ _)
  rw [← ribbon_add h]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem charge_add (h : M ≤ N) (i) (hx : F.Actual x) :
    N.charge i x = M.charge i x + ↑(F.beta i (N.val ⊓ F.rep x) M.val).toReal := by
  apply tendsto_nhds_unique (N.tendsto_charge i hx)
  refine (add_limit (M.tendsto_charge i hx)
    (EReal.tendsto_coe.mpr (F.tendsto_beta i (N.small.mono inf_le_left) M.large))
    (M.charge_ne_top i _) (EReal.coe_ne_top _)).congr ?_
  intro a
  rw [← ribbon_add h]
  congr 1
  ring

theorem charge_change (h : M ≤ N) (i) (hx : F.Actual x) :
    N.charge i x = M.charge i x + (F.beta i (N.val ⊓ F.rep x) M.val : EReal) := by
  rw [charge_add h i hx, EReal.coe_ennreal_toReal
    (F.beta_finite i (N.small.mono inf_le_left) M.large).ne]

end Model

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section

/-!
## Basic charge identities

-/

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal

theorem cancel_coe (c : ℝ) {x y : EReal} (h : x + c = y + c) : x = y := by
  rw [← EReal.add_sub_cancel_right (a := x) (b := c), h, EReal.add_sub_cancel_right]

namespace Fam

variable {D : DivSys} {F : Fam D} [F.Sound]

attribute [local instance] basicAPI

namespace Model

variable {M N : F.Model} {x : F.Generic}

theorem charge_twist_nonneg {d} (hd : 0 ≤ d) (M : F.Model) (i) (hx : F.Actual x) :
    (twist d M).charge i x = M.charge i x + ↑(D.deg d i * rk x) := by
  rw [charge_add (twist_ge hd M) i hx, F.basic.beta_spec i hd M hx,
    ENNReal.toReal_ofReal (mul_nonneg (D.deg_nonneg hd i) (rk_nonneg _))]

theorem charge_twist (d) (M : F.Model) (i) (hx : F.Actual x) :
    (twist d M).charge i x = M.charge i x + ↑(D.deg d i * rk x) := by
  let e := d ⊔ 0
  apply cancel_coe (D.deg (e-d) i * rk x)
  rw [← charge_twist_nonneg (sub_nonneg.mpr le_sup_left) _ _ hx,
    ← twist_add, sub_add_cancel, charge_twist_nonneg le_sup_right _ _ hx,
    add_assoc, ← EReal.coe_add, ← add_mul, ← Pi.add_apply, ← map_add, add_sub_cancel]

omit [F.Sound] in
theorem charge_bot (M : F.Model) (i) : M.charge i ⊥ = 0 := by
  simp [charge, F.rep_bot]

omit [F.Sound] in
theorem ribbon_line (d) (i a) : (F.line d).ribbon i ⊤ a = max (a + D.deg d i) 0 := by
  simp [ribbon, F.band_scalar, ENNReal.toReal_ofReal']

theorem charge_line (d) (i) : (F.line d).charge i ⊤ = ↑(D.deg d i) := by
  apply tendsto_nhds_unique ((F.line d).tendsto_charge i F.actual_top)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (-D.deg d i)] with a ha
  rw [ribbon_line, max_eq_left (by linarith), F.rk_top, one_mul, add_sub_cancel_left]

theorem charges_line (d) : (F.line d).charges = D.deg d := by
  ext i
  simp [charges, charge_line]

theorem charges_free : F.free.charges = 0 := by
  rw [free, charges_line, map_zero]

theorem charge_top (M : F.Model) (i) : (M.charges i : EReal) = M.charge i ⊤ := by
  refine EReal.coe_toReal (M.charge_ne_top i _) ?_
  obtain ⟨d,-,lo,-⟩ := M.bounds
  refine ne_bot_of_le_ne_bot ?_ (charge_mono lo i ⊤)
  rw [charge_line]
  exact EReal.coe_ne_bot _

theorem charges_twist (d) (M : F.Model) :
    (twist d M).charges = M.charges + D.deg d := by
  ext i
  apply EReal.coe_eq_coe_iff.mp
  rw [charge_top, charge_twist d M i F.actual_top, F.rk_top, mul_one, Pi.add_apply,
      EReal.coe_add, charge_top]

theorem charges_sub (h : M ≤ N) (i) :
    N.charges i - M.charges i = (F.beta i N.val M.val).toReal := by
  rw [sub_eq_iff_eq_add', ← EReal.coe_eq_coe_iff, charge_top, charge_add h i F.actual_top,
    EReal.coe_add, charge_top, rep_top, inf_top_eq]

theorem charges_mono : Monotone (fun M : F.Model => M.charges) := by
  intro M N h i
  rw [← EReal.coe_le_coe_iff, charge_top, charge_top]
  exact charge_mono h i ⊤

theorem charges_modular (M N : F.Model) :
    M.charges + N.charges = (M ⊔ N).charges + (M ⊓ N).charges := by
  ext i
  rw [Pi.add_apply, Pi.add_apply, ← sub_eq_sub_iff_add_eq_add,
    charges_sub inf_le_left, charges_sub le_sup_right, val_sup, F.beta_bd_left, val_inf,
    Gap.sup, Gap.inf]

omit [F.Sound] in
theorem charge_free_le (i x) : F.free.charge i x ≤ 0 := by
  refine (F.free.charge_le i x 0).trans ?_
  rw [mul_zero, sub_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff, ribbon, val_free]
  simpa using F.band_le_rk i 0 (inf_le_left (b := F.rep x))

theorem charge_line_le (d) (i) (hx : F.Actual x) :
    (F.line d).charge i x ≤ ↑(D.deg d i * rk x) := by
  have e : twist d F.free = F.line d := by rw [free, F.basic.twist_line, add_zero]
  rw [← e, charge_twist d F.free i hx]
  exact add_le_of_nonpos_left (charge_free_le i x)

theorem charge_upper' {d} (h : F.line d ≤ M) (i) (hx : F.Actual x) :
    M.charge i x ≤ ↑(M.charges i - D.deg d i * (1 - rk x)) := by
  rw [charge_add h i hx]
  have e : M.charges i - D.deg d i * (1 - rk x) =
      D.deg d i * rk x + (M.charges i - (F.line d).charges i) := by
    rw [charges_line]
    ring
  rw [e, charges_sub h, EReal.coe_add]
  exact add_le_add (charge_line_le d i hx)
    (EReal.coe_le_coe_iff.mpr (ENNReal.toReal_mono
      (F.beta_finite i M.small (F.line d).large).ne ((F.beta i).mono_left inf_le_left)))

theorem charge_finite_iff_of_le (h : M ≤ N) (i) (hx : F.Actual x) :
    M.charge i x ≠ ⊥ ↔ N.charge i x ≠ ⊥ := by
  rw [charge_add h i hx, EReal.add_ne_bot_iff, and_iff_left (EReal.coe_ne_bot _)]

theorem charge_finite_iff (M N : F.Model) (i) (hx : F.Actual x) :
    M.charge i x ≠ ⊥ ↔ N.charge i x ≠ ⊥ :=
  (charge_finite_iff_of_le le_sup_left i hx).trans
    (charge_finite_iff_of_le le_sup_right i hx).symm

end Model

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
