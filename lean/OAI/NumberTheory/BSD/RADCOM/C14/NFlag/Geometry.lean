module
public import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Basic
import OAI.NumberTheory.ShaFiniteness.Flags.Convex
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsAdd

/-!
# Normalized flags: within-host operations

The API here lifts some common lemmas. When trying something not covered
here, consider `flag_at X` to directly use the full flag API.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.NFlag

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped unitInterval

variable {C : Sheet} [C.Length] [C.Complete] {X : C.Ob}
  {U : C.Cut} {x y z w : C.NFlag} {a b c d : ℝ}

section Operations

protected theorem add_comm (h : x.host = y.host) : x + y = y + x := by
  flag_at x.host; exact cadd_comm ..

protected theorem add_le_add (hx : x ≤ z) (hy : y ≤ w) (h : x.host = y.host) :
    x + y ≤ z + w := by
  have := host_eq hx; have hw := host_eq hy
  flag_at x.host at hx hy ⊢
  exact cadd_mono hx hy

theorem smul_mono (hx : x ≤ y) (a : ℝ) : a • x ≤ a • y := by
  have := host_eq hx
  flag_at x.host at hx ⊢
  exact dil_mono a hx

protected theorem shift_mono (hx : x ≤ y) (a : ℝ) : x.shift a ≤ y.shift a := by
  have := host_eq hx
  flag_at x.host at hx ⊢
  exact OAI.NumberTheory.HeckeWeil.AR.ShiftLat.shift_mono a hx

protected theorem anchor_mono (X : C.Ob) (h : a ≤ b) : X.anchor a ≤ X.anchor b := by
  flag_at X; exact OAI.NumberTheory.HeckeWeil.AR.anchor_mono h

theorem add_anchor (h : x.host = X) (a : ℝ) : x + X.anchor a = x.shift a := by
  flag_at X; exact cadd_anchor ..

theorem anchor_add (h : x.host = X) (a : ℝ) : X.anchor a + x = x.shift a := by
  flag_at X; exact anchor_cadd ..

protected theorem shift_anchor (X : C.Ob) (a b : ℝ) : (X.anchor a).shift b = X.anchor (a+b) := by
  flag_at X; exact OAI.NumberTheory.HeckeWeil.AR.shift_anchor ..

@[simp] protected theorem shift_zero (x : C.NFlag) : x.shift 0 = x := by
  flag_at x.host; simp

protected theorem shift_shift (x : C.NFlag) (a b : ℝ) : (x.shift a).shift b = x.shift (a+b) := by
  flag_at x.host; exact (OAI.NumberTheory.HeckeWeil.AR.shift_add ..).symm

theorem shift_add_shift (h : x.host = y.host) (a b : ℝ) :
    x.shift a + y.shift b = (x + y).shift (a+b) := by
  flag_at x.host; exact cadd_shift ..

protected theorem one_smul (x : C.NFlag) : (1 : ℝ) • x = x := by
  flag_at x.host; exact dil_one ..

protected theorem zero_smul (x : C.NFlag) : (0 : ℝ) • x = x.host.anchor 0 := by
  flag_at x.host; rw [dil_zero_left, anchor_zero]

protected theorem smul_smul (ha : 0 ≤ a) (hb : 0 ≤ b) (x : C.NFlag) :
    a • b • x = (a*b) • x := by
  flag_at x.host; exact dil_dil ha hb _

protected theorem smul_add (a : ℝ) (h : x.host = y.host) :
    a • (x+y) = a • x + a • y := by
  flag_at x.host; exact dil_cadd ..

protected theorem add_smul (ha : 0 ≤ a) (hb : 0 ≤ b) (x : C.NFlag) :
    (a+b) • x = a • x + b • x := by
  flag_at x.host; exact dil_add ha hb _

theorem smul_anchor (X : C.Ob) (ha : 0 ≤ a) (b : ℝ) :
    a • X.anchor b = X.anchor (a*b) := by
  flag_at X; exact dil_anchor ha _

theorem mix_eq (h : x.host = y.host) (t : I) :
    x.mix y t = (1-t : ℝ) • x + (t:ℝ) • y := by
  flag_at x.host; exact chord_eq_cadd ..

theorem clip_eq (h : x.host = X) (a b : ℝ) :
    x.clip a b = x ⊓ X.anchor b ⊔ X.anchor a := by
  flag_at X; rfl

end Operations
section Cap

theorem inCap_iff (h : x.host = X) :
    x.InCap a b ↔ X.anchor a ≤ x ∧ x ≤ X.anchor b := by
  flag_at X; rfl

theorem InCap.left (hx : x.InCap a b) : x.host.anchor a ≤ x :=
  ((inCap_iff rfl).mp hx).1

theorem InCap.right (hx : x.InCap a b) : x ≤ x.host.anchor b :=
  ((inCap_iff rfl).mp hx).2

theorem InCap.mono (hx : x.InCap a b) (h : c ≤ a) (h' : b ≤ d) : x.InCap c d :=
  (inCap_iff rfl).mpr ⟨(NFlag.anchor_mono _ h).trans hx.left,
    hx.right.trans (NFlag.anchor_mono _ h')⟩

theorem InCap.add (hx : x.InCap a b) (hy : y.InCap c d) (h : x.host = y.host) :
    (x+y).InCap (a+c) (b+d) := by
  flag_at x.host at hx hy ⊢
  constructor
  · rw [← shift_anchor, ← cadd_anchor]; exact cadd_mono hx.1 hy.1
  · rw [← shift_anchor, ← cadd_anchor]; exact cadd_mono hx.2 hy.2

theorem InCap.smul (hx : x.InCap a b) (hc : 0 ≤ c) :
    (c • x).InCap (c*a) (c*b) := by
  flag_at x.host at hx ⊢
  exact hx.dil hc

theorem InCap.shift (hx : x.InCap a b) (c : ℝ) :
    (x.shift c).InCap (a+c) (b+c) := by
  flag_at x.host at hx ⊢
  exact hx.shift c

theorem InCap.cut_top (hx : x.InCap a b) (hc : c ≤ a) : x.cut c = x.host.full := by
  flag_at x.host at hx ⊢
  rw [hx.cut_top hc]; rfl

theorem InCap.cut_bot (hx : x.InCap a b) (hc : b < c) : x.cut c = ⊥ := by
  flag_at x.host at hx ⊢
  rw [hx.cut_bot hc]; rfl

theorem inCap_indic (X : C.Ob) (U : C.Cut) : (X.indic U).InCap 0 1 := by
  flag_at X; exact inCap_ind _

protected theorem inCap_clip (x : C.NFlag) (h : a ≤ b) : (x.clip a b).InCap a b := by
  flag_at x.host; exact inCap_clip _ h

end Cap

section Simple

theorem Simple.inCap (hx : x.Simple) : ∃ a b, x.InCap a b := by
  flag_at x.host at hx ⊢
  exact hx.capped

protected theorem simple_anchor (X : C.Ob) (a : ℝ) : (X.anchor a).Simple := by
  flag_at X; exact simple_anchor _

theorem simple_indic (X : C.Ob) (U : C.Cut) : (X.indic U).Simple := by
  flag_at X; exact simple_ind _

theorem Simple.shift (hx : x.Simple) (a : ℝ) : (x.shift a).Simple := by
  flag_at x.host at hx ⊢
  exact hx.shift _

theorem Simple.smul (hx : x.Simple) (a : ℝ) : (a • x).Simple := by
  flag_at x.host at hx ⊢
  exact hx.dil _

theorem Simple.inf (hx : x.Simple) (hy : y.Simple) (h : x.host = y.host) :
    (x ⊓ y).Simple := by
  flag_at x.host at hx hy ⊢
  exact hx.inf hy

theorem Simple.sup (hx : x.Simple) (hy : y.Simple) (h : x.host = y.host) :
    (x ⊔ y).Simple := by
  flag_at x.host at hx hy ⊢
  exact hx.sup hy

theorem Simple.add (hx : x.Simple) (hy : y.Simple) (h : x.host = y.host) :
    (x + y).Simple := by
  flag_at x.host at hx hy ⊢
  exact hx.cadd hy

theorem Simple.mix (hx : x.Simple) (hy : y.Simple) (h : x.host = y.host) (t : I) :
    (x.mix y t).Simple := by
  flag_at x.host at hx hy ⊢
  exact hx.chord hy t

theorem Simple.clip (hx : x.Simple) (a b : ℝ) : (x.clip a b).Simple := by
  rw [clip_eq rfl]
  exact (hx.inf (NFlag.simple_anchor ..) rfl).sup (NFlag.simple_anchor ..) rfl

end Simple

section CutAdd

theorem le_cut_add (h : x.host = y.host) (hc : c ≤ a + b) :
    x.cut a ⊓ y.cut b ≤ (x+y).cut c := by
  apply le_trans _ ((x+y).anti hc)
  flag_at x.host
  exact inf_le_cut_cadd (x.valAt x.host) (y.valAt x.host) a b

theorem Simple.rec_cut_add (hx : x.Simple) (h : x.host = y.host) (t : ℝ)
    (P : C.Cut → Prop)
    (term : ∀ a, P (x.cut a ⊓ y.cut (t-a)))
    (sup : ∀ U V, P U → P V → P (U ⊔ V)) :
    P ((x+y).cut t) := by
  flag_at x.host at hx term ⊢
  exact hx.rec_cut_cadd _ _ (fun U : NC x.host => P U.val) term (fun _ _ => sup _ _)

theorem Simple.cut_add_le (hx : x.Simple) (h : x.host = y.host)
    (hu : ∀ a, x.cut a ⊓ y.cut (b-a) ≤ U) :
    (x+y).cut b ≤ U :=
  hx.rec_cut_add h b (· ≤ U) hu (fun _ _ => sup_le)

theorem cut_add_le (h : x.host = y.host) (bc : b < c)
    (hu : ∀ a, x.cut a ⊓ y.cut (b-a) ≤ U) :
    (x+y).cut c ≤ U := by
  flag_at x.host at hu ⊢
  apply le_trans (b := (x.host.nc U).val) _ inf_le_left
  rw [← NC.le_def]
  apply (cut_cadd_le _ _ bc).trans
  apply iSup_le
  intro a
  rw [NC.le_def]
  exact le_inf (hu a) (NC.le _)

end CutAdd

end OAI.NumberTheory.BSD.RADCOM.Sheet.NFlag

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
variable {C : Sheet} [C.Length] [C.Complete] {X : C.Ob}

omit [C.Complete] in
theorem NC.len_val_mul (a : NC X) : len a.val = X.rk * len a := by
  rw [len_eq]
  rcases X.rk_nonneg.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact le_antisymm ((len_mono a.le).trans h.ge) a.val.len_nonneg
  · exact (mul_div_cancel₀ _ h.ne').symm

theorem NC.dist_val_mul (a b : NC X) : dist a.val b.val = X.rk * dist a b := by
  rw [Cut.dist_eq, dist_eq_d1]
  simp only [d1, OAI.NumberTheory.HeckeWeil.AR.gap, ← NC.val_inf, NC.len_val_mul]
  ring

theorem NC.continuous_val : Continuous (NC.val : NC X → _) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨X.rk,X.rk_nonneg⟩) fun a b => (NC.dist_val_mul a b).le).continuous

namespace NFlag
variable {U : C.Cut} {x y z w : C.NFlag} {a b c d : ℝ}
open Filter
open scoped Topology unitInterval

theorem left (x : C.NFlag) (a : ℝ) : ContinuousWithinAt x.cut (Set.Iic a) a :=
  NC.continuous_val.continuousAt.comp_continuousWithinAt ((isFil_cut x.val).left a)

theorem le_cut (hu : ∀ b < a, U ≤ x.cut b) : U ≤ x.cut a :=
  ge_of_tendsto ((x.left a).mono Set.Iio_subset_Iic_self)
    (eventually_nhdsWithin_of_forall hu)

theorem cut_mono (h : x ≤ y) (a : ℝ) : x.cut a ≤ y.cut a :=
  (le_iff_cut (host_eq h)).mp h a

theorem add_le_iff (hy : x.host = y.host) (hz : x.host = z.host) :
    x+y ≤ z ↔ ∀ a b, x.cut a ⊓ y.cut b ≤ z.cut (a+b) := by
  refine ⟨fun h a b => (le_cut_add hy le_rfl).trans (cut_mono h (a+b)), fun h => ?_⟩
  rwₒ [le_iff_cut]
  exact fun a => le_cut fun b hb => cut_add_le hy hb fun t => by
    simpa using h t (b-t)

section Mean

theorem mean_add (h : x.host = y.host) : (x+y).mean = x.mean + y.mean := by
  flag_at x.host; exact len_cadd ..

theorem mean_mono (h : x ≤ y) : x.mean ≤ y.mean := by
  have := host_eq h
  flag_at x.host at h ⊢
  exact len_mono h

theorem eq_of_mean (h : x ≤ y) (hm : y.mean ≤ x.mean) : x = y := by
  have := host_eq h
  flag_at x.host at h hm ⊢
  exact h.eq_or_lt.resolve_right fun h' => hm.not_gt (strictMono_len h')

theorem mean_smul (ha : 0 ≤ a) (x : C.NFlag) : (a • x).mean = a * x.mean := by
  flag_at x.host; exact len_dil ha _

theorem mean_anchor (h : 0 < X.rk) (a : ℝ) : (X.anchor a).mean = a := by
  flag_at X; rw [len_anchor, NC.rate_one h, one_mul]

@[simp] theorem mean_zero (X : C.Ob) : (X.anchor 0).mean = 0 := by
  flag_at X; rw [len_anchor, mul_zero]

theorem mean_shift (hx : x.host = X) (h : 0 < X.rk) (a : ℝ) :
    (x.shift a).mean = x.mean + a := by
  flag_at X; rw [len_shift, NC.rate_one h, one_mul]

theorem mean_mix (h : x.host = y.host) (t : I) :
    (x.mix y t).mean = (1-t:ℝ) * x.mean + t * y.mean := by
  flag_at x.host; exact len_chord ..

theorem mean_indic (hu : U ≤ X.full) : (X.indic U).mean = len U / X.rk := by
  flag_at X; rw [indic, CutTheory.len_ind]
  change len (X.nc U) = _
  rw [NC.len_eq, val_nc hu]

end Mean

section Distances

@[simp] theorem d₁_self (x : C.NFlag) : x.d₁ x = 0 := by
  flag_at x.host; exact d1_self _

theorem d₁_nonneg (x y : C.NFlag) : 0 ≤ x.d₁ y := by
  flag_at x.host; exact d1_nonneg _ _

theorem d₁_comm (h : x.host = y.host) : x.d₁ y = y.d₁ x := by
  flag_at x.host; exact d1_comm ..

theorem d₁_triangle (h : x.host = y.host) (h' : x.host = z.host) :
    x.d₁ z ≤ x.d₁ y + y.d₁ z := by
  flag_at x.host; exact d1_triangle ..

theorem d₁_shift (h : x.host = y.host) (a : ℝ) :
    (x.shift a).d₁ (y.shift a) = x.d₁ y := by
  flag_at x.host; exact d1_shift ..

theorem d₁_smul (h : x.host = y.host) (ha : 0 ≤ a) :
    (a • x).d₁ (a • y) = a * x.d₁ y := by
  flag_at x.host; exact d1_dil ha ..

@[simp] theorem d₂_self (x : C.NFlag) : x.d₂ x = 0 := by
  flag_at x.host; exact dist_self _

theorem d₂_nonneg (x y : C.NFlag) : 0 ≤ x.d₂ y := by
  flag_at x.host; exact dist_nonneg

theorem d₂_comm (h : x.host = y.host) : x.d₂ y = y.d₂ x := by
  flag_at x.host; exact dist_comm ..

theorem d₂_triangle (h : x.host = y.host) (h' : x.host = z.host) :
    x.d₂ z ≤ x.d₂ y + y.d₂ z := by
  flag_at x.host; exact dist_triangle ..

theorem d₂_shift (h : x.host = y.host) (a : ℝ) :
    (x.shift a).d₂ (y.shift a) = x.d₂ y := by
  flag_at x.host; exact dist_shift ..

theorem d₂_smul (h : x.host = y.host) (ha : 0 ≤ a) :
    (a • x).d₂ (a • y) = a * x.d₂ y := by
  flag_at x.host; exact dist_dil ha ..

theorem d₂_add (hy : x.host = y.host) (hz : x.host = z.host) (hw : x.host = w.host) :
    (x+y).d₂ (z+w) ≤ x.d₂ z + y.d₂ w := by
  flag_at x.host; exact dist_cadd_le ..

theorem d₁_le_d₂ (x y : C.NFlag) : x.d₁ y ≤ x.d₂ y := by
  flag_at x.host
  exact (d1_le ..).trans (mul_le_of_le_one_left dist_nonneg
    (Real.sqrt_le_one.mpr (NC.rate_le_one x.host)))

theorem d₁_eq (h : x.host = y.host) : x.d₁ y = x.gap y + y.gap x := by
  flag_at x.host; rfl

protected theorem gap_eq (_h : x.host = y.host) : x.gap y = x.mean - (x ⊓ y).mean := by
  flag_at x.host; rfl

theorem gap_add (hy : x.host = y.host) (hz : x.host = z.host) (hw : x.host = w.host) :
    (x+y).gap (z+w) ≤ x.gap z + y.gap w := by
  flag_at x.host
  rw [OAI.NumberTheory.HeckeWeil.AR.gap, OAI.NumberTheory.HeckeWeil.AR.gap, OAI.NumberTheory.HeckeWeil.AR.gap, sub_add_sub_comm, ← len_cadd, ← len_cadd]
  exact sub_le_sub_left (len_mono <| le_inf
    (cadd_mono inf_le_left inf_le_left)
    (cadd_mono inf_le_right inf_le_right)) _

theorem d₁_add (hy : x.host = y.host) (hz : x.host = z.host) (hw : x.host = w.host) :
    (x+y).d₁ (z+w) ≤ x.d₁ z + y.d₁ w := by
  rwₒ [d₁_eq, d₁_eq, d₁_eq, add_add_add_comm (x.gap z)]
  exact add_le_add (gap_add hy hz hw)
    (gap_add (hz.symm.trans hw) hz.symm (hz.symm.trans hy))

end Distances

end NFlag
end OAI.NumberTheory.BSD.RADCOM.Sheet
