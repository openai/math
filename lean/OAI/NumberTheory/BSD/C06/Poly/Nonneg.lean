module

public import OAI.NumberTheory.BSD.C06.Poly.Tail
import OAI.NumberTheory.BSD.C06.Poly.Calc
import OAI.NumberTheory.BSD.C06.Poly.Change
import OAI.NumberTheory.BSD.C06.Poly.Grid
import OAI.NumberTheory.BSD.C06.Poly.Topology
import OAI.NumberTheory.BSD.AG.Widths.Square
import OAI.NumberTheory.BSD.AG.Widths.ProjectPos
import OAI.NumberTheory.BSD.AG.FMat.PDLift
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Nonnegative polynomials

`P.Nonneg W` means nonnegative on the PSD cone above W.
It implies monotonicity there and is preserved by PSD differentiation.

We also give sampling and compactness using any positive definite width,
and vanishing if zero at an interior point under local nonnegativity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

public section
noncomputable section

namespace OAI.NumberTheory.BSD.EP
open scoped ComplexOrder
open Filter Topology FMat

variable {s : Scope} {P Q : Poly} {U V W A : Width}
variable {x y : MarkRow} {ι : Type*} {l : Filter ι}

namespace Poly

theorem Nonneg.of_le (h : ∀ ⦃V⦄, W ≤ V → 0 ≤ P V) : P.Nonneg W :=
  fun _ _ hv => h (le_add_of_nonneg_right hv)

/-- Nonnegativity holds for arbitrary PSD increases (not necessarily real-width). -/
theorem Nonneg.eval (h : P.Nonneg W) (hv : W ≤ V) : 0 ≤ P V := by
  simpa only [P.add_project, add_sub_cancel] using
    h (realWidth_projectWidth _) (projectWidth_nonneg (sub_nonneg.mpr hv))

theorem nonneg_iff : P.Nonneg W ↔ ∀ ⦃V⦄, W ≤ V → 0 ≤ P V :=
  ⟨fun h _ => h.eval, Nonneg.of_le⟩

theorem Nonneg.self (h : P.Nonneg W) : 0 ≤ P W := h.eval le_rfl

theorem Nonneg.mono (h : P.Nonneg W) (hv : W ≤ V) : P.Nonneg V :=
  .of_le (fun _ hu => h.eval (hv.trans hu))

theorem Nonneg.zero : (0 : Poly).Nonneg W :=
  fun _ _ _ => (zero_apply _).ge

theorem Nonneg.one : (1 : Poly).Nonneg W :=
  fun _ _ _ => zero_le_one.trans (one_apply _).ge

theorem Nonneg.add (h : P.Nonneg W) (g : Q.Nonneg W) : (P+Q).Nonneg W := by
  intro V hv he
  rw [add_apply]
  exact add_nonneg (h hv he) (g hv he)

theorem Nonneg.smul (h : P.Nonneg W) {r : ℝ} (hr : 0 ≤ r) : (r • P).Nonneg W := by
  intro V hv he
  rw [smul_apply]
  exact mul_nonneg hr (h hv he)

theorem nonneg_sub : (Q-P).Nonneg W ↔ ∀ ⦃V⦄, W ≤ V → P V ≤ Q V := by
  simp only [nonneg_iff, sub_apply, sub_nonneg]

theorem Nonneg.sum {S : Finset ι} {f : ι → Poly}
    (h : ∀ i ∈ S, (f i).Nonneg W) : (∑ i ∈ S, f i).Nonneg W := by
  intro V hv he
  rw [sum_apply]
  exact Finset.sum_nonneg (fun i hi => h i hi hv he)

theorem Nonneg.limit [l.NeBot] {f : ι → Poly}
    (hf : Tendsto f l (𝓝 P)) (h : ∀ᶠ i in l, (f i).Nonneg W) : P.Nonneg W :=
  (isClosed_nonneg W).mem_of_tendsto hf h

theorem Nonneg.congr (h : P.Nonneg W)
    (he : projectWidth V = projectWidth W) : P.Nonneg V := by
  intro U hu hn
  have e : P (V + U) = P (W + U) := P.eq_of_project (by rw [map_add, map_add, he])
  exact e.symm ▸ h hu hn

theorem nonneg_project : P.Nonneg (projectWidth W) ↔ P.Nonneg W :=
  ⟨fun h => h.congr (projectWidth_projectWidth W).symm,
    fun h => h.congr (projectWidth_projectWidth W)⟩

theorem nonneg_shift : (shift V • P).Nonneg W ↔ P.Nonneg (V + W) := by
  simp only [Nonneg, shift_apply, add_assoc]

theorem nonneg_shift_zero : (shift W • P).Nonneg 0 ↔ P.Nonneg W := by
  rw [nonneg_shift, add_zero]

theorem Nonneg.shift (h : P.Nonneg W) (hv : 0 ≤ V) : (shift V • P).Nonneg W :=
  nonneg_shift.mpr (h.mono (le_add_of_nonneg_left hv))

theorem Nonneg.pre (h : P.Nonneg (pullW A (projectWidth W))) (ha : RealSubst A) :
    (pre A P).Nonneg W := by
  refine .of_le (fun V hv => ?_)
  rw [pre_apply ha]
  exact h.eval (pullW_mono A (projectWidth_mono hv))

theorem Nonneg.pre_real (h : P.Nonneg (pullW A W)) (ha : RealSubst A) (hw : RealWidth W) :
    (EP.pre A P).Nonneg W := Nonneg.pre (by rwa [hw.projectWidth_eq]) ha

theorem Nonneg.pre_zero (h : P.Nonneg 0) (ha : RealSubst A) : (EP.pre A P).Nonneg 0 :=
  Nonneg.pre (by rwa [map_zero, pullW_zero]) ha

theorem Nonneg.cut (h : P.Nonneg (W.restrict s s)) : (cut s P).Nonneg W := by
  refine .of_le (fun V hv => ?_)
  rw [cut_apply]
  exact h.eval (by rw [← pullW_proj, ← pullW_proj]; exact pullW_mono _ hv)

theorem Nonneg.cut_in (h : P.Nonneg W) (hw : W.In s) : (EP.cut s P).Nonneg W :=
  Nonneg.cut (by rwa [hw.restrict_eq])

theorem On.nonneg_restrict (hp : P.On s) : P.Nonneg (W.restrict s s) ↔ P.Nonneg W := by
  rw [← nonneg_shift_zero, hp.restrict_shift, nonneg_shift_zero]

theorem On.nonneg (hp : P.On s)
    (h : ∀ ⦃V⦄, RealWidthIn s V → 0 ≤ V → 0 ≤ P (W + V)) : P.Nonneg W := by
  intro V hv hn
  rw [← shift_apply', ← hp.restrict_shift, shift_apply']
  exact h ⟨hv.restrict s, .restrict⟩ ((FMat.nonneg_iff.mp hn).restrict s).nonneg

/-- Nonnegativity passes to the base via positive rational multiples of any direction. -/
theorem Nonneg.of_rat (h : ∀ r : ℚ, 0 < r → P.Nonneg (W + r • V)) : P.Nonneg W := by
  intro U hu hn
  have hl : Tendsto (fun n : ℕ => P (W + U + (1 / (n + 1) : ℝ) • V)) atTop (𝓝 (P (W + U))) := by
    simpa only [Function.comp_def, zero_smul, add_zero] using
      (((P.isPolynomial (W+U) V).continuous.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ge_of_tendsto' hl (fun n => ?_)
  rw [add_right_comm, show (1 / (n + 1) : ℝ) = ((1 / (n + 1) : ℚ) : ℝ) by simp,
    Rat.cast_smul_eq_qsmul]
  exact h _ (by positivity) hu hn

/-! ## PSD derivatives -/

/-- Nonnegativity on arbitrarily far translates forces nonnegative first difference. -/
private theorem ray {a b : ℝ} (h : ∀ r : ℝ, 0 ≤ r → 0 ≤ a + r * b) : 0 ≤ b := by
  by_contra! hb
  obtain ⟨n, hn⟩ := exists_nat_gt (a / (-b))
  rw [div_lt_iff₀ (neg_pos.mpr hb), mul_neg, lt_neg_iff_add_neg] at hn
  exact hn.not_ge (h n (Nat.cast_nonneg n))

private theorem square (h : P.Nonneg W) (hx : SqRow x) : (u x • P).Nonneg W := by
  refine .of_le (fun V hv => ray (a := P V) (fun r hr => ?_))
  rw [← P.add_smul_outer hx]
  exact h.eval (hv.trans (le_add_of_nonneg_right (smul_nonneg hr (outer_nonneg _))))

/-- Differentiating in any PSD direction preserves nonnegativity. -/
theorem Nonneg.D (h : P.Nonneg W) (hv : 0 ≤ V) : (D V • P).Nonneg W := by
  obtain ⟨s, hs⟩ := (projectWidth V).exists_in
  have hr : RealWidthIn s (projectWidth V) := ⟨realWidth_projectWidth V, hs⟩
  rw [← D_project]
  refine hr.psd_induction (P := fun U => (EP.D U • P).Nonneg W)
    (projectWidth_nonneg hv) ?_ ?_ ?_ ?_
  · rw [map_zero, zero_smul]
    exact .zero
  · intro A B _ _ ha _ _ hb
    rw [map_add, add_smul]
    exact ha.add hb
  · intro i _ _ r hr
    rw [map_smul, smul_assoc]
    exact (square h i.sqRow).smul hr
  · exact fun _ _ hx => square h hx.1.sqRow

theorem Nonneg.u (h : P.Nonneg W) (x : MarkRow) : (u x • P).Nonneg W :=
  h.D (outer_nonneg x)

theorem Nonneg.grad (h : P.Nonneg W) : Monotone (P.grad W) := by
  intro U V hv
  rw [← sub_nonneg, ← map_sub]
  exact (h.D (sub_nonneg.mpr hv)).self

theorem Nonneg.e_sq_le (h : P.Nonneg W) (x y : MarkRow) :
    ((e x y • P) W) ^ 2 ≤ 4 * (EP.u x • P) W * (EP.u y • P) W := by
  refine sub_nonpos.mp (discrim_le_zero (fun t => ?_))
  have he := (h.u (t • x - y)).self
  rw [u_sub, u_smul, e_smul_left, add_smul, add_smul, smul_assoc, smul_assoc,
    add_apply, add_apply, smul_apply, smul_apply, sq, mul_comm (t*t), mul_comm t ((e x y • P) W),
    add_right_comm] at he
  exact he

/-! ## Monotonicity -/

private theorem incr (h : P.Nonneg W) (hx : SqRow x) {r : ℝ} (hr : 0 ≤ r) :
    (shift (r • outer x) • P - P).Nonneg W := by
  rw [shift_smul_outer hx, add_smul, one_smul, smul_assoc, add_sub_cancel_left]
  exact (h.u x).smul hr

theorem Nonneg.shift_sub (h : P.Nonneg W) (hv : 0 ≤ V) :
    (EP.shift V • P - P).Nonneg W := by
  obtain ⟨s, hs⟩ := (projectWidth V).exists_in
  have hr : RealWidthIn s (projectWidth V) := ⟨realWidth_projectWidth V, hs⟩
  rw [← shift_project]
  refine hr.psd_induction (P := fun U => (EP.shift U • P - P).Nonneg W)
    (projectWidth_nonneg hv) ?_ ?_ ?_ ?_
  · rw [shift_zero, one_smul, sub_self]
    exact .zero
  · intro A B _ hA ha _ _ hb
    simpa only [shift_add, mul_smul, smul_sub, sub_add_sub_cancel] using
      ((hb.shift hA).add ha)
  · exact fun i _ _ _ => incr h i.sqRow
  · intro c x hx
    simpa only [one_smul] using incr h hx.1.sqRow zero_le_one

/-- Monotonicity above the given base. -/
theorem Nonneg.le (h : P.Nonneg W) (hu : W ≤ U) (hv : U ≤ V) : P U ≤ P V := by
  simpa only [sub_apply, shift_apply, sub_add_cancel, sub_nonneg] using
    (h.shift_sub (sub_nonneg.mpr hv)).eval hu

theorem Nonneg.le_of_ge (h : P.Nonneg W) (hv : W ≤ V) : P W ≤ P V :=
  h.le le_rfl hv

end Poly

/-! ## Interior vanishing -/

private theorem dir_induction {p : Width → Prop}
    (zero : p 0)
    (step : ∀ (W : Width) (d : Dir s) (r : ℝ), p W → p (W + r • outer d.row))
    (hw : RealWidthIn s W) : p W := by
  obtain ⟨ι, _, d, hd⟩ := exists_grid s
  rw [← hd hw]
  classical
  generalize (Finset.univ : Finset ι) = u
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, add_comm, Dir.step, two_smul, smul_add, ← add_smul]
    exact step _ _ _ ih

private theorem propagate {S : Width → Prop}
    (hn : ∀ Z, S Z → 0 ≤ P Z)
    (step : ∀ Z, S Z → ∀ d : Dir s, ∃ r : ℝ, r ≠ 0 ∧
       S (Z + r • outer d.row) ∧ S (Z + (-r) • outer d.row))
    (hw : RealWidthIn s W) :
    ∀ Z, S Z → P Z = 0 → P (Z + W) = 0 := by
  refine dir_induction (p := fun V => ∀ Z, S Z → P Z = 0 → P (Z + V) = 0) ?_ ?_ hw
  · intro Z _ hz; rwa [add_zero]
  intro V d t ih Z hs hz
  obtain ⟨r, hr, hp, hm⟩ := step Z hs d
  have vp := hn _ hp
  have vm := hn _ hm
  rw [P.add_smul_outer d.sqRow, hz, zero_add] at vp vm
  rw [neg_mul, neg_nonneg] at vm
  have he := ih _ hp (by rw [P.add_smul_outer d.sqRow, hz, zero_add, vm.antisymm vp])
  rw [add_right_comm, P.add_smul_outer d.sqRow, ih Z hs hz, zero_add] at he
  rw [← add_assoc, P.add_smul_outer d.sqRow, ih Z hs hz, (mul_eq_zero.mp he).resolve_left hr,
    mul_zero, add_zero]

variable {B : Width}

private theorem interior_aux {S : Width → Prop} (hs : S 0)
    (hs' : ∀ Z, S Z → ∀ (d : Dir s) (r : ℚ), S (Z + (r : ℝ) • outer d.row))
    (ha : A.PD s) (hb : B.PD s) (hz : P 0 = 0)
    (hn : ∀ Z, S Z → (A + Z).PD s → (B - Z).PD s → 0 ≤ P Z)
    (hw : W.In s) : P W = 0 := by
  refine Samples.realWidthIn s ?_ hw
  intro W (hw' : RealWidthIn s W)
  rw [← zero_add W]
  refine propagate (S := fun Z => S Z ∧ (A + Z).PD s ∧ (B - Z).PD s)
    (fun _ h => hn _ h.1 h.2.1 h.2.2) ?_ hw' 0 ⟨hs, by simpa, by simpa⟩ hz
  rintro Z ⟨hZ, p, q⟩ d
  have dx : RealWidthIn s (outer d.row) := ⟨d.sqRow.realWidth, .outer d.support⟩
  let ok (r : ℝ) := (A + (Z + r • outer d.row)).PD s ∧ (B - (Z + r • outer d.row)).PD s
  have ev : ∀ᶠ r in 𝓝 0, ok r := by
    filter_upwards [p.perturb dx.2 dx.1.herm, q.perturb dx.neg.2 dx.neg.1.herm] with r h₁ h₂
    dsimp only [ok]
    rw [← add_assoc, ← sub_sub]
    exact ⟨h₁, by simpa only [sub_eq_add_neg, smul_neg] using h₂⟩
  have ev' : ∀ᶠ r in 𝓝 0, ok (-r) :=
    (show Tendsto (fun r : ℝ => -r) (𝓝 0) (𝓝 0) by
      simpa using continuous_neg.tendsto (0 : ℝ)).eventually ev
  obtain ⟨a, b, ⟨ha, hb⟩, he⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ev.and ev')
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hb
  have hg : ok r ∧ ok (-(r : ℝ)) := he ⟨ha.trans hr, hr'⟩
  exact ⟨r, hr.ne', ⟨hs' _ hZ d r, hg.1⟩, by simpa only [Rat.cast_neg] using hs' _ hZ d (-r), hg.2⟩

private theorem interior_real (ha : A.PD s) (hb : B.PD s) (hz : P 0 = 0)
    (hn : ∀ Z, RealWidthIn s Z → (A + Z).PD s → (B - Z).PD s → 0 ≤ P Z)
    (hw : W.In s) : P W = 0 := by
  refine interior_aux RealWidthIn.zero ?_ ha hb hz hn hw
  intro Z hz d r
  exact hz.add (.smul ⟨d.sqRow.realWidth, .outer d.support⟩ _)

private theorem interior_good (ad : AllDiv s) (ha : A.PD s) (hb : B.PD s) (hz : P 0 = 0)
    (hn : ∀ Z, GoodWidthIn s Z → (A + Z).PD s → (B - Z).PD s → 0 ≤ P Z)
    (hw : W.In s) : P W = 0 := by
  refine interior_aux GoodWidthIn.zero ?_ ha hb hz hn hw
  intro Z hz d r
  obtain ⟨_, hd⟩ := d.div (d.div_of_allDiv ad)
  rw [Rat.cast_smul_eq_qsmul]
  exact hz.add (hd.outer.qsmul ad _)

private theorem of_shift_zero (h : shift W • P = 0) : P = 0 := by
  calc
    P = (shift (-W) * shift W) • P := by rw [← shift_add, neg_add_cancel, shift_zero, one_smul]
    _ = _ := by rw [mul_smul, h, smul_zero]

/-- Local minimum 0 forces global vanishing. -/
theorem Poly.On.interior_zero (hp : P.On s) (ha : A.PD s) (hb : B.PD s) (hz : P U = 0)
    (hn : ∀ Z, RealWidthIn s Z → (A + Z).PD s → (B - Z).PD s → 0 ≤ P (U + Z)) :
    P = 0 :=
  of_shift_zero ((hp.op (shift U)).ext .zero (fun _ hw => by
    rw [Poly.zero_apply]
    exact interior_real ha hb (by rwa [shift_apply, add_zero])
      (by simpa only [shift_apply] using hn) hw))

/-- Local minimum test on good increments, on a divided scope. -/
theorem Poly.On.interior_zero_good (hp : P.On s) (ad : AllDiv s)
    (ha : A.PD s) (hb : B.PD s) (hz : P U = 0)
    (hn : ∀ Z, GoodWidthIn s Z → (A + Z).PD s → (B - Z).PD s → 0 ≤ P (U + Z)) :
    P = 0 :=
  of_shift_zero ((hp.op (shift U)).ext .zero (fun _ hw => by
    rw [Poly.zero_apply]
    exact interior_good ad ha hb (by rwa [shift_apply, add_zero])
      (by simpa only [shift_apply] using hn) hw))

theorem Poly.Nonneg.eq_zero (h : P.Nonneg U) (hp : P.On s)
    (hv : (V - U).PD s) (hz : P V = 0) : P = 0 := by
  refine hp.interior_zero hv hv hz (fun Z _ hl _ => h.eval ?_)
  exact sub_nonneg.mp (by rw [add_sub_right_comm]; exact hl.nonneg)

theorem Poly.Nonneg.pos (h : P.Nonneg U) (hp : P.On s)
    (hv : (V - U).PD s) (hz : P ≠ 0) : 0 < P V :=
  (h.eval (sub_nonneg.mp hv.nonneg)).lt_of_ne (fun e => hz (h.eq_zero hp hv e.symm))

/-! ## Samples and compactness -/

theorem Samples.interior (ha : A.PD s) (hb : B.PD s) :
    Samples s {Z | RealWidthIn s Z ∧ (A + Z).PD s ∧ (B - Z).PD s} :=
  fun _ hn _ => interior_real ha hb
    (hn _ ⟨.zero, by simpa, by simpa⟩) (fun _ h₁ h₂ h₃ => (hn _ ⟨h₁, h₂, h₃⟩).ge)

theorem Samples.interior_good (ad : AllDiv s) (ha : A.PD s) (hb : B.PD s) :
    Samples s {Z | GoodWidthIn s Z ∧ (A + Z).PD s ∧ (B - Z).PD s} :=
  fun _ hn _ => EP.interior_good ad ha hb
    (hn _ ⟨.zero, by simpa, by simpa⟩) (fun _ h₁ h₂ h₃ => (hn _ ⟨h₁, h₂, h₃⟩).ge)

theorem Samples.translate {S T : Set Width} (h : Samples s S) (hv : V.In s)
    (he : ∀ W ∈ S, V + W ∈ T) : Samples s T := by
  intro P hn W hw
  simpa only [shift_apply, add_sub_cancel] using
    h (P := shift V • P) (fun _ hi => by rw [shift_apply, hn _ (he _ hi)]) (hw.sub hv)

private theorem margin (ha : A.PD s) :
    ∃ V : Width, V.PD s ∧ (A - V).PD s ∧ RealWidthIn s V ∧
      (AllDiv s → GoodWidthIn s V) := by
  have hr : RealWidthIn s (-projW s) := .neg .proj
  obtain ⟨a, b, ⟨ha, hb⟩, he⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ha.perturb hr.2 hr.1.herm)
  obtain ⟨r, r₀, rb⟩ := exists_rat_btwn hb
  have h : (A + (r : ℝ) • (-projW s)).PD s := he ⟨ha.trans r₀, rb⟩
  rw [smul_neg, ← sub_eq_add_neg] at h
  refine ⟨_, PD.proj.smul r₀, h, .smul .proj _, fun ad => ?_⟩
  rw [Rat.cast_smul_eq_qsmul]
  exact .qsmul (.proj ad) ad _

theorem Samples.small (ha : A.PD s) :
    Samples s {V | RealWidthIn s V ∧ V.PD s ∧ (A - V).PD s} := by
  obtain ⟨V, hv, hp, hr, _⟩ := margin ha
  refine (Samples.interior hv hp).translate hv.supp (fun Z h => ⟨hr.add h.1, h.2.1, ?_⟩)
  rw [← sub_sub]
  exact h.2.2

theorem Samples.small_good (ad : AllDiv s) (ha : A.PD s) :
    Samples s {V | GoodWidthIn s V ∧ V.PD s ∧ (A - V).PD s} := by
  obtain ⟨V, hv, hp, _, hr⟩ := margin ha
  refine (Samples.interior_good ad hv hp).translate hv.supp (fun Z h =>
    ⟨(hr ad).add h.1, h.2.1, ?_⟩)
  rw [← sub_sub]
  exact h.2.2

/-- Compactness from a single interior upper bound. -/
theorem isCompact_nonneg_le (ha : A.PD s) (U : Width) (r : ℝ) :
    IsCompact {P : Poly | P.On s ∧ P.Nonneg U ∧ P (U + A) ≤ r} := by
  let T := {W | ∃ V : Width, W = U.restrict s s + V ∧ 0 ≤ V ∧ V ≤ A}
  have hs : Samples s T := (Samples.small ha).translate .restrict
    (fun V h => ⟨V, rfl, h.2.1.nonneg, sub_nonneg.mp h.2.2.nonneg⟩)
  refine hs.isCompact ((isClosed_on _).inter ((isClosed_nonneg _).inter
    (isClosed_le (Poly.continuous_eval _) continuous_const))) (fun _ h => h.1) ?_
  rintro _ ⟨V, rfl, hv, le⟩
  refine ⟨Set.Icc 0 r, isCompact_Icc, fun P h => ?_⟩
  rw [← shift_apply, h.1.restrict_shift, shift_apply]
  have hle := le_add_of_nonneg_right (a := U) hv
  exact ⟨h.2.1.eval hle, (h.2.1.le hle (by gcongr)).trans h.2.2⟩

theorem isCompact_nonneg (ha : A.PD s) :
    IsCompact {P : Poly | P.On s ∧ P.Nonneg 0 ∧ P A = 1} :=
  (isCompact_nonneg_le ha 0 1).of_isClosed_subset
    ((isClosed_on _).inter ((isClosed_nonneg _).inter
      (isClosed_eq (Poly.continuous_eval _) continuous_const)))
    (fun _ h => ⟨h.1, h.2.1, by rw [zero_add, h.2.2]⟩)

end OAI.NumberTheory.BSD.EP
