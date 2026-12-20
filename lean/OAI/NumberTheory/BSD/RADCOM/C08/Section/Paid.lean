module
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
public import OAI.NumberTheory.BSD.RADCOM.Pressure.CapDefs
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Visible
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Focus
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap

/-!
# The lower bound for finite test intersections

`Paid` remembers the intersection and a total price, defined for
tests that control raw loss in the gain rule, uniformly over foci.
For every positive rate, all sufficiently thin tests are available
at that rate, uniformly over tapes, for a fixed core cut on A.

`Paid.lower` is the main estimate, valid in unnormalized tapes as
well (proved by amplification).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Kernel
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} {G : QGroup}
local notation "e[" A "]" => Ob.full (W.η.ob A)

@[expose] def Allowed (R : Rotor W G) (A : W.C.Ob) (X : W.G.Cut)
    (P : Profile G) (y : Z G) (η : ℝ) : Prop :=
  0 ≤ η ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃z : Z G⦄ ⦃F : Profile G⦄ ⦃H : W.G.Cut⦄,
    F.ThinAt z δ → W.Visible A H → H ≤ R.action.tr A X z →
    R.Agree A F P H (R.action.tr A X y) η

inductive Paid (T : Kernel W G) (R : Rotor W G) (A : W.C.Ob) (X : W.G.Cut) :
    W.G.Cut → ℝ → Prop
  | full {p} : 0 ≤ p → T.Paid R A X e[T.obj * A] p
  | meet {U V p q} : T.Paid R A X U p → T.Paid R A X V q → T.Paid R A X (U ⊓ V) (p + q)
  | test {P y η} : Allowed R A X P y η →
      T.Paid R A X (W.cyl T.obj A (T.ker P) (R.action.tr A X y)) (T.ρ * P.mass * η)

variable {T : Kernel W G} {R : Rotor W G} {A : W.C.Ob} {X H U : W.G.Cut} {p : ℝ}

lemma exists_allowed [R.ActionRules] (hX : R.action.Core A X) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ → Allowed R A X P y η := by
  obtain ⟨δ,hδ,h⟩ := hX.exists_agree_thin η hη
  exact ⟨δ,hδ,fun _ _ ht => ⟨hη.le,δ,hδ,fun _ _ _ hf hv hl => h hv hl hf ht⟩⟩

lemma amplify_test [W.Strict] (B : W.C.Ob) (P : Profile G) :
    W.cyl (T.amplify B).obj A ((T.amplify B).ker P) X =
      e[B] * W.cyl T.obj A (T.ker P) X := by
  rw [amplify_obj, amplify_ker, Coh.cyl, Coh.cyl, Ob.cross, Ob.cross, W.η.ob_mulT,
    Ob.full_mul, Cut.mul_sup_cut, mul_assoc, mul_assoc]

lemma amplify_top [W.Strict] (B : W.C.Ob) :
    e[(T.amplify B).obj * A] = e[B] * e[T.obj * A] := by
  rw [amplify_obj, mul_assoc, W.η.ob_mulT, Ob.full_mul]

lemma Input.exists_normal [W.Strict] [W.Scaled] [R.KernelRules] (hT : T.Input R) :
    ∃ B : W.C.Ob, W.Neutral B ∧ 0 < W.r B ∧ (T.amplify B).Normal R := by
  obtain ⟨B,_,_,hB,-,r,-⟩ :=
    Coh.Scaled.exists_scale (W := W) T.ρ⁻¹ (inv_pos.mpr hT.ρ_pos)
  have hp : 0 < W.r B := by rw [r]; exact inv_pos.mpr hT.ρ_pos
  refine ⟨B,hB,hp,hT.amplify hB hp,?_⟩
  rw [amplify_ρ,r,inv_mul_cancel₀ hT.ρ_pos.ne']

namespace Paid

lemma nonneg (h : T.Paid R A X U p) (hT : T.Input R) : 0 ≤ p := by
  induction h with
  | full hp => exact hp
  | meet _ _ h k => exact add_nonneg h k
  | test a => exact mul_nonneg (mul_nonneg hT.ρ_pos.le (Profile.mass_nonneg _)) a.1

section

variable [W.Strict] [R.KernelRules] [R.action.Basic]

lemma core (h : T.Paid R A X U p) (hT : T.Input R) (hX : R.action.Core A X) :
    R.action.Core (T.obj * A) U := by
  induction h with
  | full => exact ((hT.neutral.core_full _).mul hX).neutral.core_full _
  | meet _ _ h k => exact h.inf k
  | test => exact (hT.core _).cyl (hX.tr _)

lemma amplify (h : T.Paid R A X U p) (hT : T.Input R) (hX : R.action.Core A X)
    (B : W.C.Ob) :
    (T.amplify B).Paid R A X (e[B] * U) (W.r B * p) := by
  induction h with
  | full hp =>
    rw [← amplify_top]
    exact .full (mul_nonneg (W.r_nonneg _) hp)
  | meet u v h k =>
    rw [Cut.mul_inf_cut le_rfl (u.core hT hX).le (v.core hT hX).le, mul_add]
    exact h.meet k
  | test a =>
    rw [← amplify_test, ← mul_assoc, ← mul_assoc, ← amplify_ρ]
    exact .test a

end

variable {z : Z G}

private def Loss (T : Kernel W G) (R : Rotor W G) (A : W.C.Ob) (z : Z G)
    (H U : W.G.Cut) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ F, T.GoodFocus F z e[T.obj] ε →
    ∃ L, R.Gain T A F H U L ∧ L ≤ p + ε * C

variable [R.GainRules]

private lemma Loss.meet {V : W.G.Cut} {q : ℝ}
    (h : Loss T R A z H U p) (k : Loss T R A z H V q) : Loss T R A z H (U ⊓ V) (p + q) := by
  obtain ⟨C,c,h⟩ := h
  obtain ⟨D,d,k⟩ := k
  refine ⟨C + D, add_nonneg c d, ?_⟩
  filter_upwards [h,k] with ε h k
  intro F f
  obtain ⟨_,h,u⟩ := h F f
  obtain ⟨_,k,v⟩ := k F f
  exact ⟨_, h.inf k, by linear_combination u + v⟩

private lemma Loss.agree (hT : T.Normal R) {δ η : ℝ} {P : Profile G} {Y : W.G.Cut}
    (hδ : 0 < δ) (hη : 0 ≤ η)
    (h : ∀ ⦃F : Profile G⦄, F.ThinAt z δ → R.Agree A F P H Y η) :
    Loss T R A z H (W.cyl T.obj A (T.ker P) Y) (P.mass * η) := by
  have k : 0 ≤ (kappa G).real P.support := MeasureTheory.measureReal_nonneg
  refine ⟨_,mul_nonneg hη k, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hδ)] with ε hε
  intro F f
  refine ⟨_,(h (f.thin.mono hε)).gain hT f.lsc, ?_⟩
  linear_combination η * (kappa G).real P.support * f.thin.height_le

private lemma loss (h : T.Paid R A X U p) (hT : T.Normal R)
    (hA : W.Neutral A) (hv : W.Visible A H) (l : H ≤ R.action.tr A X z) :
    Loss T R A z H U p := by
  induction h with
  | full hp =>
    exact ⟨0,le_rfl,Eventually.of_forall fun ε F _ =>
      ⟨_, hT.gain_full hA F H, by simpa using hp⟩⟩
  | meet _ _ h k => exact h.meet k
  | test a =>
    rcases a with ⟨hη,δ,hδ,h⟩
    rw [hT.unit, one_mul]
    exact Loss.agree hT hδ hη fun _ ht => h ht hv l

variable [W.Core] [R.FocusRules]

private lemma Loss.bound (hT : T.Normal R) (w : 0 < T.width)
    (hA : W.Neutral A) (hH : W.Reg A H) (hp : 0 ≤ p)
    (h : Loss T R A z H U p) :
    W.deg A H + z.R * T.width * len H ≤ z.R * (len U + p) := by
  obtain ⟨C,c,h⟩ := h
  let f := fun ε : ℝ =>
    (z.R + ε * z.R) * (len U + (p + ε * C)) + ε * z.R * ((1 + T.width) * W.r A)
  have t : Tendsto f (𝓝[>] 0) (𝓝 (z.R * (len U + p))) := by
    have cf : Continuous f := by fun_prop
    simpa [ContinuousWithinAt,f] using (cf.continuousWithinAt (x := 0) (s := Set.Ioi (0:ℝ)))
  refine ge_of_tendsto t ?_
  filter_upwards [h, self_mem_nhdsWithin] with ε h (hε : 0 < ε)
  obtain ⟨F,hF⟩ := hT.exists_focus w z ε hε
  obtain ⟨L,g,l⟩ := h F hF
  apply le_of_mul_le_mul_left _ hF.mass_pos
  have co := hF.comass_pos
  have lu := U.len_nonneg
  dsimp only [f]
  linear_combination hF.lower hT hA hH + g.bound (hF.reg.cyl hH) le_rfl + F.comass * l +
    (len U + (p + ε * C)) * (abs_le.mp hF.comass_close).2

variable [R.ActionRules]

private lemma lower_normal (h : T.Paid R A X U p) (hT : T.Normal R)
    (hX : R.action.Core A X) (z : Z G) (M : Profile G) :
    W.cap A (R.action.tr A X z) (z.R * (T.width - M.mass)) / z.R ≤
      len (U ⊓ T.ker M * e[A]) + p := by
  have q := z.R_pos
  have m := M.mass_nonneg
  have hp := h.nonneg hT.toInput
  have hA := hX.neutral
  refine (div_le_iff₀' q).mpr <| hA.bundle.cap_le_iff.mpr fun H hH l => ?_
  have lh := H.len_nonneg
  rcases le_or_gt T.width 0 with w|w
  · apply le_trans _ (mul_nonneg q.le (add_nonneg (Cut.len_nonneg _) hp))
    exact add_nonpos (hA.le hH) (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos q.le (sub_nonpos.mpr (w.trans m))) lh)
  have k : Loss T R A z H (T.ker M * e[A]) (M.mass * len H) := by
    rw [← Coh.cyl_bot_right]
    exact Loss.agree hT one_pos lh fun _ _ => (hA.core_bot _).agree_len hH.visible _ _
  linear_combination
    Loss.bound hT w hA hH (add_nonneg hp (mul_nonneg m lh))
      ((h.loss hT hA hH.visible l).meet k)

end Paid

lemma Input.amplify_mask [W.Strict] (hT : T.Input R) (B : W.C.Ob) (M : Profile G)
    (l : U ≤ e[T.obj * A]) :
    (e[B] * U) ⊓ (T.amplify B).ker M * e[A] =
      e[B] * (U ⊓ T.ker M * e[A]) := by
  rw [amplify_ker, mul_assoc]
  rw [W.η.ob_mulT] at l
  exact (Cut.mul_inf_cut le_rfl l (Cut.mul_le_full (hT.ker_le M) le_rfl)).symm

variable [W.Core] [W.Scaled] [R.ActionRules] [R.KernelRules] [R.GainRules] [R.FocusRules]

lemma Paid.lower_mask (h : T.Paid R A X U p) (hT : T.Input R) (hX : R.action.Core A X)
    (z : Z G) (M : Profile G) :
    T.ρ * (W.cap A (R.action.tr A X z) (z.R * (T.width - M.mass)) / z.R) ≤
      len (U ⊓ T.ker M * e[A]) + p := by
  obtain ⟨B,-,r,hS⟩ := hT.exists_normal
  have k := (h.amplify hT hX B).lower_normal hS hX z M
  have l := (h.core hT hX).le
  rw [amplify_width,hT.amplify_mask B M l,
    Cut.len_mul le_rfl (inf_le_left.trans l)] at k
  apply le_of_mul_le_mul_left _ r
  rw [← mul_assoc, ← amplify_ρ, hS.unit, one_mul, mul_add]
  exact k

lemma Paid.lower (h : T.Paid R A X U p) (hT : T.Input R) (hX : R.action.Core A X)
    (z : Z G) :
    T.ρ * (W.cap A (R.action.tr A X z) (z.R * T.width) / z.R) - p ≤ len U := by
  have k := h.lower_mask hT hX z 0
  rw [Profile.mass_zero,sub_zero] at k
  exact (sub_le_iff_le_add.mpr k).trans (len_mono inf_le_left)

end OAI.NumberTheory.BSD.RADCOM.Kernel
