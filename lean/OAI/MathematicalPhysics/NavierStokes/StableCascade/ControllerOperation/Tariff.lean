module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Root
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Basic
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Hooks
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated

/-!
# Arithmetic pricing

Account for the small polynomial hooks by the stage calculus.
On a ball of radius R we pay one price M both in `Arrow.Reg`
and for output size. In bilinear composition we may pay the
bilinear factor times the **square** of the price so far.
Without override here; with override use a constant arrow.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ControllerOperation

open Analysis.AsymptoticField RegularStages
open scoped FastCol

variable [Scale]

def gate (A B : VS) (R : ℝ) (f : A.X → B.X) (df : A.X → A.X → B.X) : A ⇝ B :=
  ⟨fun x => ‖x‖ ≤ R, f, df⟩

structure Tariff (A B : VS) (R M : ℝ)
    (f : A.X → B.X) (df : A.X → A.X → B.X) : Prop where
  radius : 1 ≤ R
  reg : (gate A B R f df).Reg M
  norm {x} : ‖x‖ ≤ R → ‖f x‖ ≤ M

namespace Tariff
open Arrow

variable {A B C D : VS} {R M N : ℝ}
  {f : A.X → B.X} {df : A.X → A.X → B.X}
  {g : A.X → C.X} {dg : A.X → A.X → C.X}

lemma mono (h : Tariff A B R M f df) (b : M ≤ N) : Tariff A B R N f df :=
  ⟨h.radius, h.reg.mono b, fun hx => (h.norm hx).trans b⟩

/-- Install a ball qualification. -/
lemma ball {a : A ⇝ B} (h : a.Reg M) (r : 1 ≤ R)
    (ok : ∀ {x}, ‖x‖ ≤ R → a.Ok x) : (gate A B R a.out a.push).Reg M :=
  h.withGate _ ok fun hx hy => um_transfer hx hy ((inv_le_one_of_one_le₀ h.one).trans r)

lemma input (A : VS) (h : 1 ≤ R) : Tariff A A R R (fun x => x) (fun _ v => v) :=
  ⟨h, ball (reg_id.mono h) h fun _ => trivial, fun hx => hx⟩

lemma pair (hf : Tariff A B R M f df) (hg : Tariff A C R M g dg) :
    Tariff A (B ×ₚ C) R M (fun x => (f x, g x)) (fun x v => (df x v, dg x v)) :=
  ⟨hf.radius, ball (hf.reg.prod hg.reg) hf.radius fun hx => ⟨hx, hx⟩,
    fun hx => max_le (hf.norm hx) (hg.norm hx)⟩

lemma add {g : A.X → B.X} {dg}
    (hf : Tariff A B R M f df) (hg : Tariff A B R M g dg) :
    Tariff A B R M (fun x => f x + g x) (fun x v => df x v + dg x v) :=
  ⟨hf.radius, ball (hf.reg.plus hg.reg) hf.radius fun hx => ⟨hx, hx⟩,
    fun hx => um_add (hf.norm hx) (hg.norm hx)⟩

lemma lin' (hf : Tariff A B R M f df) (C : VS)
    {L : B.X →L[𝓡] C.X} (n : 1 ≤ N) (niL : NearlyInternal L) (hL : ‖L‖ ≤ N) :
    Tariff A C R (N * M) (fun x => L (f x)) (fun x v => L (df x v)) where
  radius := hf.radius
  reg := ball ((reg_clm _ n niL hL).comp hf.reg) hf.radius fun hx => ⟨hx, trivial⟩
  norm hx := (L.le_of_opNorm_le hL _).trans
    (mul_le_mul_of_nonneg_left (hf.norm hx) (zero_le_one.trans n))

lemma lin (hf : Tariff A B R M f df) (C : VS)
    {L : B.X →L[𝓡] C.X} {L₀} (hL : LinDesc L L₀) :
    Tariff A C R M (fun x => L (f x)) (fun x v => L (df x v)) :=
  (hf.lin' C le_rfl hL.ni hL.norm).mono (one_mul M).le

lemma fst {f : A.X → (B ×ₚ C).X} {df}
    (hf : Tariff A (B ×ₚ C) R M f df) :
    Tariff A B R M (fun x => (f x).1) (fun x v => (df x v).1) :=
  (hf.lin' B (L := ContinuousLinearMap.fst 𝓡 B.X C.X) le_rfl NearlyInternalOn.id.fst
    (ContinuousLinearMap.norm_fst_le ..)).mono (one_mul M).le

lemma snd {f : A.X → (B ×ₚ C).X} {df}
    (hf : Tariff A (B ×ₚ C) R M f df) :
    Tariff A C R M (fun x => (f x).2) (fun x v => (df x v).2) :=
  (hf.lin' C (L := ContinuousLinearMap.snd 𝓡 B.X C.X) le_rfl NearlyInternalOn.id.snd
    (ContinuousLinearMap.norm_snd_le ..)).mono (one_mul M).le

/-- Composition with `Arrow.Bi`. We choose the other order of summands. -/
lemma bil' (hf : Tariff A B R M f df) (hg : Tariff A C R M g dg)
    {p} (h : Bi B C D p N) :
    Tariff A D R (N * M * M) (fun x => p (f x) (g x))
      (fun x v => p (f x) (dg x v) + p (df x v) (g x)) := by
  have F := hf.pair hg
  refine ⟨hf.radius, ?_, ?_⟩
  · rw [show (fun x v => p (f x) (dg x v) + p (df x v) (g x)) =
          (fun x v => p (df x v) (g x) + p (f x) (dg x v)) from
          funext fun _ => funext fun _ => add_comm ..]
    exact ball ((h.reg hf.reg.one).comp F.reg) hf.radius fun hx => ⟨hx, F.norm hx⟩
  · intro x hx
    have nn := zero_le_one.trans h.one
    exact (h.bound ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hf.norm hx) nn)
      (hg.norm hx) (norm_nonneg _) (mul_nonneg nn hf.reg.nonneg))

lemma bil (hf : Tariff A B R M f df) (hg : Tariff A C R M g dg)
    (D : VS) {p : B.X →L[𝓡] C.X →L[𝓡] D.X} {p₀} (hp : BiDesc p p₀) :
    Tariff A D R (M * M) (fun x => p (f x) (g x))
      (fun x v => p (f x) (dg x v) + p (df x v) (g x)) :=
  (hf.bil' hg (D := D) (bi_clm p le_rfl hp.ni hp.norm)).mono (by rw [one_mul])

lemma smul_le (a : 𝓡) : ‖a • ContinuousLinearMap.id 𝓡 B.X‖ ≤ ‖a‖ :=
  (norm_smul_le ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)

lemma smul' (hf : Tariff A B R M f df)
    {c : 𝓡} (n : 1 ≤ N) (h : ‖c‖ ≤ N) :
    Tariff A B R (N * M) (fun x => c • f x) (fun x v => c • df x v) :=
  hf.lin' B n ((NearlyInternalOn.const c).smul NearlyInternalOn.id) ((smul_le c).trans h)

lemma smul (hf : Tariff A B R M f df)
    (c : 𝓡) (h : ‖c‖ ≤ 1) :
    Tariff A B R M (fun x => c • f x) (fun x v => c • df x v) :=
  (hf.smul' le_rfl h).mono (one_mul M).le

lemma scalar {f : A.X → 𝓡} {df}
    (hf : Tariff A VS.r R M f df) (hg : Tariff A C R M g dg) :
    Tariff A C R (M * M) (fun x => f x • g x)
      (fun x v => f x • dg x v + df x v • g x) := by
  exact (hf.bil' hg (bi_smul _)).mono (by rw [one_mul])

lemma squared (hf : Tariff A B R M f df) : Tariff A B R (M * M) f df :=
  hf.mono (le_mul_of_one_le_right hf.reg.nonneg hf.reg.one)

end Tariff

/-! ## The signal hooks -/

open ResponseSwitch
variable [p : Params] (d : ℕ → Dim)
open Budget (fee one_le_fee)

omit p in
lemma choice_reg (k : Knobs d) : (choose d k).Reg 1 := by
  let A := VS.of (Table .late d)
  let B := Late d
  cases k with
  | none => exact Arrow.reg_snd (A := A) (B := B)
  | some s =>
    apply Arrow.reg_clm (A := A ×ₚ B) (B := B)
      ((select s).comp (ContinuousLinearMap.fst ..)) le_rfl
    · exact ⟨fun i z e => z.1 e (reprSeq s i e), fun _ _ _ h =>
        select_represents (represents_reprSeq s) h.fst⟩
    · exact ((select s).opNorm_comp_le _).trans (ProductBound.le_one (select_norm s)
        (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))

omit p in
lemma one_percent : ‖(1/100 : 𝓡)‖ ≤ 1 := by
  simp

abbrev Bill (R M : ℝ) {A B} (a : A ⇝ B) :=
  Tariff A B R M a.out a.push

variable [Separated p]

lemma sound_bill : Bill (fee 929.34) (fee 929.35) (sense d) := by
  have t := Tariff.input (Late d ×ₚ Y d ×ₚ Y d) (one_le_fee 929.34)
  have hear₀ := ((t.snd.fst.bil t.snd.snd (Y d) chad_desc).smul _ one_percent).mono
    (by trop [] : _ ≤ fee 929.35)
  have ti := fun c => t.fst.lin (Y d) (tune_desc d c)
  have tsum := (((ti 0).add (ti 1)).add (ti 2)).mono
    (by trop [] : _ ≤ fee 929.35)
  simpa only [Bill, sense, sound, hear, Fin.sum_univ_three, smul_add] using hear₀.add tsum

lemma drive_bill : Bill (fee 929.34) (fee 929.35) (drive d) := by
  have t := Tariff.input (Late d ×ₚ U d ×ₚ VS.r ×ₚ U d) (one_le_fee 929.34)
  exact ((t.snd.fst.bil t.snd.snd.snd (U d) chad_desc).add
    (t.snd.snd.fst.scalar (t.fst.lin (U d) (static_desc d)))).mono (by trop [])

omit [Separated p] in
lemma norm_launch : ‖(launchGain : 𝓡)‖ ≤ Real.exp (p.B 910) :=
  (norm_cpowN _).le

omit [Scale] in
lemma launch_one : 1 ≤ Real.exp (p.B 910) :=
  Real.one_le_exp (by separate)

lemma meter_bill : Bill (fee 929.34) (fee 929.39) (meter d) := by
  have t := Tariff.input (Early d ×ₚ U d ×ₚ U d) (one_le_fee 929.34)
  have c := (t.snd.fst.bil t.snd.snd (U d) chad_desc).lin (Meter d)
    (cpull_desc (fun _ => Prod.snd))
  exact (((t.fst.lin (Meter d) (grid_desc d)).squared.bil c (Meter d) chad_desc).smul'
    launch_one norm_launch).mono (by trop [])

/-- A bound on width. -/
abbrev Small (J : ℕ → Type) [∀ i, Fintype (J i)] :=
  PolyCard J ∧ ‖laneCount J‖ ≤ Real.exp Expo.visc

lemma Small.bi {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    (h : Small J) :
    Arrow.Bi (VS.of (MatR I J)) (VS.of (ArrR J)) (VS.of (ArrR I))
      (fun a x => cmat a x) (Real.exp Expo.visc) :=
  Arrow.bi_clm (A := VS.of (MatR I J)) (B := VS.of (ArrR J)) (C := VS.of (ArrR I))
    cmat (Real.one_le_exp (by separate : 0 ≤ Expo.visc)) (cmat_desc h.1).ni
    ((cmat_desc h.1).norm.trans h.2)

lemma launch_bill (h : Small fun i => (d i).U) :
    Bill (fee 929.36) (fee 929.39) (launch d none) := by
  have t := Tariff.input (Early d ×ₚ U d ×ₚ U d) (one_le_fee 929.36)
  have g := t.fst.lin (Meter d) (grid_desc d)
  have a := t.snd.fst.bil t.snd.snd (U d) chad_desc
  have b := t.fst.lin (Z d) (bias_desc d)
  have dmul := g.squared.bil' a (D := Z d) h.bi
  exact ((dmul.smul' launch_one norm_launch).mono (by trop [] : _ ≤ fee 929.39)).add
    ((b.smul 2 (by simp)).mono (by trop []))

lemma control_bill (h : Small fun i => (d i).Cell) :
    Bill (fee 929.9) (fee 939.1) (control d) := by
  have t := Tariff.input (Late d ×ₚ Y d ×ₚ Tape d) (one_le_fee 929.9)
  have g := t.fst.lin (Bank d) (ctrl_desc d)
  have a := t.snd.lin (Tape d) (head_desc d)
  have dmul := g.bil' a (D := U d) h.bi
  exact (dmul.smul' (c := controlGain) (one_le_fee 939) (norm_cpowN _).le).mono (by trop [])

lemma launch_reg (h : Small fun i => (d i).U) (j) :
    (launch d j).Reg (fee 929.39) := by
  have l : (launch d none).Reg (fee 929.39) := (launch_bill d h).reg
  cases j with
  | none => exact l
  | some z =>
    exact Tariff.ball ((Arrow.reg_const z).mono l.one) (one_le_fee _) fun _ => trivial

theorem rated (h : Small fun i => (d i).U) (g : Small fun i => (d i).Cell) : Rated d where
  choice := choice_reg d
  emits := Arrow.reg_clm (pigment d) le_rfl (pigment_desc d).ni (pigment_desc d).norm
  senses := ((sound_bill d).reg).mono (by trop [])
  sound := (sound_bill d).norm
  drives := ((drive_bill d).reg).mono (by trop [])
  lights := launch_reg d h
  meters := (meter_bill d).reg
  controls := (control_bill d g).reg

omit [Separated p] in
lemma small {J : ℕ → Type} [∀ i, Fintype (J i)]
    (h : (fun i => (Fintype.card (J i) : ℝ)) ≼ scalePower Expo.visc) : Small J := by
  have a : PolyCard J := ⟨_, h⟩
  exact ⟨a, a.rep.norm_le_exp_iff.mpr h⟩

open Width
variable [Width] [Delayed]

lemma rating
    (hu : (fun i => ((panel i).u : ℝ)) ≼ scalePower Expo.visc)
    (hy : (fun i => ((panel i).y : ℝ)) ≼ scalePower Expo.visc) :
    HookRating := by
  have a : Small (fun i => (panel i).U) := small (hu.congr
    (holds_of_all fun _ => by rw [Fintype.card_fin]))
  have b : Small (fun i => (panel i).Cell) := by
    refine small ?_
    have hc := (Growth.const ((Budget.depth + 1 : ℕ) : ℝ)).mul (hy.add hu)
    rw [one_mul] at hc
    apply hc.congr (holds_of_all fun i => ?_)
    rw [Fintype.card_prod, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Delayed.delay,
      Nat.cast_mul, Nat.cast_add ((panel i).y)]
    rfl
  exact ⟨rated _ a b, a.1, b.1⟩

end StableCascade.ControllerOperation

namespace StableCascade.ControllerOperation
open Analysis.AsymptoticField Width

public theorem pay : WStep (Narrow Delayed) (: HookRating) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  have h : scalePower (Expo.visc * 0.00001) ≼ scalePower Expo.visc :=
    growth_scalePower_iff.mpr (by separate)
  exact rating (Narrow.u.trans h) (Narrow.y.trans h)

end StableCascade.ControllerOperation

end

end OAI.MathematicalPhysics.NavierStokes
