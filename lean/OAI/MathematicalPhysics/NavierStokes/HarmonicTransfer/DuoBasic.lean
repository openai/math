module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frequency
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section

namespace HarmonicTransfer

class Challenge where
  goal : Width

variable [Challenge]

class NarrowOnly : Prop where
  eq : Challenge.goal = .narrow

/-- Broad target (in addition to the narrow reference). -/
class WideOnly : Prop where
  eq : Challenge.goal = .wide

@[ext] structure World where
  width : Width
  fits : Challenge.goal = .narrow → width = .narrow
  deriving DecidableEq

abbrev Duo (E : Type*) := World → E

namespace World

def dry : World := ⟨.narrow, fun _ => rfl⟩
def wet : World := ⟨Challenge.goal, id⟩

@[simp] theorem width_dry : dry.width = .narrow := rfl
@[simp] theorem width_wet : wet.width = Challenge.goal := rfl

theorem eq_dry (h : Challenge.goal = .narrow) (w : World) : w = dry := World.ext (w.fits h)

theorem dry_or_wet (w : World) : w = dry ∨ w = wet := by
  cases h : w.width with
  | narrow => exact .inl (World.ext h)
  | wide =>
    cases hh : Challenge.goal with
    | narrow => exact .inl (eq_dry hh w)
    | wide => exact .inr (World.ext (h.trans hh.symm))

instance : Fintype World := ⟨{dry, wet}, fun w => by simpa using w.dry_or_wet⟩

/-- Case split: dry or wet. In case of coincidence returns the first. -/
def split {α : Type*} (x y : α) : Duo α :=
  fun i => match i.width with
    | .narrow => x
    | .wide => y

variable {α : Type*}

@[simp] lemma split_dry (x y : α) : split x y dry = x := rfl

variable [WideOnly]

lemma wet_wide : wet.width = .wide := WideOnly.eq

@[simp] lemma split_wet (x y : α) : split x y wet = y := by
  unfold split; rw [wet_wide]

end World

end HarmonicTransfer
end

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField Set
open scoped Pointwise

/-! ## Normalized difference -/

variable [Scale]

/-- The scale of the gap between worlds. -/
abbrev duoGap : 𝓡 := cpowN (-1e32)

theorem duoGap_ne : duoGap ≠ 0 := (cpowN_pos _).ne'

theorem norm_duoGap_lt : ‖duoGap‖ < 1 := by
  rw [norm_cpowN]
  exact Real.exp_lt_one_iff.mpr (by norm_num)

theorem norm_duoGap_le : ‖duoGap‖ ≤ 1 := norm_duoGap_lt.le

variable [Challenge] {X Y : Type*}

/-- Normalized difference. -/
def duoDiff [Sub X] [SMul 𝓡 X] (x : Duo X) : X :=
  duoGap⁻¹ • (x .wet - x .dry)

section Algebra

variable [AddCommGroup X] [Module 𝓡 X]

theorem smul_duoDiff (x : Duo X) : duoGap • duoDiff x = x .wet - x .dry :=
  smul_inv_smul₀ duoGap_ne _

theorem duoDiff_add (x y : Duo X) : duoDiff (x + y) = duoDiff x + duoDiff y := by
  unfold duoDiff
  rw [← smul_add, Pi.add_apply, Pi.add_apply, add_sub_add_comm]

theorem duoDiff_const (a : X) : duoDiff (fun _ => a) = 0 := by simp [duoDiff]

@[simp] theorem duoDiff_zero : duoDiff (0 : Duo X) = 0 := duoDiff_const _

theorem duoDiff_smul (a : 𝓡) (x : Duo X) :
    duoDiff (a • x) = a • duoDiff x := by
  unfold duoDiff
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, smul_comm]

def duoDiffLinear : Duo X →ₗ[𝓡] X where
  toFun := duoDiff
  map_add' := duoDiff_add
  map_smul' := duoDiff_smul

theorem duoDiff_neg (x : Duo X) : duoDiff (-x) = -duoDiff x :=
  map_neg duoDiffLinear x

theorem duoDiff_sub (x y : Duo X) : duoDiff (x - y) = duoDiff x - duoDiff y :=
  map_sub duoDiffLinear x y

theorem wet_eq (x : Duo X) : x .wet = x .dry + duoGap • duoDiff x := by
  rw [smul_duoDiff, add_sub_cancel]

variable [AddCommGroup Y] [Module 𝓡 Y]

theorem duoDiff_prod (x : Duo X) (y : Duo Y) :
    duoDiff (fun i => (x i, y i)) = (duoDiff x, duoDiff y) := rfl

theorem duoDiff_fst (z : Duo (X × Y)) :
    duoDiff (fun i => (z i).1) = (duoDiff z).1 := rfl

theorem duoDiff_snd (z : Duo (X × Y)) :
    duoDiff (fun i => (z i).2) = (duoDiff z).2 := rfl

theorem duoDiff_map {F : Type*} [FunLike F X Y] [LinearMapClass F 𝓡 X Y]
    (f : F) (x : Duo X) : duoDiff (fun i => f (x i)) = f (duoDiff x) := by
  rw [duoDiff, duoDiff, map_smul, map_sub]

end Algebra

theorem duoDiff_mul [Ring X] [Algebra 𝓡 X] (x y : Duo X) :
    duoDiff (x * y) = duoDiff x * y .dry + x .wet * duoDiff y := by
  unfold duoDiff
  rw [Pi.mul_apply, Pi.mul_apply, smul_mul_assoc, mul_smul_comm, ← smul_add, mul_sub, sub_mul,
    add_comm, sub_add_sub_cancel]

/-! ## Boxes of pairs -/

section
variable [Sub X] [SMul 𝓡 X]

/-- The same constraints on values in each world (at the world's own width)
and on their normalized difference (at the goal width). -/
def duoSet (B : Width → Set X) : Set (Duo X) :=
  {x | (∀ i, x i ∈ B i.width) ∧ duoDiff x ∈ B Challenge.goal}

theorem mem_duoSet {B : Width → Set X} {x : Duo X} :
    x ∈ duoSet B ↔ (∀ i, x i ∈ B i.width) ∧ duoDiff x ∈ B Challenge.goal := Iff.rfl

theorem duoSet_prod {s : Width → Set X} {t : Width → Set Y}
    [Sub Y] [SMul 𝓡 Y]
    {x : Duo X} {y : Duo Y} (hx : x ∈ duoSet s) (hy : y ∈ duoSet t) :
    (fun w => (x w, y w)) ∈ duoSet (fun v => s v ×ˢ t v) :=
  ⟨fun w => ⟨hx.1 w, hy.1 w⟩, hx.2, hy.2⟩

end

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]

def duoDiffL : Duo X →L[𝓡] X where
  __ := duoDiffLinear
  cont := continuous_const.smul ((continuous_apply _).sub (continuous_apply _))

section Boxes

variable {s t : Width → Set X}

theorem duoSet_mono (h : ∀ w, s w ⊆ t w) : duoSet s ⊆ duoSet t :=
  fun _ hx => ⟨fun i => h _ (hx.1 i), h _ hx.2⟩

theorem smul_duoSet {c : 𝓡} (hc : c ≠ 0) (s : Width → Set X) :
    c • duoSet s = duoSet (fun w => c • s w) := by
  ext x
  simp only [mem_duoSet, mem_smul_set_iff_inv_smul_mem₀ hc, duoDiff_smul, Pi.smul_apply]

private theorem duoSet_eq :
    duoSet s = univ.pi (fun i : World => s i.width) ∩ duoDiffL ⁻¹' s Challenge.goal := by
  ext x
  simp only [mem_duoSet, mem_inter_iff, mem_pi, mem_univ, forall_true_left,
    mem_preimage]
  rfl

theorem isDisk_duoSet (h : ∀ w, IsDisk (s w)) : IsDisk (duoSet s) := by
  rw [duoSet_eq]
  exact (IsDisk.pi fun _ _ => h _).inter ((h _).preimage _)

theorem isClosed_duoSet (h : ∀ w, IsClosed (s w)) : IsClosed (duoSet s) := by
  rw [duoSet_eq]
  exact (isClosed_set_pi fun _ _ => h _).inter ((h _).preimage duoDiffL.continuous)

theorem saturated_duoSet (h : ∀ i : World, Saturated (s i.width)) : Saturated (duoSet s) := by
  rw [duoSet_eq]
  exact (Saturated.pi fun i _ => h i).inter ((h .wet).preimage _)

theorem isBox_duoSet (h : ∀ w, IsBox (s w)) : IsBox (duoSet s) :=
  ⟨isDisk_duoSet (fun w => (h w).toIsDisk), isClosed_duoSet (fun w => (h w).isClosed),
    (Bornology.IsBounded.pi fun i : World => (h i.width).isBounded).subset
      fun _ hx i _ => hx.1 i⟩

end Boxes

/-! ## Propagation for rigid maps

We give two versions of the change estimate:

* `duo_schwarz` near a constant pair. No saturation needed; uses a strict
  slack factor.
* `duoSet_schwarz` near **any** pair. For saturated targets, no slack.
-/

variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

section

variable {a : Width → Set X} {x : Duo X} {δ : 𝓡}

theorem duo_delta (h : x ∈ δ • duoSet a) (w) : x w ∈ δ • a w.width := by
  rcases h with ⟨z, hz, rfl⟩
  exact ⟨_, hz.1 w, rfl⟩

variable [IsUltrametricDist Y] [CompleteSpace Y]

/-- A fixed formula (in both worlds) allows propagating two-scale
estimates near a constant pair. -/
theorem duo_schwarz {b : Width → Set Y} {f : X → Y}
    (ha : ∀ w : World, IsBox (a w.width)) (hb : ∀ w : World, IsBox (b w.width))
    (hf : ∀ w : World, RigOn f (a w.width))
    (hm : ∀ w : World, MapsTo f (a w.width) (b w.width))
    {θ : 𝓡} (hδ : ‖δ‖ < 1) (hθ : ‖δ‖ < ‖θ‖)
    {y : X} (hy : ∀ w : World, y ∈ a w.width)
    (hx : (fun w => x w - y) ∈ δ • duoSet a) :
    (fun w => f (x w) - f y) ∈ θ • duoSet b := by
  have single (w : World) := show x w - y ∈ δ • a w.width from duo_delta hx w
  rw [smul_duoSet (norm_pos_iff.mp ((norm_nonneg _).trans_lt hθ))]
  refine ⟨fun w => (hf w).schwarz (ha w).toIsDisk (hb w).toIsDisk (hb w).isClosed
    (hm w) hδ hθ (hy w) (single w), ?_⟩
  have hcross : x .wet - x .dry ∈ (duoGap * δ) • a Challenge.goal := by
    rcases hx with ⟨z, hz, he⟩
    have h (w) : δ • z w = x w - y := congrFun he w
    refine ⟨_, hz.2, ?_⟩
    change (duoGap * δ) • duoDiff z = _
    rw [mul_comm, mul_smul, smul_duoDiff, smul_sub, h, h, sub_sub_sub_cancel_right]
  have had := (ha .wet).toIsDisk
  have wet : x .wet ∈ a Challenge.goal := by
    simpa using had.add (had.smul_subset hδ.le (single .wet)) (hy .wet)
  have d : ‖duoGap * δ‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) norm_duoGap_le).trans_lt hδ
  have dry : x .dry ∈ a Challenge.goal := by
    simpa using had.sub wet (had.smul_subset d.le hcross)
  have c : ‖duoGap * δ‖ < ‖duoGap * θ‖ := by
    rw [norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_left hθ (norm_pos_iff.mpr duoGap_ne)
  rw [duoDiff, sub_sub_sub_cancel_right, ← mem_smul_set_iff_inv_smul_mem₀ duoGap_ne,
    smul_smul]
  exact (hf .wet).schwarz had (hb .wet).toIsDisk (hb .wet).isClosed
    (hm .wet) d c dry hcross

end

variable {a : Set X} {b : Set Y} {s : Width → Set X} {t : Width → Set Y} {f : X → Y}

/-- For a disk, both-world membership holds if `.wet` and difference belong. -/
theorem dry_mem_of_wet (ha : IsDisk a) {x : Duo X}
    (hx : x .wet ∈ a) (hd : duoDiff x ∈ a) : x .dry ∈ a := by
  have h := ha.smul norm_duoGap_le hd
  rw [smul_duoDiff] at h
  simpa using ha.sub hx h

/-- Lift rigidity (static width-dependent domain `s`). -/
theorem rigOn_duoSet (hf : ∀ w : World, RigOn f (s w.width)) :
    RigOn (fun x w => f (x w)) (duoSet s) :=
  RigOn.pi fun w => (hf w).comp (rigOn_apply w) fun _ hx => hx.1 w

variable [IsUltrametricDist Y] [CompleteSpace Y]

/-- Difference estimate: `a` is the wide disk. -/
theorem duoDiff_mem (ha : IsDisk a) (hb : IsDisk b) (hc : IsClosed b) (hs : Saturated b)
    (hf : RigOn f a) (hm : MapsTo f a b) {x : Duo X}
    (hx : x .wet ∈ a) (hd : duoDiff x ∈ a) :
    duoDiff (fun w => f (x w)) ∈ b :=
  hf.inv_smul_sub_mem ha hb hc hs hm norm_duoGap_lt
    (dry_mem_of_wet ha hx hd) hd

/-- Pointwise bounds + fixed formulas give paired bounds. -/
theorem mapsTo_duoSet
    (ha : IsDisk (s Challenge.goal))
    (hb : IsDisk (t Challenge.goal)) (hc : IsClosed (t Challenge.goal))
    (hs : Saturated (t Challenge.goal))
    (hf : RigOn f (s Challenge.goal)) (hm : ∀ w : World, MapsTo f (s w.width) (t w.width)) :
    MapsTo (fun x w => f (x w)) (duoSet s) (duoSet t) :=
  fun _ hx =>
    ⟨fun w => hm w (hx.1 w),
      duoDiff_mem ha hb hc hs hf (hm .wet) (hx.1 .wet) hx.2⟩

/-- Schwarz estimate on paired values. -/
theorem duoSet_schwarz
    (ha : ∀ v, IsDisk (s v))
    (hb : ∀ v, IsDisk (t v)) (hc : ∀ v, IsClosed (t v)) (hs : ∀ v, Saturated (t v))
    (hf : ∀ w : World, RigOn f (s w.width))
    (hm : ∀ w : World, MapsTo f (s w.width) (t w.width))
    {δ : 𝓡} (hδ : ‖δ‖ < 1)
    {x y : Duo X} (hy : y ∈ duoSet s) (h : δ⁻¹ • (x - y) ∈ duoSet s) :
    δ⁻¹ • (fun w => f (x w) - f (y w)) ∈ duoSet t :=
  (rigOn_duoSet hf).inv_smul_sub_mem (isDisk_duoSet ha) (isDisk_duoSet hb)
    (isClosed_duoSet hc) (saturated_duoSet (fun _ => hs _))
    (mapsTo_duoSet (ha _) (hb _) (hc _) (hs _) (hf .wet) hm) hδ hy h

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
