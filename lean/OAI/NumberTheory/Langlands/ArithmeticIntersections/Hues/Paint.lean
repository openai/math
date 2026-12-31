module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Page
import OAI.NumberTheory.Langlands.Study.StudyWittModule

/-!
# Analytic matrices, pair operations, boxes
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Digit BLine

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {D E : Type} [AddCommGroup D] [AddCommGroup E]

variable {F : Type} [AddCommGroup F]

local notation:25 D₁:25 " ⟶ₚ " D₂:25 => DA p D₁ →ₗ[A] DA p D₂

lemma Painted.of_cols {m : ℝ → K → (D ⟶ₚ E)} (hs : StepOn m (slit p))
    (h : ∀ u ∈ slit p, ∀ d : D, S.MRegOn V (fun z => m u z (DA.ι p d))) :
    Painted S V m := by
  refine ⟨hs, fun u hu x => ?_⟩
  induction x using DA.induction_on with
  | smul a d =>
    simp only [map_smul]
    exact (h u hu d).smul (Study.wRegOn_const _)
  | add _ _ hx hy =>
    simp only [map_add]
    exact hx.add hy

lemma painted_const (m : D ⟶ₚ E) : Painted S V (fun _ _ => m) :=
  ⟨StepOn.const _, fun _ _ _ => Study.mRegOn_const _⟩

lemma Painted.add {m n : ℝ → K → (D ⟶ₚ E)}
    (hm : Painted S V m) (hn : Painted S V n) :
    Painted S V (fun u z => m u z + n u z) :=
  ⟨hm.step.map₂ hn.step (fun f g z => f z + g z),
   fun u hu x => (hm.ink u hu x).add (hn.ink u hu x)⟩

private lemma mReg_app {m : K → (D ⟶ₚ E)} (hm : ∀ x, S.MRegOn V (fun z => m z x))
    {x : K → DA p D} (hx : S.MRegOn V x) :
    S.MRegOn V (fun z => m z (x z)) := by
  induction hx with
  | atom h x => simp only [map_smul]; exact (hm x).smul h
  | add _ _ i j => simp only [map_add]; exact i.add j
  | congr _ he i =>
    exact i.congr (fun d hd => (he d hd).mono fun z e => congrArg (m z) e)

lemma Painted.comp {m : ℝ → K → (E ⟶ₚ F)} {n : ℝ → K → (D ⟶ₚ E)}
    (hm : Painted S V m) (hn : Painted S V n) :
    Painted S V (fun u z => m u z ∘ₗ n u z) :=
  ⟨hm.step.map₂ hn.step (fun f g z => f z ∘ₗ g z),
   fun u hu x => mReg_app (hm.ink u hu) (hn.ink u hu x)⟩

open AddMonoidHom (inl inr fst snd)

def pairMap (m : D ⟶ₚ E) (n : D ⟶ₚ F) : D ⟶ₚ E × F :=
  DA.map p (inl E F) ∘ₗ m + DA.map p (inr E F) ∘ₗ n

def copairMap (m : D ⟶ₚ F) (n : E ⟶ₚ F) : D × E ⟶ₚ F :=
  m ∘ₗ DA.map p (fst D E) + n ∘ₗ DA.map p (snd D E)

lemma Painted.pair {m : ℝ → K → (D ⟶ₚ E)} {n : ℝ → K → (D ⟶ₚ F)}
    (hm : Painted S V m) (hn : Painted S V n) :
    Painted S V (fun u z => pairMap (m u z) (n u z)) :=
  ((painted_const _).comp hm).add ((painted_const _).comp hn)

lemma Painted.copair {m : ℝ → K → (D ⟶ₚ F)} {n : ℝ → K → (E ⟶ₚ F)}
    (hm : Painted S V m) (hn : Painted S V n) :
    Painted S V (fun u z => copairMap (m u z) (n u z)) :=
  (hm.comp (painted_const _)).add (hn.comp (painted_const _))

lemma comap_pairMap (m : D ⟶ₚ E) (n : D ⟶ₚ F) (X : DRaw p E) (Y : DRaw p F) :
    (dprod X Y).comap (locMap (pairMap m n)) =
      X.comap (locMap m) ⊓ Y.comap (locMap n) := by
  rw [pairMap, map_add, locMap_comp, locMap_comp, ← DA.loc, ← DA.loc]
  refine Submodule.ext fun x => ?_
  rw [Submodule.mem_comap, mem_dprod, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, map_add, map_add, DA.loc_fst_inl, DA.loc_fst_inr,
    DA.loc_snd_inl, DA.loc_snd_inr, add_zero, zero_add]
  rfl

lemma map_copairMap (m : D ⟶ₚ F) (n : E ⟶ₚ F) (X : DRaw p D) (Y : DRaw p E) :
    (dprod X Y).map (locMap (copairMap m n)) =
      X.map (locMap m) ⊔ Y.map (locMap n) := by
  rw [copairMap, map_add, locMap_comp, locMap_comp, ← DA.loc, ← DA.loc,
    dprod, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 2 <;> refine LinearMap.ext fun x => ?_
  · rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      DA.loc_fst_inl, DA.loc_snd_inl, map_zero, add_zero]
  · rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      DA.loc_fst_inr, DA.loc_snd_inr, map_zero, zero_add]

lemma Rack.qshift_box (R : Rack p) (d : R.index → ℝ) (q : ℚ) :
    qshift q (R.box d) = R.box (fun i => q * logP p + d i) := by
  unfold Rack.box
  rw [← shift_q, ← dPi_shift]
  simp only [shift_q, qshift_shift]

lemma Rack.box_between (R : Rack p) (d : R.index → ℝ)
    {a b : ℝ} (ha : ∀ i, a ≤ d i) (hb : ∀ i, d i ≤ b) : Between a b (R.box d) :=
  Between.dPi fun i => ⟨shift_anti (hb i), shift_anti (ha i)⟩

lemma pane_between (P : Pane p D) (u : ℝ) (z : K)
    {a b : ℝ} (h : Between a b (P.rack.box (P.depth u))) :
    Between a b (P.cell u z) := by
  rw [Pane.cell, comap_locMap_equiv]
  exact h.map (map_std (P.basis u z).symm.surjective)

/-- Fixed-depth bounded shell. -/
structure Cubed (X : DShell p D) (w : ℝ) : Prop where
  valid : IsShell X
  depth : BDepth (-w) w X (-logP p) 0

variable {w : ℝ}

lemma Cubed.between {X : DShell p D} (h : Cubed X w) (hw : 0 ≤ w) :
    BetweenOn (-w) w X (-logP p) 0 := by
  simpa only [Real.exp_zero, mul_one] using h.depth.betweenOn (neg_nonpos.mpr hw) hw

variable [ShellAPI]

lemma Cubed.direct [Finite D] [PPower p D] [Finite E] [PPower p E]
    {X : DShell p D} {Y : DShell p E} (hX : Cubed X w) (hY : Cubed Y w) :
    Cubed (direct X Y) w :=
  ⟨hX.valid.direct hY.valid, fun _ hu => (hX.depth hu).dprod (hY.depth hu)⟩

lemma Depth.box {R : Rack p} {d : ℝ → R.index → ℝ} (h : Depth R w d) :
    Cubed (fun u => R.box (d u)) w := by
  refine ⟨?_, fun u hu => R.box_between _ (fun i => (abs_le.mp (h.bound u hu i)).1)
    (fun i => (abs_le.mp (h.bound u hu i)).2)⟩
  let X (i) : DShell p (R.slot i) := fun u => shift (d u i) (std p _)
  have hX i : IsShell (X i) :=
    ShellFacts.shift_var isShellOn_std (h.meas i) (fun u hu => h.bound u hu i)
  have e : (fun u => R.box (d u)) = directPi X := funext fun _ => (directPi_apply X _).symm
  rw [e]
  exact IsShellOn.directPi hX

lemma cubed_scalar [Finite D] [PPower p D] {a : ℝ} (h : |a| ≤ w) :
    Cubed (fun _ => shift a (std p (DA p D))) w := by
  have h' : Between (-w) w (shift a (std p (DA p D))) :=
    ⟨shift_anti (abs_le.mp h).2, shift_anti (abs_le.mp h).1⟩
  exact ⟨ShellFacts.step (StepOn.const _) (fun _ _ => h'.isLat), fun _ _ => h'⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues
