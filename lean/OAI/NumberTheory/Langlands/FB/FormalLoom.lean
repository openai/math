module

public import OAI.NumberTheory.Langlands.QLinear.QLinear
import OAI.NumberTheory.Langlands.FB.FBIso

import OAI.NumberTheory.Langlands.Length.Recover
import OAI.NumberTheory.Langlands.FB.Prefix
import OAI.NumberTheory.Langlands.Length.WinProfile

public import OAI.NumberTheory.Langlands.Transverse.Loom.Window.FlatLoom
public import OAI.CategoryTheory.Langlands.WinPP
public import OAI.NumberTheory.Langlands.CoreBasic
import OAI.CategoryTheory.Langlands.TailTensorLength
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Profile-reading hypotheses for formal bundles

Here a formal window is indexed by width only (central parameters).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FB

open CategoryTheory.Langlands

open scoped Ac
open Transverse MeasureTheory

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C]

theorem evals_separate : Depths.Separating (evlen (C := C)) where
  nonempty := (evalLaw C).nonempty_of_neZero
  sep {X S T} h k := by
    have a : (len C).sb S = (len C).sb T := by
      unfold Length.sb
      rw [← integral_evlen,← integral_evlen]
      congr 1; funext e; exact k e
    by_contra n
    exact ((len_faithful C).sb_strictMono X (lt_of_le_of_ne h n)).ne a
  law i := {
    tensor := profile_tensor i
    kill {X Y d} hx := hx.tensor_right _
  }

variable (C) in
def loom (d : ℝ) : Loom (FB C) C where
  F := win d
  pp := winTensorPP C d

theorem loom_window {d : ℝ} (hd : 0 < d) : (loom C d).Window d evlen where
  pos := hd
  sep := evals_separate
  flat X i := (evlen i).flat_win X d
  tensor X Y := by
    refine ⟨.refl _,fun U => ?_,fun V => ?_⟩
    · erw [IsoA.refl_hom,Mor.aid_push]; rfl
    erw [IsoA.refl_hom,Mor.aid_push]
    exact winTensorPP_lcyl X V

/-- A size witness at its second moment has constant evaluated rank. -/
theorem constant_rank_of_square (A : FB C) (a : ℝ)
    (h : len C (win 1 A) = a)
    (k : len C (win 1 (A ⊗ₒ A)) = a^2)
    (e : Eval C) : evlen e (win 1 A) = a := by
  let X := win 1 A
  let Y := win 1 (A ⊗ₒ A)
  let f := fun w => evlen w Y - (2*a)*evlen w X + a^2
  have cf : Continuous f := ((continuous_evlen _).sub
    (continuous_const.mul (continuous_evlen _))).add continuous_const
  have eqn (w) : f w = (evlen w X - a)^2 := by
    have p : evlen w Y = evlen w X * evlen w X :=
      evlen_win_tensor w A (killed_win _ _)
    unfold f; rw [p]; ring
  have z : ∫ w, f w ∂evalLaw C = 0 := by
    have hi : Integrable (fun e => evlen e Y - 2*a*evlen e X) (evalLaw C) :=
      (integrable_evlen _).sub ((integrable_evlen _).const_mul _)
    unfold f
    rw [integral_add hi (integrable_const _),
      integral_sub (integrable_evlen _) ((integrable_evlen _).const_mul _),integral_const_mul,
      integral_const,probReal_univ,one_smul,integral_evlen,integral_evlen,h,k]
    ring
  have : f = (fun _ => 0) := by
    refine Measure.eq_of_ae_eq (μ := evalLaw C) ?_ cf continuous_const
    exact (integral_eq_zero_iff_of_nonneg (fun w => by rw [eqn]; positivity) (cf.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).mp z
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((eqn e).symm.trans (congrFun this _)))

/-- Coherent ribbons imply the hypothesis on size availability
for formal transverse projection, even assuming the size specification
only in ordinary rank. -/
theorem sizes_of_ribbons
    (I : {a : ℝ // 0 < a} → FB C)
    (size : ∀ a, len C (win 1 (I a)) = a)
    (mul : ∀ a b, Nonempty (IsoA (I a ⊗ₒ I b) (I ⟨a*b,mul_pos a.2 b.2⟩))) :
    ∀ a : ℝ, 0 < a → ∃ A : FB C, ∀ e, evlen e (win 1 A) = a := by
  intro a ha
  let p : {a : ℝ // 0 < a} := ⟨a,ha⟩
  refine ⟨I p, fun e => constant_rank_of_square _ _ (size p) ?_ e⟩
  rw [(len C).iso (((win 1).map_isIso (mul p p).some.hom_isIso).iso), size, sq]

end OAI.NumberTheory.Langlands.FB

namespace OAI.NumberTheory.Langlands.FB
open scoped Ac

theorem qlinear_win (C : Ac) [Abel C] [Tau C] [QLinear C] : QLinear (FB C) where
  isIso_nsmul_aid X n hn := by
    let f := n • aid X
    have h (d) : ((win d).map f).IsIso := by
      have hm : (win d).map f = n • (win d).map (aid X) :=
        map_nsmul ((win d).mapHom _ _) _ _
      rw [hm,AF.map_aid]
      exact QLinear.isIso_nsmul_aid _ _ hn
    exact (mkIso (fun d => (h d).iso) (fun k => down_nat f k)).hom_isIso

end OAI.NumberTheory.Langlands.FB

namespace OAI.NumberTheory.Langlands.FB

open scoped Ac
open MeasureTheory

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]

/-- Encoding check: given window candidates, tail projections and
flatness for every evaluation, one gets the prefix axiom as used by FB. -/
theorem prefix_exists_flat (W : ℝ → C) (proj : ∀ {d e}, d ≤ e → Mor (W e) (W d))
    (ep : ∀ {d e} (h : d ≤ e), (proj h).Epic)
    (ex : ∀ {d e} (h : d ≤ e), ExactA (tau d (W e)) (proj h))
    (kill : ∀ d, Depths.Killed d (W d))
    (flat : ∀ e d t, 0 ≤ t → t < d →
      (evlen e).profile (W d) t = (evlen e).profile (W d) 0)
    {d b : ℝ} (h : d ≤ b) : ∃ g, proj h ≫ₐ g = tau (b-d) (W b) ∧ g.Monic := by
  refine prefix_exists_linear _ _ ep ex (len C (W 1)) ?_ h
  intro a
  rw [← integral_evlen, ← integral_evlen, ← integral_const_mul]
  congr 1
  funext e
  let D := max a 1
  have f := ((evlen e).flat_iff_profile (kill D)).mpr (flat e _)
  have k {c} (hc : c ≤ D) :
      evlen e (W c) = max c 0 * (evlen e).profile (W D) 0 := by
    have h₁ := (evlen e).rk_add (ex hc)
    have h₂ := (evlen e).ker_add_rk (tau c (W D))
    rw [(evlen e).rk_epic (ep hc), add_comm] at h₁
    rw [(evlen e).sb_tau_ker, f.linear_profile,min_eq_left hc] at h₂
    exact add_right_cancel (h₁.trans h₂.symm)
  rw [k (le_max_left a 1), k (le_max_right a 1), max_eq_left (zero_le_one : (0:ℝ) ≤ 1),
    one_mul]

end OAI.NumberTheory.Langlands.FB
