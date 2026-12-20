module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Defs
public import OAI.NumberTheory.HeckeWeil.G.ScaleStage
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Transfer

/-!
# Window conditions under positive rescaling
-/

public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open AR OAI.NumberTheory.BSD.RADCOM.C02
open Rescale (factor factor_pos)
open Scaled

variable {F : Frame} {W : Web F} {P : Type} {ν : P → ℝ}

theorem Web.Windows.scaled [Copies F] [Lat W] [Blocks W] (h : W.Windows) (c : ℝ) :
    (W.scaled c).Windows := by
  intro A a b hab
  exact Cell.Win.of_injective (e := W.cell A) (fun _ x => x.val) (h a.val b.val hab)
    (fun _ => Rescale.val_injective)
    (fun _ => val_inf) (fun _ => val_sup)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl)
    val_mix

theorem Web.Corner.scaled [Copies F] [Lat W] [Blocks W] (h : W.Corner) (c : ℝ) :
    (W.scaled c).Corner := by
  intro A a b hab I i x hl hu
  change x.val ≤ (stack (W := W.scaled c) I _).val at hu
  rw [val_stack_only] at hu
  obtain ⟨y, hy, hy', eq⟩ := h (div_le_div_of_nonneg_right hab (factor_pos c).le)
    I i x.val hl hu
  exact ⟨scalePt c y, hy, hy', Rescale.ext (by rw [val_stack_only]; exact eq)⟩

theorem Bare.Windows.scaled {S : Bare ν} (h : S.Windows) (c : ℝ) :
    (S.scaled c).Windows where
  gen := Web.Windows.scaled h.gen c
  loc v := Web.Windows.scaled (h.loc v) c

private lemma valPow {c : ℝ} {A : F} (x : W.scaled c A) (n : ℕ) :
    (powPt x n).val = powPt x.val n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powPt_succ, powPt_succ, val_ten, ih]

variable [RescaleAPI.{1}] {S : Stage ν}

theorem Robust.scaled (h : Robust S) (c : ℝ) : Robust (S.scaled c) := by
  let r := factor c
  have hpos : 0 < r ^ 2 := pow_pos (factor_pos c) _
  intro A x a ha
  have ha' : ↑(a / r ^ 2 : ℝ) < S.h x.val := by
    rw [← (WT.mul_strict hpos).lt_iff_lt, ← WithTop.coe_mul,
      mul_div_cancel₀ _ hpos.ne']
    exact ha
  obtain ⟨C, hC⟩ := h x.val _ ha'
  refine ⟨r * C, fun n y => ?_⟩
  rw [height, Scaled.dist_eq, valPow]
  apply le_trans _ (WT.mul_le hpos.le (hC n y.val))
  rw [← WithTop.coe_mul, WithTop.coe_le_coe, mul_sub, mul_left_comm (r ^ 2) (n : ℝ),
    mul_div_cancel₀ _ hpos.ne']
  dsimp only [r]
  exact le_of_eq (by ring)

theorem Stage.Trimmed.scaled (h : S.Trimmed) (c : ℝ) : (S.scaled c).Trimmed := by
  intro A x
  have map : Set.MapsTo (scalePt c) {x : S.X A | S.h x ≠ ⊤}
      {y : (S.scaled c).X A | (S.scaled c).h y ≠ ⊤} :=
    fun _ hx => WithTop.mul_ne_top WithTop.coe_ne_top hx
  exact map.closure (Rescale.continuous_rescale c) (h A x.val)

theorem Stage.Refined.scaled (h : S.Refined) (c : ℝ) : (S.scaled c).Refined where
  windows := h.windows.scaled c
  corner := Web.Corner.scaled h.corner c
  corner_loc v := Web.Corner.scaled (h.corner_loc v) c
  robust := Robust.scaled h.robust c
  trimmed := Stage.Trimmed.scaled h.trimmed c

end OAI.NumberTheory.HeckeWeil.G
