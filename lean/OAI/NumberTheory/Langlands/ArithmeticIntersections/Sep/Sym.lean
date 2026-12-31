module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.Witness
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Regular

/-!
# Symmetrized volumes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open scoped Ac Classical

variable {F : Type} [Field F] {B : Type} {s : Assay F B}
  {p : B → ℕ+}

namespace Assay.Page
variable {A D : Row s.C}

/-- n copies and a catalyst, multiplied. -/
def pile (x : s.Page p A) (z : s.Page p D) : ℕ → (Σ E, s.Page p E)
  | 0 => ⟨_, z⟩
  | n+1 => ⟨_, x.mul (pile x z n).2⟩

lemma proj_refl (x : s.Page p A) : x.proj (.refl A) = x := by
  have h : (x.proj (.refl A)).tri = x.tri := by
    funext K
    apply Tri.ext
    · rw [proj_tri, Blk.send_mat]
      change Blk.lane (Equiv.refl _) (s.ev (aid _) K) * (x.tri K).mat = _
      rw [s.ev_aid, ← Blk.eye_eq, Blk.lane_eye, Blk.eye_mul]
    · rfl
  cases x
  unfold proj
  congr

end Assay.Page

namespace Sheet

variable (S : Sheet F)

/-- All scalar tariffs are trivial. -/
def Trivial : Prop := ∀ K, ∀ x : F, x ≠ 0 → S.abs K x = 1

variable (s p)

/-- Symmetrized volume. Values in probability units. Calibration predicates follow separately. -/
structure Sym where
  val {A} : s.Page p A → ℝ
  mul {A D} (x : s.Page p A) (y : s.Page p D) : val (x.mul y) = val x + val y

  same {A D : Row s.C} : A.Same D → val (.base s p A) = val (.base s p D)

  regular {A D} {x : s.Page p A} {f} {y : s.Page p D} :
    S.Trivial → S.Witness x f y → s.Regular S.U f → val x ≤ val y

  laws : ∃ V : (s.charts p).Volume, V.W = S.rel s p ∧
    ∀ {A D} (x : s.Page p A) (π : A.Proj D),
      V.val x π = D.dim * (val (x.proj π) - val (.base s p D))

namespace Sym
variable {S s p} (H : S.Sym s p)

def offset (A : Row s.C) : ℝ := H.val (.base s p A)

/-- Calibrated against an underlying raw volume `v`.
Dominates it, arbitrarily tightly per copy via powers and catalysts.
-/
structure Taut (v : ∀ {A}, s.Page p A → ℝ) : Prop where
  dominates {A} (x : s.Page p A) : v x ≤ H.val x
  optimal {A} (x : s.Page p A) {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (_ : 0 < n) (D : Row s.C) (z : s.Page p D),
      n * (H.val x - ε) + H.val z ≤ v (x.pile z n).2

/-- Sticky calibration: for small pages there is additionally such a recovery
with small catalysts. -/
structure Against (v : ∀ {A}, s.Page p A → ℝ) : Prop extends H.Taut v where
  sticky {A} (x : s.Page p A) : x.Small → ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (_ : 0 < n) (D : Row s.C) (z : s.Page p D),
      z.Small ∧ n * (H.val x - ε) + H.val z ≤ v (x.pile z n).2

/-- Calibration for the (single-site) raw volume of the sheet. -/
abbrev Sticky : Prop := H.Against S.vol

/-- Dominance on the powers of one tape grade. -/
def Dominates (g : Rows.Grade s.C) : Prop :=
  ∀ {A} (y : s.Page p A) (n : ℕ), A.grade = g ^ n → S.vol y ≤ H.val y

lemma Sticky.dominance {H : S.Sym s p} (h : H.Sticky) (g : Rows.Grade s.C) :
    H.Dominates g := fun y _ _ => h.dominates y

/-- Copy volume data for definitional equalities. -/
@[instance_reducible]
def copy {C : Ac} [Tensor C] [Rows C] {G : Charts C} (V : G.Volume)
    (W : G.Rel) (v : ∀ {A D}, G A → A.Proj D → ℝ)
    (hw : V.W = W) (hv : @V.val = @v) : G.Volume where
  W := W
  val := v
  theory := hw ▸ V.theory
  origin := by subst v; exact V.origin
  shift := by subst v; exact V.shift
  pre := by subst W v; exact V.pre
  post := by subst v; exact V.post
  mul := by subst v; exact V.mul
  sum := by subst v; exact V.sum
  tri := by subst v; exact V.tri

/-- The associated projected volume. -/
@[instance_reducible]
def volume : (s.charts p).Volume :=
  copy H.laws.choose (S.rel s p)
    (fun {_ D} x π => D.dim * (H.val (Assay.Page.proj x π) - H.offset D))
    H.laws.choose_spec.1
    (by funext _ _ _ _; exact H.laws.choose_spec.2 ..)

variable {A D : Row s.C}

lemma offset_eq (a : A.Same D) : H.offset A = H.offset D := H.same a

lemma volume_W : H.volume.W = S.rel s p := rfl

lemma volume_val (x : s.Page p A) (π : A.Proj D) :
    H.volume.val x π = D.dim * (H.val (x.proj π) - H.offset D) := rfl

lemma volume_v (x : s.Page p A) (π : A.Proj D) :
    H.volume.v x π = H.val (x.proj π) - H.offset D := by
  rw [Charts.Volume.v, H.volume_val, mul_div_cancel_left₀ _ D.dim_ne_zero]

lemma volume_v_refl (x : s.Page p A) :
    H.volume.v x (.refl A) = H.val x - H.offset A := by
  rw [H.volume_v, x.proj_refl]

end Sym
end Sheet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
