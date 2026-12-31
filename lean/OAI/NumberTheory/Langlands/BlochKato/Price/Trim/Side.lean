module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Chain
public import OAI.NumberTheory.Langlands.BlochKato.Price.Opposite
public import OAI.NumberTheory.Langlands.BlochKato.Price.Laws

/-!
# One side: mixtures of prices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Trim

open NNReal
open scoped Ac
variable {C : Ac} [Tensor C] {d : C → ℝ≥0}

/-- Geometric convex hull of prices obeying soft rules.
Includes the target dimension itself, useful to separate off
the target discount. Also avoids a Hölder pitfall on stacks;
the geometric means need not themselves be soft. -/
inductive Cheap (d : C → ℝ≥0) : Quote C → Prop where
  | soft {e} : Soft d e → Cheap d e
  | geo {e e'} : Cheap d e → Cheap d e' → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      Cheap d ⟨fun f => e.val f ^ t * e'.val f ^ (1 - t)⟩

lemma Cheap.op {e : Quote C} (h : Cheap d e) :
    Cheap (C:=C.op) (fun X => d X.unop) ⟨fun f => e.val f.unop⟩ := by
  induction h with
  | soft h =>
    exact .soft ⟨fun _ => h.cap _, fun f g => h.desc f.unop g.unop,
      fun f g => h.lift f.unop g.unop, fun f g => h.tensor f.unop g.unop⟩
  | geo _ _ ht h ih ih' => exact .geo ih ih' ht h

variable (r : Rank C)

lemma soft_rank : Soft r.dim r.quoted :=
  ⟨fun _ => le_rfl, r.lift, r.desc, fun f g => (r.mul f g).le⟩

lemma cheap_target : Cheap r.dim ⟨fun {_ Y} _ => r.dim Y⟩ :=
  .soft ⟨fun _ => le_rfl, fun _ _ => (r.dim_bip ..).le, fun _ _ => le_self_add,
    fun _ _ => (r.dim_mul ..).le⟩

def Covers (w : ℝ) (e : Quote C) : Prop :=
  ∀ {X Y} (f : Mor X Y), r.val f ≤ r.dim X ^ (1 - w) * e.val f ^ w

def CoversCut (i j : ℝ) (e : Quote C) : Prop :=
  ∀ {X Y} (f : Mor X Y), r.val f ≤ r.dim X ^ i * e.val f ^ (j - i) * r.dim Y ^ (1 - j)

/-- Mix with the target dimension. -/
def Mix (t : ℝ) (e : Quote C) : Quote C :=
  ⟨fun {_ Y} f => e.val f ^ t * r.dim Y ^ (1 - t)⟩

lemma Cheap.mix {t : ℝ} {e : Quote C} (h : Cheap r.dim e) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Cheap r.dim (Mix r t e) :=
  h.geo (cheap_target r) ht ht'

lemma separates (w t : ℝ) (e : Quote C) :
    CoversCut r (1 - w) (1 - w + t * w) e ↔ Covers r w (Mix r t e) := by
  unfold CoversCut Covers Mix
  simp_rw [mul_rpow, ← rpow_mul, add_sub_cancel_left,
    show 1 - (1 - w + t * w) = (1 - t) * w by ring, mul_assoc]

end Trim

end OAI.NumberTheory.Langlands.BlochKato.Price
