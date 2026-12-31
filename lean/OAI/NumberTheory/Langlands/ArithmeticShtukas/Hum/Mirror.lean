module

public import OAI.NumberTheory.Langlands.Row.Flaring
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum
public import OAI.NumberTheory.Langlands.Score2.ScoreBT

/-!
Reflection of probe budgets, pointwise upper and recession equality.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum

open CategoryTheory.Langlands
open FB Row Filter Topology
universe u
variable [GenericKit.{u}] [VelocityKit.{u}] [LMS.CompletionTheory.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable {A B : Row (FB C)} {h : A.Same B}

/-- At the bottom edge the background precisely encodes the target.
This is used at finite-step flags. -/
def Mirror (h : A.Same B) (l : B.Burst) (z : h.sum.Burst) (g : A.Burst) : Prop :=
  ∀ u p, bip.snd.act p ∈ l.ge u → (p ∈ z.ge u ↔ bip.fst.act p ∈ g.ge u)

variable {l : B.Burst} {z : h.sum.Burst} {g : A.Burst}

set_option backward.isDefEq.respectTransparency.types false in
omit [VelocityKit] [LMS.CompletionTheory] in
lemma Mirror.trace (H : Mirror h l z g) (x : A.Burst) :
    (z ⊔ x.prod l).mean = z.mean + gap x g := by
  have meet : x.prod l ⊓ z = (x ⊓ g).prod l := by
    ext u p
    change ((_ ∧ _) ∧ _) ↔ ((_ ∧ _) ∧ _)
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,(H u p b).mp c⟩,b⟩,
      fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,(H u p b).mpr c⟩⟩
  change rk (z ⊔ x.prod l) = rk z + gap x g
  rw [sup_comm, ← sub_eq_iff_eq_add', ← gap_eq, gap, gap, meet]
  simp only [Score2.rk_eq, Score2.toScore_prod]
  rw [Score.mean_prod, Score.mean_prod]
  ring
  all_goals exact (Score2.l2 _).l1

variable {L : ℝ → system C B} {Z : ℝ → system C h.sum} {X : ℝ → system C A}
variable {x : A.Burst}

lemma Mirror.upper (H : Mirror h l z g) (hL : Flaring L l)
    (hZ : Flaring Z z) (hX : Flaring X x) {t} (ht : 0 < t) :
    hum h (L t) (Z t) (X t) ≤ t * ((z.mean + gap x g) / A.dim) := by
  rw [hum, div_mul_eq_mul_div, ← mul_div_assoc, ← H.trace]
  exact div_le_div_of_nonneg_right
    ((hZ.sup (hX.sum hL h)).upper ht) A.dim_pos.le

lemma Mirror.tendsto (H : Mirror h l z g) (hL : Flaring L l)
    (hZ : Flaring Z z) (hX : Flaring X x) :
    Tendsto (fun t => hum h (L t) (Z t) (X t) / t) atTop
      (𝓝 ((z.mean + gap x g) / A.dim)) := by
  rw [← H.trace]
  refine (((hZ.sup (hX.sum hL h)).val).div_const A.dim).congr' ?_
  filter_upwards with t
  unfold hum
  ring

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum
