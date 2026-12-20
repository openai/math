module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeFacts
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Bundled twists for section degree

Operations and the high-degree filter. `H.Step G D` if we can boost
from H to G along a section with exact divisor D.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open C11EC AG AG.Space

@[ext] structure Twist where
  L : Line M
  deg : ℤ
  isTwist : IsTwist L deg

namespace Twist

instance : Zero Twist := ⟨⟨0, 0, .zero⟩⟩
instance : Add Twist :=
  ⟨fun H G ↦ ⟨H.L+G.L, H.deg+G.deg, H.isTwist.add G.isTwist⟩⟩
instance : Neg Twist :=
  ⟨fun H ↦ ⟨-H.L, -H.deg, H.isTwist.neg⟩⟩
instance : Sub Twist :=
  ⟨fun H G ↦ ⟨H.L-G.L, H.deg-G.deg, H.isTwist.sub G.isTwist⟩⟩
instance : SMul ℕ Twist :=
  ⟨fun n H ↦ ⟨n • H.L, n • H.deg, H.isTwist.nsmul n⟩⟩
instance : SMul ℤ Twist :=
  ⟨fun n H ↦ ⟨n • H.L, n • H.deg, H.isTwist.zsmul n⟩⟩

instance : AddCommGroup Twist := fast_instance%
  Function.Injective.addCommGroup (fun H : Twist ↦ (H.L,H.deg))
    (fun _ _ h ↦ Twist.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

variable (H G : Twist)

def degHom : Twist →+ ℤ where
  toFun := deg
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma degHom_apply : degHom H = H.deg := rfl
@[simp] lemma deg_zero : (0 : Twist).deg = 0 := rfl
@[simp] lemma deg_add : (H + G).deg = H.deg + G.deg := rfl
@[simp] lemma deg_neg : (-H).deg = -H.deg := rfl
@[simp] lemma deg_sub : (H - G).deg = H.deg - G.deg := rfl

def LHom : Twist →+ Line M where
  toFun := L
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma LHom_apply : LHom H = H.L := rfl
@[simp] lemma L_zero : (0 : Twist).L = 0 := rfl
@[simp] lemma L_add : (H + G).L = H.L + G.L := rfl
@[simp] lemma L_neg : (-H).L = -H.L := rfl
@[simp] lemma L_sub : (H - G).L = H.L - G.L := rfl

instance : Countable Twist := by
  let S := {L : Line M | ∃ d, IsTwist L d}
  have : Countable S := IsTwist.countable.to_subtype
  let f (H : Twist) : S × ℤ := (⟨H.L, _, H.isTwist⟩, H.deg)
  apply Function.Injective.countable (f := f)
  exact fun _ _ e ↦ Twist.ext (congrArg (fun p ↦ p.1.val) e) (congrArg Prod.snd e)

def std (d : ℤ) : Twist :=
  ⟨d • theta, d, by simpa using isTwist_theta.zsmul d⟩

@[simp] lemma deg_std (d) : (std d).deg = d := rfl

def divisor (D : Finset Γ) : Twist := ⟨divL D, D.card, isTwist_divL D⟩

@[simp] lemma deg_divisor (D) : (divisor D).deg = D.card := rfl

def along (b : Γ) (n : ℤ) : Twist :=
  ⟨_, _, H.isTwist.pull_stepM b n⟩

@[simp] lemma deg_along (b n) : (H.along b n).deg = H.deg * n^2 := rfl
lemma L_along (b n) : (H.along b n).L = H.L.pull (stepM b n) := rfl

def move (b : Γ) : Twist := H.along b 1

@[simp] lemma deg_move (b) : (H.move b).deg = H.deg := by simp [move]

def up (n : ℕ) : Twist := H.along 0 n

@[simp] lemma deg_up (n) : (H.up n).deg = H.deg * (n : ℤ)^2 := rfl

section high
open Filter

def high : Filter Twist := comap deg atTop

lemma tendsto_std : Tendsto std atTop high :=
  tendsto_comap_iff.mpr tendsto_id

instance : NeBot high := tendsto_std.neBot

lemma tendsto_deg : Tendsto deg high atTop := tendsto_comap

lemma high_ge (d : ℤ) : ∀ᶠ H in high, d ≤ H.deg :=
  tendsto_deg.eventually (eventually_ge_atTop d)

lemma eventually_high {p : Twist → Prop} :
    (∀ᶠ H in high, p H) ↔ ∃ d, ∀ H : Twist, d ≤ H.deg → p H := by
  rw [high, eventually_comap, eventually_atTop]
  exact ⟨fun ⟨d,h⟩ ↦ ⟨d,fun H hH ↦ h _ hH H rfl⟩,
    fun ⟨d,h⟩ ↦ ⟨d,by rintro e he H rfl; exact h H he⟩⟩

lemma tendsto_along (b) {n : ℤ} (hn : n ≠ 0) :
    Tendsto (fun H : Twist ↦ H.along b n) high high := by
  refine tendsto_comap_iff.mpr (tendsto_atTop.2 fun d ↦ ?_)
  filter_upwards [high_ge d, high_ge 0] with H hH h0
  have hp : 0 < n^2 := sq_pos_of_ne_zero hn
  exact hH.trans (le_mul_of_one_le_right h0 (by omega))

lemma tendsto_up (n : ℕ) [NeZero n] :
    Tendsto (fun H : Twist ↦ H.up n) high high :=
  tendsto_along 0 (by exact_mod_cast NeZero.ne n)

lemma tendsto_add : Tendsto (fun H ↦ H + G) high high :=
  tendsto_comap_iff.mpr (tendsto_atTop.2 fun d ↦
    (high_ge (d - G.deg)).mono fun _ h ↦ sub_le_iff_le_add.mp h)

end high

/-- A simple-zero boost. -/
structure Step (D : Finset Γ) : Prop where
  deg : G.deg = H.deg + D.card
  code : ∃ u ∈ code (G.L - H.L), ∀ t, u t = 0 ↔ t ∈ D

lemma step_divisor (D : Finset Γ) : H.Step (H + divisor D) D where
  deg := rfl
  code := by
    rw [L_add, add_sub_cancel_left]
    exact ⟨_, evalT_mem (divS_mem D), evalT_divS_zero D⟩

lemma divisor_step (D : Finset Γ) : (H - divisor D).Step H D := by
  simpa using (H - divisor D).step_divisor D

variable {H G}

lemma Step.trans [DecidableEq Γ] {K} {D E}
    (h : H.Step G D) (g : G.Step K E) (hDE : Disjoint D E) :
    H.Step K (D ∪ E) where
  deg := by rw [g.deg, h.deg, Finset.card_union_of_disjoint hDE, Int.natCast_add, add_assoc]
  code := by
    rw [← sub_add_sub_cancel K.L G.L H.L, add_comm]
    obtain ⟨u,hu,zu⟩ := h.code
    obtain ⟨v,hv,zv⟩ := g.code
    exact ⟨_, code_mul hu hv, fun t ↦ by simp [zu,zv]⟩

variable [CodeFacts]

lemma step_avoid (h : H.deg + 2 ≤ G.deg) (S : Finset Γ) :
    ∃ D, H.Step G D ∧ Disjoint D S := by
  obtain ⟨D, e, hd, hu⟩ :=
    CodeFacts.code_boost (G.isTwist.sub H.isTwist) (by omega) S
  exact ⟨D, ⟨by omega, hu⟩, hd⟩

lemma exists_step (h : H.deg + 2 ≤ G.deg) : ∃ D, H.Step G D :=
  (step_avoid h ∅).imp fun _ h' ↦ h'.1

lemma step_cover (T : Finset Γ) (h : H.deg + T.card + 2 ≤ G.deg) (S : Finset Γ)
    (hd : Disjoint T S) :
    ∃ D, H.Step G D ∧ T ⊆ D ∧ Disjoint D S := by
  classical
  obtain ⟨E, hE, dis⟩ := step_avoid (H := H + divisor T) h (T ∪ S)
  rw [Finset.disjoint_union_right] at dis
  exact ⟨_, (H.step_divisor T).trans hE dis.1.symm, Finset.subset_union_left,
    Finset.disjoint_union_left.mpr ⟨hd,dis.2⟩⟩

lemma step_miss (h : H.deg + 2 ≤ G.deg) (t : Γ) : ∃ D, H.Step G D ∧ t ∉ D := by
  simpa using step_avoid h {t}

lemma step_except (T : Finset Γ) (h : H.deg + T.card + 2 ≤ G.deg)
    {t : Γ} (ht : t ∉ T) :
    ∃ D, H.Step G D ∧ T ⊆ D ∧ t ∉ D := by
  simpa using step_cover T h {t} (by simpa)

lemma step_contains (T : Finset Γ) (h : H.deg + T.card + 2 ≤ G.deg) :
    ∃ D, H.Step G D ∧ T ⊆ D := by
  simpa using step_cover T h ∅ (by simp)

end Twist
end OAI.NumberTheory.BSD.RADCOM.C11
