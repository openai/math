module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SeamBasic

/-!
# Balancing, levels, and reversal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

open Multiplicative

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {K L : OpenNormalSubgroup G} {A : Type*}

theorem Factors.mono {f : TimeGroup G → A} (h : Factors f K) (hL : L ≤ K) :
    Factors f L :=
  fun s g k hk => h s g k (hL hk)

theorem Factors.same {f : TimeGroup G → A} (h : Factors f K)
    {g g' : G} (hK : g⁻¹ * g' ∈ K) (s) : f (s, g) = f (s, g') := by
  simpa using (h s g _ hK).symm

theorem Factors.left {f : TimeGroup G → A} (h : Factors f K)
    (s g k) (hk : k ∈ K) : f (s, k * g) = f (s, g) := by
  symm
  apply h.same
  rw [← mul_assoc]
  exact K.isNormal'.conj_mem' k hk g

theorem Factors.inv {f : TimeGroup G → A} (h : Factors f K) :
    Factors (fun z => f z⁻¹) K := by
  intro s g k hk
  simp only [Prod.inv_mk, mul_inv_rev]
  exact h.left _ _ _ (inv_mem hk)

/-- Unbalance a profile. -/
def unbal (f : TimeGroup G → ℝ) (z : TimeGroup G) : ℝ := exp (-(z.1.toAdd / 2)) * f z

omit [Group G] [TopologicalSpace G] in
@[simp] theorem balanced_unbal (f : TimeGroup G → ℝ) : balanced (unbal f) = f := by
  funext z
  change exp _ * (exp _ * f z) = _
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

theorem Factors.unbal {f : TimeGroup G → ℝ} (h : Factors f K) : Factors (unbal f) K :=
  fun s g k hk => congrArg (exp (-(s.toAdd / 2)) * ·) (h s g k hk)

namespace Seam

variable {p q : Seam G}

def ofBal (f : TimeGroup G → ℝ) (h : ∃ K, Factors f K)
    (hw : ∀ j, ∃ C, Across (cone 4) j f C) : Seam G :=
  ⟨unbal f,
   by obtain ⟨K, hK⟩ := h; exact ⟨K, hK.unbal⟩,
   by rw [balanced_unbal]; exact hw⟩

@[simp]
theorem bal_ofBal (f : TimeGroup G → ℝ) (h hw) : (ofBal f h hw).bal = f :=
  balanced_unbal f

namespace Level

theorem mono (hp : p.Level K) (hL : L ≤ K) : p.Level L := Factors.mono hp hL

theorem bal (hp : p.Level K) : Factors p.bal K := by
  intro s g k hk
  rw [bal_apply, bal_apply, hp s g k hk]

theorem zero : (0 : Seam G).Level K := fun _ _ _ _ => rfl

theorem add (hp : p.Level K) (hq : q.Level K) : (p + q).Level K :=
  fun s g k hk => congrArg₂ (· + ·) (hp s g k hk) (hq s g k hk)

theorem neg (hp : p.Level K) : (-p).Level K :=
  fun s g k hk => congrArg (- ·) (hp s g k hk)

theorem sub (hp : p.Level K) (hq : q.Level K) : (p - q).Level K := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem smul (hp : p.Level K) (r : ℝ) : (r • p).Level K :=
  fun s g k hk => congrArg (r * ·) (hp s g k hk)

end Level

@[simp]
theorem factors_bal : Factors p.bal K ↔ p.Level K := by
  refine ⟨fun h s g k hk => ?_, Level.bal⟩
  rw [p.via_bal, p.via_bal (s, g), h s g k hk]

omit [TopologicalSpace G] in
private theorem reverse_across {a : ℝ} {j : ℕ} {f : TimeGroup G → ℝ} {C : ℝ}
    (h : Across (cone a) j f C) : Across (cone a) j (fun z => f z⁻¹) C :=
  fun g => (h g⁻¹).reflect (by simp [cone])

private def rev (p : Seam G) : Seam G :=
  ofBal (fun z => p.bal z⁻¹)
    (by obtain ⟨K, hK⟩ := p.exists_level; exact ⟨K, hK.bal.inv⟩)
    (fun j => ⟨_, reverse_across (p.bound j)⟩)

private theorem bal_rev (p : Seam G) : p.rev.bal = fun z => p.bal z⁻¹ := bal_ofBal ..

private theorem rev_involutive : Function.Involutive (rev (G := G)) := by
  intro p
  apply bal_injective
  simp [bal_rev]

/-- Transpose a seam. -/
@[no_expose] def flip : Seam G ≃ₗ[ℝ] Seam G where
  toFun := rev
  invFun := rev
  left_inv := rev_involutive
  right_inv := rev_involutive
  map_add' p q := bal_injective (by rw [bal_rev, map_add, map_add, bal_rev, bal_rev]; rfl)
  map_smul' a p := bal_injective (by rw [bal_rev, map_smul, map_smul, bal_rev]; rfl)

@[simp] theorem flip_flip (p : Seam G) : p.flip.flip = p := rev_involutive p

theorem bal_flip (p : Seam G) : p.flip.bal = fun z => p.bal z⁻¹ := bal_rev _

theorem flip_apply (p : Seam G) (z : TimeGroup G) :
    p.flip z = exp (-z.1.toAdd) * p z⁻¹ := by
  rw [p.flip.via_bal, bal_flip]
  beta_reduce
  rw [p.bal_apply, ← mul_assoc, ← Real.exp_add]
  congr 2
  change -(_ / 2) + -_ / 2 = _
  ring

theorem flip_mono : Monotone (flip (G := G)) := by
  intro p q h z
  rw [flip_apply, flip_apply]
  exact mul_le_mul_of_nonneg_left (h _) (Real.exp_pos _).le

@[simp]
theorem flip_le_flip : p.flip ≤ q.flip ↔ p ≤ q := by
  exact ⟨fun h => by simpa using flip_mono h, fun h => flip_mono h⟩

@[simp]
theorem flip_nonneg : 0 ≤ p.flip ↔ 0 ≤ p := by
  simpa using (flip_le_flip (p := 0) (q := p))

theorem Level.flip (hp : p.Level K) : p.flip.Level K := by
  rw [← factors_bal, bal_flip]
  exact hp.bal.inv

@[simp] theorem weight_flip (p : Seam G) (j : ℕ) : p.flip.weight j = p.weight j := by
  have h (q : Seam G) : q.flip.weight j ≤ q.weight j := by
    apply weight_le
    rw [bal_flip]
    exact reverse_across (q.bound j)
  exact le_antisymm (h p) (by simpa using h p.flip)

end Seam
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
