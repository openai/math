module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.EtalePullback
public import OAI.NumberTheory.Transcendence.Deep.ATower

/-!
# Adic cohomology bridge
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Deep OAI.ArithmeticGeometry.FunctionField

structure TowerModel (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) where
  F (X : Scheme.{0}) (n : ℕ) : EtSh X
  lower (X : Scheme.{0}) (n : ℕ) : F X (n+1) ⟶ F X n
  coeff {X Y : Scheme} (f : X ⟶ Y) (n : ℕ) :
    (Et.invImage f).star.obj (F Y n) ⟶ F X n
  tower (X : Scheme.{0}) : ATower.{1} ℓ
  pull {X Y : Scheme} (f : X ⟶ Y) : (tower Y).Hom (tower X)
  iso (X : Scheme) (n : ℕ) : tower X n ≃+ H (F X n) i
  iso_lower (X : Scheme) (n : ℕ) (x) :
    iso X n ((tower X).map (Nat.le_succ n) x) =
      Sheaf.H.map (lower X n) i (iso X (n+1) x)
  iso_pull {X Y : Scheme} (f : X ⟶ Y) (n : ℕ) (x) :
    iso X n ((pull f).f n x) = (Et.invImage f).pull (coeff f n) i (iso Y n x)

namespace TowerModel

variable {ℓ : ℕ} [Fact ℓ.Prime]

lemma nsmul (t : ATower ℓ) (a : ℤ_[ℓ]) (n : ℕ) (x : t n) :
    a • x = (a.toZModPow n).val • x := by
  have h : a - (a.toZModPow n).val ∈ RingHom.ker (PadicInt.toZModPow n) := by simp
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h
  obtain ⟨b, hb⟩ := h
  rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], ← sub_eq_zero, ← sub_smul, hb, mul_smul,
    ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, t.kill]

variable {i : ℕ} (t : TowerModel ℓ i)

abbrev adic : Adic ℓ i where
  F := t.F
  lower := t.lower
  coeff := t.coeff
  invImage := Et.invImage
  HZ X := (t.tower X).Lim
  proj {X} n := (t.iso X n).toAddMonoidHom.comp ((t.tower X).proj n).toAddMonoidHom
  smul {X} a n x := by
    change t.iso X n (a • x n) = _ • t.iso X n (x n)
    rw [nsmul, map_nsmul]
  compat {X} x n := by
    change Sheaf.H.map _ _ (t.iso X (n+1) (x _)) = t.iso X n (x _)
    rw [← t.iso_lower, x.compat]
  pullZ f := (t.pull f).lim
  pullZ_proj f x n := t.iso_pull f n (x n)
  limit {X} y hy := by
    let v n := (t.iso X n).symm (y n)
    have e (n : ℕ) : t.iso X n (v n) = y n := (t.iso X n).apply_symm_apply _
    have h (n : ℕ) : (t.tower X).map (Nat.le_succ n) (v (n+1)) = v n := by
      apply (t.iso X n).injective
      exact (t.iso_lower ..).trans (((congrArg _ (e (n+1))).trans (hy n)).trans (e n).symm)
    have chain {m n} (l : m ≤ n) : (t.tower X).map l (v n) = v m := by
      induction n, l using Nat.le_induction with
      | base => apply ATower.map_self
      | succ n l ih => rw [← ATower.map_map _ l (Nat.le_succ n), h, ih]
    exact ⟨⟨v, chain⟩, e, fun z hz =>
      ATower.Lim.ext fun n => (t.iso X n).injective ((hz n).trans (e n).symm)⟩

end TowerModel
end OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
