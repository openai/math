module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.HodgeWeights

/-!
# Reindexing on restriction to one parameter
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix DirectSum DeligneAction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (s : DeligneAction V)

lemma DeligneAction.regrade (c : ℂˣ →* SDel) (d : HodgeIndex → ℤ)
    (h : ∀ i t, char i.1 i.2 (c t) = (t : ℂ)^d i) (j : ℤ) :
    cocharWeight (s.act.comp c) j = part s.piece (fun i => d i = j) := by
  ext x
  rw [mem_cocharWeight]
  refine s.restrict_eq c (fun t => (t : ℂ)^j) x _ (fun i _ => ?_)
  simp only [h]
  exact ⟨fun e => two_zpow_injective (k := ℂ) (e (Units.mk0 2 (by norm_num))),
    fun e t => by rw [e]⟩

abbrev onWeight : ℂˣ →* SDel := (MonoidHom.id _).prod (MonoidHom.id _)
abbrev onFlag : ℂˣ →* SDel := MonoidHom.inl _ _

lemma DeligneAction.W_eq (n : ℤ) :
    s.W n = part (cocharWeight (s.act.comp onWeight)) (fun j => -j ≤ n) := by
  rw [funext (s.regrade onWeight (fun i => -(i.1+i.2)) FiltrationLimits.weight.test), part_fiber]
  simp only [neg_neg]

lemma DeligneAction.flag_test (i : HodgeIndex) (t : ℂˣ) :
    char i.1 i.2 (onFlag t) = (t : ℂ)^(-i.1) := by
  simp [char,onFlag]

lemma DeligneAction.F_eq (p : ℤ) :
    s.F p = part (cocharWeight (s.act.comp onFlag)) (fun j => p ≤ -j) := by
  rw [funext (s.regrade onFlag (fun i => -i.1) DeligneAction.flag_test), part_fiber]
  simp only [neg_neg]
