module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Resonance

/-!
# Extending p-adic columns from integral evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open Function Resonance

variable {R T W X : Type} [Ring R]
    {p : ℕ} [Fact p.Prime] [AddCommGroup T] [Module ℚ_[p] T]
    [AddCommGroup W] [Module R W] [AddCommGroup X] [Module R X]
    {A : Type} [AddCommGroup A] {f : A →+ T} {act : ℤ_[p] →+* Module.End R W}

namespace Columns

theorem lift (hf : Dense p f) (hi : Injective f)
    (hw : Free p W) (hx : Free p X)
    (g : A →+ (W →ₗ[R] X))
    (bal : ∀ (r : ℤ_[p]) (a : A), ∃ b : A, f b = unit p r • f a ∧
      ∀ x, g b x = g a (act r x)) :
    ∃ c : Columns R ℚ_[p] T W X,
      (∀ r, c.act (unit p r) = act r) ∧ ∀ a, c.e (f a) = g a := by
  obtain ⟨op, hop⟩ := lift_action p (free_linearMap hw) act
  obtain ⟨e, he⟩ := Resonance.lift hf hi (free_linearMap hx) g
  refine ⟨⟨op, e, ?_⟩, hop, he⟩
  have h (r : ℤ_[p]) (t : T) (x : W) :
      e (unit p r • t) x = e t (op (unit p r) x) := by
    obtain ⟨n, a, ha⟩ := hf t
    obtain ⟨b, hb, eh⟩ := bal r a
    rw [← he, ← he, hb, ha, shift_apply] at eh
    rw [smul_comm, map_nsmul, map_nsmul] at eh
    rw [hop]
    exact (hx n).1 (eh x)
  intro q t x
  obtain ⟨n, r, hr⟩ := dense_unit p q
  change unit p r = p ^ n • q at hr
  have j := h r t x
  rw [hr, smul_assoc, map_nsmul, map_nsmul, LinearMap.smul_apply,
    LinearMap.smul_apply, map_nsmul] at j
  exact (hx n).1 j

theorem reader (hf : Dense p f) (hw : Free p W) (c : Columns R ℚ_[p] T W X)
    (ℓ : Module.Dual ℚ_[p] T)
    (h : ∀ (I : Type) [Fintype I] (a : I → A) (x : I → W),
      (∑ i, c.e (f (a i)) (x i)) = 0 → (∑ i, c.act (ℓ (f (a i))) (x i)) = 0) :
    ℓ ∈ c.readers := by
  intro I _ t x e
  obtain ⟨n, a, r⟩ := common hf t
  have j := h I a x
  simp only [r, shift_apply, map_nsmul, LinearMap.smul_apply, ← Finset.smul_sum] at j
  rw [e, smul_zero] at j
  refine (hw n).1 ?_
  rw [map_zero]; exact j rfl

theorem unique (hf : Dense p f) (hw : Free p W) (hx : Free p X)
    (c d : Columns R ℚ_[p] T W X)
    (ha : ∀ r, c.act (unit p r) = d.act (unit p r))
    (he : ∀ a, c.e (f a) = d.e (f a)) :
    c = d := by
  have ha' := Resonance.ext (dense_unit p) (free_linearMap hw)
    c.act.toAddMonoidHom d.act.toAddMonoidHom ha
  have e := DFunLike.congr_fun ha'
  have η : c.act = d.act := RingHom.ext e
  have θ := Resonance.ext hf (free_linearMap hx) c.e d.e he
  cases c; cases d; congr

end Columns
end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
