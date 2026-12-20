module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Trace

/-!
# Trace with explicit modulus

Convenience wrapper. Since there is at most one compatible module structure,
we can pass around a finite-free predicate on the underlying additive group,
and use trace with no module argument.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

def Kill (n : ℕ) (A : Type*) [AddCommGroup A] := ∀ x : A, n • x = 0

abbrev Kill.module (h : Kill n A) : Module (ZMod n) A :=
  AddCommGroup.zmodModule h

lemma kill_of_module (n A) [AddCommGroup A] [Module (ZMod n) A] : Kill n A :=
  fun x => by rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]

lemma Kill.of_dvd (h : Kill n A) {m : ℕ} (d : n ∣ m) : Kill m A := by
  obtain ⟨k,rfl⟩ := d
  exact fun x => by rw [mul_comm n, mul_smul, h, smul_zero]

def ZFree (n : ℕ) (A : Type*) [AddCommGroup A] : Prop :=
  ∃ _ : Module (ZMod n) A, Module.Finite (ZMod n) A ∧ Module.Free (ZMod n) A

lemma ZFree.kill (h : ZFree n A) : Kill n A :=
  letI := h.choose; kill_of_module n A


lemma zfree_pi (n : ℕ) (I : Type*) [Finite I] : ZFree n (I → ZMod n) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

lemma Kill.of_equiv (h : Kill n A) (e : A ≃+ B) : Kill n B := by
  intro x
  apply e.symm.injective
  rw [map_nsmul, map_zero, h]

lemma ZFree.of_equiv (h : ZFree n A) (e : A ≃+ B) : ZFree n B := by
  let := (h.kill.of_equiv e).module
  obtain ⟨_,_,_⟩ := h
  let g := LinearEquiv.ofBijective (AddMonoidHom.toZModLinearMap n e.toAddMonoidHom) e.bijective
  exact ⟨inferInstance, .equiv g, .of_equiv g⟩

lemma ZFree.of_bijective (h : ZFree n A) {f : A →+ B} (hf : Function.Bijective f) : ZFree n B :=
  h.of_equiv (.ofBijective f hf)

open scoped Classical in
/-- Trace, when the module structure exists. -/
def ztr (n : ℕ) : (A →+ A) →+ ZMod n :=
  if h : Nonempty (Module (ZMod n) A) then
    letI := h.some
    (LinearMap.trace (ZMod n) A).toAddMonoidHom.comp
      (AddMonoidHom.toZModLinearMapEquiv n).toAddMonoidHom
  else 0

lemma ztr_eq [m : Module (ZMod n) A] (f : A →+ A) :
    ztr n f = LinearMap.trace (ZMod n) A (f.toZModLinearMap n) := by
  have h : Nonempty (Module (ZMod n) A) := ⟨m⟩
  rw [ztr, dite_eq_left h]
  have := Subsingleton.elim h.some m
  subst m
  rfl


lemma ztr_comp_comm (ha : ZFree n A) (hb : ZFree n B) (f : B →+ A) (g : A →+ B) :
    ztr n (f.comp g) = ztr n (g.comp f) := by
  obtain ⟨_,_,_⟩ := ha
  obtain ⟨_,_,_⟩ := hb
  rw [ztr_eq, ztr_eq]
  exact LinearMap.trace_comp_comm' (g.toZModLinearMap n) (f.toZModLinearMap n)

lemma ztr_conj (ha : ZFree n A) {e : A →+ B} (he : Function.Bijective e)
    {f : A →+ A} {g : B →+ B} (h : ∀ x, e (f x) = g (e x)) :
    ztr n f = ztr n g := by
  let E := AddEquiv.ofBijective e he
  let u := f.comp E.symm.toAddMonoidHom
  have hf : u.comp e = f := by
    ext x
    exact congrArg f (E.symm_apply_apply x)
  have hg : e.comp u = g := by
    ext y
    exact (h _).trans (congrArg g (E.apply_symm_apply y))
  exact hf ▸ hg ▸ ztr_comp_comm ha (ha.of_equiv E) u e

lemma ztr_pi (n : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → ZMod n) →+ (I → ZMod n)) :
    ztr n f = ∑ i, f (Pi.single i 1) i := by
  rw [ztr_eq, LinearMap.trace_eq_matrix_trace _ (Pi.basisFun (ZMod n) I)]
  simp [Matrix.trace]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
