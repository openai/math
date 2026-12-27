module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Cofin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ExactDefs

/-!
# Two bockstein criteria

Take a primary group A and cyclic exact sequence `A -p→ A → B → A`.

* A cofinite iff B finite.
* Given a map to such a sequence, bijectivity on B implies bijectivity
  on A. Indeed surjectivity on socle and injectivity mod p follow
  immediately and together give surjectivity; now injectivity on socle
  follows too.

This argument doesn't need any grading or any bound on exponents.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.AddLES

open Common Function

variable {A B A' B' : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup A'] [AddCommGroup B']
  {p : Nat.Primes} {i : A →+ B} {d : B →+ A} {i' : A' →+ B'} {d' : B' →+ A'}

variable (t : AddLES (nsmulAddMonoidHom p.val) i d)
include t

theorem cofin_iff (h : primary p A) : Cofin p A ↔ Finite B := by
  constructor
  · intro ha
    refine (Cofin.of_exact t.right ha ha).finite_of_killed 2 fun b => ?_
    obtain ⟨a, e⟩ := (t.right (nsmulAddMonoidHom p.val b)).mp (by
      rw [nsmulAddMonoidHom_apply, map_nsmul]
      exact t.left.apply_apply_eq_zero b)
    rw [killed_iff, sq, mul_smul, ← nsmulAddMonoidHom_apply, ← nsmulAddMonoidHom_apply,
      ← e, nsmulAddMonoidHom_apply, ← map_nsmul]
    exact t.middle.apply_apply_eq_zero a
  · intro fin
    let f (b : B) : ntors A p := ⟨d b, ntors.mem_iff.mpr (t.left.apply_apply_eq_zero b)⟩
    refine ⟨h, Finite.of_surjective f fun x => ?_⟩
    obtain ⟨b, hb⟩ := (t.left x.val).mp (ntors.mem_iff.mp x.property)
    exact ⟨b, Subtype.ext hb⟩

theorem bijective_bockstein (t' : AddLES (nsmulAddMonoidHom p.val) i' d')
    (u : A →+ A') (v : B →+ B')
    (hi : ∀ a, v (i a) = i' (u a)) (hd : ∀ b, u (d b) = d' (v b))
    (h : primary p A) (h' : primary p A')
    (hv : Bijective v) :
    Bijective u := by
  have sur : Surjective u := by
    intro x
    obtain ⟨n, hx⟩ := h' x
    induction n generalizing x with
    | zero => exact ⟨0, by rw [killed_zero_iff.mp hx, map_zero]⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih (p.val • x) (by rw [killed_iff, ← mul_smul, ← pow_succ]; exact hx)
      have : i a = 0 := hv.1 (by rw [hi, ha, map_zero]; exact t'.middle.apply_apply_eq_zero x)
      obtain ⟨c, rfl⟩ := (t.middle _).mp this
      have : p.val • (x - u c) = 0 := by rw [smul_sub, ← map_nsmul, ← ha]; exact sub_self _
      obtain ⟨b', e⟩ := (t'.left _).mp this
      obtain ⟨b, rfl⟩ := hv.2 b'
      exact ⟨d b + c, by rw [map_add, hd, e, sub_add_cancel]⟩
  refine ⟨h.inj_test u ?_, sur⟩
  intro x zero hx
  obtain ⟨b, rfl⟩ := (t.left _).mp hx
  rw [hd] at zero
  obtain ⟨a', e⟩ := (t'.right _).mp zero
  obtain ⟨a, rfl⟩ := sur a'
  exact (t.right b).mpr ⟨a, hv.1 ((hi a).trans e)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.AddLES
