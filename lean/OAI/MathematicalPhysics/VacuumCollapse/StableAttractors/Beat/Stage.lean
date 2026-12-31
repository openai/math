module
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Subquotient algebras

For both quotienting out the negligible and extracting principal symbols,
it is useful to have a subquotient algebra with certain representation
properties. We expose the latter, not its implementation.

Index the generic construction by data `S : Stage R`: a subalgebra (`Ok`)
and an ideal in it (`Small`). Use the representation relation `Rel x a`
from `R` to the resulting algebra `S.Out`. We reason with the relation
rather than dependent types; e.g. to prove an identity in `S.Out`, represent
both sides and apply `Rel.eq` (sufficient to show the representatives agree
modulo small).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

public structure Stage (R : Type) [CommRing R] [Algebra ℚ R] where
  Ok : R → Prop
  Small : R → Prop
  zero : Small 0
  ok : ∀ {x}, Small x → Ok x
  rat : ∀ r, Ok (algebraMap ℚ _ r)
  add : ∀ {x y}, Ok x → Ok y → Ok (x+y)
  mul : ∀ {x y}, Ok x → Ok y → Ok (x*y)
  small_add : ∀ {x y}, Small x → Small y → Small (x+y)
  small_mul : ∀ {x y}, Ok x → Small y → Small (x*y)

namespace Stage

variable {R : Type} [CommRing R] [Algebra ℚ R] (S : Stage R)

private def subalg : Subalgebra ℚ R where
  carrier := {x | S.Ok x}
  algebraMap_mem' := S.rat
  add_mem' := S.add
  mul_mem' := S.mul

private def ideal : Ideal S.subalg where
  carrier := {x | S.Small x.val}
  zero_mem' := S.zero
  add_mem' := S.small_add
  smul_mem' x _ hy := S.small_mul x.property hy

public def Out : Type := S.subalg ⧸ S.ideal

public section

@[no_expose] instance : CommRing S.Out := (inferInstance : CommRing (_ ⧸ S.ideal))
@[no_expose] instance : Algebra ℚ S.Out := (inferInstance : Algebra ℚ (_ ⧸ S.ideal))

private def mkQ : S.subalg →ₐ[ℚ] S.Out := Ideal.Quotient.mkₐ _ _

variable {S} {x y : R} {a b : S.Out}

def Rel (x : R) (a : S.Out) : Prop :=
  ∃ h, S.mkQ ⟨x, h⟩ = a

theorem Rel.ok (hx : Rel x a) : S.Ok x := hx.choose

theorem Rel.add (hx : Rel x a) (hy : Rel y b) : Rel (x+y) (a+b) := by
  rcases hx with ⟨h, rfl⟩
  rcases hy with ⟨k, rfl⟩
  exact ⟨S.add h k, map_add S.mkQ ⟨x, h⟩ ⟨y, k⟩⟩

theorem Rel.mul (hx : Rel x a) (hy : Rel y b) : Rel (x*y) (a*b) := by
  rcases hx with ⟨h, rfl⟩
  rcases hy with ⟨k, rfl⟩
  exact ⟨S.mul h k, map_mul S.mkQ ⟨x, h⟩ ⟨y, k⟩⟩

theorem Rel.rat (r : ℚ) : Rel (algebraMap ℚ R r) (algebraMap ℚ S.Out r) :=
  ⟨S.rat r, S.mkQ.commutes r⟩

theorem Rel.zero : Rel 0 (0 : S.Out) := by simpa using Rel.rat (S := S) 0
theorem Rel.one : Rel 1 (1 : S.Out) := by simpa using Rel.rat (S := S) 1

theorem Rel.neg (hx : Rel x a) : Rel (-x) (-a) := by simpa using (Rel.rat (-1)).mul hx

theorem Rel.sub (hx : Rel x a) (hy : Rel y b) : Rel (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem Rel.unique (hx : Rel x a) (hy : Rel x b) : a = b :=
  hx.choose_spec.symm.trans hy.choose_spec

theorem rel_zero_iff : Rel x (0 : S.Out) ↔ S.Small x :=
  ⟨fun ⟨h, e⟩ => (Ideal.Quotient.eq_zero_iff_mem (I := S.ideal) (a := ⟨x, h⟩)).mp e,
    fun h => ⟨S.ok h, Ideal.Quotient.eq_zero_iff_mem.mpr h⟩⟩

theorem Rel.eq_zero (hx : Rel x a) : a = 0 ↔ S.Small x := by
  rw [← rel_zero_iff]
  exact ⟨fun h => h ▸ hx, hx.unique⟩

theorem Rel.eq (hx : Rel x a) (hy : Rel y b) : a = b ↔ S.Small (x-y) :=
  sub_eq_zero.symm.trans (hx.sub hy).eq_zero

theorem Rel.change (hx : Rel x a) (h : S.Small (y-x)) : Rel y a := by
  simpa using (rel_zero_iff.mpr h).add hx

variable (S) in
def out (x : R) : S.Out := by
  classical
  exact if h : S.Ok x then S.mkQ ⟨x, h⟩ else 0

theorem rel_out (hx : S.Ok x) : Rel x (S.out x) := by
  classical
  rw [out, dite_eq_left hx]
  exact ⟨hx, rfl⟩

theorem Rel.out (hx : Rel x a) : S.out x = a :=
  (rel_out hx.ok).unique hx

theorem Out.exists_rel (a : S.Out) : ∃ x, Rel x a := by
  obtain ⟨x, e⟩ := Ideal.Quotient.mk_surjective (I := S.ideal) a
  exact ⟨x, x.property, e⟩

def Out.rep (a : S.Out) : R := a.exists_rel.choose

theorem Out.rel (a : S.Out) : Rel a.rep a := a.exists_rel.choose_spec

variable {R' : Type} [CommRing R'] [Algebra ℚ R'] {S' : Stage R'}

structure Respects (S : Stage R) (S' : Stage R') (f : R →+* R') : Prop where
  ok : ∀ ⦃x⦄, S.Ok x → S'.Ok (f x)
  small : ∀ ⦃x⦄, S.Small x → S'.Small (f x)

variable {f : R →+* R'}

private theorem rel_map (hx : Rel x a) (h : S.Respects S' f) :
    Rel (f x) (S'.out (f a.rep)) := by
  apply (rel_out (h.ok a.rel.ok)).change
  rw [← map_sub]
  exact h.small ((hx.eq a.rel).mp rfl)

def Respects.map (h : S.Respects S' f) : S.Out →+* S'.Out where
  toFun a := S'.out (f a.rep)
  map_zero' := (rel_map Rel.zero h).unique (by rw [map_zero]; exact .zero)
  map_one' := (rel_map Rel.one h).unique (by rw [map_one]; exact .one)
  map_add' a b := by
    apply (rel_map (a.rel.add b.rel) h).unique
    rw [map_add]
    exact (rel_map a.rel h).add (rel_map b.rel h)
  map_mul' a b := by
    apply (rel_map (a.rel.mul b.rel) h).unique
    rw [map_mul]
    exact (rel_map a.rel h).mul (rel_map b.rel h)

theorem Rel.map (hx : Rel x a) (h : S.Respects S' f) : Rel (f x) (h.map a) :=
  rel_map hx h

end
end Stage

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
