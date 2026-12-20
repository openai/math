module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.ZTrace

/-!
# Finite group modules

Small record, storing finiteness of the underlying abelian group but no specific
exponent or scalar ring, for finite-monodromy arguments.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

structure FRep (G : Type) [Group G] where
  V : Type
  [grp : AddCommGroup V]
  [finite : Finite V]
  act : G → V →+ V
  one : ∀ x, act 1 x = x
  mul : ∀ g h x, act (g*h) x = act g (act h x)

namespace FRep

attribute [instance] grp finite

variable {G : Type} [Group G]

instance : CoeSort (FRep G) Type := ⟨V⟩

def homs (A B : FRep G) : AddSubgroup (A →+ B) where
  carrier := {f | ∀ g x, f (A.act g x) = B.act g (f x)}
  add_mem' h k g x := by rw [AddMonoidHom.add_apply, h, k, ← map_add]; rfl
  neg_mem' h g x := by rw [AddMonoidHom.neg_apply, h, ← map_neg]; rfl
  zero_mem' g x := (map_zero _).symm

def Hom (A B : FRep G) := ↥(homs A B)

variable {A B C : FRep G}

namespace Hom

instance : AddCommGroup (A.Hom B) := inferInstanceAs (AddCommGroup ↥(homs A B))

def toAdd : (A.Hom B) →+ (A →+ B) := (homs A B).subtype

abbrev hom (f : A.Hom B) : A →+ B := toAdd f

lemma comm (f : A.Hom B) (g x) : f.hom (A.act g x) = B.act g (f.hom x) := f.2 g x

@[ext] lemma ext {f f' : A.Hom B} (h : f.hom = f'.hom) : f = f' := Subtype.ext h

def mk (f : A →+ B) (h : ∀ g x, f (A.act g x) = B.act g (f x)) : A.Hom B := ⟨f,h⟩

def id (A : FRep G) : A.Hom A := .mk (.id _) fun _ _ => rfl

def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C :=
  .mk (g.hom.comp f.hom) fun _ _ => by simp [comm]

@[simp] lemma hom_comp (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).hom = g.hom.comp f.hom := rfl

def eval (x : A) : A.Hom B →+ B where
  toFun f := f.hom x
  map_zero' := rfl
  map_add' _ _ := rfl

end Hom

abbrev sub (A : FRep G) (S : AddSubgroup A) (h : ∀ g, Set.MapsTo (A.act g) S S) :
    FRep G where
  V := S
  act g := ((A.act g).comp S.subtype).codRestrict S (fun x => h g x.property)
  one _ := Subtype.ext (A.one _)
  mul g k _ := Subtype.ext (A.mul g k _)

def subι (S : AddSubgroup A) (h) : (A.sub S h).Hom A := .mk S.subtype fun _ _ => rfl


/-- Permutation representation. -/
abbrev perm (G : Type) [Group G] (X : Type) [MulAction G X] [Finite X] (n : ℕ) [NeZero n] :
    FRep G where
  V := X → ZMod n
  act g := { toFun f := fun x => f (g⁻¹ • x), map_zero' := rfl, map_add' := fun _ _ => rfl }
  one f := funext fun x => show f ((1 : G)⁻¹ • x) = _ by simp
  mul g h f := funext fun x => show f ((g*h)⁻¹ • x) = _ by rw [mul_inv_rev, mul_smul]; rfl

section

variable {I : Type} [Finite I]

abbrev pi (A : FRep G) (I : Type) [Finite I] : FRep G where
  V := I → A
  act g := { toFun f := fun i => A.act g (f i), map_zero' := funext fun _ => map_zero _
             map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  one _ := funext fun _ => A.one _
  mul g h _ := funext fun _ => A.mul g h _

def proj (A : FRep G) (i : I) : (A.pi I).Hom A :=
  .mk (Pi.evalAddMonoidHom _ i) (fun _ _ => rfl)

variable [DecidableEq I]

def single (A : FRep G) (i : I) : A.Hom (A.pi I) :=
  .mk (AddMonoidHom.single (fun _ => A.V) i) fun g x => by
    funext j
    change Pi.single (M := fun _ => A.V) i (A.act g x) j = A.act g (Pi.single (M := fun _ => A.V) i x j)
    simp only [Pi.single_apply]; split <;> simp


lemma proj_single (i j : I) (x : A) :
    (A.proj i).hom ((A.single j).hom x) = if i = j then x else 0 :=
  Pi.single_apply ..

lemma proj_single_eq (A : FRep G) (i j : I) :
    (A.proj i).comp (A.single j) = if i = j then .id A else 0 := by
  split <;> rename_i h
  · exact Hom.ext (AddMonoidHom.ext fun x => (proj_single i j x).trans (ite_eq_left h))
  · exact Hom.ext (AddMonoidHom.ext fun x => (proj_single i j x).trans (ite_eq_right h))

end

section Regular

variable [Fintype G] {n : ℕ} [NeZero n]

abbrev reg (G : Type) [Group G] [Fintype G] (n : ℕ) [NeZero n] :=
  perm G G n

lemma reg_zfree : ZFree n (reg G n) := zfree_pi ..

/-- Universal equivariant map; sends the unit vector at 1 to x. -/
def send (h : Kill n A) (x : A) : (reg G n).Hom A := by
  letI := h.module
  refine .mk {
    toFun := fun r => ∑ g, (r g : ZMod n) • A.act g x
    map_zero' := ?_
    map_add' := ?_
  } ?_

  · exact Finset.sum_eq_zero fun _ _ => zero_smul (ZMod n) _
  · intro a b
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => add_smul (a g) (b g) _
  · intro a r
    change ∑ g, r (a⁻¹*g) • A.act g x = A.act a (∑ g, r g • A.act g x)
    rw [map_sum, ← Equiv.sum_comp (Equiv.mulLeft a)]
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, ZMod.map_smul, mul]

lemma send_eq (h : Kill n A) (x : A) (r : reg G n) :
    (send h x).hom r = ∑ g, (r g).val • A.act g x := by
  let := h.module
  exact Finset.sum_congr rfl fun g _ => by
    rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_zmod_val]

def sends (h : Kill n A) : A →+ ((reg G n).Hom A) where
  toFun := send h
  map_zero' := by
    ext r
    change (send h 0).hom r = 0
    simp [send_eq h]
  map_add' x y := by
    ext r
    change (send h _).hom r = (send h x).hom r + (send h y).hom r
    simp [send_eq h, smul_add, Finset.sum_add_distrib]

lemma comp_send (f : A.Hom B) (ha : Kill n A) (hb : Kill n B) (x : A) :
    f.comp (send ha x) = send hb (f.hom x) := by
  ext r
  simp [send_eq ha, send_eq hb, Hom.comm]


lemma send_unit (h : Kill n A) [DecidableEq G] (x : A) :
    (send h x).hom (Pi.single 1 1) = x := by
  let := h.module
  change ∑ g, (Pi.single (M := fun _ => ZMod n) 1 1 g) • A.act g x = x
  simp [Pi.single_apply, ite_smul, one]

def cover (h : Kill n A) [Fintype A] : ((reg G n).pi A).Hom A :=
  ∑ x : A, (send h x).comp ((reg G n).proj x)

lemma cover_surj (h : Kill n A) [Fintype A] : Function.Surjective (cover h).hom := by
  classical
  intro x
  let v := ((reg G n).single x).hom (Pi.single 1 1)
  use v
  change Hom.eval v (cover h) = x
  rw [cover, map_sum, Finset.sum_eq_single x]
  · change (send h x).hom ((proj _ x).hom v) = x
    unfold v
    rw [proj_single, ite_eq_left rfl, send_unit]
  · intro y _ hy
    change (send h y).hom ((proj _ y).hom v) = 0
    unfold v
    rw [proj_single, ite_eq_right hy, map_zero]
  · simp

/-- Permutation by right multiplication on coefficients:
the basis vector at x moves to x*h⁻¹. -/
def right (h : G) : (reg G n).Hom (reg G n) :=
  .mk { toFun f := fun x => f (x*h), map_zero' := rfl, map_add' := fun _ _ => rfl }
    fun g f => funext fun x => show f (g⁻¹ * (x*h)) = _ by rw [← mul_assoc]; rfl

end Regular

end FRep

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
