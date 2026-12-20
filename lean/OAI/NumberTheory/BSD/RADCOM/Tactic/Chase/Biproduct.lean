module
public import OAI.NumberTheory.BSD.RADCOM.Tactic.Chase.RuleFacts
public import OAI.NumberTheory.BSD.RADCOM.Cat.Plus

/-! Biproduct rules. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Chase.Cert
open Sheet

variable (C : Sheet)

/-- The laws we use for one side of a biproduct. With both sides, these
characterize the biproduct; e.g., inverse implies joint injectivity.
The version of inverse is handy for avoiding fresh witnesses: if we know
one coordinate vanishes we can get a graph fact for `i`, without having
to add a new generator only to get an equation immediately. -/
structure Side (X Z : C.Cut) (p q i : C.Arr) : Prop where
  diag : ∀ x ∈ X, p (i x) = x
  off : ∀ x, q (i x) = 0
  inv : ∀ z ∈ Z, q z = 0 → i (p z) = z

theorem side_left (X Z : C.Cut) (p q i : C.Arr) (A B : C.Ob)
    (ex : X = A.full) (ez : Z = (A ⊞ B).full)
    (ep : p = A.fst B) (eq : q = A.snd B) (ei : i = A.inl B) :
    Side C X Z p q i := by
  subst X Z p q i
  exact {
    diag := fun x hx => by rw [Ob.fst_inl_apply, Ob.id_apply hx]
    off := Ob.snd_inl_apply A B
    inv := fun z hz h => by
      have e := Ob.unzip hz
      rwa [h, Ob.zip_zero_right] at e
  }

theorem side_right (X Z : C.Cut) (p q i : C.Arr) (A B : C.Ob)
    (ex : X = B.full) (ez : Z = (A ⊞ B).full)
    (ep : p = A.snd B) (eq : q = A.fst B) (ei : i = A.inr B) :
    Side C X Z p q i := by
  subst X Z p q i
  exact {
    diag := fun x hx => by rw [Ob.snd_inr_apply, Ob.id_apply hx]
    off := Ob.fst_inr_apply A B
    inv := fun z hz h => by
      have e := Ob.unzip hz
      rwa [h, Ob.zip_zero_left] at e
  }

def kernel (q : C.Arr) : AddSubgroup C.El :=
  (⊥ : AddSubgroup C.El).comap q.run

theorem kernel_in (q : C.Arr) (z y : C.El)
    (g : G C q z y) (e : E C y) : M C (kernel C q) z :=
  ⟨g.eq.trans e.eq⟩

def onKernel (q : C.Arr) (Z : C.Cut) : AddSubgroup C.El :=
  kernel C q ⊓ Z.sg

theorem onKernel_in (q : C.Arr) (Z : C.Cut) (z : C.El)
    (k : M C (kernel C q) z) (m : M C Z.sg z) : M C (onKernel C q Z) z :=
  ⟨k.mem, m.mem⟩

variable (X Z : C.Cut) (p q i : C.Arr) (h : Side C X Z p q i)
include h

theorem diag (x z : C.El) (a : G C i x z) (b : M C X.sg x) :
    G C p z x :=
  ⟨by rw [← a.eq, h.diag x b.mem]⟩

theorem off (x z : C.El) (a : G C i x z) :
    G C q z (zz C) :=
  ⟨by rw [← a.eq, h.off]; rfl⟩

theorem inv (z x : C.El) (g : G C p z x) (k : M C (onKernel C q Z) z) :
    G C i x z :=
  ⟨by rw [← g.eq, h.inv z k.mem.2 k.mem.1]⟩

end OAI.NumberTheory.BSD.RADCOM.Chase.Cert
