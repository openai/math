module

public import OAI.NumberTheory.Langlands.AG.QIdeal.Basic
public import OAI.NumberTheory.Langlands.AG.QC.BShort

/-!
# Cycle data

Given a closed subspace cut out by I, take O/I on X. For a positive-codimension
closed subvariety Z, this is the module we resolve to define rational cycle classes
via Chern character.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open AG Space

set_option autoImplicit false

variable {R S : Type} [CommRing R] [CommRing S]
variable (I : Ideal R) (J : Ideal S) (φ : R →+* S)

def mapQ (h : J = I.map φ) : R ⧸ I →ₛₗ[φ] S ⧸ J :=
  I.mapQ J ⟨⟨φ,map_add φ⟩,map_mul φ⟩
    (by subst J; exact fun a h => Ideal.mem_map_of_mem φ h)

lemma mapQ_isBC (h : J = I.map φ) : IsBC (mapQ I J φ h) := by
  intro P _ _ f
  let g := LinearMap.toSpanSingleton S P (f (I.mkQ 1))
  have eg (x : R) : g (φ x) = f (I.mkQ x) := by
    change φ x • f _ = _
    rw [← f.map_smulₛₗ,← I.mkQ.map_smul,smul_eq_mul,mul_one]
  have le : J ≤ g.ker := by
    rw [h,Ideal.map_le_iff_le_comap]
    intro x hx
    change g (φ x) = 0
    rw [eg, show I.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero]
  refine ⟨J.liftQ g le, ?_, ?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := I.mkQ_surjective x
    exact eg x

  · intro a ha
    apply LinearMap.ext
    intro y
    obtain ⟨y,rfl⟩ := J.mkQ_surjective y
    change a _ = y • _
    have e := ha (I.mkQ 1)
    change a (J.mkQ (φ 1)) = _ at e
    rw [← e,map_one,← map_smul,← map_smul,smul_eq_mul,mul_one]

variable {k : Type} [CommRing k] {X : Space k}

/-- O/I on X. -/
def closedModule (I : QIdeal X) : QC X :=
  QC.mk' (fun {A} x => .of _ (A ⧸ I.val x))
    (fun φ h => mapQ _ _ _ (h ▸ I.naturality φ _))
    (fun x a => by
      obtain ⟨_,rfl⟩ := (I.val x).mkQ_surjective a
      rfl)
    (fun {_ _ _ x _ _} _ _ _ _ a => by
      obtain ⟨_,rfl⟩ := (I.val x).mkQ_surjective a
      rfl)
    (fun _ _ => mapQ_isBC ..)

lemma closedModule_finite (I : QIdeal X) : (closedModule I).IsFinite :=
  fun {A} x => inferInstanceAs (Module.Finite A (A ⧸ I.val x))

lemma closedModule_zero (I : QIdeal X) {A : CommAlgCat.{0} k} (x : X A)
    (h : ∀ p, point x p ∈ I.good) :
    Subsingleton ((closedModule I).obj x) := by
  change Subsingleton (A ⧸ I.val x)
  rw [(I.val_eq_top x).mpr h]
  infer_instance


/-- Vector bundle with constant rank. -/
structure Leaf (X : Space k) where
  V : QC X
  r : ℕ
  rank : V.HasRank r

open Limits

/-- Finite resolution. Intended for schemes (QC an abelian category). -/
inductive Resolved : QC X → List (Leaf X) → Prop
  | nil {M} (h : IsZero M) : Resolved M []
  | cons {M N l} {E : Leaf X} {i : N ⟶ E.V} {p : E.V ⟶ M} (h : SEPair i p)
      (g : Resolved N l) : Resolved M (E :: l)

def euler {G : Type*} [AddCommGroup G] (f : Leaf X → G) : List (Leaf X) → G
  | [] => 0
  | a :: l => f a - euler f l

structure ResolutionLaw (X : Space k) : Prop where
  exists' (I : QIdeal X) (h : Dense I.good) : ∃ l, Resolved (closedModule I) l
  independent {G : Type 1} [AddCommGroup G] (f : Leaf X → G)
    (add : ∀ (E F H : Leaf X) (i : E.V ⟶ F.V) (p : F.V ⟶ H.V), QC.BShort i p →
      f E + f H = f F)
    {M : QC X} {l r} (hl : Resolved M l) (hr : Resolved M r) :
    euler f l = euler f r

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
