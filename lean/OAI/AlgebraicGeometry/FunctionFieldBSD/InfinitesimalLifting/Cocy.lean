module

public import OAI.NumberTheory.Transcendence.Geo.Point.Basic

/-!
# Encoding additive torsors

Like `OAI.NumberTheory.Transcendence.AGp.Code` for Ga, but on **all** affine points
(hence automatically locally trivial).
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- Additive torsor cocycle. -/
structure Cocy (X : Scheme.{0}) where
  val {R S : Type} [CommRing R] [CommRing S] (x : X.pt R) (φ : R →+* S) : S
  comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (x : X.pt R) (φ : R →+* S) (ψ : S →+* T) :
    val x (ψ.comp φ) = ψ (val x φ) + val (x.map φ) ψ

namespace Cocy

variable {X Y Z : Scheme.{0}} {R S K : Type} [CommRing R] [CommRing S] [CommRing K]

/-- Trivialization of the torsor. -/
structure Triv (c : X.Cocy) where
  val {R : Type} [CommRing R] (x : X.pt R) : R
  nat {R S : Type} [CommRing R] [CommRing S] (x : X.pt R) (φ : R →+* S) :
    val (x.map φ) = φ (val x) + c.val x φ

@[ext (iff := false)]
lemma ext {c d : X.Cocy} (h : ∀ {R S : Type} [CommRing R] [CommRing S]
    (x : X.pt R) (φ : R →+* S), c.val x φ = d.val x φ) : c = d := by
  cases c; cases d
  congr
  funext
  apply h

@[simp] lemma id (c : X.Cocy) (x : X.pt R) :
    c.val x (.id R) = 0 := by
  simpa using c.comp x (.id R) (.id R)

instance : Zero X.Cocy := ⟨⟨fun _ _ => 0, by simp⟩⟩
instance : Add X.Cocy := ⟨fun c d => ⟨fun x φ => c.val x φ + d.val x φ, by
  intros; simp only [comp,map_add]; abel⟩⟩
instance : Neg X.Cocy := ⟨fun c => ⟨fun x φ => - c.val x φ, by
  intros; simp only [comp,map_neg]; abel⟩⟩

section
variable (c d : X.Cocy) (x : X.pt R) (φ : R →+* S)

@[simp] lemma zero_val : (0 : X.Cocy).val x φ = 0 := rfl
@[simp] lemma add_val : (c+d).val x φ = c.val x φ + d.val x φ := rfl
@[simp] lemma neg_val : (-c).val x φ = -c.val x φ := rfl

instance : AddCommGroup X.Cocy where
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  add_assoc _ _ _ := by ext; simp [add_assoc]
  add_comm _ _ := by ext; simp [add_comm]
  neg_add_cancel _ := by ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec

def eval (x : X.pt R) (φ : R →+* S) : X.Cocy →+ S := ⟨⟨fun c => c.val x φ,rfl⟩, fun _ _ => rfl⟩

@[simp] lemma sub_val : (c-d).val x φ = c.val x φ - d.val x φ :=
  map_sub (eval x φ) _ _

end

@[simp] lemma sum_val {ι : Type*} (s : Finset ι) (c : ι → X.Cocy)
    (x : X.pt R) (φ : R →+* S) :
    (∑ i ∈ s, c i).val x φ = ∑ i ∈ s, (c i).val x φ :=
  map_sum (eval x φ) c s

def pull (c : X.Cocy) (f : Y ⟶ X) : Y.Cocy :=
  ⟨fun x φ => c.val (f.pt x) φ, by intros; rw [comp, pt.pt_map]⟩

@[simp] lemma pull_val (c : X.Cocy) (f : Y ⟶ X) (x : Y.pt R) (φ : R →+* S) :
    (c.pull f).val x φ = c.val (f.pt x) φ := rfl

def scale (c : X.Cocy) (f : X ⟶ Sp K) (k : K) : X.Cocy :=
  ⟨fun x φ => φ ((f.pt x).toRingHom k) * c.val x φ, by
    intros
    rw [comp,pt.pt_map,Sp.toRingHom_map]
    simp only [RingHom.comp_apply,map_mul,mul_add]⟩

@[simp] lemma scale_val (c : X.Cocy) (f : X ⟶ Sp K) (k : K)
    (x : X.pt R) (φ : R →+* S) :
    (c.scale f k).val x φ = φ ((f.pt x).toRingHom k) * c.val x φ := rfl

end Cocy

end AlgebraicGeometry.Scheme
