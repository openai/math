module

public import OAI.NumberTheory.Langlands.AG.Equiv
import OAI.NumberTheory.Langlands.AG.PerfectionLocal
import OAI.NumberTheory.Langlands.AG.SpaceScheme
public import OAI.NumberTheory.Langlands.AG.SpaceRed
public import OAI.NumberTheory.Langlands.AG.QC.Move
public import OAI.NumberTheory.Langlands.AG.Bund
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs

/-!
# Proper descent of bundle sections: interface

Here "proper" is given just by universal closedness. Sections constant
on field fibers descend over a perfect base. This file specifies the statement as a
typeclass; see ProperDescentClosure for the proof.

We isolate the geometric hypothesis on the base as `PerfectPresentation`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set Function Filter _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k}

/-- An fpqc cover by perfect affines with reduced overlaps. -/
def PerfectPresentation (Y : Space k) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (_ : ZeroCast k p)
    (ι : Type 1) (A : ι → CommAlgCat.{0} k) (a : ∀ i, Spec (A i) ⟶ Y),
    (∀ i, PerfectRing (A i) p) ∧ FpqcJoint a ∧
    ∀ i j, Reduced (pb (a i) (a j))

class ProperDescent (k : Type) [CommRing k] : Prop where
  sec {X Y : Space k} {f : X ⟶ Y}
    (hy : PerfectPresentation Y) (hu : UniversallyClosed f) (ho : Surjective (ptMap f))
    (hx : Reduced X)
    {M : QC Y} (hm : M.IsBundle) (s : ((QC.pull f).obj M).Sec)
    (hs : ∀ L : CommAlgCat.{0} k, IsField L → ∀ (x y : X L) (e : f.app x = f.app y),
      M.move e (s.eval x) = s.eval y) :
    ∃ t : M.Sec, t.pull f = s

lemma presentation_reduced_ring (A : Type*) [CommRing A]
    (p : ℕ) [Fact p.Prime] [PerfectRing A p] : IsReduced A := by
  have hi : Function.Injective (fun x : A => x ^ p) :=
    PerfectRing.bijective_frobenius.injective
  constructor
  rintro x ⟨n, h⟩
  have step (m : ℕ) (hm : x^(p^m) = 0) : x = 0 := by
    induction m with
    | zero => simpa using hm
    | succ m ih =>
      rw [pow_succ, pow_mul] at hm
      exact ih (hi (hm.trans (zero_pow (Fact.out : p.Prime).ne_zero).symm))
  exact step n (pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le h)

lemma PerfectPresentation.reduced (h : PerfectPresentation Y) : Reduced Y := by
  obtain ⟨p, _, _, ι, A, a, ha, hf, -⟩ := h
  intro B x
  rw [mem_red]
  refine (hf x).mono ?_
  rintro C φ ⟨i, y, hy⟩
  have : PerfectRing (A i) p := ha i
  refine ⟨A i, presentation_reduced_ring _ p, (a i).app (𝟙 (A i)), fun _ => trivial, y, ?_⟩
  erw [← hy, ← Hom.naturality]
  exact congrArg _ (Category.id_comp y)

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

private lemma reduced_local [PerfectLocal p X] : Reduced X := by
  intro A x
  rw [mem_red]
  refine ((PerfectLocal.zarEquiv (p := p)).surj x).fpqc.mono ?_
  rintro B φ ⟨z, hz⟩
  exact ⟨core p B, presentation_reduced_ring _ p, z, fun _ => trivial, core.proj p B, hz⟩

lemma PerfectLocal.perfectPresentation (Y : Space k) [PerfectLocal p Y] :
    PerfectPresentation Y := by
  let ι := Σ A : CommAlgCat.{0} k, Y (core p A)
  refine ⟨p, ‹_›, ‹_›, ι, fun i => core p i.1, fun i => ofPoint i.2, fun _ => inferInstance, ?_,
    fun _ _ => reduced_local p⟩
  intro A x
  refine ((PerfectLocal.zarEquiv (p := p)).surj x).fpqc.mono ?_
  rintro B φ ⟨z, hz⟩
  exact ⟨⟨B, z⟩, core.proj p B, hz⟩

end OAI.NumberTheory.Langlands.AG
