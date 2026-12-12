module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.DeligneBound
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Matrix

/-!
# Correspondences

For specialization (residue, automorphisms) of matrix identities.
This layer will let us focus on individual equations; it encapsulates
the appeal to actual external finiteness of the index.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

open Nonstandard

section
variable [M : World] [Arith M]

abbrev Link := ★ ℂ → ★ ℂ → Prop

structure Strand (R : Link) : Prop where
  zero : R 0 0
  add {x y z w} : R x y → R z w → R (x + z) (y + w)
  func {x y z} : R x y → R x z → y = z

@[expose] def Ties (R S : Link) :=
  ∀ ⦃x y z w⦄, R x y → S z w → S (x*z) (y*w)

structure EntryCorrespondence (R : Link) : Prop extends Strand R where
  rat (q : ℚ) : R q q
  ties : Ties R R
  conj {x y} : R x y → R (star x) (star y)

variable {i : Ix}

abbrev Vc (i : Ix) := ★ (i → ℂ)
abbrev Mc (i : Ix) := ★ (Matrix i i ℂ)

@[expose] def VR (R : Link) (x y : Vc i) : Prop :=
  ∀ a : i.E, R ☆(x a) ☆(y a)
@[expose] def MR (R : Link) (A B : Mc i) : Prop :=
  ∀ a b : i.E, R ☆(A a b) ☆(B a b)

variable {R : Link}

lemma Strand.sum {α : Type} (r : Strand R) (s : Finset α)
    (f g : α → ★ ℂ) (h : ∀ a, R (f a) (g a)) : R (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using r.zero
  | insert a s n ih => rw [Finset.sum_insert n,Finset.sum_insert n]; exact r.add (h a) ih

lemma EntryCorrespondence.one (r : EntryCorrespondence R) : R 1 1 := by simpa using r.rat 1

lemma EntryCorrespondence.neg (r : EntryCorrespondence R) {x y} (h : R x y) : R (-x) (-y) := by
  simpa using r.ties (r.rat (-1)) h

end

/-- Collapse nested operation terms by transfer at the endpoints (in eventual scope). -/
lemma byEnds {α : Type} {R : α → α → Prop} {x y z w : α} (h : R x y)
    (p : x = z ∧ y = w := by transfer; exact ⟨rfl,rfl⟩) :
    R z w := p.1 ▸ p.2 ▸ h

lemma v_sum : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {R : Link}, Strand R →
    ∀ {x y : Vc i}, VR R x y → R ☆(∑ a, x a) ☆(∑ a, y a) := by
  eventually M =>
  intro i _ R r x y h
  have v (x : Vc i) : ∑ a, asVec ℂ i.E x a = ☆(∑ a, x a) := ‡(asVec_sum ℂ) i.E x
  rw [← v,← v]
  refine r.sum _ _ _ (fun a => ?_)
  rw [asVec_apply,asVec_apply]
  exact h a

lemma m_v : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {R S : Link}, Ties R S → Strand S →
    ∀ {A B : Mc i} {x y : Vc i}, MR R A B → VR S x y → VR S ☆(A *ᵥ x) ☆(B *ᵥ y) := by
  eventually M =>
  intro i _ R S t s A B x y h g a
  have e : VR S ☆(fun b => A a b * x b) ☆(fun b => B a b * y b) :=
    fun b => byEnds (t (h a b) (g b))
  exact byEnds (‡v_sum s e)

lemma m_mul : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {R : Link}, EntryCorrespondence R →
    ∀ {A B C D : Mc i}, MR R A B → MR R C D → MR R ☆(A*C) ☆(B*D) := by
  eventually M =>
  intro i _ R r A B C D h g a b
  have v : VR R ☆(C.col b) ☆(D.col b) := fun j => byEnds (g j b)
  exact byEnds (‡m_v r.ties r.toStrand h v a)

lemma m_smul : ∀ᵂ M, ∀ {i : Ix} {R : Link}, EntryCorrespondence R →
    ∀ {x y : ★ ℂ} {A B : Mc i}, R x y → MR R A B → MR R ☆(x • A) ☆(y • B) := by
  eventually M =>
  intro i R r x y A B h g a b
  exact byEnds (r.ties h (g a b))

lemma v_smul : ∀ᵂ M, ∀ {i : Ix} {R : Link}, EntryCorrespondence R →
    ∀ {x y : ★ ℂ} {v w : Vc i}, R x y → VR R v w → VR R ☆(x • v) ☆(y • w) := by
  eventually M =>
  intro i R r x y v w h g a
  exact byEnds (r.ties h (g a))

lemma m_zero : ∀ᵂ M, ∀ {i : Ix} {R : Link}, Strand R →
    MR R (☆0 : Mc i) ☆0 := by
  eventually M =>
  intro i R r a b
  exact byEnds r.zero

lemma m_add : ∀ᵂ M, ∀ {i : Ix} {R : Link}, Strand R →
    ∀ {x y v w : Mc i}, MR R x y → MR R v w →
      MR R ☆(x + v) ☆(y + w) := by
  eventually M =>
  intro i R r x y v w h g a b
  exact byEnds (r.add (h a b) (g a b))

lemma m_eq : ∀ᵂ M, ∀ {i : Ix} {R : Link}, Strand R →
    ∀ {x y v w : Mc i}, MR R x y → MR R v w → x = v → y = w := by
  eventually M =>
  rintro i R r x y v w h g rfl
  have e := fun a b => r.func (h a b) (g a b)
  transfer [e]
  ext; exact e _ _

lemma v_zero : ∀ᵂ M, ∀ {i : Ix} {R : Link}, Strand R →
    VR R (☆0 : Vc i) ☆0 := by
  eventually M =>
  intro i R r a
  exact byEnds r.zero

lemma v_add : ∀ᵂ M, ∀ {i : Ix} {R : Link}, Strand R →
    ∀ {x y v w : Vc i}, VR R x y → VR R v w →
      VR R ☆(x + v) ☆(y + w) := by
  eventually M =>
  intro i R r x y v w h g a
  exact byEnds (r.add (h a) (g a))

lemma v_eq : ∀ᵂ M, ∀ {i : Ix} {R : Link}, Strand R →
    ∀ {x y v w : Vc i}, VR R x y → VR R v w → x = v → y = w := by
  eventually M =>
  rintro i R r x y v w h g rfl
  have e := fun a => r.func (h a) (g a)
  transfer [e]
  ext; exact e _

lemma m_adj : ∀ᵂ M, ∀ {i : Ix} {R : Link}, EntryCorrespondence R →
    ∀ {A B : Mc i}, MR R A B → MR R ☆(Aᴴ) ☆(Bᴴ) := by
  eventually M =>
  intro i R r A B h a b
  exact byEnds (r.conj (h b a))

lemma m_one : ∀ᵂ M, ∀ {i : Ix} {R : Link}, EntryCorrespondence R →
    MR R (☆1 : Mc i) ☆1 := by
  eventually M =>
  intro i R r a b
  by_cases h : a = b
  · refine byEnds r.one ?_
    transfer [h]; subst b; simp
  · refine byEnds r.zero ?_
    transfer [h]; simp [h]

lemma m_sub : ∀ᵂ M, ∀ {i : Ix} {R : Link}, EntryCorrespondence R →
    ∀ {x y v w : Mc i}, MR R x y → MR R v w → MR R ☆(x-v) ☆(y-w) := by
  eventually M =>
  intro i R r x y v w h g a b
  refine byEnds (r.add (h a b) (r.neg (g a b))) ?_
  transfer; simp [sub_eq_add_neg]

lemma v_star : ∀ᵂ M, ∀ {i : Ix} {R : Link}, EntryCorrespondence R →
    ∀ {x y : Vc i}, VR R x y → VR R ☆(star x) ☆(star y) := by
  eventually M =>
  intro i R r x y h a
  exact byEnds (r.conj (h a))

lemma v_out : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {R : Link} {x : Vc i},
    (∀ a : i.E, ∃ y, R ☆(x a) y) → ∃ y, VR R x y := by
  eventually M =>
  intro i _ R x h
  choose y hy using h
  obtain ⟨z,rfl⟩ := ‡(asVec_surjective ℂ) i.E y
  exact ⟨z,hy⟩

lemma m_out : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {R : Link} {A : Mc i},
    (∀ a b : i.E, ∃ y, R ☆(A a b) y) → ∃ B, MR R A B := by
  eventually M =>
  intro i _ R A h
  choose y hy using h
  obtain ⟨z,e⟩ := ‡(asMat_surjective ℂ) i.E i.E (Matrix.of y)
  refine ⟨☆z,fun a b => byEnds (hy a b) ?_⟩
  refine ⟨rfl, (congrArg (fun m => m a b) e.symm).trans ?_⟩
  rw [asMat_apply]
  simp only [show toIx i.E = Equiv.refl i.E from rfl, Equiv.refl_apply]
  transfer +merge
  rfl

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
