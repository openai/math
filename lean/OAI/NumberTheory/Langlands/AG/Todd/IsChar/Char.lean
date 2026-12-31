module

public import OAI.NumberTheory.Langlands.AG.Todd.Generate
public import OAI.NumberTheory.Langlands.AG.BundTensor
public import OAI.NumberTheory.Langlands.QCProd
public import OAI.NumberTheory.Langlands.AG.QC.Line.Basic
import OAI.NumberTheory.Langlands.AG.QC.Spec
import OAI.NumberTheory.Langlands.HasRankExact

/-!
Character of a p-nil augmented algebra of the expected rank, in terms of the conormal
lines. Here we're purely in the affine case.
-/

public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Todd

variable {k : Type} [CommRing k]
variable {R : Type*} [CommRing R]

structure IsChar {X : Space k} (c : Bund X → R) : Prop where
  iso {E F : Bund X} : (E.obj ≅ F.obj) → c E = c F
  unit : c (Bund.unit X) = 1
  prod (E F : Bund X) (h) : c ⟨E.obj.prod F.obj, h⟩ = c E + c F
  tensor (E F : Bund X) : c (Bund.tensor E F) = c E * c F

namespace IsChar

variable {A : CommAlgCat.{0} k}
variable {B : Type} [CommRing B] [Algebra A B]

/-- There's a bundle of rank n and character r mapping to B and covering V.
Stable under sums and products (all three invariants simultaneously).
With matching rank, a witness covering B determines its character (`computed`). -/
private def Witness (c : Bund (Spec A) → R) (V : Submodule A B) (n : ℕ) (r : R) : Prop :=
  ∃ E : Bund (Spec A), E.obj.HasRank n ∧ c E = r ∧
    ∃ f : E.obj.obj (𝟙 A) →ₗ[A] B, V ≤ LinearMap.range f

variable {c : Bund (Spec A) → R} (h : IsChar c)

include h

private lemma one : Witness c (1 : Submodule A B) 1 1 := by
  refine ⟨Bund.unit _, QC.unit_isLine _, h.unit, Algebra.linearMap A B, ?_⟩
  intro b hb
  obtain ⟨a, rfl⟩ := Submodule.mem_one.mp hb
  exact ⟨a, rfl⟩

variable {V W : Submodule A B} {n m : ℕ} {r s : R}

private lemma add (u : Witness c V n r) (v : Witness c W m s) :
    Witness c (V + W) (n + m) (r + s) := by
  obtain ⟨E, he, rfl, f, hf⟩ := u
  obtain ⟨F, hv, rfl, g, hg⟩ := v
  have rank : (E.obj.prod F.obj).HasRank (n + m) := fun _ x ↦ (he x).prod (hv x)
  refine ⟨⟨_, rank.isBundle⟩, rank, h.prod E F _, LinearMap.coprod f g, ?_⟩
  intro b hb
  obtain ⟨_, hx, _, hy, rfl⟩ := Submodule.mem_sup.mp hb
  obtain ⟨x, rfl⟩ := hf hx
  obtain ⟨y, rfl⟩ := hg hy
  exact ⟨(x,y), rfl⟩

open TensorProduct in
private lemma mul (u : Witness c V n r) (v : Witness c W m s) :
    Witness c (V * W) (n * m) (r * s) := by
  obtain ⟨E, he, rfl, f, hf⟩ := u
  obtain ⟨F, hv, rfl, g, hg⟩ := v
  let l := TensorProduct.lift (LinearMap.mul A B) ∘ₗ TensorProduct.map f g
  refine ⟨_, he.tensor hv, h.tensor E F, l, Submodule.mul_le.mpr ?_⟩
  intro a ha b hb
  obtain ⟨x, rfl⟩ := hf ha
  obtain ⟨y, rfl⟩ := hg hb
  refine ⟨x ⊗ₜ y, ?_⟩
  change l (x ⊗ₜ y) = _
  simp [l]

private lemma geo (u : Witness c V 1 r) {p : ℕ} (hp : 0 < p) :
    Witness c (∑ j ∈ Finset.range p, V ^ j) p (∑ j ∈ Finset.range p, r ^ j) := by
  induction p, hp using Nat.le_induction with
  | base => simpa using h.one (B := B)
  | succ p _ ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp_rw [pow_zero, pow_succ, ← Finset.sum_mul]
    simpa only [mul_one] using h.add (h.mul ih u) h.one

private lemma products {p : ℕ} {ι : Type} {V : ι → Submodule A B} {r : ι → R}
    (u : ∀ i, Witness c (V i) p (r i)) (s : Finset ι) :
    Witness c (∏ i ∈ s, V i) (p ^ s.card) (∏ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.one (B := B)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact h.mul (u i) ih

private lemma computed (u : Witness c (⊤ : Submodule A B) n r) (E : Bund (Spec A))
    (rank : HasRank A B n) (e : E.obj.obj (𝟙 A) ≃ₗ[A] B) : c E = r := by
  obtain ⟨F, hF, rfl, f, hf⟩ := u
  have sur : Function.Surjective f := fun _ ↦ hf trivial
  have inj := (hF (𝟙 A)).injective_of_surjective rank sur
  let g := e.trans (LinearEquiv.ofBijective f ⟨inj, sur⟩).symm
  exact h.iso ((QC.specEv A).preimageIso (LinearEquiv.toModuleIso g))

lemma augmented (D : Aug A) (E : Bund (Spec A)) (e : E.obj.obj (𝟙 A) ≃ₗ[A] D.B)
    {p : ℕ} (hp : 0 < p) (nil : ∀ b ∈ D.I, b ^ p = 0)
    (rank : HasRank A D.B (p ^ n))
    (L : Fin n → QC.Line (Spec A))
    (split : (∀ i, (L i).sheaf.obj (𝟙 A)) ≃ₗ[A] D.Omega) :
    c E = ∏ i, ∑ j ∈ Finset.range p, c (L i).bund ^ j := by
  have := rank.finite
  obtain ⟨f, hf⟩ := D.generate nil (fun i ↦ (L i).isLine (𝟙 A)) split
  have w (i) : Witness c (LinearMap.range (f i)) 1 (c (L i).bund) :=
    ⟨(L i).bund, (L i).isLine, rfl, f i, le_rfl⟩
  have u := h.products (fun i ↦ h.geo (w i) hp) Finset.univ
  rw [Finset.card_univ, Fintype.card_fin, hf] at u
  exact h.computed u E rank e

end IsChar
end OAI.NumberTheory.Langlands.AG.Todd
