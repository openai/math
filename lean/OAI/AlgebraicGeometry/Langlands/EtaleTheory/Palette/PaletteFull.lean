module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.InkFull
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Palette
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Transport geometric InkFull to any model of a line
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site Function Sh
set_option autoImplicit false

namespace Palette

open NumberTheory.Langlands

variable [IntegralBC] {X Z P W Q : Spc} {ℓ : ℕ} [Fact ℓ.Prime]
variable {i : Z ⟶ X} (a : Palette ℓ i)

/-- A test on a line: the bottom stamp generates `H²` of residue coefficients
(at every exponent, via `Mu.down`). -/
def Paints (v : Q ⟶ X) : Prop :=
  ∀ [IsScheme Q] {W : Spc} {g : W ⟶ Z} {k : W ⟶ Q} (sq : IsPullback g k i v) (n : ℕ),
  (a.ink sq n).Full (residue etale Q ℓ)

variable [IsScheme P] {f : P ⟶ X} {g : W ⟶ Z} {k : W ⟶ P} (sq : IsPullback g k i f)

lemma transfer [IsScheme Q] (u : Q ⟶ P) [IsIso u] {j : W ⟶ Q}
    (e : 𝟙 W ≫ k = j ≫ u) (t : IsPullback g j i (u ≫ f)) (A : Sh etale P) (n : ℕ)
    (h : (a.ink t n).Full (A.pull u)) :
    (a.ink sq n).Full A := by
  let b := a.ink sq n
  let c := a.ink t n
  have r : Surjective (b.pull c e A) :=
    ((b.twist A).bijective_move e).app (𝟙 W) |>.surjective
  have s : A.Supported u := fun p hp => False.elim (hp
    ((p.hit_iff u).mpr ⟨p.x ≫ CategoryTheory.inv u, by simp⟩))
  have bij := (closed_border (.of_isIso u)).pullH s 2
  intro y
  obtain ⟨x,hx⟩ := h (A.pullH u 2 y)
  obtain ⟨x,rfl⟩ := r x
  exact ⟨x,bij.injective ((b.cls_pull c e (a.stable f u rfl n) A x).trans hx)⟩

variable [Concrete] [LynFacts] [CurveAPI] [CurveBeam] [CoverCompactAPI] [CarouselTheory]
variable {K : Type} [Field K] [IsAlgClosed K]

theorem onto (invK : InvertibleOn (spec K) ℓ)
    {π : P ⟶ spec K} (m : Lyn (spec K) ⟶ P) [IsIso m]
    (hm : m ≫ π = Lyn.π _) (fin : FiniteMap (k ≫ π)) (hw : Nonempty W.Pt)
    (test : a.Paints (m ≫ f))
    {U R : Spc} (v : P ⟶ R) {j : U ⟶ R} (hj : OpenImm j)
    (inc : Set.range (ptMap (k ≫ v)) ⊆ Set.range (ptMap j))
    (n : ℕ) (base : Mu.Basis P (ℓ^(n+1)))
    {A : Sh etale R} (tors : A.Killed (ℓ^(n+1))) (l : (A.pull j).FinLisse) :
    (a.ink sq n).Full (A.pull v) := by
  let k' := k ≫ CategoryTheory.inv m
  have := (Lyn.facts (spec K)).proper.finiteType.representable.scheme
  have e : 𝟙 W ≫ k = k' ≫ m := by simp [k']
  have t := (IsPullback.of_horiz_isIso ⟨e⟩).paste_horiz sq
  have p := pb.isPullback j (m ≫ v)
  have fi : FiniteMap (k' ≫ Lyn.π _) := by
    rw [← hm,← Category.assoc,← e,Category.id_comp]; exact fin
  have c : Set.range (ptMap k') ⊆ Set.range (ptMap (pb.snd j (m ≫ v))) := by
    rw [p.flip.range_ptMap]
    rintro _ ⟨x,rfl⟩
    rw [Set.mem_preimage,← ptMap_comp,← Category.assoc,← e,Category.id_comp]
    exact inc (Set.mem_range_self _)
  refine a.transfer sq m e t (A.pull v) n (ink_full (hj.base p) ?_ invK fi c
    (base.pull m) (test t n) ?_ (tors.pull (m ≫ v)))
  · obtain ⟨x,_⟩ := c (Set.mem_range_self hw.some)
    exact ⟨x⟩
  · change (A.pull (pb.snd j (m ≫ v) ≫ m ≫ v)).FinLisse
    rw [← p.w]
    exact l.pull (pb.fst j (m ≫ v))

end Palette

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
