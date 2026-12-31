module

public import OAI.NumberTheory.Langlands.SpaceRebase
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs

import OAI.NumberTheory.Langlands.AG.Separated

/-!
# Morphism properties under base ring change
-/

public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k l : Type} [CommRing k] [CommRing l] (σ : k →+* l)
variable {W X Y : Space k} {U : Space l} {A B : CommAlgCat.{0} l}

namespace Rebase

open Langlands

/-- A point of base change is a point over the restricted algebra, and the
pullback to the point is the same whether viewed over k or l. -/
def test {f : X ⟶ Y} {i : U ⟶ X.baseChange σ} {g : U ⟶ Spec A}
    {j : Spec A ⟶ Y.baseChange σ}
    (sq : IsPullback i g (f.baseChange σ) j) :
    Rebase σ (pb.snd f (ofPoint (j.app (𝟙 A)))) g :=
  let e : Spec.toBaseChange σ A ≫
      (ofPoint (X := Y) (j.app (𝟙 A))).baseChange σ = j := ofPoint_app_id j
  let t := (pb.isPullback f (ofPoint (X := Y) (j.app (𝟙 A)))).baseChange σ
  ⟨_, (show IsPullback i g (f.baseChange σ) (_ ≫ _) by rw [e]; exact sq).of_right' t⟩

variable {σ} {f : X ⟶ Spec (restrictAlg σ A)} {g : U ⟶ Spec A}
variable (r : Rebase σ f g)
include r

lemma quasiCompact (h : IsQuasiCompact X) : IsQuasiCompact U := by
  obtain ⟨I, hI, R, x, hx⟩ := h
  choose B u e he using (fun i => r.ess (x i))
  refine ⟨I, hI, B, u, fun t => ?_⟩
  obtain ⟨i, p, hp⟩ := hx (r.homeo t)
  rw [← he, point_map] at hp
  exact ⟨i, (Set.ext_iff.mp (r.span _) _).mp ⟨_, hp⟩⟩

lemma charts {P : RingProperty} (h : OnCharts k P f) : OnCharts l P g := by
  intro B u hu
  have := h _ ((r.chart u).mp hu)
  rw [r.comm] at this
  exact this

end Rebase

variable {f : X ⟶ Y} {P : RingProperty}

lemma Representable.baseChange (hf : Representable f) : Representable (f.baseChange σ) := by
  intro A U i g j sq
  have := hf.test (ofPoint (X := Y) (j.app (𝟙 A)))
  exact (Rebase.test σ sq).scheme

lemma Locally.baseChange (hf : Locally P f) : Locally P (f.baseChange σ) :=
  ⟨hf.representable.baseChange σ, fun _ _ _ _ _ sq =>
    (Rebase.test σ sq).charts (hf.charts.test _)⟩

lemma Affine.baseChange (hf : Affine f) : Affine (f.baseChange σ) :=
  fun _ _ _ _ _ sq => (Rebase.test σ sq).affine (hf.test _)

lemma AffineWith.baseChange (hf : AffineWith P f) : AffineWith P (f.baseChange σ) := by
  refine ⟨hf.affine.baseChange σ, ?_⟩
  intro A B φ i j sq
  let p := ofPoint (X := Y) (j.app (𝟙 A))
  let r : Rebase σ (pb.snd f p) (Spec.map φ) := Rebase.test σ sq
  have u := (r.universal (𝟙 B)).mp (inferInstanceAs (IsIso (𝟙 _)))
  have e : ofPoint (r.app (𝟙 B)) ≫ pb.snd f p = Spec.map (restrictMap σ φ) := by
    erw [ofPoint_comp, r.comm]; rfl
  have sq : IsPullback (ofPoint (r.app (𝟙 B)) ≫ pb.fst f p)
      (Spec.map (restrictMap σ φ)) f p := by
    rw [← e]
    apply (pb.isPullback f p).of_iso (asIso (ofPoint (r.app (𝟙 B)))).symm
      (.refl _) (.refl _) (.refl _) <;> simp
  exact hf.ring sq

lemma QuasiCompact.baseChange (hf : QuasiCompact f) : QuasiCompact (f.baseChange σ) :=
  fun _ _ _ _ _ sq => (Rebase.test σ sq).quasiCompact (hf.test _)

lemma UniversallyClosed.baseChange (hf : UniversallyClosed f) : UniversallyClosed (f.baseChange σ) :=
  fun _ _ _ _ _ sq => (Rebase.test σ sq).closed (hf.test _)

lemma Separated.baseChange (hf : Separated f) : Separated (f.baseChange σ) :=
  ⟨hf.diagonal.baseChange σ⟩

lemma QuasiSeparated.baseChange (hf : QuasiSeparated f) : QuasiSeparated (f.baseChange σ) :=
  ⟨hf.diagonal.baseChange σ⟩

lemma Immersion.baseChange (hf : Immersion f) : Immersion (f.baseChange σ) := by
  obtain ⟨Z, i, j, hi, hj, rfl⟩ := hf
  exact ⟨_, _, _, hi.baseChange σ, hj.baseChange σ, rfl⟩

lemma FiniteType.baseChange (hf : FiniteType f) : FiniteType (f.baseChange σ) :=
  ⟨hf.locallyFiniteType.baseChange σ, hf.quasiCompact.baseChange σ⟩

lemma FinitePresentation.baseChange (hf : FinitePresentation f) :
    FinitePresentation (f.baseChange σ) :=
  ⟨hf.locallyFinitePresentation.baseChange σ, hf.quasiCompact.baseChange σ,
    hf.quasiSeparated.baseChange σ⟩

lemma Proper.baseChange (hf : Proper f) : Proper (f.baseChange σ) :=
  ⟨hf.finiteType.baseChange σ, hf.separated.baseChange σ, hf.universallyClosed.baseChange σ⟩

lemma IsAffine.baseChange (hx : IsAffine X) : IsAffine (X.baseChange σ) :=
  ((hx.affine .pt (toPt X)).baseChange σ).isAffine (IsAffine.pt (k := l))

instance [IsScheme X] : IsScheme (X.baseChange σ) := by
  have : Representable (toPt (X.baseChange σ)) := (representable (toPt X)).baseChange σ
  exact this.scheme

instance [QcSepScheme X] : QcSepScheme (X.baseChange σ) :=
  .of_base (representable (toPt _))
    ((quasiCompact (toPt X)).baseChange σ) ((separated (toPt X)).baseChange σ)

end OAI.NumberTheory.Langlands.AG
