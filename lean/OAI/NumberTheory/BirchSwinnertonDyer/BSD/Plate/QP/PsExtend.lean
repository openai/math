module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP

/-! # Coordinate embeddings of projective spaces -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP

open Common CategoryTheory
open Function (Embedding extend)
open PS (Point)

variable (R : Type) [CommRing R]
variable {S : Type} [CommRing S]
variable {ι κ μ : Type} (e : ι ↪ κ) (d : κ ↪ μ)

/-- Coordinates with zeros added. Done fiberwise for strict base change. -/
def extendCoord (k : κ) : (PS.hyperplane R ι).Section where
  app x := extend e (Point.coord x) 0 k
  naturality f hf h := by
    by_cases hk : k ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hk
      simp only [e.injective.extend_apply]
      exact (PS.coord R i).naturality f hf h
    · rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk]
      exact map_zero _

lemma extendCoord_image (i : ι) : extendCoord R e (e i) = PS.coord R i :=
  LineBundle.Section.ext fun _ => e.injective.extend_apply _ _ _

lemma extendCoord_zero {k} (hk : k ∉ Set.range e) : extendCoord R e k = 0 :=
  LineBundle.Section.ext fun _ => Function.extend_apply' _ _ _ hk

lemma extendCoord_generated : LineBundle.Generated (extendCoord R e) := by
  intro T _ a x
  apply top_unique
  rw [← PS.generated R ι x]
  exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨e i, by dsimp only; rw [extendCoord_image]⟩)

variable [Finite ι] [Finite κ] [Finite μ]

/-- Coordinate inclusion: extend the coordinate list along e by zeros. -/
def psExtend : ps R ι ⟶ ps R κ :=
  ⟨LineBundle.Generated.toPS (extendCoord_generated R e)⟩

lemma psExtend_bc (a : R →+* S) : (psExtend R e).bc a = psExtend S e := rfl

def psExtendIso :
    LineBundle.Iso ((PS.hyperplane R κ).pull (psExtend R e).hom) (PS.hyperplane R ι) :=
  LineBundle.Generated.iso (extendCoord_generated R e)

lemma psExtendIso_coord (k) :
    (psExtendIso R e).sections ((PS.coord R k).pull _) = extendCoord R e k :=
  LineBundle.Generated.iso_coord _ _

variable {R}
variable (a : R →+* S) {M : LineMod S} {x : Point ι S}

lemma psExtend_rep_self (x : Point ι S) :
    Point.Rep ((psExtend R e).hom.app a x) x.line (extend e x.coord 0) :=
  LineBundle.Generated.rep (extendCoord_generated R e) x

lemma psExtend_rep {v : ι → M} (h : x.Rep M v) :
    Point.Rep ((psExtend R e).hom.app a x) M (extend e v 0) := by
  let h' := psExtend_rep_self e a x
  refine ⟨h'.equiv.trans h.equiv, fun k => ?_⟩
  rw [LinearEquiv.trans_apply,h'.equiv_coord]
  by_cases hk : k ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hk
    rw [e.injective.extend_apply,e.injective.extend_apply,h.equiv_coord]
  · rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk]
    exact map_zero _

lemma psExtend_coords {v} (h : x.Coords v) :
    Point.Coords ((psExtend R e).hom.app a x) (extend e v 0) :=
  psExtend_rep e a h

lemma psExtend_restrict {v : κ → M} (h : Point.Rep ((psExtend R e).hom.app a x) M v) :
    x.Rep M (v ∘ e) := by
  let h' := psExtend_rep_self e a x
  refine ⟨h'.equiv.symm.trans h.equiv, fun i => ?_⟩
  rw [LinearEquiv.trans_apply,← e.injective.extend_apply x.coord 0 i,
    ← h'.equiv_coord,LinearEquiv.symm_apply_apply,h.equiv_coord]
  rfl

lemma psExtend_rep_iff (v : ι → M) :
    Point.Rep ((psExtend R e).hom.app a x) M (extend e v 0) ↔ x.Rep M v := by
  refine ⟨fun h => ?_,psExtend_rep e a⟩
  convert psExtend_restrict e a h using 1
  exact funext fun _ => (e.injective.extend_apply _ _ _).symm

lemma psExtend_injective : Function.Injective ((psExtend R e).hom.app a) := by
  intro x y h
  exact ((psExtend_rep_iff e a _).mp (h.symm ▸ psExtend_rep_self e a y)).unique (Point.rep_coord y)

lemma psExtend_range (y : Point κ S) :
    y ∈ Set.range ((psExtend R e).hom.app a) ↔ ∀ k ∉ Set.range e, y.coord k = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ k hk
    let p := psExtend_rep_self e a x
    exact p.equiv.injective (by rw [map_zero,p.equiv_coord]; exact Function.extend_apply' _ _ _ hk)
  · intro h
    have eq : extend e (y.coord ∘ e) 0 = y.coord := by
      funext k
      by_cases hk : k ∈ Set.range e
      · obtain ⟨i,rfl⟩ := hk
        exact e.injective.extend_apply _ _ _
      · rw [Function.extend_apply' _ _ _ hk,h _ hk]
        rfl
    have span : Submodule.span S (Set.range (y.coord ∘ e)) = ⊤ := by
      apply top_unique
      rw [← y.span,Submodule.span_le]
      rintro _ ⟨k,rfl⟩
      by_cases hk : k ∈ Set.range e
      · obtain ⟨i,rfl⟩ := hk
        exact Submodule.subset_span ⟨i,rfl⟩
      · rw [h _ hk]; exact Submodule.zero_mem _
    obtain ⟨x,hx⟩ := Point.exists_rep _ _ span
    exact ⟨x,(psExtend_rep e a hx).unique (eq.symm ▸ y.rep_coord)⟩

variable (R)

lemma psExtend_refl : psExtend R (Embedding.refl ι) = 𝟙 _ := by
  apply hom_ext
  ext S _ a x : 1
  change Point ι S at x
  apply (psExtend_rep_self _ a x).unique
  have e : extend (Embedding.refl ι) x.coord 0 = x.coord :=
    funext fun _ => (Embedding.refl ι).injective.extend_apply _ _ _
  rw [e]
  exact x.rep_coord

lemma psExtend_trans : psExtend R (e.trans d) = psExtend R e ≫ psExtend R d := by
  apply hom_ext
  ext S _ a x : 1
  change Point ι S at x
  apply (psExtend_rep_self _ a x).unique
  convert psExtend_rep d a (psExtend_rep_self e a x) using 1
  funext i
  by_cases hi : i ∈ Set.range d
  · obtain ⟨k,rfl⟩ := hi
    rw [d.injective.extend_apply]
    by_cases hk : k ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hk
      rw [e.injective.extend_apply]
      exact (e.trans d).injective.extend_apply _ _ _
    · rw [Function.extend_apply' _ _ _ hk]
      exact Function.extend_apply' _ _ _ (by rintro ⟨j,h⟩; exact hk ⟨j,d.injective h⟩)
  · rw [Function.extend_apply' _ _ _ hi]
    exact Function.extend_apply' _ _ _ (by rintro ⟨j,h⟩; exact hi ⟨_,h⟩)

/-- Coordinate hyperplane (last coordinate zero). -/
abbrev psLast (n : ℕ) : ps R (Fin n) ⟶ ps R (Fin (n+1)) :=
  psExtend R Fin.castSuccEmb

variable {R} {n : ℕ}

lemma extend_castSucc {A : Type*} [Zero A] (v : Fin n → A) :
    extend Fin.castSuccEmb v 0 = Fin.snoc v 0 := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    exact Function.extend_apply' _ _ _ (by rintro ⟨j,h⟩; exact Fin.castSucc_ne_last j h)
  | cast j =>
    rw [Fin.snoc_castSucc]
    exact Fin.castSuccEmb.injective.extend_apply _ _ _

lemma psLast_rep {x : Point (Fin n) S} {v : Fin n → M} (h : x.Rep M v) :
    Point.Rep ((psLast R n).hom.app a x) M (Fin.snoc v 0) :=
  extend_castSucc v ▸ psExtend_rep _ a h

lemma psLast_coords {x : Point (Fin n) S} {v} (h : x.Coords v) :
    Point.Coords ((psLast R n).hom.app a x) (Fin.snoc v 0) :=
  psLast_rep a h

lemma psLast_range (y : Point (Fin (n+1)) S) :
    y ∈ Set.range ((psLast R n).hom.app a) ↔ y.coord (Fin.last n) = 0 := by
  rw [psLast,psExtend_range]
  constructor
  · intro h
    exact h _ (by rintro ⟨j,h⟩; exact Fin.castSucc_ne_last j h)
  · intro h i hi
    cases i using Fin.lastCases with
    | last => exact h
    | cast j => exact (hi ⟨j,rfl⟩).elim

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP
