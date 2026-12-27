module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Coast.Harbor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.StationSplit
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.PitchAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.AbelianJoin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Stencil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Omit

/-!
# Results from factorization through a finite depth
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

variable {ι G : Type} [Group G]
variable {C : Type*} [Category* C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
variable {V : Type}

variable [LinearOrder ι] [Finite V]
variable {ℓ : ℝ} {bw : ι → ℝ} {fee : V → ℝ → ℝ → ℝ} {U W Fin : C → Prop}

namespace Coast.Fair

variable {b : Base ι G} {F : Coast b.Valid V C}
variable (h : F.Fair ℓ bw fee U W Fin)

include h in
lemma projector (A : Sample b.Valid) (firm : A.test.val.Firm ℓ bw) :
    ∃ (σ : Station A ℓ bw) (r : V → ℝ), ∀ (a : F.Cut A), a.Real → a.Deep r →
      ∀ k : ℤ, k+3 ≤ A.block.card →
        ∀ x : LargeIso A ℓ bw (-1) (homologyFunctor C _ (k-1)) F.Y,
          ∃ f, a.δ k ≫ f = σ.transfer x A := by
  obtain ⟨c⟩ := exists_convoy A firm
  refine ⟨c.station, fun v => fee v c.U c.H, fun a real deep k many x => ?_⟩
  obtain ⟨u, e, -⟩ := h.lift c many a deep real x
    (h.tested'.toTests13.largeIso (.long b) _ _ (by omega))
  exact ⟨u, e⟩

/- Once the Y and Z projectors admit compatible factorizations, their images
(the formal-block cohomology) are finite and the map between them is an iso. -/
omit [Abelian C] in
private lemma finish {Y Z A B T D : C}
    {p : Y ⟶ Z} {q : A ⟶ B} {π : T ⟶ B} [IsIso π] {r : A ⟶ T} {s : T ⟶ D}
    {δ : A ⟶ D} {u : D ⟶ A}
    {i : Y ⟶ A} {v : A ⟶ Y} {j : Z ⟶ B} {w : B ⟶ Z}
    (retract : ∀ ⦃X W⦄, Retract X W → Fin W → Fin X) (small : Fin D)
    (a : i ≫ v = 𝟙 _) (b : j ≫ w = 𝟙 _)
    (nat : p ≫ j = i ≫ q) (nat' : q ≫ w = v ≫ p)
    (rp : r ≫ π = q) (rs : r ≫ s = δ)
    (y : δ ≫ u = v ≫ i) (z : s ≫ u ≫ q = π ≫ w ≫ j) :
    Fin Y ∧ IsIso p := by
  have sec : (i ≫ δ) ≫ u ≫ v = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc δ, y, Category.assoc v, a, Category.comp_id, a]
  refine ⟨retract ⟨i ≫ δ, u ≫ v, sec⟩ small, ⟨j ≫ inv π ≫ s ≫ u ≫ v, ?_, ?_⟩⟩
  · rw [← rp] at nat
    rw [← Category.assoc, nat, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc,
      ← Category.assoc r, rs, ← Category.assoc, sec]
  · simp only [Category.assoc, ← nat']
    rw [← Category.assoc u, ← Category.assoc s, z]
    simp [b]

include h

private lemma compare_firm [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]
    (y : FaceLimit F.Y) (z : FaceLimit F.Z)
    (A : Sample b.Valid) (firm : A.test.val.Firm ℓ bw)
    (k : ℤ) (many : k+3 ≤ A.block.card) :
    Fin (((faceCochain (-1) A.block).obj y.diagram).homology (k-1)) ∧
      IsIso (homologyMap ((faceCochain (-1) A.block).map (y.map z F.q)) (k-1)) := by
  obtain ⟨c⟩ := exists_convoy A firm
  obtain ⟨a, real, deep⟩ := h.source_exists c (fun v => fee v c.U c.H)
  have Y := h.tested.toTests13.largeIso (A:=A) (.long b) (-1) (k-1) (by omega)
  have Z := h.tested'.toTests13.largeIso (A:=A) (.long b) (-1) (k-1) (by omega)
  obtain ⟨u, e, e'⟩ := h.lift c many a deep real Y Z
  exact finish h.calm.retract (h.calm.finite a real k)
    (y.back_section _ _ c.station Y) (z.back_section _ _ c.station Z)
    (homologyMap_square (y.eval_naturality (-1) z F.q A) _)
    (y.back_natural _ _ c.station Y z Z F.q)
    (h.clear.δ_π A k) (Cut.δ_resQ le_top k)
    (e.trans (y.back_eval _ _ c.station Y A.test).symm)
    (e'.trans (congrArg (_ ≫ ·) (z.back_eval _ _ c.station Z A.test).symm))

lemma finite_compare [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]
    (y : FaceLimit F.Y) (z : FaceLimit F.Z) (inf : b.axes.Infinite)
    (J : Finset ι) (axes : (↑J : Set ι) ⊆ b.axes)
    (i : ℤ) (many : i+1 < J.card) :
    Fin (((faceCochain (-1) J).obj y.diagram).homology i) ∧
      IsIso (homologyMap ((faceCochain (-1) J).map (y.map z F.q)) i) := by
  obtain ⟨K, kAxes, card⟩ := inf.exists_subset_card_eq (i+4).toNat
  let N := J ∪ K
  have kN : K ⊆ N := Finset.subset_union_right
  have jN : J ⊆ N := Finset.subset_union_left
  have nAxes : (↑N : Set ι) ⊆ b.axes := by
    simpa only [N, Finset.coe_union] using Set.union_subset axes kAxes
  obtain ⟨M, valid, firm⟩ := exists_firm b N nAxes h.pos bw
  let A : Sample b.Valid := ⟨N, M, fun s => (valid s).1⟩
  have bound : i+1+3 ≤ N.card := by
    have := Finset.card_le_card kN
    omega
  have cmp := h.compare_firm y z A firm (i+1) bound
  rw [add_sub_cancel_right] at cmp
  have Y := y.isIso_faceRes_H (h.tested.toTests13.stable h.pos) (-1) jN nAxes i (by omega)
  have Z := z.isIso_faceRes_H (h.tested'.toTests13.stable h.pos) (-1) jN nAxes i (by omega)
  let g := homologyMap ((faceRes (-1) jN).app y.diagram) i
  refine ⟨h.calm.retract ⟨inv g, g, IsIso.inv_hom_id g⟩ cmp.1, ?_⟩
  rw [← isIso_comp_left_iff g, ← homologyMap_square ((faceRes (-1) jN).naturality _),
    isIso_comp_right_iff]
  exact cmp.2

end Coast.Fair
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
