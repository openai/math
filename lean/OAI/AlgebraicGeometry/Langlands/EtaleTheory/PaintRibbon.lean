module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Palette.PaletteFull
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Ribbon
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Ribbon.RibbonCore

/-!
# Ribbon from marked palette
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space Site Sh
set_option autoImplicit false

variable [IntegralBC] [Concrete] [LynFacts]
variable [CurveAPI] [CurveBeam] [CoverCompactAPI] [CarouselTheory]

theorem painted_ribbon {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (invK : InvertibleOn (spec K) ℓ)
    {Y P : Spc} {u : spec K ⟶ Y}
    {f : P ⟶ Lyn Y} {π : P ⟶ spec K}
    (sq : IsPullback f π (Lyn.π Y) u)
    (b : ∀ n : ℕ, Mu.Basis P (ℓ^(n+1)))
    (s : ∀ n, (b (n+1)).down (pow_dvd_pow ℓ (Nat.le_succ _)) = b n)
    {U : Spc} {j : U ⟶ Lyn Y} (hj : OpenImm j)
    {Z : Spc} {i : Z ⟶ Lyn Y} (a : Palette ℓ i)
    (test : a.Paints (Lyn.map u))
    (fin : FiniteMap (i ≫ Lyn.π _))
    (surj : Function.Surjective (ptMap (i ≫ Lyn.π _)))
    (inside : Set.range (ptMap i) ⊆ Set.range (ptMap j)) :
    Nonempty (Ribbon ℓ j f) := by
  let W := pb i f
  let k : W ⟶ P := pb.snd i f
  have t := pb.isPullback i f
  have h := t.paste_vert sq
  have hw : Nonempty W.Pt := by
    have : Function.Surjective (ptMap (k ≫ π)) := Set.range_eq_univ.mp (by
      rw [h.flip.range_ptMap, Set.range_eq_univ.mpr surj, Set.preimage_univ])
    have ne : Nonempty (spec K).Pt := ⟨(⟨GeoFld.of K,𝟙 _⟩ : etale.Pt (spec K)).loc⟩
    exact this.nonempty
  have ff : FiniteMap (k ≫ π) := fin.base h
  have := ((Lyn.facts Y).proper.base sq).finiteType.representable.scheme
  have := ff.representable.scheme
  have all (A : Sh etale W) := A.margin_finiteMap ff
  have sep := ff.proper.separated
  let d : Ribbon.Batch ℓ k f :=
    { a := a.ink t
      b := b
      step := a.down f
      down := s
      mark := fun {g} hg => pb.lift (pb.fst i f) (k ≫ g)
        (show _ ≫ i = _ ≫ f by rw [Category.assoc,hg]; exact t.w)
      over := fun _ => rfl
      stable := fun {g} hg => a.stable f g hg }
  refine d.ribbon (fun e => (all _).exact sep e) (fun e => (all _).gamma sep e)
    (fun e => (all _).finite sep e) ?_
  intro n A tors l
  let m := (Lyn.pullback u).isoIsPullback _ _ sq
  refine a.onto t invK (π := π) m.hom (by simp [m]) ff hw (by simpa [m]) f hj ?_ n (b n) tors l
  rw [← t.w]
  rintro _ ⟨x,rfl⟩
  exact inside ⟨_,(ptMap_comp _ _ _).symm⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
