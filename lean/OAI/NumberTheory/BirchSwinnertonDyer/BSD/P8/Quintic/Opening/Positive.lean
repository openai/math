module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Res
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Criterion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.DualProd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complement
import OAI.NumberTheory.BirchSwinnertonDyer.Polarization

/-!
# Taking the sum of polarizations
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening

open Common CategoryTheory

open Biext AV

section
open AlgebraicGeometry
variable {K : Type} [Field K] {X Y : AV K}

private lemma sum_aux {δ : Type} (u : δ → X.Hom Y)
    {g : Y.Hom Y.dual} (hg : IsPolarization g)
    (t : Finset δ) (ht : t.Nonempty) :
    ∃ (Z : AV K) (w : X.Hom Z) (f : Z.Hom Z.dual),
      IsPolarization f ∧
      w ≫ f ≫ dualHom w = ∑ i ∈ t, u i ≫ g ≫ dualHom (u i) ∧
      ∀ i ∈ t, ∃ v : Z.Hom Y, w ≫ v = u i := by
  classical
  induction ht using Finset.Nonempty.cons_induction with
  | singleton i =>
      exact ⟨Y,u i,g,hg, by simp, by simpa using Exists.intro (𝟙 _) (Category.comp_id (u i))⟩
  | @cons i t h _ ih =>
      obtain ⟨Z,w,f,hf,e,hv⟩ := ih
      refine ⟨Y.prod Z, Biprod.pair (u i) w, polProd g f,hg.prod hf, ?_, ?_⟩
      · rw [polProd_def,Preadditive.add_comp,Preadditive.comp_add,Finset.sum_cons,←e]
        simp only [Category.assoc,←dualHom_comp,Biprod.pair_p₁_assoc,Biprod.pair_p₂_assoc,
          Biprod.pair_p₁,Biprod.pair_p₂]
      · intro j hj
        rcases Finset.mem_cons.mp hj with rfl|hj
        · exact ⟨Biprod.p₁ _ _,Biprod.pair_p₁ ..⟩
        · obtain ⟨v,hv⟩ := hv j hj
          exact ⟨Biprod.p₂ _ _ ≫ v,(Biprod.pair_p₂_assoc ..).trans hv⟩

lemma sum_pol {δ : Type} [Fintype δ] [Nonempty δ] (u : δ → X.Hom Y)
    (hu : ∀ (T : GS K) (a b : T ⟶ X.toGS), (∀ i, a ≫ u i = b ≫ u i) → a = b)
    {g : Y.Hom Y.dual} (hg : IsPolarization g) :
    IsPolarization (∑ i, u i ≫ g ≫ dualHom (u i)) := by
  obtain ⟨Z,w,f,hf,e,hv⟩ := sum_aux u hg _ Finset.univ_nonempty
  have : Mono w := ⟨fun a b h => hu _ _ _ (fun i => by
    obtain ⟨v,hv⟩ := hv i (Finset.mem_univ i)
    rw [←hv,←Category.assoc,h, Category.assoc])⟩
  have := GS.closedImmersion_of_mono w
  rw [← e]
  exact hf.pull w inferInstance

variable [CharZero K] {L' : Type} [Field L'] [CharZero L']

private lemma test (P : Biext X.toGS Y.toGS) (g : X.Hom Y) :
    IsPolarization (g ≫ P.linear) ↔ P.IsAdjoint P.flip g g ∧ (P.diagonal g).IsAmpleClosed :=
  (P.spec_isPolarization_linear g P.linear_isAdjoint).symm.trans (P.spec_isPolarization g)

private lemma across_bc (P : Biext X.toGS Y.toGS) (g : X.Hom Y) (i : K →+* L') :
    IsPolarization (g ≫ P.linear) ↔
    IsPolarization (A := X.bc i) (g.bc i ≫ ((P.bc i).linear (A := X.bc i) (B := Y.bc i))) := by
  rw [test,test (X := X.bc i) (Y := Y.bc i)]
  refine and_congr (P.isAdjoint_bc_iff _ _ _ i).symm ?_
  exact ⟨fun h => h.bc i, fun h => .of_bc i h⟩

end

private lemma neg_bc {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    {X : AV K} (P : Biext X.toGS X.toGS) (i : K →+* L) :
    IsPolarization (-P.linear) ↔
      IsPolarization (-((P.bc i).linear (A := X.bc i) (B := X.bc i))) := by
  have h := across_bc P (-𝟙 _) i
  change _ ↔ IsPolarization ((-(𝟙 (X.bc i).toGS)) ≫ _) at h
  simpa using h

local notation "ι" => algebraMap ℚ (AlgebraicClosure ℚ)

lemma positive {n : ℕ} [NeZero n] {E : AV ℚ} (W : Wheel E n)
    {P : Biext E.toGS E.toGS} (hp : IsPolarization (-P.linear)) :
    IsPolarization (-(W.PX P).linear) := by
  let m := ((W.PX P).bc ι).linear (A := W.X.bc ι) (B := W.X.bc ι)
  let p := (P.bc ι).linear (A := E.bc ι) (B := E.bc ι)
  have e (j) : W.incl j ≫ (-m) = (-p) ≫ dualHom (A := W.X.bc ι) (B := E.bc ι) (W.proj j) := by
    rw [Preadditive.comp_neg, Preadditive.neg_comp]
    exact congrArg Neg.neg ((isAdjoint_iff_linear (A := W.X.bc ι) (B := W.X.bc ι)
      (C := E.bc ι) (D := E.bc ι) ..).mp (W.px_proj P j))
  apply (neg_bc _ ι).mpr
  change IsPolarization (-m)
  rw [← Category.id_comp (-m)]
  erw [← W.total, Preadditive.sum_comp]
  simp_rw [Category.assoc,e]
  exact sum_pol (X := W.X.bc ι) W.proj (fun _ _ _ => W.proj_ext) ((neg_bc P ι).mp hp)


lemma same_dim (X Y : AV ℚ) (e : X.toGS.bc ι ≅ Y.toGS.bc ι) : X.dim = Y.dim := by
  rw [← X.dim_bc ι,← Y.dim_bc ι]
  exact GS.dim_iso e

lemma width (E : AV ℚ) {n : ℕ} [NeZero n]
    {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (κ : Gal(K/ℚ) ≃* Multiplicative (ZMod n)) (i : K →ₐ[ℚ] AlgebraicClosure ℚ) :
    (Wheel.res E κ i).X.dim = n * E.dim := by
  refine ((Wheel.res E κ i).X.dim_bc _).symm.trans
    ((GS.dim_iso (Wheel.resSplit E κ i)).trans ?_)
  rw [GS.dim_pi,Finset.sum_const,Finset.card_univ,ZMod.card, GS.dim_bc]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening
