module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Port
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ShortExact

/-!
# Two products

The absolute kernel over a splitting field;
and primary Sha on products.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec Conductor _root_.CategoryTheory CategoryTheory _root_.Function Function

namespace BSD

namespace P8.Wheel
open Common GS
variable {E : AV ℚ} {n : ℕ} [NeZero n] (W : Wheel E n)
local notation "Ω" => AlgebraicClosure ℚ
local notation "I" => {i : ZMod n // i ≠ 0}

private def peel :
    W.absolute.A.HomOver (pi fun _ : I => E.toGS) Ω :=
  piLift (fun i : I => W.absolute.i.baseChange Ω ≫ W.proj i.val)

local notation "α" => algebraMap ℚ Ω
local notation "G" => (fun _ : I => E.toGS)

private theorem peel_iso : IsIso W.peel := by
  let i := W.absolute.i.baseChange Ω
  let t := W.aug.baseChange Ω
  let F := fun j : I => (G j).bc α
  let f : W.absolute.A.toGS.bc α ⟶ pi F := W.peel
  have ex : FpqcExact i t := (W.absolute.tr_exact.bc α).fpqc
  have := ex.mono
  have back (j) : W.incl j ≫ t = 𝟙 _ := W.incl_aug j
  have proj (j : I) : f ≫ piπ F j = i ≫ W.proj j := rfl
  obtain ⟨r, hr⟩ := ex.lift (𝟙 _ - t ≫ W.incl 0) (by simp [back])
  have hr' : i ≫ r = 𝟙 _ := by
    rw [←cancel_mono i, Category.assoc, hr, Preadditive.comp_sub, ←Category.assoc, ex.comp]
    simp
  have hz : W.incl 0 ≫ r = 0 := by
    rw [←cancel_mono i, Category.assoc, hr, Preadditive.comp_sub, ←Category.assoc, back]
    simp
  change IsIso f
  let g (j : ZMod n) := W.incl j ≫ r
  refine ⟨∑ j : I, piπ F j ≫ g j, ?_, ?_⟩
  · simp only [Preadditive.comp_sum, ←Category.assoc, proj]
    simp only [Category.assoc, ←Preadditive.comp_sum]
    have e := Fintype.sum_eq_add_sum_subtype_ne (fun j => W.proj j ≫ g j) 0
    rw [show g 0 = 0 from hz, Limits.comp_zero, zero_add] at e
    rw [←e]
    simp only [g, ←Category.assoc, ←Preadditive.sum_comp, W.total]
    rw [Category.comp_id,hr']
  · apply pi_ext
    intro j
    have d (k : I) :
        g k ≫ i ≫ W.proj j =
        if k = j then 𝟙 _ else 0 := by
      unfold g
      rw [Category.assoc, ←Category.assoc r, hr]
      simp [Preadditive.sub_comp, incl_proj, j.prop.symm, Subtype.ext_iff]
    simp only [Category.assoc, proj, Preadditive.sum_comp, d]
    rw [Finset.sum_eq_single j]
    · simp
      rfl
    · intro k _ ne; rw [ite_eq_right ne]; simp
    · simp

private theorem peel_gal (σ : GalAbs ℚ) (h : W.χm σ = 0) :
    W.peel.gal σ = W.peel := by
  refine pi_ext (J := fun i => (G i).bc α) fun i => ?_
  let p := piπ G i
  have pr : W.peel ≫ p.baseChange Ω = W.absolute.i.baseChange Ω ≫ W.proj i := rfl
  have g := congrArg (fun f => NatHom.gal f σ) pr
  beta_reduce at g
  unfold χm at h
  rw [NatHom.comp_gal,NatHom.baseChange_gal,NatHom.comp_gal,NatHom.baseChange_gal,
      W.proj_gal,h,add_zero,←pr] at g
  exact g

private theorem descend {k K L : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [IsGalois K L]
    {X Y : GS k} (f : X.HomOver Y L) [IsIso f]
    (h : ∀ σ : L ≃ₐ[K] L, f.gal (σ.restrictScalars k) = f) :
    Nonempty (X.bc (algebraMap k K) ≅ Y.bc (algebraMap k K)) := by
  obtain ⟨u,hu⟩ := hom_descent_extendOver K f h
  have hi (σ : L ≃ₐ[K] L) : NatHom.gal (inv f) (σ.restrictScalars k) = inv f := by
    rw [←cancel_epi f,IsIso.hom_inv_id]
    have g := (NatHom.comp_gal f (inv f) (σ.restrictScalars k)).symm
    rwa [h,IsIso.hom_inv_id,NatHom.id_gal] at g
  obtain ⟨v,hv⟩ := hom_descent_extendOver K (inv f) hi
  refine ⟨u,v,?_,?_⟩
  · apply extendOver_injective (L:=L)
    simp [hu,hv]
  · apply extendOver_injective (L:=L)
    simp [hu,hv]

theorem split {K : Type} [Field K] [Algebra ℚ K] (j : K →ₐ[ℚ] Ω)
    (h : ∀ σ : GalAbs ℚ, (∀ x, σ (j x) = j x) → W.χm σ = 0) :
    Nonempty (W.absolute.A.toGS.bc (algebraMap ℚ K) ≅ (pi G).bc (algebraMap ℚ K)) := by
  let := j.toAlgebra
  have : IsScalarTower ℚ K Ω := .of_algebraMap_eq' j.comp_algebraMap.symm
  have : IsGalois K Ω := IsGalois.tower_top_of_isGalois ℚ K Ω
  have := W.peel_iso
  exact descend W.peel fun σ => W.peel_gal _ (h _ fun x => σ.commutes x)

end P8.Wheel

namespace Common.GS

variable {K : Type} [Field K] [NumberField K] [Places K]
    {ι : Type} [Finite ι] (X : ι → GS K) [∀ i, (X i).IsAV] (p : Nat.Primes)

def piShaPrimary : (pi X).ShaPrimary p ≃+ (Π i, (X i).ShaPrimary p) :=
  AddEquiv.ofBijective
    (AddMonoidHom.pi (fun i => PPrimary.map p (piπ X i).onSha)) (by
      classical
      let := Fintype.ofFinite ι
      constructor
      · rw [injective_iff_map_eq_zero]
        intro z hz
        apply Subtype.ext
        have h i : (piπ X i).onSha z.val = 0 := congrArg Subtype.val (congrFun hz i)
        let f : (pi X ⟶ pi X) →+ (pi X).Sha :=
          AddMonoidHom.mk' (fun u => u.onSha z.val) fun u v => by rw [onSha_add]; rfl
        have t : f (𝟙 _) = z.val := by
          change (𝟙 _ : pi X ⟶ pi X).onSha z.val = _
          rw [onSha_id]; rfl
        rw [←t,←pi_total,map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        change (piπ X i ≫ piι X i).onSha z.val = 0
        rw [onSha_comp,AddMonoidHom.comp_apply,h,map_zero]
      · intro z
        use ∑ i, PPrimary.map p (piι X i).onSha (z i)
        funext i
        change PPrimary.map p (piπ X i).onSha _ = _
        rw [map_sum,Finset.sum_eq_single i]
        · apply Subtype.ext
          change ((piπ X i).onSha.comp (piι X i).onSha) (z i).val = _
          rw [←onSha_comp,piι_π_same,onSha_id]; rfl
        · intro j _ ne
          apply Subtype.ext
          change ((piπ X i).onSha.comp (piι X j).onSha) (z j).val = 0
          rw [←onSha_comp,piι_π_ne X ne,onSha_zero]; rfl
        · simp)

end Common.GS

namespace P8.Voyager
open Common GS

/-- A power over the field K; exponent strictly positive. -/
def Power (K : Type) [Field K] [Algebra ℚ K] (E Z : AV ℚ) : Prop :=
  ∃ (I : Type) (_ : Finite I), Nonempty I ∧
    Nonempty (Z.toGS.bc (algebraMap ℚ K) ≅
      (pi fun _ : I => E.toGS).bc (algebraMap ℚ K))

variable {K : Type} [Field K] [Algebra ℚ K] {E : AV ℚ}
local notation "β" => algebraMap ℚ K

theorem Power.one : Power K E E :=
  ⟨Unit, inferInstance, inferInstance,
    ⟨⟨piLift (fun _ => 𝟙 _), piπ (fun _ : Unit => E.toGS.bc β) (), rfl, rfl⟩⟩⟩

theorem Power.product {ι : Type} [Finite ι] [Nonempty ι] {Z : ι → AV ℚ}
    (h : ∀ i, Power K E (Z i)) :
    Power K E (AV.pi Z) := by
  choose I _ hn he using h
  let X := fun i => (Z i).toGS.bc β
  let Y := E.toGS.bc β
  let T := fun i => pi (fun _ : I i => Y)
  let G := fun _ : Sigma I => Y
  let e i : X i ≅ T i := (he i).some
  let e₁ : pi X ≅ pi T := ⟨piMap (fun i => (e i).hom), piMap (fun i => (e i).inv),
    by
      apply pi_ext
      intro
      unfold piMap
      rw [Category.assoc,piLift_π,←Category.assoc, piLift_π]
      simp,
    by
      apply pi_ext
      intro
      unfold piMap
      rw [Category.assoc,piLift_π,←Category.assoc, piLift_π]
      simp⟩
  let e₂ : pi T ≅ pi G :=
    ⟨piLift (fun i => piπ T i.1 ≫ piπ _ i.2),
     piLift (fun i => piLift (fun j => piπ G ⟨i,j⟩)), rfl,rfl⟩
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  exact ⟨Sigma I,inferInstance,⟨i,(hn i).some⟩,⟨e₁ ≪≫ e₂⟩⟩

theorem Power.kernel {q : Nat.Primes} {n m : ℕ} [NeZero m]
    (χ : Character q n) (d : m ∣ n) (hm : 1 < m) :
    Power (Conductor.K q n) E ((χ.lower d).wheel E).absolute.A := by
  have := χ.neZero
  have : Fact (1 < m) := ⟨hm⟩
  let j := Wheel.basisEmb (Conductor.K q n)
  refine ⟨_,_,⟨1,one_ne_zero⟩,Wheel.split _ j (fun σ h => ?_)⟩
  rw [←(χ.layer E d).lower]
  have e : (χ.wheel E).χm σ = 0 := by
    have q0 : GalAbs.quotient j σ = 1 := AlgEquiv.ext fun x =>
      j.injective ((GalAbs.quotient_apply j σ x).trans (h x))
    change (χ.κ (GalAbs.quotient j σ)).toAdd = _
    rw [q0,map_one]
    rfl
  rw [e,map_zero]

end P8.Voyager
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
