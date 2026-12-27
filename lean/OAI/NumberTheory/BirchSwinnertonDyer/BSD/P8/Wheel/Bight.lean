module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Step.Buoy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Soundings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Eval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Float
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent

/-!
# Returning from fields to cyclic coordinates

Identify the points and cohomology of a cyclic wheel over ℚ with those of
E over the field, by evaluation. This is compatible with the field action
and with diagonals between wheels (`Bight.eq_power`, `Bight.eq_delta`).
Use this with inflation-restriction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel

open CategoryTheory Common GS Function

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m]
    (W : Wheel E n) {V : Wheel E m}
    {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F]

local notation "Ω" => AlgebraicClosure ℚ

/-- Identification at a field. -/
structure Bight (i : K →ₐ[ℚ] Ω) where
  flag : W.X.HomOver E.toGS K
  root : flag.mapOver i = W.proj 0
  cut (σ : GalAbs ℚ) : (∀ x, σ (i x) = i x) → W.χm σ = 0
  degree : Module.finrank ℚ K = n
  point : Bijective (flag.onBase.comp (W.X.extend ℚ K))
  cohom (D : Slice) : Bijective ((flag.s1 D).comp (W.X.bcSlice D (algebraMap ℚ K)))

section
variable (E)

def bight [IsGalois ℚ K]
    (κ : Gal(K/ℚ) ≃* Multiplicative (ZMod n)) (i : K →ₐ[ℚ] Ω) :
    (res E κ i).Bight i where
  flag := (E.bc (algebraMap ℚ K)).resEval ℚ
  root := by
    rw [res_proj,spoke_zero]
    exact E.resEval_mapOver i
  cut σ h := by
    have e : GalAbs.quotient i σ = 1 :=
      AlgEquiv.ext fun x => i.injective ((GalAbs.quotient_apply i σ x).trans (h x))
    rw [χm,res_χ,char_apply,e,map_one]
    rfl
  degree := by rw [← card_spoke κ, Nat.card_eq_fintype_card, ZMod.card]
  point := (evalPts E κ i).bijective
  cohom D := by exact (E.bc (algebraMap ℚ K)).evalSlice_bijective ℚ D

def headwater (j : ℚ →ₐ[ℚ] Ω) : (one E).Bight j where
  flag := 𝟙 _
  root := NatHom.id_mapOver _
  cut _ _ := rfl
  degree := Module.finrank_self ℚ
  point :=
    have f : ∀ x, E.extend ℚ ℚ x = x := E.extend_self
    ⟨fun x y h => (f x).symm.trans (h.trans (f y)),fun x => ⟨x,f x⟩⟩
  cohom D := by
    rw [s1_id, AddMonoidHom.id_comp]
    have f : ∀ x, E.bcSlice D (algebraMap ℚ ℚ) x = x := E.bcSlice_id D
    exact ⟨fun x y h => (f x).symm.trans (h.trans (f y)),fun x => ⟨x,f x⟩⟩

end

namespace Bight

open NatHom

variable {W} {i : K →ₐ[ℚ] Ω} (P : Bight W i) (D : Slice)

def pt : W.X.pts ℚ →+ E.pts K :=
  P.flag.onBase.comp (W.X.extend ℚ K)

def fieldMap : W.X.S1 D →+ (E.toGS.bc (algebraMap ℚ K)).S1 D :=
  (P.flag.s1 D).comp (W.X.bcSlice D (algebraMap ℚ K))

lemma pt_bij : Bijective P.pt := P.point

lemma fieldMap_bij : Bijective (P.fieldMap D) := P.cohom D

private lemma capstan {Y : GS ℚ} [Y.LocallyFiniteType] (u : Y ⟶ W.X.toGS)
    (f : F →ₐ[ℚ] K) (π : Y.HomOver E.toGS F)
    (h : π.mapOver f = u.baseChange K ≫ P.flag)
    (x : Y.S1 D) :
    E.deck D f (π.s1 D (Y.bcSlice D (algebraMap ℚ F) x)) =
      P.fieldMap D (u.s1 D x) := by
  rw [deck_natural,deck_bcSlice,h,s1_comp,fieldMap,
    AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,bcSlice_s1]

section
variable [IsGalois ℚ K]

lemma eq_power (σ : GalAbs ℚ) (a : ℕ) (h : W.χm σ = -(a : ZMod n)) (x) :
    E.deck D (GalAbs.quotient i σ).toAlgHom (P.fieldMap D x) =
      P.fieldMap D ((W.s ^ a).s1 D x) := by
  refine P.capstan D _ _ _ ?_ x
  apply mapOver_injective i
  beta_reduce
  have : i.comp (GalAbs.quotient i σ).toAlgHom = σ.toAlgHom.comp i :=
    AlgHom.ext (GalAbs.quotient_apply _ _)
  rw [mapOver_mapOver,this,← mapOver_mapOver,P.root,comp_mapOver,
    baseChange_mapOver,P.root,W.pow_proj]
  change (W.proj 0).gal σ = _
  rw [proj_gal,← χm,h,sub_eq_add_neg]

end

variable {j : F →ₐ[ℚ] Ω} (R : Bight V j)
    (L : Step W V) {f : F →ₐ[ℚ] K} (fit : i.comp f = j)

include fit

private lemma map_flag :
    R.flag.mapOver f = L.Δ.baseChange K ≫ P.flag := by
  apply mapOver_injective i
  beta_reduce
  rw [mapOver_mapOver,fit,R.root,comp_mapOver,baseChange_mapOver,
    P.root,L.Δ_proj,map_zero]

lemma eq_delta (x) :
    E.deck D f (R.fieldMap D x) = P.fieldMap D (L.Δ.s1 D x) :=
  P.capstan D _ f R.flag (P.map_flag R L fit) x

lemma eq_pt (x) : E.mapPts f (R.pt x) = P.pt (L.Δ.onPts ℚ x) := by
  rw [pt,pt,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    ← mapOver_naturality,P.map_flag R L fit,comp_onBase]
  unfold GS.extend
  have : f.comp (IsScalarTower.toAlgHom ℚ ℚ F) = IsScalarTower.toAlgHom ℚ ℚ K :=
    Subsingleton.elim _ _
  rw [mapPts_mapPts,this,← onPts_mapPts]
  rfl

variable [IsGalois ℚ K]

include R L in
lemma fixed (x) (hx : (W.s ^ m).s1 D x = x)
    (g : Gal(K/ℚ)) (hg : ∀ y, g (f y) = f y) :
    E.deck D g.toAlgHom (P.fieldMap D x) = P.fieldMap D x := by
  obtain ⟨σ,rfl⟩ := GalAbs.quotient_surjective i g
  have cut : L.red (W.χm σ) = 0 := by
    rw [Step.red,L.lower]
    apply R.cut
    rw [← fit]
    intro y
    change σ (i (f y)) = _
    rw [← GalAbs.quotient_apply,hg]; rfl
  obtain ⟨a,ha⟩ : ∃ a : ℕ, (a : ZMod n) = -W.χm σ :=
    ⟨_,ZMod.natCast_zmod_val _⟩
  obtain ⟨b,rfl⟩ : m ∣ a :=
    (ZMod.natCast_eq_zero_iff a m).mp (by rw [← map_natCast L.red,ha,map_neg,cut,neg_zero])
  rw [P.eq_power D σ (m*b) (by rw [ha,neg_neg]),pow_mul]
  suffices ∀ t : ℕ, ((W.s ^ m) ^ t).s1 D x = x from by rw [this]
  intro t
  induction t with
  | zero => rw [pow_zero,CategoryTheory.End.one_def,s1_id]; rfl
  | succ t ih => rw [pow_succ',CategoryTheory.End.mul_def,s1_comp,AddMonoidHom.comp_apply,ih,hx]

omit [IsGalois ℚ K] in
include P R in
private lemma inj (h : Injective (E.deck D f)) : Injective (L.Δ.s1 D) :=
  fun _ _ he => (R.fieldMap_bij D).injective (h (by
    rw [P.eq_delta D R L fit,P.eq_delta D R L fit,he]))

include P R in
theorem sound : L.Sound := by
  let := f.toAlgebra
  have : IsGalois F K := IsGalois.tower_top_of_isGalois ℚ F K
  constructor
  · intro D p hD h
    have no : NoP (E.pts K) p := by
      intro y hy
      obtain ⟨x,rfl⟩ := P.pt_bij.surjective y
      rw [← map_nsmul,map_eq_zero_iff _ P.pt_bij.injective] at hy
      rw [h x hy,map_zero]
    obtain ⟨di,dr⟩ := E.deck_pass D (K := F) hD no
    refine ⟨P.inj D R L fit di,fun x => ?_⟩
    constructor
    · rintro ⟨y,rfl⟩
      rw [← AddMonoidHom.comp_apply,← s1_comp,← L.pow_Δ,V.s_pow,
        CategoryTheory.End.one_def,Category.id_comp]
    · intro hx
      obtain ⟨y,hy⟩ := (dr _).mpr fun g =>
        P.fixed D R L fit x hx _ (fun z => g.commutes z)
      obtain ⟨z,rfl⟩ := (R.fieldMap_bij D).surjective y
      exact ⟨z,(P.fieldMap_bij D).injective ((P.eq_delta D R L fit z).symm.trans hy)⟩
  · intro D hs hn
    refine P.inj D R L fit (E.deck_stable D (K := F) (L := K) ?_ ?_)
    · intro y
      obtain ⟨x,rfl⟩ := P.pt_bij.surjective y
      obtain ⟨x,rfl⟩ := hs x
      exact ⟨_,P.eq_pt R L fit x⟩
    · have deg := Module.finrank_mul_finrank ℚ F K
      rw [R.degree,P.degree] at deg
      rw [show Module.finrank F K = n / m by
        rw [← deg]
        exact (Nat.mul_div_cancel_left _ (NeZero.pos m)).symm]
      intro y hy
      obtain ⟨x,rfl⟩ := P.pt_bij.surjective y
      rw [← map_nsmul,map_eq_zero_iff _ P.pt_bij.injective] at hy
      rw [hn x hy,map_zero]
omit fit

include P in
theorem sound_absolute : W.absolute.Sound :=
  P.sound (headwater E _) W.absolute (f := IsScalarTower.toAlgHom ℚ ℚ K) rfl

end Bight

variable (E) [IsGalois ℚ K]
    (κ : Gal(K/ℚ) ≃* Multiplicative (ZMod n)) (i : K →ₐ[ℚ] Ω)

theorem diag_s1_sel [Places K] (D : Slice) (x : E.S1 D) :
    (res E κ i).absolute.Δ.s1 D x ∈ (res E κ i).X.selSlice D ↔
      E.bcSlice D (algebraMap ℚ K) x ∈ (E.bc (algebraMap ℚ K)).selSlice D := by
  let i := algebraMap ℚ K
  let X := E.toGS.bc i
  refine (X.evalSlice_mem_iff ℚ D _).symm.trans ?_
  change (X.resEval ℚ).s1 D ((X.res ℚ).bcSlice D i ((E.resUnit K).s1 D x)) ∈ X.selSlice D ↔ _
  rw [bcSlice_s1,← AddMonoidHom.comp_apply,← s1_comp,
    E.resUnit_resEval,s1_id]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel
