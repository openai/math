module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Tuple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fpqc

/-!
# Coordinate presentation of the restriction of scalars
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

open Common CategoryTheory

namespace Wheel

open GS.NatHom
local notation "Ω" => AlgebraicClosure ℚ

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m] (W : Wheel E n)

variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K]
  (κ : Gal(K/ℚ) ≃* Multiplicative (ZMod n))
  (i : K →ₐ[ℚ] AlgebraicClosure ℚ)

/-- The absolute cyclic character. -/
def char : GalAbs ℚ →ₜ* Multiplicative (ZMod n) :=
  ContinuousMonoidHom.comp ⟨κ.toMonoidHom, continuous_of_discreteTopology⟩ (GalAbs.quotient i)

section
omit [NeZero n]
lemma char_apply (σ : GalAbs ℚ) : char κ i σ = κ (GalAbs.quotient i σ) := rfl

lemma char_surjective : Function.Surjective (char κ i) :=
  κ.surjective.comp (GalAbs.quotient_surjective i)

def turn (j : ZMod n) : Gal(K/ℚ) := κ.symm (Multiplicative.ofAdd j)

def spoke (j : ZMod n) : K →ₐ[ℚ] Ω := i.comp (turn κ j).toAlgHom

section

omit [IsGalois ℚ K] [FiniteDimensional ℚ K]

@[simp] lemma turn_zero : turn κ 0 = 1 := by simp [turn]
lemma turn_add (a b) : turn κ (a + b) = turn κ a * turn κ b := by simp [turn]

@[simp] lemma spoke_zero : spoke κ i 0 = i := by rw [spoke, turn_zero]; rfl

lemma spoke_add (a b) :
    spoke κ i (a + b) = (spoke κ i a).comp (turn κ b).toAlgHom := by rw [spoke, turn_add]; rfl

lemma spoke_injective : Function.Injective (spoke κ i) := by
  intro a b h
  have : turn κ a = turn κ b := AlgEquiv.ext fun x => i.injective (DFunLike.congr_fun h x)
  exact Multiplicative.ofAdd.injective (κ.symm.injective this)

end

lemma spoke_gal (σ : GalAbs ℚ) (j) :
    σ.toAlgHom.comp (spoke κ i j) = spoke κ i (j + (char κ i σ).toAdd) := by
  rw [add_comm, spoke_add]
  have : turn κ (char κ i σ).toAdd = GalAbs.quotient i σ := by simp [turn, char_apply]
  ext x
  change σ (i (turn κ j x)) = i (turn κ _ (turn κ j x))
  rw [this, GalAbs.quotient_apply]

include κ in
lemma card_spoke : Nat.card (ZMod n) = Module.finrank ℚ K :=
  (Nat.card_congr (Multiplicative.ofAdd.trans κ.symm.toEquiv)).trans (IsGalois.card_aut_eq_finrank ..)

end

lemma spoke_bijective : Function.Bijective (spoke κ i) :=
  Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨spoke_injective κ i, by
    rw [AlgHom.card, ← Nat.card_eq_fintype_card]
    exact card_spoke κ⟩

lemma char_independent (i' : K →ₐ[ℚ] Ω) : char κ i = char κ i' := by
  obtain ⟨j, rfl⟩ := (spoke_bijective κ i).2 i'
  ext σ
  apply add_left_cancel (a := j)
  apply spoke_injective κ i
  rw [← spoke_gal, spoke_add]
  simpa only [spoke_zero, zero_add] using! spoke_gal κ (spoke κ i j) σ 0

lemma spoke_push :
    RingPushout (algebraMap ℚ K) (algebraMap ℚ Ω) (.pi fun j => (spoke κ i j).toRingHom)
      (.pi fun _ => RingHom.id Ω) :=
  .of_embeddings _ (spoke_injective κ i) (card_spoke κ)

variable (E)


/-- The projection for an embedding. -/
def pr : ((E.bc (algebraMap ℚ K)).res ℚ).HomOver E.toGS Ω :=
  E.resBCoord _ _ i.comp_algebraMap

section
omit [IsGalois ℚ K]
lemma label_pr (g : Gal(K/ℚ)) :
    (E.resLabel K g).baseChange Ω ≫ pr E i = pr E (i.comp g.toAlgHom) :=
  E.resLabel_resBCoord _ _

private lemma bcMap_pr {g : ℚ →+* Ω} (j : Ω →+* Ω)
    (h : j.comp (algebraMap ℚ Ω) = g) :
    (pr E i).bcMap j h =
      E.resBCoord g (j.comp i.toRingHom) (Subsingleton.elim ..) := by
  subst g
  exact E.resBCoord_bc _ _

lemma gal_pr (σ : GalAbs ℚ) : (pr E i).gal σ = pr E (σ.toAlgHom.comp i) :=
  bcMap_pr E i _ σ.toAlgHom.comp_algebraMap

end

def resSplit := E.resBSplit (spoke_push κ i)

lemma resSplit_π (j) :
    (resSplit E κ i).hom ≫ GS.piπ _ j = pr E (spoke κ i j) := rfl

/-- A cyclic restriction of scalars with chosen index zero `i`. -/
@[instance_reducible]
def res : Wheel E n where
  χ := char κ i
  X := (E.bc (algebraMap ℚ K)).res ℚ
  proj j := pr E (spoke κ i j)
  incl j := GS.piι (fun _ : ZMod n => E.toGS.bc (algebraMap ℚ Ω)) j ≫ (resSplit E κ i).inv
  incl_proj a b := by
    rw [← resSplit_π, Category.assoc, Iso.inv_hom_id_assoc]
    split
    · subst b
      exact GS.piι_π_same ..
    · exact GS.piι_π_ne _ (by assumption)
  total := by
    simp_rw [← resSplit_π, Category.assoc]
    rw [← Preadditive.comp_sum]
    simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp, GS.pi_total]
    simp
  proj_gal j σ := by rw [gal_pr, spoke_gal]
  s := E.resLabel K (turn κ (-1))
  s_proj j := by rw [label_pr, ← spoke_add, sub_eq_add_neg]
  aug := E.resTrace K
  aug_baseChange := E.resTrace_split (spoke_push κ i)
  diag := E.resUnit K
  diag_proj _ := E.resUnit_resBCoord _

lemma res_proj (j) : (res E κ i).proj j = pr E (spoke κ i j) := rfl
lemma res_χ : (res E κ i).χ = char κ i := rfl

abbrev evalPts : (res E κ i).X.pts ℚ ≃+ E.pts K :=
  (E.bc (algebraMap ℚ K)).resPts ℚ

lemma evalPts_s (x) : evalPts E κ i ((res E κ i).s.onPts ℚ x) =
    turn κ (-1) • evalPts E κ i x :=
  E.resPts_resLabel _ x

lemma evalPts_diag (y) : evalPts E κ i ((res E κ i).diag.onPts ℚ y) = E.extend ℚ K y :=
  GS.resPts_resUnit y

lemma map_evalPts (x) :
    E.mapPts i (evalPts E κ i x) =
      (res E κ i).coord (.id _ _) 0 ((res E κ i).X.extend ℚ Ω x) := by
  rw [coord_apply, mapOver_id, res_proj, spoke_zero]
  exact (E.resBCoord_eval_map i.comp_algebraMap x).symm

namespace Step

variable {E κ i}
  {M : Type} [Field M] [Algebra ℚ M] [FiniteDimensional ℚ M] [IsGalois ℚ M]
  {μ : Gal(M/ℚ) ≃* Multiplicative (ZMod m)}
  {j : M →ₐ[ℚ] AlgebraicClosure ℚ}
  (L : Step (res E κ i) (res E μ j))

lemma evalPts_Δ (e : M →ₐ[ℚ] K) (h : i.comp e = j) (x) :
    evalPts E κ i (L.Δ.onPts ℚ x) = E.mapPts e (evalPts E μ j x) := by
  have h' : Function.Injective (E.mapPts i) := E.map_injective_ff (ff_field _) i.comp_algebraMap
  apply h'
  rw [GS.mapPts_mapPts, h, map_evalPts, map_evalPts, GS.extend, ← onPts_mapPts, L.coord_Δ, map_zero]

lemma spoke_comp (e : M →ₐ[ℚ] K) (h : i.comp e = j) (a : ZMod n) :
    (spoke κ i a).comp e = spoke μ j (L.red a) := by
  obtain ⟨σ, hσ⟩ := char_surjective κ i (Multiplicative.ofAdd a)
  obtain rfl : a = (char κ i σ).toAdd := by rw [hσ]; rfl
  rw [show L.red (char κ i σ).toAdd = (char μ j σ).toAdd from L.lower σ]
  have h₁ := spoke_gal κ i σ 0
  have h₂ := spoke_gal μ j σ 0
  simp only [spoke_zero, zero_add] at h₁ h₂
  rw [← h₁, ← h₂, AlgHom.comp_assoc, h]

end Step

/-- A compatible choice of embeddings for number fields presented inside `ℂ`. -/
def basisEmb (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] : F →ₐ[ℚ] Ω :=
  IsAlgClosed.lift.comp (IntermediateField.inclusion (le_algebraicClosure ℚ ℂ F))

lemma basisEmb_comp {F G : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F]
    [FiniteDimensional ℚ G] (h : F ≤ G) :
    (basisEmb G).comp (IntermediateField.inclusion h) = basisEmb F := rfl

end Wheel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
