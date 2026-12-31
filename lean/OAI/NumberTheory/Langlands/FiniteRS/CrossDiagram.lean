module

public import OAI.NumberTheory.Langlands.FiniteRS.Crossing
public import OAI.NumberTheory.Langlands.BinaryDiagramInvolution
import OAI.NumberTheory.Langlands.BZ.ProductDiagram
import OAI.NumberTheory.Langlands.MGL.SimpleBin

/-! # Diagram symmetry of the local coefficient -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open MeasureTheory.Langlands

open _root_.MeasureTheory BZ MGL

variable {K : Type} [NontriviallyNormedField K]
  {a b n : ℕ} {ψ : AddCharacter K}
  {π : SmRep (MGL a K)} {σ : SmRep (MGL b K)}

abbrev dia (π : SmRep (MGL a K)) := π.pull diagramₜ

def undia (L : wh ψ⁻¹ (dia π)) : wh ψ π := by
  refine ⟨L.val,fun u hu v => ?_⟩
  have e := L.property _ ((diagram_mem_unip _).mpr hu) v
  change L.val (π.ρ (diagram (diagram u)) v) = _ at e
  rw [diagram_diagram,simpleSum_diagram hu] at e
  simpa using e

local notation "Y" => Matrix (Fin b) (Fin a) K
local notation "X" => Matrix (Fin a) (Fin b) K

set_option backward.isDefEq.respectTransparency.types false in
private def T : Y ≃ₜ X where
  toFun y := antiT (-y)
  invFun x := antiT (-x)
  left_inv y := Matrix.ext fun i j => by simp [antiT]
  right_inv x := Matrix.ext fun i j => by simp [antiT]
  continuous_toFun := continuous_matrix fun i j =>
    ((continuous_apply_apply j.rev i.rev).neg)
  continuous_invFun := continuous_matrix fun i j =>
    ((continuous_apply_apply j.rev i.rev).neg)

variable [LocalFld K] [IsUltrametricDist K]


omit [LocalFld K] [IsUltrametricDist K] in
lemma Generic.dia (hp : Generic ψ π) : Generic ψ⁻¹ (dia π) := by
  refine ⟨inv_ne_one.mpr hp.char,hp.irred.pull surjective_diagramₜ, ?_⟩
  obtain ⟨_,h⟩ := hp.exists_wh
  exact Submodule.nontrivial_iff_ne_bot.mp ⟨⟨_,_,whDiagram_ne h⟩⟩

private abbrev D (h : a+b=n) (π : SmRep (MGL a K)) (σ : SmRep (MGL b K)) :
    (dia (lowerProdAt h π σ)).Iso (lowerProdAt (rev h) (dia σ) (dia π)) :=
  (exists_diagram_lowerProdAt h (rev h) π σ).choose

variable (h : a+b=n)

private lemma ev_D (L : wh ψ⁻¹ (dia π)) (S : wh ψ⁻¹ (dia σ)) (g : MGL n K)
    (f : lowerProdAt h π σ) :
    ev (rev h) _ _ S.val L.val g (D h π σ f) =
      ev h π σ (undia L).val (undia S).val (diagram g) f := by
  rw [ev_eq,D,(exists_diagram_lowerProdAt ..).choose_spec]
  exact tensorEval_comm (undia S).val (undia L).val _

variable [CrossingInput] [MeasurableSpace K] [BorelSpace K]

private lemma preserving (hc : ψ ≠ 1) :
    MeasurePreserving (T : Y ≃ₜ X) (rect ψ⁻¹) (rect ψ) := by
  rw [rect,Fourier.haar_inv hc]
  have : (matMeasure (Fin b) (Fin a) ψ.haar).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let := Measure.IsAddHaarMeasure.isNegInvariant_of_regular (matMeasure (Fin b) (Fin a) ψ.haar)
  exact (antiT_preserving ψ.haar).comp (Measure.measurePreserving_neg _)

private lemma lam_D (hc : ψ ≠ 1) (L : wh ψ⁻¹ (dia π)) (S : wh ψ⁻¹ (dia σ)) (f) :
    (lam (rev h) S L).val (D h π σ f) = (lam h (undia L) (undia S)).val f := by

  change (undia (whPull _ (D h π σ).toHom (lam (rev h) S L))).val f = _
  congr 2
  apply wh_ext_onOpen hc
  intro v hv
  change (lam (rev h) S L).val (D h π σ v) = _
  have e : inducedWhIntegrand (rev h) S L (D h π σ v) =
      inducedWhIntegrand h (undia L) (undia S) v ∘ T := by
    funext y
    rw [Function.comp_apply,inducedWhIntegrand,inducedWhIntegrand,← ev_eq,← ev_eq,ev_D,
      show rad₂ _ _ h (T y) = diagram (rad₂ _ _ (rev h) y) from (diagram_rad₂ ..).symm,
      simpleSum_diagram (rad₂_mem_unip ..)]
    simp
  rw [inducedWh_onOpen hc _ h _ _ hv,inducedWh_integral (inv_ne_one.mpr hc),e]
  · exact (preserving hc).integral_comp T.measurableEmbedding _
  · rw [e]
    exact (compact_inducedWhIntegrand _ _ hv).comp_homeomorph _

variable {h}

lemma Crossing.reverse {c : ℂ} (hc : Crossing h ψ π σ c) :
    Crossing (rev h) ψ⁻¹ (dia σ) (dia π) c := by
  obtain ⟨M,hm,r⟩ := hc.crosses
  let N := (D (rev h) σ π).toHom.comp ((M.pull diagramₜ).comp (D h π σ).symm.toHom)
  have ne (f) : N (D h π σ f) = D (rev h) σ π (M f) := by
    change D (rev h) σ π (M ((D h π σ).symm (D h π σ f))) = _
    rw [SmRep.Iso.symm_apply_apply]
  have e (S : wh ψ⁻¹ (dia σ)) (L : wh ψ⁻¹ (dia π)) (f) (g) :
      (fun y => ev (rev h) (dia σ) (dia π) S.val L.val (cross (rev h) y * g) (D h π σ f)) =
      fun y => ev h π σ (undia L).val (undia S).val (cross h (T y) * diagram g) f := by
    funext y
    rw [ev_D, map_mul,cross,cross,map_mul,diagram_rad₂,diagram_swap₂]
    rfl
  refine ⟨hc.right.dia,hc.left.dia,
    (D h π σ).irred_iff.mp (hc.source.pull surjective_diagramₜ),hc.ne,?_,N,?_,?_⟩
  · intro S L v g
    obtain ⟨f,rfl⟩ := (D h π σ).surjective v
    rw [e]
    have i := hc.conv (undia L) (undia S) f (diagram g)
    exact ((preserving hc.left.char).integrable_comp i.1).mpr i
  · intro S L v g
    obtain ⟨f,rfl⟩ := (D h π σ).surjective v
    rw [ne,e,ev_D, hm]
    exact ((preserving hc.left.char).integral_comp T.measurableEmbedding _).symm

  · intro S L
    ext v
    obtain ⟨f,rfl⟩ := (D h π σ).surjective v
    change (lam (rev (rev h)) L S).val (N (D h π σ f)) =
      c * (lam (rev h) S L).val (D h π σ f)
    rw [ne,lam_D _ hc.left.char,lam_D _ hc.left.char]
    change (whPull ψ M (lam (rev h) _ _)).val f = _
    rw [r]; rfl

omit [CrossingInput] [MeasurableSpace K] [BorelSpace K] in
lemma dia_twist (π : SmRep (MGL a K)) (χ : LocalChar K) :
    dia (π.detTwist χ) = (dia π).detTwist χ⁻¹ := by
  have e : (dia (π.detTwist χ)).ρ = ((dia π).detTwist χ⁻¹).ρ := by
    ext g v
    change (π.detTwist χ).ρ (diagram g) v = _
    rw [SmRep.detTwist_ρ,SmRep.detTwist_ρ,det_diagram,map_inv]
    rfl
  unfold dia SmRep.pull SmRep.detTwist SmRep.twist
  congr 1

lemma Crossing.shift_reverse {c s : ℂ} (hc : Crossing h ψ (positive π s) (negative σ s) c) :
    Crossing (rev h) ψ⁻¹ (positive (dia σ) s) (negative (dia π) s) c := by
  simpa only [positive,negative,dia_twist,LocalChar.normPow_neg,inv_inv] using hc.reverse
end OAI.NumberTheory.Langlands.FiniteRS
