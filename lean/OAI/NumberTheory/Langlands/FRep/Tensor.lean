module

public import OAI.NumberTheory.Langlands.WeightsTheory
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.NumberTheory.Langlands.FRep.CutAPI
public import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.FRepExact

/-!
# Tensor compatibility of weight filtrations

To lift through the convolution use strictness and devissage in the left
argument; for simple left argument, the cut in the right argument already
induces a cut in the tensor product.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FRep

open Function
open scoped TensorProduct Pointwise

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X Y Z W : FRep (QpBar p) (AbsGal F)}
  {ι : QpBar p ≃+* ℂ} {j : ℤ}

lemma IsWeightCut.mem_iff {S : Y.Subrep} (hs : Y.IsWeightCut ι j S)
    {i : X.Hom Y} {q : Y.Hom Z} (e : ShortExact i q)
    (hx : X.WeightsIn ι (Set.Iic j)) (hz : Z.WeightsIn ι (Set.Ioi j))
    (y : Y) : y ∈ S ↔ q y = 0 := by
  constructor
  · intro h
    have eq := hs.low.hom_eq_zero hz
      (Set.disjoint_left.mpr (fun _ hx => not_lt.mpr (Set.mem_Iic.mp hx)))
      (q.comp (Y.subtype S) : (Y.sub S).Hom Z)
    exact congrArg (fun f => f ⟨y,h⟩) eq
  · rw [e.exact]
    rintro ⟨x,rfl⟩
    exact hs.mem hx i x

lemma HasWeightFiltration.dual_mem_iff (hx : X.HasWeightFiltration ι)
    (hd : X.dual.HasWeightFiltration ι) (j) (a : X.dual) :
    a ∈ X.dual.weightFil ι j ↔ ∀ x ∈ X.weightFil ι (-j-1), X.pair a x = 0 := by
  let S := X.weightFil ι (-j-1)
  have hs : X.IsWeightCut ι (-j-1) S := hx.cut _
  rw [(hd.cut j).mem_iff (X.shortExact_sub_quot S).dual
    (hs.high.dual.mono (by
      rintro z hz; change -j-1 < -z at hz
      change z ≤ j; omega))
    (hs.low.dual.mono (by
      rintro z hz; change -z ≤ -j-1 at hz
      change j < z; omega))]
  change ((X.subtype S).dualMap a : (X.sub S) →ₗ[QpBar p] QpBar p) = 0 ↔ _

  exact ⟨fun h x hx => LinearMap.congr_fun h ⟨x,hx⟩,
    fun h => LinearMap.ext fun x => h _ x.2⟩

noncomputable def tensorFil (X Y : FRep (QpBar p) (AbsGal F))
    (ι : QpBar p ≃+* ℂ) (j : ℤ) : Submodule (QpBar p) (X.tensor Y) :=
  Submodule.span _ {z | ∃ k, ∃ x ∈ X.weightFil ι k, ∃ y ∈ Y.weightFil ι (j-k),
    x ⊗ₜ[QpBar p] y = z}

lemma tmul_mem_tensorFil {k : ℤ} {x : X} {y : Y}
    (hx : x ∈ X.weightFil ι k) (hy : y ∈ Y.weightFil ι (j-k)) :
    x ⊗ₜ[QpBar p] y ∈ X.tensorFil Y ι j :=
  Submodule.subset_span ⟨_,_,hx,_,hy,rfl⟩

lemma tensorFil_le {M : Submodule (QpBar p) (X.tensor Y)}
    (h : ∀ k, ∀ x ∈ X.weightFil ι k, ∀ y ∈ Y.weightFil ι (j-k), x ⊗ₜ[QpBar p] y ∈ M) :
    X.tensorFil Y ι j ≤ M :=
  Submodule.span_le.mpr (by rintro _ ⟨k,x,hx,y,hy,rfl⟩; exact h _ _ hx _ hy)

lemma HasWeightFiltration.tensorFil_le (hx : X.HasWeightFiltration ι)
    (hy : Y.HasWeightFiltration ι) (h : (X.tensor Y).HasWeightFiltration ι) (j) :
    X.tensorFil Y ι j ≤ ((X.tensor Y).weightFil ι j).toSubmodule := by
  apply FRep.tensorFil_le
  intro k x hx' y hy'
  have hw := (hx.cut k).low.tensor (hy.cut (j-k)).low
  exact (h.cut j).mem (hw.mono (by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    change a ≤ k at ha
    change b ≤ j-k at hb
    change a+b ≤ j
    omega))
    ((X.subtype _).tensorMap (Y.subtype _))
    ((⟨x,hx'⟩ : X.sub _) ⊗ₜ[QpBar p] (⟨y,hy'⟩ : Y.sub _))

private lemma reverse_pure (hy : Y.HasWeightFiltration ι)
    (h : (X.tensor Y).HasWeightFiltration ι)
    {k} (wx : X.HasWeight ι k) (j : ℤ) :
    ((X.tensor Y).weightFil ι j).toSubmodule ≤ X.tensorFil Y ι j := by
  have hs := hy.cut (j-k)
  have e := (Y.shortExact_sub_quot (Y.weightFil ι (j-k))).lTensor X
  have l := wx.weightsIn_singleton.tensor hs.low
  have r := wx.weightsIn_singleton.tensor hs.high
  intro z hz
  obtain ⟨m,rfl⟩ := (e.exact z).mp (((h.cut j).mem_iff e
    (l.mono (by
      rintro _ ⟨a,ha,b,hb,rfl⟩
      change a = k at ha
      change b ≤ j-k at hb
      change a+b ≤ j
      omega))
    (r.mono (by
      rintro _ ⟨a,ha,b,hb,rfl⟩
      change a = k at ha
      change j-k < b at hb
      change j < a+b
      omega)) z).mp hz)
  clear hz
  induction m using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | tmul x y =>
    have hx : x ∈ X.weightFil ι k := by
      rw [(wx.weightsIn Set.self_mem_Iic).cut_top.fil_eq]
      exact True.intro
    exact tmul_mem_tensorFil hx y.2

private lemma reverse_step {i : X.Hom Y} {q : Y.Hom Z}
    (hy : Y.HasWeightFiltration ι)
    (hw : W.HasWeightFiltration ι)
    (h : (Y.tensor W).HasWeightFiltration ι)
    (e : ShortExact i q)
    (ih : ((X.tensor W).weightFil ι j).toSubmodule ≤ X.tensorFil W ι j)
    (ih' : ((Z.tensor W).weightFil ι j).toSubmodule ≤ Z.tensorFil W ι j) :
    ((Y.tensor W).weightFil ι j).toSubmodule ≤ Y.tensorFil W ι j := by
  let i' := i.tensorMap W.idHom
  let q' := q.tensorMap W.idHom
  have E : ShortExact i' q' := e.rTensor W
  let M := Y.tensorFil W ι j
  have ml : X.tensorFil W ι j ≤ M.comap i'.toLinearMap := by
    apply tensorFil_le
    intro k x hx w hw
    rw [← hy.fil_comap _ e.injective] at hx
    change i x ∈ Y.weightFil ι k at hx
    exact tmul_mem_tensorFil hx hw
  have mr : Z.tensorFil W ι j ≤ M.map q'.toLinearMap := by
    apply tensorFil_le
    intro k z hz w hw
    rw [← hy.fil_map _ e.surjective] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact ⟨_,tmul_mem_tensorFil hy hw,rfl⟩
  intro y mem
  have hq : q' y ∈ (Z.tensor W).weightFil ι j := by
    rw [← h.fil_map q' E.surjective]
    exact ⟨_,mem,rfl⟩
  obtain ⟨m,hm,eq⟩ := mr (ih' hq)
  have eq : q' m = q' y := eq
  obtain ⟨x,he⟩ := (E.exact (y - m)).mp (by rw [map_sub, eq, sub_self])
  have hx : x ∈ (X.tensor W).weightFil ι j := by
    rw [← h.fil_comap i' E.injective]
    change i' x ∈ (Y.tensor W).weightFil ι j
    rw [he]
    exact Subrepresentation.sub_mem _ mem (hy.tensorFil_le hw h j hm)
  have ht : i' x ∈ M := ml (ih hx)
  rw [← sub_add_cancel y m, ← he]
  exact M.add_mem ht hm

lemma Geometric.weightFil_tensor [PeriodRings] [GeoAPI] [GeoWeightPurity]
    [WeightFiltrationTheory] (hx : X.Geometric) (hw : W.Geometric)
    (ι : QpBar p ≃+* ℂ) (j : ℤ) :
    ((X.tensor W).weightFil ι j).toSubmodule = X.tensorFil W ι j := by
  have fw := (hw.mixed ι).toHasWeightFiltration
  refine le_antisymm ?_
    ((hx.mixed ι).toHasWeightFiltration.tensorFil_le fw
      ((hx.tensor hw).mixed ι).toHasWeightFiltration j)
  induction X using ses_induction with
  | zero X d =>
    exact reverse_pure fw ((hx.tensor hw).mixed ι).toHasWeightFiltration
      (hasWeight_of_dim_eq_zero (w := 0) d) _
  | step X Y Z e hs ih =>
    obtain ⟨ha,hc⟩ := e.geometric hx
    obtain ⟨k,w⟩ := ha.simple_weight hs ι
    obtain ⟨i,q,e⟩ := e
    exact reverse_step (hx.mixed ι).toHasWeightFiltration fw
      ((hx.tensor hw).mixed ι).toHasWeightFiltration e
      (reverse_pure fw ((ha.tensor hw).mixed ι).toHasWeightFiltration w _) (ih hc)

end OAI.NumberTheory.Langlands.FRep
