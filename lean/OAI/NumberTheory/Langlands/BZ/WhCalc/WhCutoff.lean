module

public import OAI.NumberTheory.Langlands.BZ.WhReduce
import OAI.NumberTheory.Langlands.Contract
public import OAI.NumberTheory.Langlands.MGL.BinaryLemmas
import OAI.NumberTheory.Langlands.MGL.BinaryTop
import OAI.NumberTheory.Langlands.LocalScale
import OAI.NumberTheory.Langlands.SmRep.Twist

/-!
# Cutoff integral formula for induced Whittaker form
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

namespace WhCalc

open MeasureTheory.Langlands Langlands
open Langlands.MGL Geo Filter _root_.Topology Set _root_.MeasureTheory
open scoped TensorProduct

variable {K : Type} [NontriviallyNormedField K] {a b n : ℕ}

def nb (h : a+b=n) (A : unip a K) (B : unip b K) : unip n K :=
  ⟨block₂ a b h (A,B), (block₂_mem_unip ..).mpr ⟨A.2,B.2⟩⟩

def nr (h : a+b=n) (X : Mat K a b) : unip n K :=
  ⟨_,rad_mem h X⟩

def cutoff (K : Type) [NontriviallyNormedField K] (a b : ℕ) : Filter (Set (Mat K a b)) where
  sets := {T | ∃ C, IsCompact C ∧
    ∃ (A : Finset (unip a K)) (B : Finset (unip b K)) (D : Finset (Mat K a b)),
      ∀ S, IsCompact S → IsOpen S → C ⊆ S →
        (∀ u ∈ A, ∀ X, u.val.val * X ∈ S ↔ X ∈ S) →
        (∀ u ∈ B, ∀ X, X * u.val.val ∈ S ↔ X ∈ S) →
        (∀ Y ∈ D, ∀ X, X + Y ∈ S ↔ X ∈ S) →
        S ∈ T}
  univ_sets := ⟨∅,isCompact_empty,∅,∅,∅, by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨C,hc,A,B,D,h⟩ hs
    exact ⟨C,hc,A,B,D,fun _ c o s a b d => hs (h _ c o s a b d)⟩
  inter_sets := by
    classical
    rintro _ _ ⟨C,hc,A,B,D,h⟩ ⟨C',hc',A',B',D',h'⟩
    exact ⟨_,hc.union hc', A ∪ A', B ∪ B', D ∪ D', fun _ c o s a b d =>
      ⟨h _ c o (subset_union_left.trans s)
        (fun u hu => a _ (Finset.mem_union_left _ hu))
        (fun u hu => b _ (Finset.mem_union_left _ hu))
        (fun u hu => d _ (Finset.mem_union_left _ hu)),
       h' _ c o (subset_union_right.trans s)
        (fun u hu => a _ (Finset.mem_union_right _ hu))
        (fun u hu => b _ (Finset.mem_union_right _ hu))
        (fun u hu => d _ (Finset.mem_union_right _ hu))⟩⟩

instance [LocalFld K] [IsUltrametricDist K] : (cutoff K a b).NeBot := by
  rw [Filter.neBot_iff, Ne, ← Filter.empty_mem_iff_bot]
  rintro ⟨C,hc,A,B,D,h⟩
  have hr : IsClosedEmbedding (nr (K := K) (a := a) (b := b) rfl) := by
    apply IsClosedEmbedding.of_comp IsEmbedding.subtypeVal
    exact isClosedEmbedding_rad₂ rfl
  have ca := (A.finite_toSet.image (fun u => nb (b := b) rfl u 1)).isCompact
  have cb := (B.finite_toSet.image (fun u => nb (a := a) rfl 1 u⁻¹)).isCompact
  have cd := (hc.union D.finite_toSet.isCompact).image hr.continuous
  obtain ⟨H,hH,hc,ho⟩ := (Blocks.ones _).exists_compact_open ((ca.union cb).union cd)
  have aux (u : unip a K) (v : unip b K) (hu : nb rfl u v ∈ H) (X : Mat K a b) :
      nr rfl (u.val.val * X * v.val⁻¹.val) ∈ H ↔ nr rfl X ∈ H := by
    rw [← H.mul_mem_cancel_right hu, ← H.mul_mem_cancel_left hu (x := nb rfl u v) (y := nr rfl X)]
    have he : nb rfl u v * nr rfl X = nr rfl (u.val.val * X * v.val⁻¹.val) * nb rfl u v :=
      Subtype.ext (block₂_mul_rad₂ rfl X (u,v))
    rw [he]
  refine h _ (hr.isCompact_preimage hc) (ho.preimage hr.continuous)
    (fun X hX => hH (Or.inr ⟨X,Or.inl hX,rfl⟩)) ?_ ?_ ?_
  · intro u hu X
    simpa using aux u 1 (hH (Or.inl (Or.inl ⟨u,hu,rfl⟩))) X
  · intro u hu X
    simpa using aux 1 u⁻¹ (hH (Or.inl (Or.inr ⟨u,hu,rfl⟩))) X
  · intro Y hY X
    have he : nr rfl (X+Y) = nr rfl X * nr rfl Y := Subtype.ext (rad₂_add rfl X Y)
    simp only [mem_preimage,he]
    exact H.mul_mem_cancel_right (hH (Or.inr ⟨Y,Or.inr hY,rfl⟩))

variable [LocalFld K] [IsUltrametricDist K]
variable (h : a+b=n) (ψ : AddCharacter K)
  {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}

local notation "R" => Mat K a b
local notation "V" => lowerProdAt h π τ
local notation "T" => π.V ⊗[ℂ] τ.V

omit [LocalFld K] [IsUltrametricDist K] in
lemma whit_nb (A : unip a K) (B : unip b K) :
    ψ.whit (nb h A B) = ψ.whit A * ψ.whit B := by
  simp [nb, AddCharacter.whit_apply,simpleSum_block₂]

def F (X : R) : V →ₗ[ℂ] T :=
  (ψ.whit (nr h X))⁻¹ • lowerEval h π τ (rad₂ a b h X)

lemma lc_F (v : V) : IsLocallyConstant (fun X => F h ψ X v) := by
  let D := ((V).pull (unip n K).subtypeₜ).twist (whChar n ψ)⁻¹
  have hnr : Continuous (nr h : R → _) := (continuous_rad₂ h).subtype_mk _
  refine (congrArg IsLocallyConstant ?_).mp ((D.locallyConstant_ρ v).comp_continuous hnr |>.comp (lowerEval h π τ 1))
  funext X
  change lowerEval h π τ 1 (((whChar n ψ (nr h X))⁻¹ : ℂˣ).val • (V).ρ _ v) = _
  rw [map_smul,lowerEval_ρ,one_mul,Units.val_inv_eq_inv_val]
  rfl

lemma F_nr (X Y : R) (v : V) : F h ψ X ((V).ρ (nr h Y) v) =
    ψ.whit (nr h Y) • F h ψ (X+Y) v := by
  have e : nr h (X+Y) = nr h X * nr h Y := Subtype.ext (rad₂_add ..)
  simp only [F,LinearMap.smul_apply,lowerEval_ρ,e,rad₂_add,map_mul,mul_inv_rev,
    smul_smul, mul_inv_cancel_left₀ (ψ.whit_ne_zero _)]
  rfl

lemma F_nb (A : unip a K) (B : unip b K) (X : R) (v : V) :
    F h ψ (A.val.val * X * B.val⁻¹.val) ((V).ρ (nb h A B) v) =
    TensorProduct.map (π.ρ A) (τ.ρ B) (F h ψ X v) := by
  let Y := A.val.val * X * B.val⁻¹.val
  have e : nb h A B * nr h X = nr h Y * nb h A B :=
    Subtype.ext (block₂_mul_rad₂ h X (A,B))
  have he := congrArg ψ.whit e
  rw [map_mul,map_mul,mul_comm] at he
  have he' := mul_right_cancel₀ (ψ.whit_ne_zero _) he
  simp only [F,LinearMap.smul_apply,map_smul,lowerEval_ρ]
  rw [he', show rad₂ a b h Y * _ = block₂ a b h (A,B) * rad₂ a b h X from
    congrArg Subtype.val e.symm, lowerEval_block]
  simp [deltaHalf_apply,det_of_mem_unip A.property,det_of_mem_unip B.property,Y]

variable [MeasurableSpace K] [BorelSpace K] (μ : Measure (Mat K a b))
  [μ.IsAddHaarMeasure]
  (q : (π.V ⊗[ℂ] τ.V) →ₗ[ℂ] ℂ)

def I (v : V) (S : Set R) : ℂ := ∫ X in S, q (F h ψ X v) ∂μ

lemma I_add (v w : V) : ∀ᶠ S in cutoff K a b, I h ψ μ q (v+w) S =
    I h ψ μ q v S + I h ψ μ q w S := by
  refine ⟨∅,isCompact_empty,∅,∅,∅, fun S hc _ _ _ _ _ => ?_⟩
  simp only [I,map_add]
  exact integral_add (((lc_F h ψ v).comp q).continuous.continuousOn.integrableOn_compact hc)
    (((lc_F h ψ w).comp q).continuous.continuousOn.integrableOn_compact hc)

omit [μ.IsAddHaarMeasure] [BorelSpace K] in
lemma I_smul (z : ℂ) (v : V) (S : Set R) :
    I h ψ μ q (z • v) S = z • I h ψ μ q v S := by
  simp only [I,map_smul,smul_eq_mul,integral_const_mul]

lemma I_nr (v : V) (Y : R) : ∀ᶠ S in cutoff K a b, I h ψ μ q ((V).ρ (nr h Y) v) S =
    ψ.whit (nr h Y) * I h ψ μ q v S := by
  classical
  refine ⟨∅,isCompact_empty,∅,∅,{Y}, fun S _ ho _ _ _ hS => ?_⟩
  simp only [I,F_nr,map_smul,smul_eq_mul,integral_const_mul]
  simp only [mem_ofPred_eq]
  rw [← integral_indicator ho.measurableSet,← integral_indicator ho.measurableSet]
  conv => rhs; rw [← integral_add_right_eq_self (μ := μ) _ Y]
  simp [indicator, hS Y (by simp)]

lemma I_nb (v : V) (A : unip a K) (B : unip b K) :
    ∀ᶠ S in cutoff K a b,
      I h ψ μ q ((V).ρ (nb h A B) v) S =
      I h ψ μ (q.comp (TensorProduct.map (π.ρ A) (τ.ρ B))) v S := by
  classical
  refine ⟨∅,isCompact_empty,{A},{B⁻¹},∅, fun S _ ho _ hl hr _ => ?_⟩
  have e (X : R) : A.val.val * X * B.val⁻¹.val ∈ S ↔ X ∈ S :=
    (hr _ (Finset.mem_singleton_self _) _).trans (hl A (by simp) X)
  have hj : HasJacobian μ μ (fun X => A.val.val * X * B.val⁻¹.val) 1 := by
    have hh := (jacobian_mul_right μ B.val⁻¹).comp (jacobian_mul_left μ A.val)
    simpa [detNorm,det_of_mem_unip A.property,det_of_mem_unip B.property] using! hh
  have hj' (f : R → ℂ) : ∫ X, f (A.val.val * X * B.val⁻¹.val) ∂μ = ∫ X, f X ∂μ := by
    simpa using hj.integral f
  unfold I
  simp only [mem_ofPred_eq]
  rw [← integral_indicator ho.measurableSet,← integral_indicator ho.measurableSet,← hj']
  simp only [indicator,e,F_nb,LinearMap.comp_apply]

omit [μ.IsAddHaarMeasure] [BorelSpace K] in
lemma I_compact (v : V) (hc : HasCompactSupport (fun X => q (F h ψ X v))) :
    ∀ᶠ S in cutoff K a b, I h ψ μ q v S = ∫ X, q (F h ψ X v) ∂μ := by
  refine ⟨_,hc,∅,∅,∅,fun S _ _ hs _ _ _ =>
    setIntegral_eq_integral_of_forall_compl_eq_zero ?_⟩
  exact fun _ hx => image_eq_zero_of_notMem_tsupport (f := fun X => q (F h ψ X v)) (mt (@hs _) hx)

omit [μ.IsAddHaarMeasure] [BorelSpace K] in
lemma I_onOpen (v : V) (hv : OnOpen h v) :
    ∀ᶠ S in cutoff K a b, I h ψ μ q v S = ∫ X, q (F h ψ X v) ∂μ := by
  apply I_compact
  refine HasCompactSupport.of_support_subset_isCompact (compact h v hv) ?_
  intro X hX
  apply subset_tsupport
  intro he
  apply hX
  change q (F h ψ X v) = 0
  change lowerEval h π τ _ v = 0 at he
  simp [F,he]

omit [MeasurableSpace K] [BorelSpace K] in
def Eligible : Prop := ∀ (A : unip a K) (B : unip b K),
    q.comp (TensorProduct.map (π.ρ A) (τ.ρ B)) = (ψ.whit A * ψ.whit B) • q

lemma I_wh (hq : Eligible ψ q) (v : V) (u : unip n K) :
    ∀ᶠ S in cutoff K a b,
      I h ψ μ q ((V).ρ u v) S = ψ.whit u * I h ψ μ q v S := by
  have hex : ∃ A B Y, u = nb h A B * nr h Y := by
    obtain ⟨_,ha,_,hb,Y,e⟩ := split h _ u.property
    exact ⟨⟨_,ha⟩,⟨_,hb⟩,Y,Subtype.ext e⟩
  obtain ⟨A,B,Y,rfl⟩ := hex
  filter_upwards [I_nb h ψ μ q ((V).ρ (nr h Y) v) A B, I_nr h ψ μ q v Y] with S hb hr
  rw [Subgroup.coe_mul,SmRep.ρ_mul,hb,hq,map_mul,mul_assoc,← hr,whit_nb]
  simp [I,integral_const_mul]

theorem exists_wh (hne : ψ ≠ 1) (hq : Eligible ψ q) :
    ∃ W : wh ψ V, ∀ v : V, ∀ᶠ S in cutoff K a b, I h ψ μ q v S = W.val v := by
  let L : Submodule ℂ (V) :=
    { carrier := {v | ∃ z, ∀ᶠ S in cutoff K a b, I h ψ μ q v S = z}
      zero_mem' := ⟨0, .of_forall fun _ => by simp [I]⟩
      add_mem' := by
        rintro x y ⟨z,hz⟩ ⟨w,hw⟩
        refine ⟨z+w, ?_⟩
        filter_upwards [hz,hw,I_add h ψ μ q x y] with S hz hw e
        rw [e,hz,hw]
      smul_mem' := by
        rintro z x ⟨w,hw⟩
        exact ⟨z • w, hw.mono fun S hw => by rw [I_smul,hw]⟩ }
  have hall : ∀ v : V, ∃ z, ∀ᶠ S in cutoff K a b, I h ψ μ q v S = z := by
    refine reduce h hne L (fun v hv => ⟨_, I_onOpen h ψ μ q v hv⟩) ?_
    intro v u
    refine ⟨0, ?_⟩
    filter_upwards [I_wh h ψ μ q hq v u,
      I_add h ψ μ q ((V).ρ u v) ((-ψ.whit u) • v)] with S e e'
    rw [whChar_apply, sub_eq_add_neg, ← neg_smul, e', e, I_smul,
      smul_eq_mul,neg_mul,add_neg_cancel]
  choose W hW using hall
  let l : (V) →ₗ[ℂ] ℂ :=
    { toFun := W
      map_add' := fun x y => by
        obtain ⟨_,ha,hx,hy,e⟩ := ((hW (x+y)).and ((hW x).and ((hW y).and (I_add h ψ μ q x y)))).exists
        rwa [← ha, ← hx, ← hy]
      map_smul' := fun z x => by
        obtain ⟨_,hz,hx⟩ := ((hW (z • x)).and (hW x)).exists
        rw [← hz,I_smul,hx]; rfl }
  refine ⟨⟨l, (mem_wh' _).mpr fun u v => ?_⟩,hW⟩
  obtain ⟨_,ha,hv,e⟩ := ((hW ((V).ρ u v)).and ((hW v).and (I_wh h ψ μ q hq v u))).exists
  exact show W _ = _ * W v by rw [← ha,e,hv]

omit [MeasurableSpace K] [BorelSpace K] [LocalFld K] [IsUltrametricDist K] in
lemma eligible_tensorEval (L : wh ψ π) (M : wh ψ τ) :
    Eligible ψ (tensorEval L.val M.val) := by
  intro A B
  apply TensorProduct.ext
  ext x y
  simp [ (mem_wh' _).mp L.property, (mem_wh' _).mp M.property ]
  ring

omit [MeasurableSpace K] [BorelSpace K] in
lemma integrand (L : wh ψ π) (M : wh ψ τ) (v : V) :
    inducedWhIntegrand h L M v = fun X => tensorEval L.val M.val (F h ψ X v) := by
  funext X
  simp only [F,LinearMap.smul_apply,map_smul]
  rfl

local notation "mat" m:arg => matMeasure (Fin a) (Fin b) m

lemma eventual_I (hne : ψ ≠ 1) (m : Measure K) [m.IsAddHaarMeasure]
    (L : wh ψ π) (M : wh ψ τ) :
    ∀ v : V, ∀ᶠ S in cutoff K a b,
      I h ψ (mat m) (tensorEval L.val M.val) v S = (inducedWh m h L M).val v := by
  obtain ⟨W,hW⟩ := exists_wh h ψ (mat m) _ hne (eligible_tensorEval ψ L M)
  let P (w : wh ψ V) := ∀ v : V, OnOpen h v →
    w.val v = ∫ X, inducedWhIntegrand h L M v X ∂(mat m)
  have hw : P W := by
    intro v hv
    obtain ⟨_,a,b⟩ := ((hW v).and (I_onOpen h ψ (mat m) (tensorEval L.val M.val) v hv)).exists
    rw [integrand,← a,b]
  have he : P (inducedWh m h L M) := Classical.epsilon_spec (p := P) ⟨_,hw⟩
  rw [show inducedWh m h L M = W from wh_ext h hne fun v hv => (he v hv).trans (hw v hv).symm]
  exact hW

lemma hasCutoff (hne : ψ ≠ 1) (m : Measure K) [m.IsAddHaarMeasure]
    (L : wh ψ π) (M : wh ψ τ) (v : V) :
    HasCutoffIntegral (mat m) (inducedWhIntegrand h L M v) ((inducedWh m h L M).val v) := by
  rw [integrand]
  exact show ∀ᶠ S in cutoff K a b, (inducedWh m h L M).val v =
    I h ψ (mat m) (tensorEval L.val M.val) v S from (eventual_I h ψ hne m L M v).mono fun _ e => e.symm

lemma integral_wh (hne : ψ ≠ 1) (m : Measure K) [m.IsAddHaarMeasure]
    (L : wh ψ π) (M : wh ψ τ) (v : V) (hc : HasCompactSupport (inducedWhIntegrand h L M v)) :
    (inducedWh m h L M).val v = ∫ X, inducedWhIntegrand h L M v X ∂(mat m) := by
  rw [integrand] at hc ⊢
  obtain ⟨_,a,b⟩ := ((eventual_I h ψ hne m L M v).and
    (I_compact h ψ (mat m) _ v hc)).exists
  rw [← a,b]

end WhCalc

end OAI.NumberTheory.Langlands.BZ
