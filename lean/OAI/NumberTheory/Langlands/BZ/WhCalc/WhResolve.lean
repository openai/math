module

public import OAI.MeasureTheory.Langlands.InvariantMapOrZero

public import OAI.NumberTheory.Langlands.BZ.WhCalc.WhCutoff
import OAI.NumberTheory.Langlands.BZ.Geo.GeoMeasure
import OAI.NumberTheory.Langlands.BZ.LowerBasic
import OAI.NumberTheory.Langlands.SmRep.Twist
import OAI.NumberTheory.Langlands.MGL.BinaryTop
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# From Whittaker forms to the open-cell pairing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ.WhCalc

open MeasureTheory.Langlands Langlands

open Langlands.SmRep Langlands.MGL Geo _root_.MeasureTheory Filter Set
open scoped TensorProduct

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {a b n : ℕ}
variable (h : a+b=n) (ψ : AddCharacter K)
  {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}

local notation "R" => Mat K a b
local notation "V" => lowerProdAt h π τ
local notation "T" => π.V ⊗[ℂ] τ.V

lemma open_action {v : V} (hv : OnOpen h v) (u : unip n K) :
    OnOpen h ((V).ρ u v) := by
  intro g hz
  rw [lowerEval_ρ] at hz
  apply (mem_cell h _).mp
  have t := doubleCoset_right ((mem_cell h _).mpr (hv _ hz)) u⁻¹
  change (swap₂ a b h * (g * u.val)) * u.val⁻¹ ∈ cell K h at t
  rwa [mul_assoc,mul_inv_cancel_right] at t

lemma open_detect (v : V) (hv : OnOpen h v) (hz : ∀ X, F h ψ X v = 0) : v = 0 := by
  apply lowerProdAt_ext
  intro g
  rw [map_zero]
  by_contra hn
  obtain ⟨p,hp,X,rfl⟩ := hv _ hn
  specialize hz X
  rw [F,LinearMap.smul_apply] at hz
  have hx := (smul_eq_zero.mp hz).resolve_left (inv_ne_zero (ψ.whit_ne_zero _))
  apply hn
  erw [lowerEval_mul _ _ _ ⟨p,hp⟩,hx,map_zero,smul_zero]

variable (π τ) in
private def space : ((V).pull (unip n K).subtypeₜ).Sub where
  toSubmodule :=
    { carrier := {v | OnOpen h v}
      zero_mem' := fun _ hz => absurd (map_zero _) hz
      add_mem' := by
        intro x y hx hy g hz
        rw [map_add] at hz
        by_cases hz' : lowerEval h π τ g x = 0
        · rw [hz',zero_add] at hz; exact hy g hz
        exact hx g hz'
      smul_mem' := by
        intro c x hx g hz
        rw [map_smul] at hz
        exact hx g (right_ne_zero_of_smul hz) }
  stable u _ hv := open_action h hv u

variable (π τ) in
private def rep : SmRep (unip n K) :=
  (((V).pull (unip n K).subtypeₜ).sub (space h π τ)).twist (whChar n ψ)⁻¹

local notation "D" => rep h ψ π τ

private def start : D →ₗ[ℂ] T :=
  (lowerEval h π τ 1).comp (space h π τ).toSubmodule.subtype

private lemma start_eq (v : D) (X : R) : start h ψ ((D).ρ (nr h X) v) =
    F h ψ X v.val := by
  change lowerEval h π τ 1 (((whChar n ψ (nr h X))⁻¹ : ℂˣ).val • (V).ρ _ _) = _
  rw [map_smul,lowerEval_ρ,one_mul,Units.val_inv_eq_inv_val]
  rfl

lemma lc_nr : IsLocallyConstant (fun X : R => ψ.whit (nr h X)) := by
  let L := SmRep.char (whChar n ψ)
  have cont : Continuous (nr h : R → _) := (continuous_rad₂ h).subtype_mk _
  refine (congrArg IsLocallyConstant ?_).mp ((L.locallyConstant_ρ (1:ℂ)).comp_continuous cont)
  funext X
  exact mul_one (ψ.whit (nr h X))

lemma exists_test {s : Set R} (hc : IsCompact s) (ho : IsOpen s) (z : T) :
    ∃ v : V, OnOpen h v ∧ ∀ X, F h ψ X v = s.indicator (fun _ => z) X := by
  let f := s.indicator (fun X => ψ.whit (nr h X) • z)
  have hl : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro X
    by_cases hx : X ∈ s
    · filter_upwards [ho.mem_nhds hx, (IsLocallyConstant.iff_eventually_eq _).mp (lc_nr h ψ) X]
        with Y hy he
      simp [f,hy,hx,he]
    · filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] with Y hy
      simp [f,show Y ∉ s from hy,hx]
  obtain ⟨v,vopen,hv⟩ := exists_section h f hl
    (HasCompactSupport.of_support_subset_isCompact hc (support_indicator_subset ..))
  refine ⟨v,vopen,fun X => ?_⟩
  rw [F,LinearMap.smul_apply,hv]
  by_cases hx : X ∈ s
  · simpa only [f,indicator_of_mem hx] using inv_smul_smul₀ (ψ.whit_ne_zero (nr h X)) z
  · simp [f,hx]

private def nbr : Multiplicative R →ₜ* unip n K :=
  (rect h).codRestrict _ (fun X => rad_mem h X.toAdd)

private lemma start_chart :
    Chart (nbr h) (start h ψ (π := π) (τ := τ)) where
  bounded v := by
    refine ⟨_,compact h v.val v.property,fun X hx => ?_⟩
    change start h ψ ((D).ρ (nr h X.toAdd) v) = _
    rw [start_eq,F,LinearMap.smul_apply]
    erw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  detect v hv := by
    refine Subtype.ext (open_detect h ψ v.val v.property fun X => ?_)
    rw [← start_eq]
    exact hv (.ofAdd X)
  tests := by
    obtain ⟨K,hk,_⟩ := exhausts_mat (K := K) (a := a) (b := b) _ isCompact_empty
    refine ⟨K,hk,fun z => ?_⟩
    obtain ⟨v,vopen,hv⟩ := exists_test h ψ (s := (K : Set (Multiplicative R))) hk.1 hk.2 z
    refine ⟨⟨v,vopen⟩,fun X => ?_⟩
    change start h ψ ((D).ρ (nr h X.toAdd) _) = _
    erw [start_eq]
    exact hv _

section
variable [MeasurableSpace K] [BorelSpace K] (μ : Measure (Mat K a b))
  [μ.IsAddHaarMeasure]

/-- The open-cell formula pairing with q. -/
def Formula (L : wh ψ V) (q : (T) →ₗ[ℂ] ℂ) : Prop :=
  ∀ v : V, OnOpen h v → L.val v = ∫ X, q (F h ψ X v) ∂μ

lemma exists_formula (L : wh ψ V) : ∃ q, Eligible ψ q ∧ Formula h ψ μ L q := by
  obtain ⟨J,hJ,hint⟩ := integral_mat (start_chart h ψ (π := π) (τ := τ)) μ
  have he (v : D) (q : (T) →ₗ[ℂ] ℂ) : q (J v) = ∫ X, q (F h ψ X v.val) ∂μ := by
    simp_rw [← start_eq]
    exact hint ..
  let ℓ : D →ₗ[ℂ] ℂ := L.val.comp (space h π τ).toSubmodule.subtype
  obtain ⟨q,hq⟩ := hJ.factor ℓ (by
    intro X v
    let u := nbr h X
    change L.val (((whChar n ψ u)⁻¹ : ℂˣ).val • (V).ρ u v.val) = (1:ℂ) • L.val v.val
    rw [map_smul,(mem_wh' _).mp L.property,Units.val_inv_eq_inv_val,whChar_apply,
      smul_eq_mul,inv_mul_cancel_left₀ (ψ.whit_ne_zero _),one_smul])
  have pf : Formula h ψ μ L q :=
    fun v hv => (hq ⟨v,hv⟩).symm.trans (he _ _)
  refine ⟨q,?_,pf⟩
  intro A B
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := hJ.surjective z
  let u := nb h A B
  have op := open_action h (v := v.val) v.property u
  obtain ⟨S,hnb,hl,hr⟩ := ((I_nb h ψ μ q v.val A B).and
    ((I_onOpen h ψ μ q _ op).and
      (I_onOpen h ψ μ (q.comp (TensorProduct.map (π.ρ A) (τ.ρ B))) v.val v.property))).exists
  rw [he, ← hr, ← hnb,hl, ← pf _ op, LinearMap.smul_apply,hq]
  rw [(mem_wh' _).mp L.property,whit_nb]
  rfl

end

def box : Set R := univ.pi fun _ => univ.pi fun _ => Metric.closedBall 0 1

omit [LocalFld K] [IsUltrametricDist K] in
lemma mem_box (X : R) : X ∈ box ↔ ∀ i j, ‖X i j‖ ≤ 1 := by
  change (∀ i ∈ univ, ∀ j ∈ univ, X i j ∈ Metric.closedBall 0 1) ↔ _
  simp [Metric.mem_closedBall]

omit [LocalFld K] in
lemma box_open : IsOpen (box : Set R) :=
  isOpen_set_pi (toFinite _) fun _ _ => isOpen_set_pi (toFinite _) fun _ _ =>
    IsUltrametricDist.isOpen_closedBall _ one_ne_zero

omit [IsUltrametricDist K] in
lemma box_compact : IsCompact (box : Set R) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall ..

/-- A box test vector. -/
@[no_expose]
def test (z : T) : V := (exists_test h ψ box_compact box_open z).choose

lemma test_spec (z : T) : OnOpen h (test h ψ z) ∧
    ∀ X, F h ψ X (test h ψ z) = box.indicator (fun _ => z) X :=
  (exists_test h ψ box_compact box_open z).choose_spec

variable [MeasurableSpace K] [BorelSpace K] {μ : Measure (Mat K a b)}
  [μ.IsAddHaarMeasure] {q : (π.V ⊗[ℂ] τ.V) →ₗ[ℂ] ℂ}
  (m : Measure K) [m.IsAddHaarMeasure]

omit [BorelSpace K] [m.IsAddHaarMeasure] in
lemma box_vol [hm : IsAddHaarMeasureForMapOrZero m] :
    (matMeasure (Fin a) (Fin b) m).real box =
      m.real (Metric.closedBall 0 1) ^ (a*b) := by
  let := hm.haar
  change (Measure.pi fun _ : Fin a => Measure.pi fun _ : Fin b => m).real
    (univ.pi fun _ => univ.pi fun _ => Metric.closedBall 0 1) = _
  simp [measureReal_def,Measure.pi_pi,mul_comm a,pow_mul]

omit [BorelSpace K] in
lemma box_nonzero (μ : Measure (Mat K a b)) [hμ : IsAddHaarMeasureForMapOrZero μ] :
    (μ.real box : ℂ) ≠ 0 := by
  let := hμ.haar
  have ho : 0 < μ box := box_open.measure_pos μ ⟨0, (mem_box _).mpr (by simp)⟩
  exact_mod_cast (ENNReal.toReal_pos ho.ne' box_compact.measure_lt_top.ne).ne'

variable {h ψ}

omit [μ.IsAddHaarMeasure] in
lemma Formula.test {L : wh ψ V} (f : Formula h ψ μ L q) (z : T) :
    L.val (WhCalc.test h ψ z) = μ.real box * q z := by
  obtain ⟨op,key⟩ := test_spec h ψ z
  rw [f _ op]
  simp_rw [key, map_indicator q, Function.comp_def]
  rw [integral_indicator box_open.measurableSet,setIntegral_const]
  rfl

variable {L N : wh ψ (lowerProdAt h π τ)}

omit [μ.IsAddHaarMeasure] [BorelSpace K] in
lemma Formula.unique (f : Formula h ψ μ L q) (g : Formula h ψ μ N q) (hne : ψ ≠ 1) :
    L = N := wh_ext h hne fun v hv => (f v hv).trans (g v hv).symm

lemma induced_formula (hne : ψ ≠ 1) (l : wh ψ π) (r : wh ψ τ) :
    Formula h ψ (matMeasure (Fin a) (Fin b) m)
      (inducedWh m h l r) (tensorEval l.val r.val) := by
  intro v hv
  obtain ⟨_,e,g⟩ := ((eventual_I h ψ hne m l r v).and (I_onOpen h ψ _ _ _ hv)).exists
  exact e.symm.trans g

lemma eligible_formula (hne : ψ ≠ 1) (e : Eligible ψ q) :
    ∃ L, Formula h ψ μ L q := by
  obtain ⟨L,p⟩ := exists_wh h ψ μ q hne e
  refine ⟨L,fun v hv => ?_⟩
  obtain ⟨_,w,g⟩ := ((p v).and (I_onOpen h ψ μ q _ hv)).exists
  exact w.symm.trans g

lemma test_induced (hne : ψ ≠ 1) (l : wh ψ π) (r : wh ψ τ) (x : π) (y : τ) :
    (inducedWh m h l r).val (test h ψ (x ⊗ₜ y)) =
      (matMeasure (Fin a) (Fin b) m).real box * (l.val x * r.val y) := by
  rw [(induced_formula (h := h) m hne l r).test, tensorEval_tmul]

lemma induced_ne_zero (hne : ψ ≠ 1) {l : wh ψ π} {r : wh ψ τ}
    (hl : l ≠ 0) (hr : r ≠ 0) : inducedWh m h l r ≠ 0 := by
  intro z
  obtain ⟨x,hx⟩ : ∃ x, l.val x ≠ 0 :=
    not_forall.mp fun e => hl (Subtype.ext (LinearMap.ext e))
  apply hr; refine Subtype.ext (LinearMap.ext fun y => ?_)
  have e := test_induced (h := h) m hne l r x y
  rw [z] at e
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (box_nonzero _))).resolve_left hx

end OAI.NumberTheory.Langlands.BZ.WhCalc
