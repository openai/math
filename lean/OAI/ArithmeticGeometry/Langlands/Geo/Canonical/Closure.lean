module

public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.HTFrameAPI
public import OAI.NumberTheory.Langlands.LiftAPI
public import OAI.NumberTheory.Langlands.InertiaAPI
public import OAI.NumberTheory.Langlands.RingFacts
public import OAI.ArithmeticGeometry.Langlands.HT
public import OAI.ArithmeticGeometry.Langlands.Sen.TateAPI
public import OAI.ArithmeticGeometry.Langlands.Sen.InertiaAPI
import OAI.NumberTheory.Langlands.HTFrame.Assemble
import OAI.NumberTheory.Langlands.HTFrame.Transport
import OAI.NumberTheory.Langlands.HTFrame.Inertia
import OAI.NumberTheory.Langlands.FRep.PeriodBasic
import OAI.NumberTheory.Langlands.BdR.Filtration
import OAI.ArithmeticGeometry.Langlands.CycloRes
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.FRep.IsContinuous.ContinuousTensor
import OAI.NumberTheory.Langlands.FRep.ContinuousOpen
import OAI.NumberTheory.Langlands.ClosureHom.OpenEmbedding
import OAI.NumberTheory.Langlands.RingHom.Continuous

/-!
# The geometric APIs, closed up to the period and Sen inputs
-/

set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Geo.Canonical

open Analysis.Langlands NumberTheory.Langlands

open FRep Module ClosureHom LocalFld Topology HTFrame

variable [PeriodRings]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]

variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  {X : FRep (QpBar p) (AbsGal K)}

omit [PeriodRings] [IsUltrametricDist K] [IsUltrametricDist L] in
lemma open_gal (f : ClosureHom K L) (hf : Isometry f.base) :
    IsOpenEmbedding f.galMap.toMonoidHom :=
  f.isOpenEmbedding_galMap (f.base.finite_of_continuous_local hf.continuous)

omit [PeriodRings] in
lemma residue (f : ClosureHom K L) (hf : Isometry f.base) : resChar L = resChar K := by
  apply (resChar_eq_iff ..).mpr
  rw [← map_natCast f.base, hf.norm_map_of_map_zero (map_zero _)]
  exact (resChar_eq_iff ..).mp rfl

lemma via_lift (c : ClosureHom ℚ_[p] K) (hc : Isometry c.base) :
    X.LocalGeometric ↔ X.IsContinuous ∧ X.DRAdmissible c.galMap.toMonoidHom := by
  have hp : (resChar K).val = p := by rw [residue c hc, resChar_padic]
  let d := pClosure K p hp
  obtain ⟨a, rfl⟩ := d.exists_auto c (ringHom_eq_of_rat_dense (Padic.denseRange_ratCast p)
    _ _ (isometry_pClosure K p hp).continuous hc.continuous)
  have iff : X.DRAdmissible (pGal K p hp) ↔
      X.DRAdmissible (d.comp (auto a)).galMap.toMonoidHom :=
    dRAdmissible_conj_iff a⁻¹ (fun g => by
      change _ = (d.comp (auto a)).galMap g * _
      rw [comp_galMap_apply, auto_galMap_apply]
      simp [d])
  exact ⟨fun h => ⟨h.isContinuous, iff.mp (h.dRAdmissible hp)⟩,
    fun h => ⟨h.1, fun _ => iff.mpr h.2⟩⟩

lemma descent [PeriodRingModel] (f : ClosureHom K L) (hf : Isometry f.base) :
    (X.galRes f).LocalGeometric ↔ X.LocalGeometric := by
  have cont : (X.galRes f).IsContinuous ↔ X.IsContinuous :=
    ⟨IsContinuous.of_comp _ (open_gal f hf).isOpenMap,
      fun h => h.comp _ f.galMap.continuous⟩
  by_cases hp : (resChar K).val = p
  · let c := pClosure K p hp
    have hc : Isometry c.base := isometry_pClosure _ _ _
    have hfc : Isometry (f.comp c).base := hf.comp hc
    rw [via_lift (f.comp c) hfc, via_lift c hc, cont]
    apply and_congr_right
    intro _
    have ho := (open_gal _ hfc).isOpen_range
    have he : (f.comp c).galMap.toMonoidHom =
        c.galMap.toMonoidHom.comp f.galMap.toMonoidHom := MonoidHom.ext (comp_galMap_apply f c)
    rw [he] at ho ⊢
    exact dRAdmissible_comp_iff (open_gal _ hc).injective ho
  · have hp' : (resChar L).val ≠ p := (residue f hf).symm ▸ hp
    exact ⟨fun h => ⟨cont.mp h.isContinuous, fun e => False.elim (hp e)⟩,
      fun h => ⟨cont.mpr h.isContinuous, fun e => False.elim (hp' e)⟩⟩

open scoped TensorProduct

lemma tate [PeriodRingModel] (n : ℤ) : (tateLine K p n).LocalGeometric := by
  refine ⟨isContinuous_tateLine K p n, fun hp => ?_⟩
  apply admissible_of_tmul_one
  intro x
  let X := tateLine K p n
  let σ := BdR.rep (pGal K p hp)
  have h : PT.tmul ℚ_[p] (QpBar p) x (BdR.t p ^ (-n)) ∈ X.periodSpan σ := by
    refine mem_periodSpan (fun g => ?_)
    rw [diag_tmul]
    change PT.tmul ℚ_[p] (QpBar p) (cycloPow K p n g • x)
      ((pClosure K p hp).galMap g • (BdR.t p ^ (-n))) = _
    rw [BdR.smul_t_zpow, cycloQ_galMap, cycloPowOver_apply', ← map_zpow₀, map_smul,
      map_smul, LinearMap.smul_apply, algebraMap_smul, smul_smul,
      zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (cycloQ_ne_zero p g)), one_smul]
  have k := (X.periodSpan σ).smul_mem ((1 : QpBar p) ⊗ₜ[ℚ_[p]] (BdR.t p ^ n)) h
  rwa [PT.smul_tmul, one_smul, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (BdR.t_ne_zero p))] at k

variable [PeriodRingFacts]

lemma artin (h : X.OpenKer) : X.LocalGeometric := by
  refine ⟨h.isContinuous, fun hp => ?_⟩
  have op := open_gal _ (isometry_pClosure K p hp)
  let f := X.ρ.ker.subtype
  have ho : IsOpen (Set.range ((pGal K p hp).comp f)) := by
    change IsOpen (Set.range ((pGal K p hp) ∘ Subtype.val (p := (· ∈ X.ρ.ker))))
    rw [Set.range_comp, Subtype.range_coe_subtype]
    exact op.isOpenMap _ h
  exact (dRAdmissible_comp_iff op.injective ho).mp
    (dRAdmissible_of_trivial (fun g x => show X.ρ g.val x = x from by
      rw [show X.ρ g.val = 1 from g.property]; rfl))

lemma closure : GeoLocalClosure K p where
  prod h k := ⟨h.isContinuous.prod k.isContinuous,
    fun hp => (h.dRAdmissible hp).prod (k.dRAdmissible hp)⟩
  tensorGenerated h k := by
    refine ⟨h.isContinuous.tensorGenerated k, fun hp => ?_⟩
    have op := (open_gal _ (isometry_pClosure K p hp)).isOpen_range
    induction k with
    | self => exact h.dRAdmissible hp
    | one => exact dRAdmissible_of_trivial (by intros; rfl)
    | prod _ _ hx hy => exact hx.prod hy
    | tensor _ _ hx hy => exact hx.tensor hy
    | dual _ hx => exact hx.dual op
    | sub _ i hx =>
      obtain ⟨f, hf⟩ := i
      exact hx.of_injective op f hf
  localGeometric_tateLine := tate
  localGeometric_galRes_iff := descent
  map h σ := ⟨h.isContinuous.map _ (continuous_const_smul σ),
    fun hp => (dRAdmissible_map_iff σ.toAlgHom).mpr (h.dRAdmissible hp)⟩
  localGeometric := artin

variable [HTComparison]

lemma inputs : Inputs K p where
  closure := closure
  iff_admissible := via_lift
  iso := localHT_iso
  frame {X} h c hc τ σ hσ _ _ _ b := by
    have hg x : σ (c.labelEquiv hc τ x) = x := by
      obtain ⟨x, rfl⟩ := (c.fixedBaseEquiv hc).surjective x
      rw [labelEquiv_fixedBaseEquiv, coe_fixedBaseEquiv]
      exact c.bar.injective ((hσ x).trans (c.bar_emb _ _).symm)
    obtain ⟨w, hw, M, hM, hm⟩ := HTComparison.matrix (open_gal c hc).isOpen_range
      c.galMap.continuous ((via_lift c hc).mp h).2 _ _ hg b
    refine ⟨w, M, ⟨hM, ?_⟩, hw.symm⟩
    filter_upwards [hm] with g he
    refine he.trans (congrArg (M * ·) (congrArg Matrix.diagonal (funext fun i => ?_)))
    rw [map_zpow₀]
    exact congrArg (fun t => (algebraMap ℚ_[p] (Cp p) t) ^ w i) (cycloQ_galMap ..)

lemma all_inputs : AllInputs :=
  fun _ _ _ _ _ _ => inputs

variable [Sen.TateH0]

public scoped instance geometric : GeoAPI := HTFrame.api all_inputs

public scoped instance geometricFrames : GeoFrameAPI := HTFrame.frameAPI all_inputs

public scoped instance geometricLifts : GeoLiftAPI := HTFrame.liftAPI all_inputs

public scoped instance geometricInertia [Sen.InertiaAPI] : GeoInertiaAPI := HTFrame.inertiaAPI

end OAI.ArithmeticGeometry.Langlands.Geo.Canonical
