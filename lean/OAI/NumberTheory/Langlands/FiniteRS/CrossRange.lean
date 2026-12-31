module

public import OAI.NumberTheory.Langlands.FiniteRS.CrossMoment
import OAI.NumberTheory.Langlands.FiniteRS.JacquetGrowth
import OAI.NumberTheory.Langlands.SmRep.OuterIrred
import OAI.NumberTheory.Langlands.SmRep.OuterAdmissible
import OAI.NumberTheory.Langlands.MGL.BinaryTop

/-! # Crossing moments represented by a tensor -/

noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open _root_.MeasureTheory Filter BZ MGL
open scoped _root_.Topology TensorProduct Matrix.Norms.Elementwise

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {a b n : ℕ} {ψ : AddCharacter K}
  {π : SmRep (MGL a K)} {σ : SmRep (MGL b K)}

omit [LocalFld K] [IsUltrametricDist K] in
public lemma Generic.wh_nonzero (h : Generic ψ π) : ∃ (L : BZ.wh ψ π) (v : π), L.val v ≠ 0 := by
  obtain ⟨L,hL⟩ := h.exists_wh
  refine ⟨L, ?_⟩
  by_contra! e
  apply hL
  exact Subtype.ext (LinearMap.ext e)

omit [IsUltrametricDist K] in
public lemma observe_injective (hp : Generic ψ π) (hs : Generic ψ σ) :
    Function.Injective (observe ψ π σ) := by
  have stable d v (hv : observe ψ π σ v = 0) :
      observe ψ π σ ((π.outer σ).ρ d v) = 0 := by
    funext L S e
    change obs L S e _ = 0
    have h : obs L S (e*d) v = 0 := congrFun (congrFun (congrFun hv L) S) (e*d)
    rw [obs_mul, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Units.ne_zero _)
  let T : (π.outer σ).Sub := ⟨LinearMap.ker (observe ψ π σ), fun d v => stable d v⟩
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  by_contra h
  have ht : T = ⊤ := (hp.irred.outer hs.irred).eq_top hv h
  obtain ⟨L,x,hx⟩ := hp.wh_nonzero
  obtain ⟨S,y,hy⟩ := hs.wh_nonzero
  have m : (x ⊗ₜ[ℂ] y) ∈ T := ht.symm ▸ (show (x ⊗ₜ[ℂ] y) ∈ (⊤ : (π.outer σ).Sub) from trivial)
  change observe ψ π σ _ = 0 at m
  have e : obs L S 1 (x ⊗ₜ[ℂ] y) = 0 := congrFun (congrFun (congrFun m L) S) 1
  rw [obs_eq, map_one, Units.val_one, one_mul, map_one, Module.End.one_apply, tensorEval_tmul] at e
  exact mul_ne_zero hx hy e

def box (r : ℝ) : Set (Matrix (Fin a) (Fin b) K) := {Y | ‖Y‖ ≤ r}

omit [IsUltrametricDist K] in
lemma box_compact (r : ℝ) : IsCompact (box (K:=K) (a:=a) (b:=b) r) := by
  have eq : {Y : Fin a → Fin b → K | ‖Y‖ ≤ r} = Metric.closedBall 0 r := by
    ext; simp [Metric.mem_closedBall]
  exact show IsCompact {Y : Fin a → Fin b → K | ‖Y‖ ≤ r} from eq.symm ▸ isCompact_closedBall _ _

variable [MeasurableSpace K] [BorelSpace K] (h : a+b=n)

def trim (ψ : AddCharacter K) (f : lowerProdAt h π σ) (r : ℝ)
    (L : wh ψ π) (S : wh ψ σ) (d : Levi a b K) :=
  ∫ Y in act d⁻¹ ⁻¹' box r, ev h π σ L.val S.val (rad₂ a b h Y * block₂ a b h d) f ∂rect ψ

lemma tendsto_trim (hc : Converges h ψ π σ) (f : lowerProdAt h π σ) :
    Tendsto (trim h ψ f) atTop (𝓝 (moment h ψ f)) := by
  refine tendsto_pi_nhds.mpr fun L => tendsto_pi_nhds.mpr fun S => tendsto_pi_nhds.mpr fun d => ?_
  have un : ⋃ r, act d⁻¹ ⁻¹' box r = Set.univ :=
    Set.eq_univ_of_forall fun Y => Set.mem_iUnion.mpr ⟨_, le_rfl (a := ‖act d⁻¹ Y‖)⟩
  have ht := tendsto_setIntegral_of_monotone
    (fun r => (box_compact r).measurableSet.preimage (continuous_act d⁻¹).measurable)
    (fun _ _ h Y hy => le_trans hy h)
    (conv_rad h hc f L S (block₂ a b h d)).integrableOn
  rw [un, setIntegral_univ] at ht
  exact ht

lemma trim_obs [Analysis] (f : lowerProdAt h π σ) (r)
    (L : wh ψ π) (S : wh ψ σ) (d : Levi a b K) :
    trim h ψ f r L S d = ∫ Y in box r, obs L S d (lowerEval h π σ (rad₂ a b h Y) f) ∂rect ψ := by
  have hs := (box_compact (a:=a) (b:=b) (K:=K) r).measurableSet
  rw [trim, ← integral_indicator (hs.preimage (continuous_act d⁻¹).measurable),
    ← integral_indicator hs]
  have eq := change_obs h ((box r).indicator (fun _ => 1)) f L S d
  refine Eq.trans (integral_congr_ae ?_) (eq.trans (integral_congr_ae ?_))
  · refine Eventually.of_forall fun Y => ?_
    simp only [Set.indicator, ite_mul, one_mul, zero_mul]
    rfl
  · refine Eventually.of_forall fun Y => ?_
    simp only [Set.indicator, ite_mul, one_mul, zero_mul]

lemma trim_range [Analysis] (ψ : AddCharacter K) (f : lowerProdAt h π σ) (r) :
    ∃ v, observe ψ π σ v = trim h ψ f r := by
  let F := fun Y => lowerEval h π σ (rad₂ a b h Y) f
  have lc : IsLocallyConstant F := (lc_lower h f).comp_continuous (continuous_rad₂ h)
  obtain ⟨ι,_,x,c,_,e⟩ := quadrature lc (box_compact r) (box_compact r).measurableSet
    (rect ψ) (box_compact r).measure_lt_top.ne
  refine ⟨∑ i, c i • F (x i), ?_⟩
  funext L S d
  change obs L S d _ = _
  rw [trim_obs, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact (e _ (fun _ _ eq => congrArg (obs L S d) eq)).symm

lemma trim_fixed (f : lowerProdAt h π σ) :
    ∀ᶠ k : Levi a b K in 𝓝 1, (deltaHalf k : ℂ) = 1 ∧ ∀ r L S d,
      trim h ψ f r L S (d*k) = trim h ψ f r L S d := by
  have t : Tendsto (block₂ a b h) (𝓝 (1 : Levi a b K)) (𝓝 1) := by
    simpa only [map_one] using (continuous_block₂ h).tendsto (1 : Levi a b K)
  have hm (n) : ∀ᶠ k in 𝓝 1, k ∈ maxK n K :=
    (isOpen_maxK n K).mem_nhds (Subgroup.one_mem _)
  filter_upwards [t.eventually ((lowerProdAt h π σ).smooth f),
    (continuous_fst.tendsto (1 : Levi a b K)).eventually (hm a),
    (continuous_snd.tendsto (1 : Levi a b K)).eventually (hm b)] with k hf ha hb
  constructor
  · rw [← Prod.eta k, deltaHalf_nu, nu_of_mem_maxK ha, nu_of_mem_maxK hb, one_mul]
  · intro r L S d
    have eq : act (d*k)⁻¹ ⁻¹' box r = act d⁻¹ ⁻¹' box r := by
      ext Y
      change ‖act (d*k)⁻¹ Y‖ ≤ r ↔ ‖act d⁻¹ Y‖ ≤ r
      rw [mul_inv_rev, act_mul, norm_act k⁻¹ ((maxK a K).inv_mem ha) ((maxK b K).inv_mem hb)]
    unfold trim
    rw [eq, map_mul]
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    dsimp only
    rw [← mul_assoc, ← ev_ρ, hf]

public lemma moment_range [Analysis] (hp : Generic ψ π) (hs : Generic ψ σ)
    (hc : Converges h ψ π σ) (f : lowerProdAt h π σ) :
    ∃ v, observe ψ π σ v = moment h ψ f := by
  choose v hv using trim_range h ψ f
  have inj := observe_injective hp hs
  let s := {k | ∀ r, (π.outer σ).ρ k (v r) = v r}
  have op : s ∈ 𝓝 (1 : Levi a b K) := by
    filter_upwards [trim_fixed (ψ := ψ) h f] with k hk
    intro r
    apply inj
    funext L S d
    have e : obs L S (d*k) (v r) = obs L S d (v r) := by
      change observe ψ π σ _ _ _ _ = observe ψ π σ _ _ _ _
      rw [hv, hk.2]
    rw [obs_mul, hk.1, one_smul] at e
    exact e
  have fd := (hp.adm.outer hs.adm).fixed op
  let R := ((π.outer σ).fixed s).map (observe ψ π σ)
  have cl := Submodule.closed_of_finiteDimensional R
  have mem : moment h ψ f ∈ R := cl.mem_of_tendsto (tendsto_trim h hc f)
    (Eventually.of_forall fun r => ⟨v r, fun _ e => e r, hv r⟩)
  obtain ⟨x,_,hx⟩ := mem
  exact ⟨x,hx⟩
end OAI.NumberTheory.Langlands.FiniteRS
