module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormComp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Completeness for conormal norms

Uniform Cauchy fields converge. Uniformity up to the boundary does
not require any assumption there; only local comparison of norms
in the interior, to invoke ordinary local completeness. Conormal
norm bounds then pass directly at each point via convergence on its
neighborhood.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace BlackHoleFormation.Kerr
open SmoothBranching SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter ι} {k : ℕ}

section completeness
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
  {f : ι → X → E} {z : X}

/-- Cauchy in jet norms, uniformly on a set. -/
structure JetCauchy (k : ℕ) (l : Filter ι) (f : ι → X → E) (s : Set X) : Prop where
  cd : ∀ᶠ i in l, ∀ z ∈ s, ContDiffAt ℝ k (f i) z
  dist : ∀ ε : ℝ, 0 < ε → ∀ᶠ ij in l ×ˢ l, ∀ z ∈ s,
    jnorm k (f ij.1 - f ij.2) z ≤ ε

namespace JetCauchy

theorem uniform (h : JetCauchy k l f s) : UniformCauchySeqOn f l s := by
  intro u hu
  obtain ⟨ε, he, hu⟩ := Metric.mem_uniformity_dist.mp hu
  refine (h.dist (ε/2) (half_pos he)).mono fun ij hij z hz => hu ?_
  rw [dist_eq_norm_sub]
  exact ((norm_le_jnorm ..).trans (hij z hz)).trans_lt (half_lt_self he)

protected theorem fderiv (h : JetCauchy (k+1) l f s) (hs : IsOpen s) :
    JetCauchy k l (fun i => fderiv ℝ (f i)) s := by
  refine ⟨h.cd.mono fun i hi z hz => (hi z hz).fderiv_right (by simp), fun ε he => ?_⟩
  filter_upwards [tendsto_fst.eventually h.cd, tendsto_snd.eventually h.cd,
    h.dist ε he] with ij hi hj hij
  intro z hz
  refine le_trans ?_ (jnorm_fderiv_le.trans (hij z hz))
  apply le_of_eq
  refine jnorm_congr ?_
  filter_upwards [hs.mem_nhds hz] with y hy
  exact (fderiv_sub ((hi y hy).differentiableAt (by simp))
    ((hj y hy).differentiableAt (by simp))).symm

theorem joint_cd (h : JetCauchy k l f s) (hs : IsOpen s) (hz : z ∈ s) :
    ∀ᶠ p in l ×ˢ 𝓝 z, ContDiffAt ℝ k (f p.1) p.2 :=
  ((tendsto_fst.eventually h.cd).and
    (tendsto_snd.eventually (eventually_mem_set.mpr (hs.mem_nhds hz)))).mono
      fun _ hp => hp.1 _ hp.2

variable [l.NeBot] [CompleteSpace E]

theorem tends_classical (h : JetCauchy k l f s) :
    TendstoUniformlyOn f (fun z => limUnder l (fun i => f i z)) l s :=
  h.uniform.tendstoUniformlyOn_of_tendsto fun _ hz => (h.uniform.cauchy_map hz).le_nhds_lim

theorem cont (h : JetCauchy k l f s) :
    ContinuousOn (fun z => limUnder l (fun i => f i z)) s :=
  h.tends_classical.continuousOn (h.cd.frequently.mono fun _ hi z hz =>
    (hi z hz).continuousAt.continuousWithinAt)

theorem joint (h : JetCauchy k l f s) (hs : IsOpen s) (hz : z ∈ s) :
    Tendsto (fun p => f p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (limUnder l (fun i => f i z))) := by
  have ht : TendstoUniformlyOn (fun p => f p.1) (fun y => limUnder l (fun i => f i y))
      (l ×ˢ 𝓝 z) s :=
    fun u hu => tendsto_fst.eventually (h.tends_classical u hu)
  exact ht.tendsto_comp (h.cont z hz) (by rw [hs.nhdsWithin_eq hz]; exact tendsto_snd)

theorem tends (h : JetCauchy k l f s) (hs : IsOpen s) :
    TendsCOn k l f (fun z => limUnder l (fun i => f i z)) s := by
  induction k generalizing E with
  | zero =>
    intro z hz
    rw [Nat.cast_zero]
    exact .zero (h.joint hs hz) ((h.joint_cd hs hz).mono fun _ p => p.continuousAt)
      ((eventually_mem_set.mpr (hs.mem_nhds hz)).mono fun y hy =>
        h.cont.continuousAt (hs.mem_nhds hy))
  | succ k ih =>
    -- As in SB Ascoli
    have hd := ih (h.fderiv hs)
    have hder (y : X) (hy : y ∈ s) :
        ∀ᶠ p in l ×ˢ 𝓝 y, HasFDerivAt (f p.1) (fderiv ℝ (f p.1) p.2) p.2 :=
      (h.joint_cd hs hy).mono fun _ p => (p.differentiableAt (by simp)).hasFDerivAt
    intro z hz
    rw [Nat.cast_add, Nat.cast_one]
    refine TendsCAt.succ_of_hasFDerivAt (h.joint hs hz) (hder z hz) ?_ (hd z hz)
    refine (eventually_mem_set.mpr (hs.mem_nhds hz)).mono fun y hy =>
      hasFDerivAt_of_tendstoUniformlyOnFilter
        (f' := fun i => fderiv ℝ (f i))
        (g' := fun y => limUnder l (fun i => fderiv ℝ (f i) y)) ?_ (hder y hy)
        ((eventually_mem_set.mpr (hs.mem_nhds hy)).mono fun _ hy' =>
          h.tends_classical.tendsto_at hy')
    rw [tendstoUniformlyOnFilter_iff_tendsto]
    exact (((hd y hy).contDiffAt.continuousAt.tendsto.comp tendsto_snd).prodMk_nhds
      (hd y hy).tendsto).mono_right (nhds_le_uniformity _)

end JetCauchy
end completeness

variable {f : ι → V 4 → E} {g : V 4 → E} {z : V 4} {y : ι → V 4} {α : ℝ}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.bnorm (h : TendsCAt k l f g z) (hz : x z < 2)
    (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun i => bnorm k (f i) (y i)) l (𝓝 (bnorm k g z)) := by
  have hr : TendsCAt k l (fun i => recenter (y i)) (recenter z) 0 :=
    ((tendsCAt_const hy).prodMk tendsCAt_id).post (contDiffAt_uncurry_recenter hz)
  have h' : TendsCAt k l f g (recenter z 0) := by rwa [recenter_zero]
  have hi : Tendsto (fun i => (i,(0 : BCoord))) l (l ×ˢ 𝓝 0) :=
    tendsto_id.prodMk tendsto_const_nhds
  have ht := ((hr.andThen h').tendsto_jnorm (k := k) le_rfl).comp hi
  exact ht

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.bnorm2 (h : TendsCAt (k+2) l f g z) (hz : x z ∈ Ioo 0 2)
    (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun i => bnorm2 k α (f i) (y i)) l (𝓝 (bnorm2 k α g z)) := by
  have h₁ := h.fderiv_right (m := k+1) (by rw [add_assoc]; rfl)
  have h₂ := h₁.fderiv_right le_rfl
  have hx : Tendsto (fun i => x (y i)) l (𝓝 (x z)) := (continuous_x.tendsto z).comp hy
  exact ((h.of_le le_self_add).bnorm hz.2 hy).max
    (((h₁.of_le le_self_add).bnorm hz.2 hy).max
      ((hx.rpow_const (Or.inl hz.1.ne')).mul (h₂.bnorm hz.2 hy)))

/-- Completeness in uniform conormal norms. -/
theorem exists_limit_of_bnorm2_cauchy [l.NeBot] [CompleteSpace E]
    {s : Set (V 4)} (hs : IsOpen s) (hx : ∀ z ∈ s, x z ∈ Ioo 0 2)
    (hc : ∀ᶠ i in l, ∀ z ∈ s, ContDiffAt ℝ (k+2) (f i) z)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ ij in l ×ˢ l, ∀ z ∈ s,
      bnorm2 k α (f ij.1 - f ij.2) z ≤ ε) :
    ∃ g, TendsCOn (k+2) l f g s ∧ (∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ z ∈ s, bnorm2 k α (f i - g) z ≤ ε) := by
  let g z := limUnder l (fun i => f i z)
  have hg : TendsCOn (k+2) l f g s := by
    intro z hz
    obtain ⟨a, ha, ha'⟩ := exists_between (hx z hz).1
    obtain ⟨b, hb', hb⟩ := exists_between (hx z hz).2
    let t := s ∩ (x ⁻¹' Ioo a b)
    have ht : IsOpen t := hs.inter (isOpen_Ioo.preimage continuous_x)
    obtain ⟨C,hC,hbnd⟩ := exists_jnorm_le_bnorm2 (E := E) k α ha hb
    have hj : JetCauchy (k+2) l f t := by
      refine ⟨hc.mono fun i hi y hy => by simpa using hi y hy.1, fun ε he => ?_⟩
      filter_upwards [tendsto_fst.eventually hc, tendsto_snd.eventually hc,
        h (C⁻¹ * ε) (mul_pos (inv_pos.mpr hC) he)] with ij hi hj hij
      intro y hy
      exact (hbnd (Ioo_subset_Icc_self hy.2) ((hi y hy.1).sub (hj y hy.1))).trans
        ((le_inv_mul_iff₀ hC).mp (hij y hy.1))
    simpa using hj.tends ht z ⟨hz,ha',hb'⟩
  refine ⟨g,hg,fun ε he => ?_⟩
  filter_upwards [hc, (h ε he).curry] with i hi hij
  intro z hz
  have ht : TendsCAt (k+2) l (fun j => f i - f j) (f i - g) z :=
    (hi z hz).tendsCAt.sub (hg z hz)
  exact le_of_tendsto (ht.bnorm2 (hx z hz) tendsto_const_nhds)
    (hij.mono fun j hj => hj z hz)

end BlackHoleFormation.Kerr

end
end

end OAI.MathematicalPhysics.VacuumCollapse
