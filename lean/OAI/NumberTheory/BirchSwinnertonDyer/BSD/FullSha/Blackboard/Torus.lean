module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Gap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpAnalytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Space
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Translate
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Projective gap and torus coordinates are bi-Lipschitz
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

set_option autoImplicit false

namespace Blackboard
open Common CategoryTheory Filter Topology Asymptotics
open scoped Common.Analytic

/-! ## Infinitesimal chart control -/

open Sch Common.Arch

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def line (v : E) : Sch.analyticRing ℂ (0:E) →+* curves ℂ :=
  (RingHom.pi (fun t : ℝ => analyticEval 0 (t • v))).codRestrict _ (by
    intro f
    change DifferentiableAt ℝ (fun t : ℝ => f.val (t • v)) 0
    have hf : AnalyticAt ℂ f.val ((0:ℝ) • v) := by
      rw [zero_smul]
      exact f.property
    exact (hf.differentiableAt.restrictScalars ℝ).comp (f := fun t : ℝ => t • v) _ (by fun_prop))

private def jet (v : E) := (curvesJet ℂ).comp (line v)


private lemma jet_base (v : E) :
    (jet v).comp (analyticBase (.id ℂ) (0:E)) = algebraMap ℂ (DualNumber ℂ) :=
  curvesJet_const ℂ

private lemma jet_fst (v : E) (f : analyticRing ℂ (0:E)) :
    (jet v f).fst = f.val 0 := congrArg f.val (zero_smul ℝ v)

private lemma jet_snd {ι : Type} [Fintype ι] (f : ι → analyticRing ℂ (0:E))
    {L : E →L[ℂ] ι → ℂ} (h : HasFDerivAt (fun t i => (f i).val t) L 0)
    (v : E) (i : ι) :
    (jet v (f i)).snd = L v i := by
  have e : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  exact (hasDerivAt_pi.mp
    ((h.restrictScalars ℝ).comp_hasDerivAt_of_eq _ e (zero_smul ..).symm) i).deriv

end

variable {ι : Type} {G : GS ℂ} [G.IsAV]

private lemma jet_exp
    (p : G.space.pt (analyticBase (.id ℂ) (0:G.Lie)))
    (hp : G.space.analyticFamily (.id ℂ) 0 p =ᶠ[𝓝 0] G.exp)
    (v : G.Lie) :
    G.space.map _ (jet_base v) p = v.val := by
  let q := G.space.map (line v) (g := curvesConst ℂ) rfl p
  have hq : ∀ᶠ t in 𝓝 (0:ℝ), G.map (g := .id ℂ) (curvesEval ℂ t) rfl q =
      G.exp (t • v) := by
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => t • v) by fun_prop).tendsto 0
    filter_upwards [ht.eventually hp] with t ht'
    exact (G.space.map_map (line v) rfl (curvesEval ℂ t) rfl p).trans ht'
  let w : G.Lie := ⟨G.map _ (curvesJet_const ℂ) q, by
    rw [GS.map_map]
    have := hq.self_of_nhds
    rw [zero_smul,map_zero] at this
    exact this⟩
  have hw : G.HasVelocity (fun t : ℝ => G.exp (t • v)) w := ⟨q,hq,rfl⟩
  exact (G.space.map_map (line v) rfl _ (curvesJet_const ℂ) p).symm.trans
    (congrArg GS.Lie.val (hw.unique (G.isExp_exp v)))

variable (u : G.space ⟶ PS ℂ ι)

private lemma coord_jet
    (p : G.space.pt (analyticBase (.id ℂ) (0:G.Lie)))
    (hp : G.space.analyticFamily (.id ℂ) 0 p =ᶠ[𝓝 0] G.exp)
    (f : ι → analyticRing ℂ (0:G.Lie)) (hf : PS.Point.Coords (u.app _ p) f)
    (v : G.Lie) :
    PS.Point.Coords (u.app _ v.val) (fun i => jet v (f i)) := by
  rw [← jet_exp p hp v, u.naturality]
  exact hf.map (jet v)

omit [G.IsAV] in
private lemma coord_val
    (p : G.space.pt (analyticBase (.id ℂ) (0:G.Lie)))
    (hp : G.space.analyticFamily (.id ℂ) 0 p =ᶠ[𝓝 0] G.exp)
    (f : ι → analyticRing ℂ (0:G.Lie)) (hf : PS.Point.Coords (u.app _ p) f) :
    ∀ᶠ v in 𝓝 (0:G.Lie), PS.Point.Coords (u.app (.id ℂ) (G.exp v)) (fun i => (f i).val v) := by
  filter_upwards [hp] with v hv
  rw [← hv, ← analyticFamily_app]
  exact hf.map (analyticEval 0 v)

private lemma lift_plot :
    ∃ p : G.space.pt (analyticBase (.id ℂ) (0:G.Lie)),
      G.space.analyticFamily (.id ℂ) 0 p =ᶠ[𝓝 0] G.exp ∧
      ∃ i, PS.Point.InChart (u.app _ p) i := by
  obtain ⟨p,hp⟩ := G.analyticPtAt_exp 0
  obtain ⟨i,h⟩ := PS.Point.exists_inChart
    ((PS ℂ ι).analyticFamily (.id ℂ) 0 (u.app _ p) 0)
  obtain ⟨m,hm,k⟩ := (PS.incl ℂ i).analyticLift_open (u.app _ p)
    ((PS.range_incl ..).mpr h)
  refine ⟨G.space.map (analyticModify hm) rfl p, ?_, i, ?_⟩
  · filter_upwards [hm,hp] with v hv he
    rw [analyticFamily_modify,hv]
    exact he
  · rw [u.naturality]
    exact (PS.range_incl ..).mp k

variable [Fintype ι] [Mono u]

private lemma local_coord :
    ∃ (i : ι) (φ : G.Lie → ι → ℂ) (L : G.Lie →L[ℂ] ι → ℂ),
      HasStrictFDerivAt φ L 0 ∧ Function.Injective L ∧ (∀ v, φ v i = 1) ∧
      ∀ᶠ v in 𝓝 (0:G.Lie), PS.Point.Coords (u.app (.id ℂ) (G.exp v)) (φ v) := by
  obtain ⟨p,hp,i,h⟩ := lift_plot u
  let φ (v : G.Lie) (j : ι) := (h.normed j).val v
  have ha : AnalyticAt ℂ φ 0 :=
    (analyticAt_pi_iff (f := fun j => (h.normed j).val)).mpr fun j => (h.normed j).property
  refine ⟨i,φ,_,ha.hasStrictFDerivAt,?_,fun v => ?_,coord_val u p hp _ h.coords⟩
  · intro v w e
    have he : (fun j => jet v (h.normed j)) = (fun j => jet w (h.normed j)) := by
      funext j
      refine TrivSqZeroExt.ext ((jet_fst ..).trans (jet_fst ..).symm) ?_
      rw [jet_snd _ ha.differentiableAt.hasFDerivAt,
        jet_snd _ ha.differentiableAt.hasFDerivAt, e]
    apply GS.Lie.ext
    apply (Sch.mono_iff_app u).mp inferInstance
    exact (coord_jet u p hp _ h.coords v).unique
      (he.symm ▸ coord_jet u p hp _ h.coords w)
  · simp [φ]

local notation "Pt" G:max => GS.pt G (RingHom.id ℂ)

private lemma local_at (x : Pt G) :
    ∃ (i : ι) (φ : G.Lie → ι → ℂ) (L : G.Lie →L[ℂ] ι → ℂ),
      HasStrictFDerivAt φ L 0 ∧ Function.Injective L ∧ (∀ v, φ v i = 1) ∧
      ∀ᶠ v in 𝓝 (0:G.Lie), PS.Point.Coords (u.app (.id ℂ) (G.exp v + x)) (φ v) := by
  obtain ⟨i,φ,L,h,h',hi,he⟩ := local_coord (G.translate x ≫ u)
  refine ⟨i,φ,L,h,h',hi, ?_⟩
  filter_upwards [he] with v hv
  erw [Sch.comp_app, GS.translate_app, G.map_id x] at hv
  exact hv

private abbrev U (x : Pt G) := (u.app (.id ℂ) x : PS.Point ι ℂ)

private lemma gap_diag (x : Pt G) :
    (fun p : G.Lie × G.Lie => gap (U u (G.exp p.1 + x)) (U u (G.exp p.2 + x)))
      =Θ[𝓝 (0,0)] (fun p => p.1 - p.2) := by
  obtain ⟨i,φ,L,h,h',hi,he⟩ := local_at u x
  have hL : IsClosedEmbedding L := LinearMap.isClosedEmbedding_of_injective
    (f := L.toLinearMap) (LinearMap.ker_eq_bot.mpr h')
  refine .trans ?_ (h.isTheta_sub hL.isInducing)
  have hc := h.hasFDerivAt.continuousAt
  refine .trans ?_ (gapV_theta (hc.tendsto.comp continuousAt_fst)
    (hc.tendsto.comp continuousAt_snd) i (fun _ => hi _) (fun _ => hi _))
  apply IsTheta.of_norm_eventuallyEq_norm
  filter_upwards [continuousAt_fst.eventually he, continuousAt_snd.eventually he]
    with p hp hq
  exact congrArg _ (gap_eq hp hq)

private lemma gap_cont (x y : Pt G) :
    Tendsto (fun p : G.Lie × G.Lie => gap (U u (G.exp p.1 + x)) (U u (G.exp p.2 + y)))
      (𝓝 (0,0)) (𝓝 (gap (U u x) (U u y))) := by
  obtain ⟨_,φ,_,h,_,_,hx⟩ := local_at u x
  obtain ⟨_,ψ,_,g,_,_,hy⟩ := local_at u y
  have hx0 : (U u x).Coords (φ 0) := by simpa using hx.self_of_nhds
  have hy0 : (U u y).Coords (ψ 0) := by simpa using hy.self_of_nhds
  rw [gap_eq hx0 hy0]
  refine ((continuousAt_gapV (coords_nonzero hx0) (coords_nonzero hy0)).tendsto.comp
    ((h.hasFDerivAt.continuousAt.tendsto.comp (continuous_fst.tendsto
        ((0:G.Lie),(0:G.Lie)))).prodMk_nhds
      (g.hasFDerivAt.continuousAt.tendsto.comp (continuous_snd.tendsto
        ((0:G.Lie),(0:G.Lie)))))).congr' ?_
  filter_upwards [continuousAt_fst.eventually hx, continuousAt_snd.eventually hy]
    with p hp hq
  exact (gap_eq hp hq).symm

/-! ## Coordinates from the period lattice -/

local notation "T" => UnitAddCircle

variable {n : ℕ}

private lemma lattice_coords (hn : 2 * G.dim = n) :
    ∃ (L : G.Lie ≃L[ℝ] Fin n → ℝ) (χ : Pt G →+ (Fin n → T)),
      Function.Injective χ ∧ ∀ v i, χ (G.exp v) i = (L v i : T) := by
  have hd : Module.finrank ℤ G.lattice = n := by
    rw [G.finrank_lattice_av, Complex.finrank_real_complex, hn]
  let b := Module.finBasisOfFinrankEq ℤ G.lattice hd
  let b' := b.ofZLatticeBasis ℝ G.lattice
  let L := b'.equivFunL
  let f : G.Lie →+ (Fin n → T) :=
    { toFun := fun v i => L v i
      map_zero' := by ext1; simp
      map_add' := by intros; ext1; simp }
  have hk (v : G.Lie) : G.exp v = 0 ↔ f v = 0 := by
    rw [← G.mem_lattice, ← b.ofZLatticeBasis_span ℝ G.lattice,
      Module.Basis.mem_span_iff_repr_mem, funext_iff]
    refine forall_congr' fun i => ?_
    change b'.repr v i ∈ Set.range (algebraMap ℤ ℝ) ↔ ((b'.repr v i : ℝ) : T) = 0
    rw [AddCircle.coe_eq_zero_iff]; simp
  let χ := G.exp.liftOfSurjective G.surjective_exp_complex
    ⟨f,fun v => (hk v).mp⟩
  have h (v : G.Lie) : χ (G.exp v) = f v := by simp [χ]
  refine ⟨L, χ, (injective_iff_map_eq_zero χ).mpr ?_, fun v i => congrFun (h v) i⟩
  intro x
  obtain ⟨v,rfl⟩ := G.surjective_exp_complex x
  rw [h, hk]
  exact id

variable (L : G.Lie ≃L[ℝ] Fin n → ℝ) (χ : Pt G →+ (Fin n → T))
  (h : ∀ v i, χ (G.exp v) i = (L v i : T))

omit [G.IsAV] in
include h in
private lemma dist_diag (x : Pt G) :
    (fun p : G.Lie × G.Lie => dist (χ (G.exp p.1 + x)) (χ (G.exp p.2 + x)))
      =Θ[𝓝 (0,0)] (fun p => p.1 - p.2) := by
  refine .trans ?_ (L.hasStrictFDerivAt.isTheta_sub L.toHomeomorph.isInducing)
  have ht : Tendsto (fun p : G.Lie × G.Lie => ‖L (p.1 - p.2)‖)
      (𝓝 (0,0)) (𝓝 0) := by
    simpa using ((L.continuous.comp (continuous_fst.sub continuous_snd)).norm.tendsto (0,0))
  apply IsTheta.of_norm_eventuallyEq_norm
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ) < |1|/2)] with p hp
  rw [Real.norm_of_nonneg dist_nonneg, dist_eq_norm, ← map_sub, add_sub_add_right_eq_sub,
    ← map_sub, ← map_sub]
  have he (i : Fin n) : ‖χ (G.exp (p.1-p.2)) i‖₊ = ‖L (p.1-p.2) i‖₊ := by
    rw [h]
    exact NNReal.eq ((AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr
      ((norm_le_pi_norm _ i).trans hp))
  simp only [Pi.norm_def, he]

include h in
private lemma pair_theta (hi : Function.Injective χ) (x y : Pt G) :
    (fun p : G.Lie × G.Lie => gap (U u (G.exp p.1 + x)) (U u (G.exp p.2 + y)))
      =Θ[𝓝 (0,0)] (fun p => dist (χ (G.exp p.1 + x)) (χ (G.exp p.2 + y))) := by
  rcases eq_or_ne x y with rfl|hne
  · exact (gap_diag u x).trans (dist_diag L χ h x).symm
  have hc : Continuous fun v => χ (G.exp v) := by
    refine continuous_pi fun i => ?_
    simp_rw [h]
    exact QuotientAddGroup.continuous_mk.comp ((continuous_apply i).comp L.continuous)
  have ht : Tendsto (fun p : G.Lie × G.Lie =>
      dist (χ (G.exp p.1 + x)) (χ (G.exp p.2 + y)))
      (𝓝 (0,0)) (𝓝 (dist (χ x) (χ y))) := by
    simpa [Function.comp_def] using (((hc.comp continuous_fst).add
      (continuous_const (y := χ x))).dist ((hc.comp continuous_snd).add
      (continuous_const (y := χ y)))).tendsto (0,0)
  have hd := dist_ne_zero.mpr (hi.ne hne)
  have hg : 0 < gap (U u x) (U u y) :=
    gap_pos (((Sch.mono_iff_app u).mp inferInstance _).ne hne)
  apply IsTheta.symm
  exact isTheta_of_div_tendsto_nhds_ne_zero ((gap_cont u x y).div ht hd)
    (div_ne_zero hg.ne' hd)

include h in
private lemma theta_at (hi : Function.Injective χ) (p : Pt G × Pt G) :
    (fun q => gap (U u q.1) (U u q.2))
      =Θ[𝓝 p] (fun q => dist (χ q.1) (χ q.2)) := by
  let F (x : Pt G) (v : G.Lie) := G.exp v + x
  have hc (x) : Continuous (F x) := G.continuous_exp.add continuous_const
  have ho (x) : IsOpenMap (F x) :=
    (Homeomorph.addRight x).isOpenMap.comp G.isOpenMap_exp
  have he : Filter.map (Prod.map (F p.1) (F p.2)) (𝓝 (0,0)) = 𝓝 p := by
    rw [((ho _).prodMap (ho _)).map_nhds_eq ((hc _).prodMap (hc _)).continuousAt]
    simp [F]
  rw [← he, IsTheta, isBigO_map, isBigO_map]
  exact pair_theta u L χ h hi p.1 p.2

private lemma global_bound {X : Type} [TopologicalSpace X] [CompactSpace X]
    (f g : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hl : ∀ x, f =O[𝓝 x] g) :
    ∃ c : ℝ, ∀ x, f x ≤ c * g x := by
  let S (c : ℝ) := interior {x | f x ≤ c * g x}
  have hmono : Monotone S :=
    fun _ _ h => interior_mono (fun x e => le_trans e
      (mul_le_mul_of_nonneg_right h (hg x)))
  have cover : Set.univ ⊆ ⋃ c, S c := by
    intro x _
    obtain ⟨c,hc⟩ := isBigO_iff.mp (hl x)
    refine Set.mem_iUnion.mpr ⟨c,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hc] with y hy
    simpa [abs_of_nonneg, hf, hg] using hy
  obtain ⟨c,hc⟩ := isCompact_univ.elim_directed_cover S (fun _ => isOpen_interior)
    cover hmono.directed_le
  exact ⟨c,fun x => show x ∈ {x | f x ≤ c * g x} from interior_subset (hc (Set.mem_univ x))⟩

/-- Torus coordinates are bi-Lipschitz for the projective gap. -/
theorem torus_coords (hn : 2 * G.dim = n) :
    ∃ (χ : G.pt (.id ℂ) →+ (Fin n → UnitAddCircle)) (c : ℝ),
      Function.Injective χ ∧ 1 ≤ c ∧ ∀ x y,
        gap (u.app (.id ℂ) x) (u.app (.id ℂ) y) ≤ c * dist (χ x) (χ y) ∧
        dist (χ x) (χ y) ≤ c * gap (u.app (.id ℂ) x) (u.app (.id ℂ) y) := by
  obtain ⟨L,χ,hi,h⟩ := lattice_coords hn
  obtain ⟨a,ha⟩ := global_bound _ _ (fun _ => gap_nonneg ..) (fun _ => dist_nonneg)
    (fun p => (theta_at u L χ h hi p).1)
  obtain ⟨b,hb⟩ := global_bound _ _ (fun _ => dist_nonneg) (fun _ => gap_nonneg ..)
    (fun p => (theta_at u L χ h hi p).2)
  refine ⟨χ,max 1 (max a b),hi,le_max_left .., fun x y => ⟨?_,?_⟩⟩
  · exact (ha (x,y)).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_left ..)) dist_nonneg)
  · exact (hb (x,y)).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_right ..)) (gap_nonneg ..))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
