module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Barrier
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Slices
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Visible
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorOptic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Horizon area: comparison across cuts and conclusion
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section
open SmoothBranching

/-!
## Local generator field at a regular cut

By achronality a world-function restriction has a minimum. By Lagrange multipliers,
every generator through regular points must be normal. This identifies the direction
uniquely and gives a local smooth choice of velocity.
-/

section
namespace Physical.Area
open Set Filter
open scoped Matrix Topology ContDiff SmoothBranching.FastInstances

variable {M : Mfd 4} {g : Lor M} {U E : Set M} {x : M} {p : Tangent M}

public lemma Generator.base_mem (h : Generator g U E p) : p.base ∈ E := by
  simpa only [Lor.pos_zero] using (h.good 0 le_rfl).2

public lemma Horizon.gen (h : Horizon g U E) (hx : x ∈ E) :
    ∃ v, Generator g U E ⟨x, v⟩ := by
  obtain ⟨p, rfl, a, b, c, d⟩ := h.generators x hx
  exact ⟨p.vec, a, b, c, d⟩

lemma lagrange {F W : M → ℝ} (hf : CdAt M line 1 F x) (hw : CdAt M line 1 W x)
    (h : ∀ᶠ y in 𝓝 x, F y = F x → W x ≤ W y) :
    ∃ a b : ℝ, (a, b) ≠ 0 ∧ ∀ v, a * (jac M line F x *ᵥ v) 0 +
      b * (jac M line W x *ᵥ v) 0 = 0 := by
  let e := M.chart x
  have m : x ∈ e.source := M.mem x
  have he := e.symm.continuousAt (e.map_source m)
  have extr : IsLocalExtrOn (W ∘ e.symm)
      {y | (F ∘ e.symm) y = (F ∘ e.symm) (e x)} (e x) := by
    left
    simp only [IsMinFilter, Function.comp_apply, e.left_inv m]
    have t := he.tendsto
    rw [e.left_inv m] at t
    exact eventually_nhdsWithin_iff.mpr (t.eventually h)
  obtain ⟨a, b, n, d⟩ := extr.exists_multipliers_of_hasStrictFDerivAt_1d
    (((cdAt_iff_contDiffAt_chart line).mp hf x m).hasStrictFDerivAt (by decide))
    (((cdAt_iff_contDiffAt_chart line).mp hw x m).hasStrictFDerivAt (by decide))
  refine ⟨a, b, n, fun v => ?_⟩
  rw [jac_eq_fderiv_chart, jac_eq_fderiv_chart, linCL_symm_mulVec, linCL_symm_mulVec]
  exact DFunLike.congr_fun d v

lemma proportional [Lor.GeoAPI] [Lor.PathCalc] [Lor.NormalAPI]
    (rg : g.Regular 2 U) (hz : Horizon g U E)
    (hp : Generator g U E p) {F : M → ℝ} (hf : CdAt M line 1 F p.base)
    (lev : ∀ᶠ y in 𝓝 p.base, y ∈ E ↔ F y = 0) :
    ∃ a : ℝ, g.optRay F p.base = a • p.vec := by
  obtain ⟨O, hn, m, sub⟩ := rg.exists_normal (hz.subset hp.base_mem) univ_mem
  have su : O ⊆ U := sub.trans inter_subset_left
  obtain ⟨t, ht, l⟩ : ∃ t, 0 < t ∧ g.Lives O p t := by
    have o := hn.toRegular
    have ev := (o.isOpen_life p).eventually_mem (o.lives_zero m)
    exact ((eventually_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ))).and
      (ev.filter_mono nhdsWithin_le_nhds)).exists
  have e : g.pos O p t ∈ E := by
    rw [← l.pos_mono rg su]
    exact (hp.good t ht.le).2
  have van : g.world O p.base (g.pos O p t) = 0 := by
    have n := hp.null
    rw [Lor.world, hn.log_pos l, Lor.normSq, Tangent.smul_base, Tangent.smul_vec,
      bil_smul_left, bil_smul_right, show bil (g.mat _) p.vec p.vec = 0 from n]
    ring
  obtain ⟨a, b, ne, d⟩ := lagrange hf (hn.world_cdAt m l.pos_mem) (by
    filter_upwards [lev, hn.isOpen.eventually_mem m] with y hy my eq
    have ey := hy.mpr (eq.trans (lev.self_of_nhds.mp hp.base_mem))
    exact van.le.trans (world_nonneg hn my l.pos_mem
      (fun c => hz.achronal _ ey _ e (c.mono su))
      (fun c => hz.achronal _ e _ ey (c.mono su))))
  have eq : a • g.optRay F p.base + (b * t) • p.vec = 0 := by
    apply ext_bil_left (hn.good _ m).det_ne
    intro u
    specialize d u
    rw [Lor.optRay_eq (hn.good _ m), hn.world_jac m l.pos_mem, hn.log_pos l,
      Tangent.smul_vec, bil_smul_left] at d
    rw [bil_add_left, bil_smul_left, bil_smul_left, bil_zero_left]
    linarith only [d]
  have na : a ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at eq
    have := (mul_eq_zero.mp ((smul_eq_zero.mp eq).resolve_right hp.ne)).resolve_right ht.ne'
    subst b
    exact ne rfl
  refine ⟨a⁻¹ * -(b * t), ?_⟩
  rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left eq, inv_smul_smul₀ na]

lemma scalar_ev (rg : g.Regular ∞ U) (m : x ∈ U) {F : M → ℝ}
    (h : CdAt M line 4 F x) : ∀ᶠ y in 𝓝 x, CdAt M line 4 F y := by
  have c := (cdAt_iff_contDiffAt_chart line).mp h x (M.mem x)
  let e := M.chart x
  filter_upwards [rg.isOpen.eventually_mem m, e.open_source.eventually_mem (M.mem x),
    (e.continuousAt (M.mem x)).eventually (c.eventually (by decide))] with y my hy cy
  have cf : CdAt (flat 4) line 4 (F ∘ e.symm) (e y) := by
    rw [cdAt_iff_contDiffAt]
    exact cy
  refine (cf.comp y (cdAt_chart ((rg.regAt my).of_le (by decide)) hy)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.eventually_mem hy] with z hz
  exact congrArg F (e.left_inv hz).symm

lemma Generator.smul [Lor.GeoAPI] (h : Generator g U E p)
    (rg : g.Regular 2 U) {a : ℝ} (ha : 0 < a) : Generator g U E (a • p) where
  causal := Cone.causal.smul h.causal ha.le
  ne := smul_ne_zero ha.ne' h.ne
  null := by
    have n := h.null
    unfold Lor.normSq at *
    rw [Tangent.smul_base, Tangent.smul_vec, bil_smul_left, bil_smul_right, n]
    ring
  good t ht := by
    obtain ⟨l, m⟩ := h.good (a * t) (mul_nonneg ha.le ht)
    refine ⟨rg.lives_smul.mpr l, ?_⟩
    rw [Lor.pos, l.flow_smul rg, Tangent.smul_base]
    exact m

public lemma exists_family [Lor.GeoAPI] [Lor.PathCalc] [Lor.NormalAPI]
    (hv : g.Vacuum ∞ U) (hz : Horizon g U E)
    {f : V 2 → Tangent M} {q : V 2}
    (hf : ∀ᶠ y in 𝓝 q, Generator g U E (f y) ∧
      CdAt (flat 2) M 3 (Tangent.base ∘ f) y)
    (hl : Level E (f q).base) :
    ∃ k, Family g U E k q ∧ k q = f q ∧
      ∀ᶠ y in 𝓝 q, ∃ a : ℝ, 0 < a ∧ k y = a • f y := by
  let c := Tangent.base ∘ f
  obtain ⟨gq, cq⟩ := hf.self_of_nhds
  obtain ⟨F, cd, j, eq⟩ := hl
  have rg := hv.toRegular
  have r₂ : g.Regular 2 U := rg.of_le (by decide)
  have m : c q ∈ U := hz.subset gq.base_mem
  have good := rg.good (f q).base m
  obtain ⟨a, h₀⟩ := proportional r₂ hz gq (cd.of_le (by decide)) eq
  have na : a ≠ 0 := by
    rintro rfl
    apply j
    rw [zero_smul] at h₀
    refine mat_ext_mulVec fun w => ?_
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [Lor.optRay_eq good, h₀, bil_zero_left, Matrix.zero_mulVec, neg_zero]
    rfl
  let k (y : V 2) : Tangent M := ⟨c y, a⁻¹ • g.optRay F (c y)⟩
  have center : k q = f q := by
    dsimp only [k, c, Function.comp_apply]
    rw [h₀, inv_smul_smul₀ na]
  have ev : ∀ᶠ y in 𝓝 q, CdAt M line 4 F (c y) :=
    cq.continuousAt.eventually (scalar_ev rg m cd)
  have smooth : ∀ᶠ y in 𝓝 q, CdAt (flat 2) (M.TM rg.reg₂) 3 k y := by
    filter_upwards [ev, hf] with y hy h
    have r₃ : g.Regular 3 U := rg.of_le (by decide)
    have v := (r₃.optRay_cd (hz.subset h.1.base_mem) hy).comp (M := flat 2) y h.2
    exact CdAt.tangentSMul (r := fun _ => a⁻¹) cdAt_const v
  have future : ∀ᶠ y in 𝓝 q, ¬g.IsCausal (-k y) := by
    have bad : ¬g.IsCausal (-f q) := by
      intro ca
      have : (0 : ℝ) ≤ -1 := good.nonneg_of_causal_smul gq.causal gq.ne (by
        rw [neg_one_smul]; exact ca)
      linarith
    have o := rg.toGoodOn.isOpen_not_causal rg.isOpen
    have t := smooth.self_of_nhds.tangentNeg.continuousAt
    filter_upwards [t.eventually (o.eventually_mem (by dsimp only; rw [center]; exact ⟨m, bad⟩))]
      with y hy
    exact hy.2
  have rel : ∀ᶠ y in 𝓝 q, ∃ b : ℝ, 0 < b ∧ k y = b • f y := by
    filter_upwards [future, ev, hf, cq.continuousAt.eventually eq.eventually_nhds]
      with y hy cd' h eq'
    obtain ⟨r, hr⟩ := proportional r₂ hz h.1 (cd'.of_le (by decide)) eq'
    have e : k y = (a⁻¹ * r) • f y := by
      dsimp only [k, c, Function.comp_apply]
      rw [hr, mul_smul]
      rfl
    refine ⟨_, ?_, e⟩
    by_contra! hn
    apply hy
    rw [e]
    exact show g.causal (c y) (-((a⁻¹ * r) • (f y).vec)) from by
      rw [← neg_smul]
      exact Cone.causal.smul h.1.causal (neg_nonneg.mpr hn)
  have lev : F ∘ c =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [hf, cq.continuousAt.eventually eq] with y h hy
    exact hy.mp h.1.base_mem
  refine ⟨k, ?_, center, rel⟩
  filter_upwards [ev, hf, smooth, rel, lev.eventually_nhds] with y cd' h sk eq' lev'
  refine ⟨hv, ?_, sk, ?_⟩
  · obtain ⟨b, p, e⟩ := eq'
    exact e.symm ▸ h.1.smul r₂ p
  · intro v
    change bil (g.mat (c y)) (a⁻¹ • g.optRay F (c y)) (jac (flat 2) M c y *ᵥ v) = 0
    rw [bil_smul_left]
    apply mul_eq_zero_of_right
    rw [← neg_eq_zero, ← Lor.optRay_eq (rg.good (c y) (hz.subset h.1.base_mem)),
        Matrix.mulVec_mulVec,
        ← jac_comp (M := flat 2) (f := c) y (cd'.of_le (by decide)) (h.2.of_le (by decide)),
        jac_congr (show F ∘ c =ᶠ[𝓝 y] fun _ => 0 from lev'), jac_const, Matrix.zero_mulVec]
    rfl

end Physical.Area
end

/-!
## Tracking generators to a slice

Geodesic hit map exists, independently of what happens to the past of the cut.
Its restriction covering the horizon can be nonsmooth as a domain. We prove
density inequalities at the relevant points, with the maps themselves regular.
-/

section
namespace Physical.Area
open Set Filter
open scoped Matrix Topology ContDiff SmoothBranching.FastInstances

variable {M : Mfd 4} {g : Lor M} {U E S : Set M} {D : Set (sph 2)} {c : sph 2 → M}

-- As in SB Arc.implicit

lemma implicit {F : V 2 × ℝ → ℝ} {x : V 2} {t d : ℝ}
    (hc : ContDiffAt ℝ 1 F (x, t)) (hd : HasDerivAt (fun s => F (x, s)) d t) (hn : d ≠ 0) :
    ∃ r, CdAt (flat 2) line 1 r x ∧ r x = t ∧ ∀ᶠ y in 𝓝 x, F (y, r y) = F (x, t) := by
  have hi : ((fderiv ℝ F (x, t)).comp (ContinuousLinearMap.inr ℝ (V 2) ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hn),
      ContinuousLinearMap.ext_ring ?_⟩
    change 1 * d = _
    rw [one_mul]
    exact hd.unique ((hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const _ x).prodMk (hasDerivAt_id' _)))
  refine ⟨_, ?_, hc.implicitFunction_apply_self one_ne_zero hi,
    hc.eventually_apply_implicitFunction one_ne_zero hi⟩
  rw [cdAt_iff_contDiffAt]
  exact hc.contDiffAt_implicitFunction one_ne_zero hi

section
variable [Lor.GeoAPI] {f : V 2 → Tangent M}

lemma Live.local_hit {x : V 2} {t : ℝ} (h : Live g U E f (t, x))
    (hs : Slice g U S) (hm : spray g U f (t, x) ∈ S) :
    ∃ τ, CdAt (flat 2) line 1 τ x ∧ τ x = t ∧
      ∀ᶠ y in 𝓝 x, Live g U E f (τ y, y) ∧ spray g U f (τ y, y) ∈ S := by
  obtain ⟨F, -, tp, eq⟩ := hs.regular _ hm
  have c : ContDiffAt ℝ 1 ((F ∘ spray g U f) ∘ Prod.swap) (x, t) := by
    have d := tp.cdAt.comp (M := Optical.domain) (t, x) (h.cd.of_le (by decide))
    rw [cdAt_iff_contDiffAt] at d
    exact d.comp (x, t) (contDiffAt_snd.prodMk contDiffAt_fst)
  have v := h.lives.hasVelAt_pos h.rg
  obtain ⟨τ, ct, e, ev⟩ := implicit c
    (hasVelAt_line_iff.mp ((tp.cdAt.hasJacAt le_rfl).comp_hasVelAt t v))
    (tp.pos _ (h.lives.isCausal h.rg h.gen.causal)
      (h.lives.flow_vec_ne_zero h.rg h.gen.ne)).ne'
  subst t
  have t := ct.continuousAt.prodMk_nhds tendsto_id
  refine ⟨τ, ct, rfl, ?_⟩
  filter_upwards [ev, t.eventually h.ev,
    t.eventually (h.cd.continuousAt.eventually eq)] with y hy m eq'
  exact ⟨m, eq'.mpr (hy.trans (eq.self_of_nhds.mp hm))⟩

variable [ConnectAPI] [VariationAPI]

lemma Live.chart_density {τ : V 2 → ℝ} {a : sph 2} {p : sph 2 → M}
    (h : Live g U E f (τ ((sph 2).chart a a), (sph 2).chart a a))
    (ct : CdAt (flat 2) line 1 τ ((sph 2).chart a a))
    (hp : p ∘ ((sph 2).chart a).symm =ᶠ[𝓝 ((sph 2).chart a a)]
      fun y => spray g U f (τ y, y)) :
    CdAt (sph 2) M 1 p a ∧ densitySq g p a =
      (Optical.gram g (spray g U f) (τ ((sph 2).chart a a), (sph 2).chart a a)).det := by
  let e := (sph 2).chart a
  let Q y := spray g U f (τ y, y)
  have cq : CdAt (flat 2) M 1 Q (e a) :=
    (h.cd.of_le (show 1 ≤ _ by decide)).comp (M := flat 2) (N := Optical.domain)
      (f := fun y => (τ y, y)) (e a)
      (ct.prodMk (reg_linear (flat 2) (e a)))
  have m : a ∈ e.source := (sph 2).mem a
  have d := cdAt_chart (sph.reg 2 1 a) m
  have eq : p =ᶠ[𝓝 a] Q ∘ e := by
    filter_upwards [e.open_source.eventually_mem m, d.continuousAt.eventually hp] with b mb hb
    exact (congrArg p (e.left_inv mb).symm).trans hb
  refine ⟨(cq.comp a d).congr_of_eventuallyEq eq, ?_⟩
  rw [densitySq, eq.eq_of_nhds, jac_congr eq, jac_comp a cq d,
    jac_chart, Matrix.mul_one, ← h.graph ct]
  rfl
end

variable [Lor.GeoAPI] [Lor.NormalAPI]

lemma Generator.earlier {p : Tangent M} (h : Generator g U E p)
    (rg : g.Regular 2 U) (hz : Horizon g U E)
    {x : M} (hx : x ∈ E) (hc : g.Causal U x p.base) :
    ∃ t ≤ 0, g.Lives U p t ∧ g.pos U p t = x := by
  by_cases e : x = p.base
  · exact ⟨0, le_rfl, (h.good 0 le_rfl).1, (g.pos_zero ..).trans e.symm⟩
  obtain ⟨v, n, c, -, l, m⟩ := rg.exists_null hc (hz.achronal _ hx _ h.base_mem) e
  obtain ⟨l', m'⟩ := h.good 1 zero_le_one
  have same := rg.no_corner one_pos one_pos (p := ⟨x, v⟩) c h.causal l l' m
    (hz.achronal _ hx _ m')
  obtain ⟨a, ha, e⟩ := same.exists_pos_right (l.flow_vec_ne_zero rg n) h.ne
  have eq : g.flow U ⟨x, v⟩ 1 = a • p := Tangent.ext m e
  have b := l.back rg
  have f := l.flow_back rg
  rw [eq] at b f
  have b' := rg.lives_smul.mp b
  rw [b'.flow_smul rg] at f
  exact ⟨_, by linarith, b', congrArg Tangent.base f⟩

public lemma Horizon.comparable [Lor.PathCalc] (hz : Horizon g U E) (rg : g.Regular 2 U)
    {x y z : M} (hx : x ∈ E) (hy : y ∈ E) (m : z ∈ E)
    (xz : g.Causal U x z) (yz : g.Causal U y z) : g.Causal U x y ∨ g.Causal U y x := by
  obtain ⟨v, h⟩ := hz.gen m
  obtain ⟨a, -, la, rfl⟩ := h.earlier rg hz hx xz
  obtain ⟨b, -, lb, rfl⟩ := h.earlier rg hz hy yz
  exact (le_total a b).imp (rg.causal_pos h.causal la lb) (rg.causal_pos h.causal lb la)

variable [Lor.PathTheory] [Lor.PushAPI] [Lor.LimitAPI]
  [ConnectAPI] [VariationAPI] [CurvatureAPI]

public structure Track (g : Lor M) (U E S : Set M) (c p : sph 2 → M) (a : sph 2) : Prop where
  mem : p a ∈ S
  cd : CdAt (sph 2) M 1 p a
  past (x) : x ∈ S ∩ E → g.Causal U x (c a) →
    p a = x ∧ densitySq g p a ≤ densitySq g c a
  future : c a ∈ g.past U S →
    p a ∈ E ∧ g.Causal U (c a) (p a) ∧ densitySq g c a ≤ densitySq g p a

def Reaches (g : Lor M) (U : Set M) (p : Tangent M) (x : M) : Prop :=
  ∃ t, g.Lives U p t ∧ g.pos U p t = x

lemma track (hc : Cut g U E D c) (hv : g.Vacuum ∞ U)
    (hz : Horizon g U E) (hs : Slice g U S)
    {p : sph 2 → M} {v : sph 2 → V 4}
    (hp : ∀ a ∈ D, Generator g U E ⟨c a, v a⟩ ∧ p a ∈ S ∧
      Reaches g U ⟨c a, v a⟩ (p a)) {a} (ha : a ∈ D) :
    Track g U E S c p a := by
  let e := ((sph 2).chart a).symm
  let x := e.symm a
  let f (y : V 2) : Tangent M := ⟨c (e y), v (e y)⟩
  have m := (sph 2).mem a
  have mx : x ∈ e.source := e.map_target m
  have ex : e x = a := e.right_inv m
  have ev : ∀ᶠ y in 𝓝 x, e y ∈ D :=
    (e.continuousAt mx).eventually (hc.domain.eventually_mem (by rwa [ex]))
  have hf : ∀ᶠ y in 𝓝 x, Generator g U E (f y) ∧ CdAt (flat 2) M 3 (Tangent.base ∘ f) y := by
    filter_upwards [ev, e.open_source.eventually_mem mx] with y hy my
    refine ⟨(hp _ hy).1, (hc.cd _ hy).comp (M := flat 2) y (f := e) ?_⟩
    have d := cdAt_chart_symm (sph.reg 2 3 (e y)) (e.map_source my)
    rwa [show (sph 2).chart a (e y) = y from e.left_inv my] at d
  obtain ⟨k, hk, -, eq⟩ := exists_family hv hz hf (hc.level _ ev.self_of_nhds)
  have base : c ∘ e =ᶠ[𝓝 x] fun y => spray g U k (0, y) := by
    filter_upwards [eq] with y hy
    obtain ⟨r, -, h⟩ := hy
    rw [spray_zero, h]; rfl
  have b : c a = (k x).base := (congrArg c ex.symm).trans
    (base.eq_of_nhds.trans (spray_zero ..))
  let d t := (Optical.gram g (spray g U k) (t, x)).det
  have d₀ : densitySq g c a = d 0 :=
    (hk.zero.chart_density (τ := fun _ => 0) cdAt_const base).2
  have pos : 0 < d 0 := d₀ ▸ hc.pos a ha
  have gen := hk.fan.gen
  have gh := hs.cauchy.gh hk.rg.toGoodOn hk.rg.isOpen
  have hit (t) (l : g.Lives U (k x) t) (ht : spray g U k (t, x) ∈ S) :
      p a = spray g U k (t, x) ∧ CdAt (sph 2) M 1 p a ∧ densitySq g p a = d t := by
    have h : Live g U E k (t, x) := ⟨hk, l⟩
    obtain ⟨τ, ct, rfl, ev'⟩ := h.local_hit hs ht
    have ep : p ∘ e =ᶠ[𝓝 x] fun y => spray g U k (τ y, y) := by
      filter_upwards [ev, eq, ev'] with y my ey hy
      obtain ⟨r, -, er⟩ := ey
      have ly : g.Lives U (k y) (τ y) := hy.1.lives
      have my' : g.pos U (k y) (τ y) ∈ S := hy.2
      change p (e y) = g.pos U (k y) (τ y)
      rw [er] at ly my' ⊢
      have ly' := hk.rg.lives_smul.mp ly
      rw [Lor.pos, ly'.flow_smul hk.rg, Tangent.smul_base] at my' ⊢
      obtain ⟨g', p', s, ls, es⟩ := hp _ my
      rw [← es] at p' ⊢
      have ac := hs.cauchy.acausal
      rcases le_total s (r * τ y) with h | h
      · exact ac.eq p' my' (hk.rg.causal_pos g'.causal ls ly' h)
      · exact (ac.eq my' p' (hk.rg.causal_pos g'.causal ly' ls h)).symm
    exact ⟨(congrArg p ex.symm).trans ep.eq_of_nhds, h.chart_density ct ep⟩
  refine ⟨(hp a ha).2.1, ?_, ?_, ?_⟩
  · obtain ⟨t, l, ht⟩ := hs.cauchy.exists_pos_mem hk.rg (hz.subset gen.base_mem) gen.causal gen.ne
    exact (hit t l ht).2.1
  · rw [b, d₀]
    intro y my hy
    obtain ⟨t, ht, l, rfl⟩ := gen.earlier hk.rg hz my.2 hy
    have h := hit t l my.1
    rw [h.2.2]
    have seg : Segment g U E k x t := ⟨gh, hz, ⟨hk, l⟩, my.2, ht⟩
    exact ⟨h.1, seg.compare pos ht⟩
  · rw [b, d₀]
    intro h
    obtain ⟨t, ht, l, mt⟩ := hs.cauchy.exists_pos_mem_of_past hk.rg h gen.causal gen.ne
    have h := hit t l mt
    rw [h.1, h.2.2]
    have seg : Segment g U E k x 0 := ⟨gh, hz, hk.zero, (gen.good 0 le_rfl).2, le_rfl⟩
    have c := hk.rg.causal_pos gen.causal l.zero l ht
    rw [Lor.pos_zero] at c
    exact ⟨(gen.good t ht).2, c, seg.compare pos ht⟩

public lemma Cut.track (hc : Cut g U E D c) (hv : g.Vacuum ∞ U)
    (hz : Horizon g U E) (hs : Slice g U S) :
    ∃ p, ∀ a ∈ D, Track g U E S c p a := by
  have h (a : sph 2) : ∃ v y, a ∈ D → Generator g U E ⟨c a, v⟩ ∧ y ∈ S ∧
      Reaches g U ⟨c a, v⟩ y := by
    by_cases ha : a ∈ D
    · obtain ⟨v, h⟩ := hz.gen (hc.mem ha)
      obtain ⟨t, l, m⟩ := hs.cauchy.exists_pos_mem (hv.toRegular.of_le (by decide))
        (hz.subset h.base_mem) h.causal h.ne
      exact ⟨v, _, fun _ => ⟨h, m, t, l, rfl⟩⟩
    · exact ⟨0, c a, fun e => (ha e).elim⟩
  choose v p hp using h
  exact ⟨p, fun _ => Area.track hc hv hz hs hp⟩

end Physical.Area
end

/-!
## Horizon area: conclusion
-/

section
namespace Physical.Area
open Set Filter
open scoped Matrix Topology ContDiff

variable [Lor.GeoAPI] [Lor.NormalAPI] [Lor.PathTheory] [Lor.PushAPI] [Lor.LimitAPI]
  [ConnectAPI] [VariationAPI] [CurvatureAPI]

variable {M : Mfd 4} {g : Lor M} {U E S : Set M} {k : sph 2 → Mat 2 2}

public theorem end_area (hv : g.Vacuum ∞ U) (h : g.Cauchy U S)
    (hz : Horizon g U E) (late : Late g U E k) : EndArea g U E k where
  upper S hs ε hε := by
    obtain ⟨D, c, hc, -, cap, dens⟩ := late _ inter_subset_right (hz.compact S hs) ε hε
    obtain ⟨p, hp⟩ := hc.track hv hz hs
    refine ⟨D, p, hc.domain, fun a ha => (hp a ha).mem, fun a ha => (hp a ha).cd, ?_⟩
    intro x hx
    obtain ⟨_, ⟨a, ha, rfl⟩, ca⟩ := cap hx
    obtain ⟨e, d⟩ := (hp a ha).past x hx ca
    exact ⟨a, ⟨ha, d.trans (by linarith only [(abs_le.mp (dens a ha)).2])⟩, e⟩
  lower ε hε := by
    obtain ⟨D, c, hc, sing, -, dens⟩ := late _ (empty_subset _) isCompact_empty ε hε
    refine ⟨D, sing, ?_⟩
    intro K sub comp
    obtain ⟨S, hs, cp⟩ := cofinal hv.toRegular h (c '' K)
      ((image_mono sub).trans (hc.mem.image_subset.trans hz.subset))
      (comp.image_of_continuousOn
        (fun a ha => (hc.cd a (sub ha)).continuousAt.continuousWithinAt))
    obtain ⟨p, hp⟩ := hc.track hv hz hs
    have past (a) (ha : a ∈ K) : c a ∈ g.past U S := by
      obtain ⟨y, hy, ca⟩ := cp (mem_image_of_mem c ha)
      exact ⟨y, hy, ca.causal hv.toRegular.toGoodOn⟩
    have f (a) (ha : a ∈ K) := (hp a (sub ha)).future (past a ha)
    refine ⟨S, hs, p, ?_, fun a ha => (f a ha).1, ?_⟩
    · intro a ha b hb e
      have comp := hz.comparable (hv.toRegular.of_le (by decide))
        (hc.mem (sub ha)) (hc.mem (sub hb)) (f a ha).1
        (f a ha).2.1 (e.symm ▸ (f b hb).2.1)
      exact comp.elim (hc.separated _ (sub ha) _ (sub hb))
        (fun c => (hc.separated _ (sub hb) _ (sub ha) c).symm)
    · intro a ha
      refine ⟨(hp a (sub ha)).cd, (hc.domain.eventually_mem (sub ha)).mono
        (fun y hy => (hp y hy).mem), le_trans ?_ (f a ha).2.2⟩
      linarith only [(abs_le.mp (dens a (sub ha))).1]

public theorem makeAPI : API where
  cofinal := cofinal
  visible := visible
  small := small
  area := end_area

end Physical.Area
end

public section
namespace Assembly.Main
open Physical.Area
attribute [scoped instance] makeAPI Optical.makeAPI
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
