module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Prony.Gram
public import OAI.MathematicalPhysics.NewtonianGravity.Complex
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Orthogonal
import Mathlib.Analysis.Analytic.Uniqueness
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.NC.Implicit
import OAI.MathematicalPhysics.NewtonianGravity.NCBasic

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Prony

open Set Filter Metric Asymptotics NC Harmonic
open scoped RealInnerProductSpace Topology FastNormed

variable {p d : ℕ}

/-! ## Decoder and local prediction charts -/

def read (d : ℕ) (o : Labels p) (i : Fin p) (y : Data p) : Pack :=
  (Function.invFunOn (sample d) {x | x.Ordered o} y i).raw d

def shape (d : ℕ) (o : Labels p) (i : Fin p) (y : Data p) :=
  (read d o i y).normalize

def output (d : ℕ) (o : Labels p) (i : Fin p) (y : Data p) : Site d :=
  (shape d o i y).finish d (o.sign i)

public def decode (d : ℕ) (o : Labels p) (y : Data p) : Scene p d :=
  (fun i => (output d o i y).β, fun i => (output d o i y).X, fun i => (output d o i y).T)

/-- Quantitative conclusion for a decoder on an environment K. -/
public structure StableOn (o : Labels p) (K : Set (Scene p d)) (C c M : ℝ) : Prop where
  pos : 0 < c
  left : ∀ ⦃x⦄, x ∈ K → ∀ ⦃r⦄, r ∈ Set.Ioc 0 1 → x.Margin o C r →
    ∀ y ∈ Metric.ball x (c * r ^ 2), decode d o y.data = y
  bound : ∀ ⦃x⦄, x ∈ K → ∀ ⦃r⦄, r ∈ Set.Ioc 0 1 → x.Margin o C r →
    ABound (c * r ^ 2) (decode d o) x.data M
  /-- For perturbations, which need not come from actual scenes. There is no
  requirement to independently supply the margins or nearby scenes. -/
  nc : ∀ ⦃α : Type⦄ (ctx : NC.Ctx α) (r : α → ℝ),
    NC.Moderate ctx (fun i => (r i)⁻¹) →
    ∀ (y : α → Data p), NC.RunsR .nc ctx y →
      (∀ᶠ i in ctx.l, r i ∈ Set.Ioc 0 1 ∧
        ∃ x ∈ K, x.Margin o C (r i) ∧ dist (y i) x.data < c * (r i) ^ 2) →
      NC.RunsR .nc ctx (fun i => decode d o (y i))

variable {o : Labels p}

theorem data_of_order {x : Scene p d} (h : x.features.Ordered o) :
    x.data = sample d x.features :=
  x.data_eq_sample h.b

theorem read_eq {x : Scene p d} (h : x.features.Ordered o) (i : Fin p) :
    read d o i x.data = (x.site i).raw := by
  rw [data_of_order h, read, (Atoms.sample_inj d o).leftInvOn_invFunOn h]
  rfl

theorem ordered_event {ι : Type} {l : Filter ι} {f : ι → Atoms p} {x : Atoms p}
    (h : x.Ordered o)
    (hb : ∀ i, Tendsto (fun j => (f j).b i) l (𝓝 (x.b i)))
    (hw : ∀ i, Tendsto (fun j => (f j).w i) l (𝓝 (x.w i))) :
    ∀ᶠ j in l, (f j).Ordered o := by
  have hm : ∀ᶠ j in l, ∀ i i' : Fin p, i < i' →
      ‖(f j).b (o.perm i)‖ < ‖(f j).b (o.perm i')‖ := by
    simp only [eventually_all]
    exact fun _ _ lt => (hb _).norm.eventually_lt (hb _).norm (h.order lt)
  filter_upwards [hm, eventually_all.mpr fun i => (hb i).eventually_ne (h.b i),
    eventually_all.mpr fun i => (hw i).eventually_ne (h.w i)] with j mh b w
  exact ⟨fun _ _ => mh _ _, b, w⟩

open Atoms Features in
theorem nc_sample (d : ℕ) (x : Atoms p) :
    NCAt (sample d) x := by
  unfold sample s0 s1 s2 Atoms.w Atoms.b factor2 factor
    Features.w Features.b z a dStar
  nc
  split <;> nc

theorem nc_inverse (d : ℕ) {x : Atoms p} (h : x.Ordered o) :
    NCAt (Function.invFunOn (sample d) {z | z.Ordered o}) (sample d x) := by
  have hn := nc_sample d x
  have hb := Atoms.sample_bijective_derivative h.good
    hn.analyticAt.differentiableAt.hasFDerivAt
  have hi : (fderiv ℝ (sample d) x).IsInvertible :=
    ⟨(LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv, rfl⟩
  obtain ⟨g, hg, nc, right, -⟩ := hn.exists_inverse hi
  have t := nc.continuousAt.tendsto
  rw [hg] at t
  have ti := tendsto_pi_nhds.mp t
  apply nc.congr
  filter_upwards [right, ordered_event h (f := g)
    (fun i => (ti i).fst_nhds.fst_nhds) (fun i => (ti i).fst_nhds.snd_nhds)] with y eq mem
  have e := (Atoms.sample_inj d o).leftInvOn_invFunOn mem
  rw [eq] at e
  exact e.symm

open Features in
theorem nc_raw (d : ℕ) (x : Features) : NCAt (Features.raw d) x := by
  unfold raw b w a z dStar
  nc
  split <;> nc

theorem nc_read {x : Scene p d} (h : x.features.Ordered o) (i : Fin p) :
    NCAt (read d o i) x.data := by
  rw [data_of_order h]
  exact (nc_raw d _).comp ((nc_inverse d h).apply i)

open Pack in
theorem nc_finish (i : Fin p) {x : Pack} (h : x.Good d) :
    NCAt (fun y : Pack => y.finish d (o.sign i)) x := by
  have sign : NCConst (o.sign i) := by unfold Labels.sign; split <;> nc
  have n₁ : NCAt g₁ x := by unfold g₁ b; nc
  have core : NCAt (fun y : Pack => y.radius d) x ∧
      NCAt (fun y : Pack => y.heights d (o.sign i)) x := by
    unfold Good at h
    unfold radius heights
    split
    · rename_i hd
      rw [ite_eq_left hd] at h
      obtain ⟨hD, hT, hU⟩ := h
      have n₂ : NCAt g₂ x := by unfold g₂ c; nc
      have ncross : NCAt cross x := by unfold cross b c; nc
      have nD : NCAt disc x := by unfold disc; nc
      have nT : NCAt top x := by unfold top; nc; positivity
      have nU : NCAt u₂ x := by unfold u₂; nc; positivity
      unfold u₁₂
      constructor <;> nc <;> positivity
    · rename_i hd
      rw [ite_eq_right hd] at h
      constructor <;> nc <;> positivity
  obtain ⟨nr, nh⟩ := core
  unfold finish render b c k a w
  simp only [join_apply]
  nc

/-- Predictor conditional on staying in suitable neighborhoods
and controlling raw `k` before normalization. -/
theorem patch (o : Labels p) {K : Set (Scene p d)} (kc : IsCompact K)
    (kp : ∀ x ∈ K, Scene.Positive x) (ko : ∀ x ∈ K, (Scene.features x).Ordered o)
    {S : Fin p → Set Pack} (sc : ∀ i, IsCompact (S i)) (sg : ∀ i x, x ∈ S i → x.Good d) :
    ∃ U ∈ 𝓝ˢ (Scene.data '' K), ∃ V : Fin p → Set Pack, (∀ i, V i ∈ 𝓝ˢ (S i)) ∧
      ∀ {α : Type} (ctx : Ctx α) (r : α → ℝ), Moderate ctx (fun i => (r i)⁻¹) →
        ∀ y : α → Data p, RunsR .nc ctx y → ∀ b : Fin p → ℝ, (∀ i, 0 < b i) →
          (∀ᶠ j in ctx.l, 0 < r j ∧ y j ∈ U ∧
            ∀ i, shape d o i (y j) ∈ V i ∧ b i * r j ^ 2 ≤ (read d o i (y j)).k)
          → RunsR .nc ctx (fun j => decode d o (y j)) := by
  have data_c := kc.image_of_continuousOn fun x hx =>
    (Scene.analytic (kp x hx)).continuousAt.continuousWithinAt
  obtain ⟨U, hU, nU⟩ := NCAt.nc_compact (f := fun y i => read d o i y) data_c (by
    rintro _ ⟨x, hx, rfl⟩
    exact .pi (nc_read (ko x hx)))
  choose V hV nV using fun i =>
    NCAt.nc_compact (sc i) (fun x hx => nc_finish (o := o) i (sg i x hx))
  refine ⟨U, hU, V, hV, ?_⟩
  intro α ctx r hr y hy b hb h
  have guard := Guarded.of_inv (h.mono fun _ => And.left) hr
  have runs (i : Fin p) : RunsR .nc ctx (fun j => output d o i (y j)) := by
    apply (nV i).runsR _ (h.mono fun j hj => (hj.2.2 i).1)
    have read := (nU.runsR hy (h.mono fun _ hj => hj.2.1)).apply i
    unfold shape Pack.normalize Pack.k Pack.c
    nc
    apply ((Guarded.const (Real.sqrt_pos.mpr (hb i))).mul guard).mono
    filter_upwards [h] with j hj
    refine (Real.le_sqrt_of_sq_le ?_).trans (le_abs_self _)
    rw [mul_pow, Real.sq_sqrt (hb i).le]
    exact (hj.2.2 i).2
  unfold decode Site.β Site.X Site.T
  nc

public theorem calibration (D : Dim) :
    NCConst (Probe.ray D) ∧
    (∀ m ℓ, ℓ ≤ 2 → (ℓ = 2 → D.d = 3) →
      (Probe.ray D).readout m ℓ ≠ 0 ∧ NCConst ((Probe.ray D).readout m ℓ)) := by
  constructor
  · unfold Probe.ray Probe.point Probe.radius
    nc
  · intro m ℓ hℓ hd
    obtain ⟨z, hz, e⟩ := Probe.readout D m ℓ hℓ hd
    rw [e]
    exact ⟨Int.cast_ne_zero.mpr hz, by nc⟩

/-! ## Exact inversion locally -/

namespace Scene

variable {x : Scene p d}

theorem k_cont (hx : x.Positive) (i : Fin p) :
    ContinuousAt (fun y => (Scene.site y i).k) x := by
  unfold Site.k
  split
  · exact (smooth_transverse (hx.nz i)).continuousAt.norm.div
      (smooth_X i).continuous.continuousAt.norm
      (norm_ne_zero_iff.mpr (hx.nz i))
  · exact continuousAt_const

end Scene

theorem sign_sq (o : Labels p) (i : Fin p) : o.sign i ^ 2 = 1 := by
  unfold Labels.sign; split <;> norm_num

theorem transverse_ne {s : Site d} {b : ℝ} (h : 0 < b * height s.transverse) :
    s.transverse ≠ 0 := by
  intro hz
  rw [hz, map_zero, mul_zero] at h
  exact lt_irrefl _ h

theorem left_local (hd : d = 2 ∨ d = 3) {x : Scene p d} (hx : x.Positive)
    (ho : x.features.Ordered o)
    (ht : d = 3 → ∀ i, 0 < o.sign i * height (x.site i).transverse) :
    ∀ᶠ y in 𝓝 x, decode d o y.data = y := by
  have ord := ordered_event (f := Scene.features) ho
    (fun i => (Scene.smooth_node (hx.nz i)).continuousAt)
    (fun i => (Scene.smooth_weight (hx.nz i)).continuousAt.ofReal)
  have sgn : ∀ᶠ y in 𝓝 x, d = 3 → ∀ i, 0 < o.sign i * height (y.site i).transverse := by
    simp only [eventually_all]
    intro hd i
    exact (Scene.smooth_vertical (hx.nz i) o).continuousAt.eventually_const_lt (ht hd i)
  filter_upwards [ord, sgn] with y oy sy
  have he (i) : output d o i y.data = y.site i := by
    have hk := Site.k_pos (s := y.site i) (oy.b i) (fun hd => transverse_ne (sy hd i))
    rw [output, shape, read_eq oy]
    exact Site.finish hd (oy.b i) hk (sign_sq ..) (fun hd => sy hd i)
  simp only [decode, he]
  rfl

/-! ## Compacta controlling regular charts -/

structure Regime (p d : ℕ) where
  hd : d = 2 ∨ d = 3
  o : Labels p
  K : Set (Scene p d)
  kc : IsCompact K
  kp : ∀ x ∈ K, Scene.Positive x
  C : ℝ
  pos : 0 < C

namespace Regime

variable (e : Regime p d)

structure Index where
  x : Scene p d
  mem : x ∈ e.K
  r : ℝ
  hr : r ∈ Ioc (0 : ℝ) 1
  margin : x.Margin e.o e.C r

def base : Set (Scene p d) := closure (range (Index.x (e := e)))

theorem base_sub : e.base ⊆ e.K :=
  closure_minimal (range_subset_iff.mpr Index.mem) e.kc.isClosed

theorem base_c : IsCompact e.base := e.kc.of_isClosed_subset isClosed_closure e.base_sub

theorem base_p : ∀ x ∈ e.base, Scene.Positive x := fun _ h => e.kp _ (e.base_sub h)

theorem base_o : ∀ x ∈ e.base, (Scene.features x).Ordered e.o := by
  have hc (i) : ContinuousOn (fun x => ‖Scene.node x i‖) e.base :=
    fun x hx => (Scene.smooth_node ((e.base_p x hx).nz i)).continuousAt.norm.continuousWithinAt
  intro x hx
  refine ⟨fun i j lt => sub_pos.mp ?_, fun i => norm_pos_iff.mp ?_, (e.base_p x hx).weight_ne⟩
  · exact (inv_pos.mpr e.pos).trans_le (le_on_closure
      (by rintro _ ⟨z, rfl⟩; exact z.margin.gap i j lt)
      continuousOn_const ((hc (e.o.perm j)).sub (hc (e.o.perm i))) hx)
  · exact (inv_pos.mpr e.pos).trans_le (le_on_closure
      (by rintro _ ⟨z, rfl⟩; exact z.margin.node i) continuousOn_const (hc i) hx)

namespace Index

variable {e} (z : e.Index)

theorem baseMem : z.x ∈ e.base := subset_closure (mem_range_self _)

theorem positive : z.x.Positive := e.kp _ z.mem
theorem order : z.x.features.Ordered e.o := e.base_o _ z.baseMem

theorem vert (h : d = 3) (i : Fin p) :
    0 < e.o.sign i * height (z.x.site i).transverse :=
  z.hr.1.trans_le (z.margin.vertical h i)

abbrev s (i : Fin p) := z.x.site i
abbrev y := z.x.data
abbrev ρ := z.r ^ 2

variable (i : Fin p)

theorem nz : (z.s i).node ≠ 0 := z.order.b i
theorem kpos : 0 < (z.s i).k :=
  Site.k_pos (z.nz i) (fun hd => transverse_ne (z.vert hd i))
theorem frame : (z.s i).shape.Frame ‖(z.s i).X‖ (z.s i).e (z.s i).f :=
  Site.frame (z.nz i) (z.kpos i)

theorem k_lower (hd : d = 3) : z.r ≤ ‖(z.s i).X‖ * (z.s i).k := by
  rw [Site.radius_k (z.nz i) hd]
  refine (z.margin.vertical hd i).trans ((le_abs_self _).trans ?_)
  rw [Scene.vertical, abs_mul, show |e.o.sign i| = 1 by unfold Labels.sign; split <;> simp,
    one_mul]
  simpa only [norm_axis (show 2 < d by omega), one_mul]
    using! abs_real_inner_le_norm (axis d 2) (z.s i).transverse

theorem height_lower (hd : d = 3) :
    1 ≤ e.C * (e.o.sign i * height (z.s i).f) := by
  rw [Site.f, map_smul, smul_eq_mul, ← div_eq_inv_mul, ← mul_div_assoc, ← mul_div_assoc,
    one_le_div (mul_pos (Site.norm_pos (z.nz i)) (z.kpos i)),
    Site.radius_k (z.nz i) hd]
  exact z.margin.slope hd i

theorem shape_eq : shape d e.o i z.y = (z.s i).shape := by
  rw [shape, read_eq z.order]
  rfl

end Index

theorem frames (i : Fin p) : ∃ J : Set (V d × V d), IsCompact J ∧
    (∀ z : e.Index, ((z.s i).e, (z.s i).f) ∈ J) ∧
    ∀ g ∈ J, ‖g.1‖ = 1 ∧
      (d = 3 → ‖g.2‖ = 1 ∧ ⟪g.1, g.2⟫ = 0 ∧ height g.2 ≠ 0) := by
  have cs := isCompact_sphere (0 : V d) 1
  have es (z : e.Index) : (z.s i).e ∈ sphere (0 : V d) 1 :=
    mem_sphere_zero_iff_norm.mpr (z.frame i).e_norm
  by_cases hd : d = 3
  · have co : IsClosed {g : V d × V d | ⟪g.1, g.2⟫ = 0} :=
      isClosed_eq (continuous_fst.inner continuous_snd) continuous_const
    have ch : IsClosed {g : V d × V d | 1 ≤ e.C * (e.o.sign i * height g.2)} :=
      isClosed_le continuous_const (by fun_prop)
    refine ⟨_, (cs.prod cs).inter_right (co.inter ch), ?_, ?_⟩
    · exact fun z => ⟨⟨es z, mem_sphere_zero_iff_norm.mpr ((z.frame i).f_norm hd)⟩,
        (z.frame i).orth hd, z.height_lower i hd⟩
    · rintro g ⟨⟨a, b⟩, c, h⟩
      change 1 ≤ e.C * (e.o.sign i * height g.2) at h
      refine ⟨mem_sphere_zero_iff_norm.mp a, fun _ =>
        ⟨mem_sphere_zero_iff_norm.mp b, c, fun hz => ?_⟩⟩
      rw [hz, mul_zero, mul_zero] at h
      exact not_le.mpr zero_lt_one h
  · have c : ContinuousOn (fun x => (Scene.site x i).f) e.K := by
      simp only [Site.f, Site.k, ite_eq_right hd, mul_one]
      intro x hx
      exact (((Scene.smooth_X i).continuous.continuousAt.norm.inv₀
        (norm_ne_zero_iff.mpr ((e.kp x hx).nz i))).smul
          (Scene.smooth_transverse ((e.kp x hx).nz i)).continuousAt).continuousWithinAt
    exact ⟨_, cs.prod (e.kc.image_of_continuousOn c),
      fun z => ⟨es z, mem_image_of_mem _ z.mem⟩,
      fun g hg => ⟨mem_sphere_zero_iff_norm.mp hg.1, fun h => (hd h).elim⟩⟩

/-- The compact region for the finish chart. In space this allows limits in
which the last coordinate of the pack (normalized transverse speed)
tends to zero. -/
theorem shapes (i : Fin p) : ∃ S : Set Pack, IsCompact S ∧
    (∀ x ∈ S, x.Good d) ∧ (∀ z : e.Index, shape d e.o i z.y ∈ S) := by
  obtain ⟨J, cj, hj, fj⟩ := e.frames i
  let b (q : Scene p d × V d × V d) : Pack :=
    let s := q.1.site i
    ((‖s.X‖⁻¹ • minus q.2.1, s.weight, s.a), ‖s.X‖⁻¹ • minus q.2.2, s.k)
  have hc := (minus (d := d)).continuous
  have c : ContinuousOn b (e.K ×ˢ J) := by
    rintro ⟨x, g⟩ hx
    have xp := e.kp x hx.1
    have cr := ((Scene.smooth_X i).continuous.continuousAt.norm.inv₀
      (norm_ne_zero_iff.mpr (xp.nz i)))
    refine ContinuousAt.continuousWithinAt ?_
    have c₁ : ContinuousAt Prod.fst (x, g) := continuousAt_fst
    have c₂ : ContinuousAt Prod.snd (x, g) := continuousAt_snd
    exact ((cr.comp c₁ |>.smul (hc.continuousAt.comp c₂.fst)).prodMk
      (((Scene.smooth_weight (xp.nz i)).continuousAt.prodMk
        (Scene.smooth_a (xp.nz i)).continuousAt).comp c₁)).prodMk
        ((cr.comp c₁ |>.smul (hc.continuousAt.comp c₂.snd)).prodMk
          ((Scene.k_cont xp i).comp c₁))
  refine ⟨_, (e.kc.prod cj).image_of_continuousOn c, ?_, ?_⟩
  · rintro _ ⟨⟨x, g⟩, ⟨hx, hg⟩, rfl⟩
    obtain ⟨a, h⟩ := fj g hg
    have fr : (b (x, g)).Frame ‖(x.site i).X‖ g.1 g.2 :=
      ⟨norm_pos_iff.mpr ((e.kp _ hx).nz i), a, fun hd => (h hd).1, fun hd => (h hd).2.1, rfl, rfl⟩
    exact fr.good e.hd (fun hd => (h hd).2.2)
  · intro z
    rw [z.shape_eq i]
    exact ⟨(z.x, (z.s i).e, (z.s i).f), ⟨z.mem, hj z⟩, Prod.ext
      (Prod.ext (z.frame i).b.symm rfl)
      (Prod.ext (z.frame i).c.symm (Site.shape_k (z.nz i)).symm)⟩

/-! ## Analytic bounds through normalization

Uniformly over `e.Index`, we can pass through the regular charts
with fixed radii; to normalize transverse velocity we work at the
smaller input radius scale `ρ = r²`.
-/

abbrev y : e.Index → Data p := Index.y
abbrev ρ : e.Index → ℝ := Index.ρ
abbrev k (i : Fin p) (z : e.Index) := (z.s i).k

theorem tendsto_set {α β : Type} [TopologicalSpace β] {S : Set β} {f : α → β} (h : ∀ z, f z ∈ S) :
    Tendsto f ⊤ (𝓝ˢ S) :=
  fun _ hs => eventually_top.mpr fun z => subset_of_mem_nhdsSet hs (h z)

theorem data_c : IsCompact (Scene.data '' e.base) :=
  e.base_c.image_of_continuousOn fun _ hx =>
    (Scene.analytic (e.base_p _ hx)).continuousAt.continuousWithinAt

theorem read_est (i : Fin p) :
    AEst ⊤ e.y 1 (fun _ => read d e.o i) 1 := by
  refine AEst.fixed_compact e.data_c ?_ (tendsto_set fun z => mem_image_of_mem _ z.baseMem)
  rintro _ ⟨x, hx, rfl⟩
  exact (nc_read (e.base_o _ hx) i).analyticAt

theorem ρ_pos : ∀ᶠ z in ⊤, 0 < e.ρ z := eventually_top.mpr fun z => pow_pos z.hr.1 _

theorem ρ_bdd : e.ρ =O[⊤] (fun _ => (1 : ℝ)) :=
  (isBigO_one_iff ℝ).mpr ⟨1, eventually_top.mpr fun z =>
    (Real.norm_of_nonneg (sq_nonneg _)).trans_le (pow_le_one₀ z.hr.1.le z.hr.2)⟩

theorem variation {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : e.Index → E → F} {x : e.Index → E}
    (h : AEst ⊤ x 1 f 1) : AMov ⊤ x e.ρ f e.ρ := by
  simpa only [Pi.one_apply, one_mul, div_one] using h.mov.variation e.ρ_pos e.ρ_bdd

theorem k_bdd (i : Fin p) : e.k i =O[⊤] (fun _ => (1 : ℝ)) := by
  obtain ⟨M, h⟩ := e.kc.exists_bound_of_continuousOn
    (fun x hx => (Scene.k_cont (e.kp x hx) i).continuousWithinAt)
  exact (isBigO_one_iff ℝ).mpr ⟨M, eventually_top.mpr fun z => h z.x z.mem⟩

theorem ρ_cost (i : Fin p) : e.ρ =O[⊤] (fun z => e.k i z ^ 2) := by
  suffices h : Index.r =O[⊤] e.k i from h.pow 2
  by_cases hd : d = 3
  · obtain ⟨M, h⟩ := e.kc.exists_bound_of_continuousOn (Scene.smooth_X i).continuous.continuousOn
    refine IsBigO.of_bound M (eventually_top.mpr fun z => ?_)
    rw [Real.norm_of_nonneg z.hr.1.le, Real.norm_of_nonneg (z.kpos i).le]
    exact (z.k_lower i hd).trans (mul_le_mul_of_nonneg_right (h z.x z.mem) (z.kpos i).le)
  · refine IsBigO.of_bound 1 (eventually_top.mpr fun z => ?_)
    rw [Real.norm_of_nonneg z.hr.1.le, k, Site.k, ite_eq_right hd, norm_one, one_mul]
    exact z.hr.2

variable (i : Fin p)

abbrev gap (y : Data p) := (read d e.o i y).k

theorem gap_eq (z : e.Index) : e.gap i (e.y z) = e.k i z ^ 2 := by
  rw [gap, read_eq z.order]
  exact Site.raw_k (z.nz i)

theorem gap_est : AEst ⊤ e.y e.ρ (fun _ => e.gap i) (fun z => e.k i z ^ 2) :=
  (((e.variation (e.read_est i)).snd.snd).mono (e.ρ_cost i)).toEst <| by
    change (fun z => e.gap i (e.y z)) =O[_] _
    simp only [gap_eq]
    exact isBigO_refl ..

theorem gap_near : ∃ b : ℝ, 0 < b ∧
    ∀ᶠ z in near ⊤ e.y e.ρ, b * e.ρ z.1 ≤ e.gap i z.2 := by
  obtain ⟨M, hM, h⟩ := (e.ρ_cost i).exists_pos
  refine ⟨1 / 2 / M, by positivity, ?_⟩
  filter_upwards [tendsto_fst_near.eventually h.bound,
      (e.gap_est i).littleO.bound (show (0 : ℝ) < 1 / 2 by norm_num)] with z hz he
  rw [gap_eq, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_le] at he
  calc
    _ ≤ (1 / 2 / M) * (M * (e.k i z.1) ^ 2) := by
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at hz
      exact mul_le_mul_of_nonneg_left hz (by positivity)
    _ ≤ _ := by rw [← mul_assoc, div_mul_cancel₀ _ hM.ne']; linarith

/-- Normalize this square root at the site's own transverse scale. -/
theorem sqrt_est : AEst ⊤ e.y e.ρ (fun _ v => √(e.gap i v)) (e.k i) := by
  let g (z : e.Index) (v : Data p) := (e.k i z ^ 2)⁻¹ * e.gap i v
  have hi (z : e.Index) := inv_mul_cancel₀ (pow_ne_zero 2 (z.kpos i).ne')
  have hg : AEst ⊤ e.y e.ρ g 1 :=
    ((AEst.const e.ρ_pos (isBigO_refl (fun z => (e.k i z ^ 2)⁻¹) _)).mul
      (e.gap_est i)).mono ((isBigO_refl ..).congr_right hi)
  have ht : Tendsto (fun z => g z (e.y z)) ⊤ (𝓝 1) := by
    have : (fun z => g z (e.y z)) = fun _ => 1 := by
      funext z
      dsimp only [g]
      rw [gap_eq]
      exact hi z
    rw [this]
    exact tendsto_const_nhds
  have hs := hg.post (AEst.fixed (Real.contDiffAt_sqrt one_ne_zero).analyticAt ht)
  have hp : AEst ⊤ e.y e.ρ (fun z v => e.k i z * √(g z v)) (e.k i) := by
    simpa only [mul_one] using
      (AEst.const e.ρ_pos (isBigO_refl (e.k i) _)).mul hs
  refine hp.congr (.of_forall fun ⟨z, v⟩ => ?_)
  dsimp only [g]
  rw [Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _)), Real.sqrt_inv,
    Real.sqrt_sq (z.kpos i).le, mul_inv_cancel_left₀ (z.kpos i).ne']

theorem shape_est : AEst ⊤ e.y e.ρ (fun _ => shape d e.o i) 1 := by
  have hs (z : e.Index) : e.k i z = √(e.gap i (e.y z)) := by
    rw [e.gap_eq, Real.sqrt_sq (z.kpos i).le]
  refine ((e.read_est i).shrink e.ρ_pos e.ρ_bdd).fst.prodMk
    (AEst.prodMk ?_ ((e.sqrt_est i).mono (e.k_bdd i)))
  have hρ : e.ρ =O[⊤] e.k i := (e.ρ_cost i).trans (by
    simpa only [one_mul, ← sq] using (e.k_bdd i).mul (isBigO_refl (e.k i) ⊤))
  have hc : AEst ⊤ e.y e.ρ (fun _ v => (read d e.o i v).c) (e.k i) := by
    refine (((e.variation (e.read_est i)).snd.fst).mono hρ).toEst ?_
    obtain ⟨S, sc, -, sm⟩ := e.shapes i
    obtain ⟨M, hM⟩ := sc.exists_bound_of_continuousOn continuous_snd.fst.continuousOn
    refine IsBigO.of_bound M (eventually_top.mpr fun z => ?_)
    have hb : ‖(√(e.gap i (e.y z)))⁻¹ • (read d e.o i (e.y z)).c‖ ≤ M := hM _ (sm z)
    rw [← hs, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (z.kpos i).ne'),
      mul_comm] at hb
    exact hb

  have hi := (e.sqrt_est i).inv ((isBigO_refl ..).congr_right hs)
    (eventually_top.mpr fun z => hs z ▸ (z.kpos i).ne')
  exact (hi.smul hc).mono ((isBigO_refl ..).congr_right fun z => inv_mul_cancel₀ (z.kpos i).ne')

theorem decode_est : AEst ⊤ e.y e.ρ (fun _ => decode d e.o) 1 := by
  have h (i : Fin p) : AEst ⊤ e.y e.ρ (fun _ => output d e.o i) 1 := by
    obtain ⟨S, c, g, m⟩ := e.shapes i
    exact (e.shape_est i).post <| AEst.fixed_compact c
      (fun x hx => (nc_finish i (g x hx)).analyticAt) (tendsto_set m)
  exact (AEst.pi e.ρ_pos fun i => (h i).fst).prodMk <|
    (AEst.pi e.ρ_pos fun i => (h i).snd.fst).prodMk
      (AEst.pi e.ρ_pos fun i => (h i).snd.snd)

/-- Extend `left_local` by analyticity on such neighborhoods. -/
theorem left : ∀ᶠ z in near ⊤ Index.x e.ρ, decode d e.o z.2.data = z.2 := by
  have h : AEst ⊤ Index.x e.ρ (fun _ y => decode d e.o y.data) 1 :=
    e.decode_est.comp_mov (x := Index.x) (f := fun _ => Scene.data) <|
      e.variation <| AEst.fixed_compact e.kc
        (fun x hx => Scene.analytic (e.kp x hx)) (tendsto_set Index.mem)
  obtain ⟨δ, hδ, h⟩ := h.analyticAt
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h, e.ρ_pos] with z hz pos
  have han : AnalyticOnNhd ℝ (fun y => decode d e.o (Scene.data y))
      (ball z.x (δ * e.ρ z)) := hz
  intro y hy
  exact han.eqOn_of_preconnected_of_eventuallyEq (g := id) (fun _ _ => analyticAt_id)
    (convex_ball ..).isPreconnected (mem_ball_self (mul_pos hδ pos))
    (left_local e.hd z.positive z.order z.vert) hy

/-! ## Uniform constants and conclusion -/

theorem within {α E : Type} [SeminormedAddCommGroup E] {x y : α → E} {l : Filter α}
    {K U : Set E} (kc : IsCompact K) (hU : U ∈ 𝓝ˢ K) (hx : ∀ a, x a ∈ K)
    (h : (fun a => y a - x a) =o[l] (fun _ => (1 : ℝ))) :
    ∀ᶠ a in l, y a ∈ U := by
  obtain ⟨δ, hδ, hs⟩ := kc.exists_thickening_subset_open isOpen_interior
    (fun a ha => mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hU a ha))
  filter_upwards [lt_of_littleO h (.of_forall fun _ => one_pos) hδ] with a h
  apply hs.trans interior_subset
  rw [mul_one, ← dist_eq_norm] at h
  exact mem_thickening_iff.mpr ⟨_, hx a, h⟩

theorem near_within {α E : Type} [NormedAddCommGroup E]
    {x : α → E} {r : α → ℝ} {l : Filter α}
    {K U : Set E} (kc : IsCompact K) (hU : U ∈ 𝓝ˢ K) (hx : ∀ a, x a ∈ K)
    (hr : r =O[l] (fun _ => (1 : ℝ))) : ∀ᶠ z in near l x r, z.2 ∈ U :=
  within kc hU (fun z => hx z.1)
    (littleO_near.trans_isBigO <| hr.comp_tendsto tendsto_fst_near)

theorem stable : ∃ c M, StableOn e.o e.K e.C c M := by
  choose S sc sg sm using e.shapes
  obtain ⟨U, hU, V, hV, nc⟩ := patch e.o e.base_c e.base_p e.base_o sc sg
  choose b hb gap using e.gap_near
  have dom : ∀ᶠ z in near ⊤ e.y e.ρ,
      z.2 ∈ U ∧ ∀ i, shape d e.o i z.2 ∈ V i ∧ b i * e.ρ z.1 ≤ e.gap i z.2 := by
    apply Eventually.and
    · exact near_within (x := e.y) e.data_c hU (fun z => mem_image_of_mem _ z.baseMem) e.ρ_bdd
    rw [eventually_all]
    intro i
    refine Eventually.and ?_ (gap i)
    exact ((e.shape_est i).tendsto (.of_forall fun _ => one_pos)).eventually
      (near_within (sc i) (hV i) (sm i) (isBigO_refl ..))
  obtain ⟨a, ha, M, -, bound⟩ := e.decode_est.bound
  obtain ⟨c, ⟨⟨cpos, cle⟩, dom⟩, left⟩ :=
    (((eventually_mem_set.mpr (Ioc_mem_nhdsGT ha)).and
      (eventually_near_small dom)).and (eventually_near_small e.left)).exists
  refine ⟨c, M, ⟨cpos, ?_, ?_, ?_⟩⟩
  · exact fun x hx r hr hm => eventually_top.mp left ⟨x, hx, r, hr, hm⟩
  · intro x hx r hr hm
    have h := eventually_top.mp bound ⟨x, hx, r, hr, hm⟩
    simp only [Pi.one_apply, abs_one, mul_one] at h
    exact h.shrink (mul_le_mul_of_nonneg_right cle (sq_nonneg _))
  · intro α ctx r hr y hy hw
    apply nc ctx r hr y hy b hb
    filter_upwards [hw]
    rintro j ⟨rj, x, hx, hm, h⟩
    exact ⟨rj.1, eventually_top.mp dom ⟨x, hx, r j, rj, hm⟩ (y j) h⟩

end Regime

/-- Stable, NC decoder for labeled scenes. -/
public theorem decode_stable (hd : d = 2 ∨ d = 3) (o : Labels p)
    (K : Set (Scene p d)) (kc : IsCompact K) (kp : ∀ x ∈ K, Scene.Positive x)
    (C : ℝ) (hc : 1 ≤ C) :
    ∃ c M, StableOn o K C c M :=
  Regime.stable ⟨hd, o, K, kc, kp, C, one_pos.trans_le hc⟩

/-- Stability of reconstruction (§2). For fixed labels, one decoder
works on all compacta of positive masses and configurations avoiding
the origin. Assume ordered, separated and nonvanishing node moduli.
In space we also need vertical transversality (signed vertical component
at least r, and dominating a fixed fraction of transverse speed).
Then this decoder is smooth on data balls of radius proportional to
r², with corresponding derivative bounds throughout. -/
public theorem stability (hd : d = 2 ∨ d = 3) (o : Labels p)
    (K : Set (Scene p d)) (kc : IsCompact K) (kp : ∀ x ∈ K, Scene.Positive x)
    (C : ℝ) (hc : 1 ≤ C) :
    ∃ a > 0, ∃ M : ℝ,
    ∀ x ∈ K, ∀ r ∈ Ioc (0 : ℝ) 1, x.Margin o C r →
      decode d o x.data = x ∧
      ∀ y ∈ ball x.data (a * r ^ 2), ContDiffAt ℝ ⊤ (decode d o) y ∧
        ∀ n : ℕ, ‖iteratedFDeriv ℝ n (decode d o) y‖ ≤ (n / (a * r ^ 2)) ^ n * M := by
  obtain ⟨c, M, h⟩ := decode_stable hd o K kc kp C hc
  refine ⟨c / 2, half_pos h.pos, M, fun x hx r hr m =>
    ⟨h.left hx hr m _ (mem_ball_self (mul_pos h.pos (pow_pos hr.1 _))), fun y hy => ?_⟩⟩
  have pos := mul_pos (half_pos h.pos) (pow_pos hr.1 2)
  have b := (h.bound hx hr m).move (s := c / 2 * r ^ 2) (y := y) (by
    rw [div_mul_eq_mul_div] at hy ⊢
    exact (add_le_add_left (mem_ball.mp hy).le _).trans (add_halves _).le)
  exact ⟨b.contDiffAt pos, b.norm_iteratedFDeriv_le pos⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.Prony
