module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.CoreRay.Quiet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPrimerBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManForward

/-!
# Propagation of the horizon to the marker and core ray theorem

Compare ADd3, ADl.

* At the reference horizon, follow regular optical characteristics
  back from scri.
* Thus construct a perturbed optical function, prescribing
  the zero section on the bottom.
* Read its moving cut on the marker. Show characteristics back
  from there can again be followed; apply the sheet construction.
* Combine this and the quiet result in `makeCoreRayAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.CoreRay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Filter Set Ray
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Eikonal

namespace Fold

/-! ### The backwards reference characteristics -/

variable {m : Model} {s j : ℕ∞ω} {d : Bend} {ρ a δ : ℝ} {z : Depth}
  {f : Hy Rig} {μ : Hy ℝ} {X : Hy (V 4 → V 4)} {L : Hy (Set (V 4))}
variable {sec last : sph 2 → ℝ} {h : V 4 → ℝ}
  {k : ℕ} {secA : Hy (sph 2 → ℝ)}

structure Setting (m : Model) (s j : ℕ∞ω) (d : Bend) (ρ a δ : ℝ) (z : Depth)
    (f : Hy Rig) (μ : Hy ℝ) (X : Hy (V 4 → V 4)) (L : Hy (Set (V 4)))
    (sec last : sph 2 → ℝ) (h : V 4 → ℝ) (k : ℕ) (secA : Hy (sph 2 → ℝ)) : Prop
    extends RaySet m s j d ρ a δ z f μ X L where
  lens : FoldLens m s sec last
  gap : ∀ θ, last θ + 2 * δ ≤ m.late θ.1
  blade : Blade m s sec last h
  high : (k : ℕ∞ω) + 32 ≤ j
  entry : CutTends (k+32) secA sec

namespace Setting
open SmoothBranching.Extensions

variable (H : Setting m s j d ρ a δ z f μ X L sec last h k secA)

include H

lemma jRoom (r : ℕ) (hr : r ≤ 32 := by decide) : ((k+r:ℕ) : ℕ∞ω) ≤ j :=
  (by exact_mod_cast Nat.add_le_add_left hr k : ((k+r:ℕ) : ℕ∞ω) ≤ k + 32).trans H.high

lemma sRoom (r : ℕ) (hr : r ≤ 32 := by decide) : ((k+r:ℕ) : ℕ∞ω) ≤ s :=
  (H.jRoom _ hr).trans H.le

lemma sTwo : 2 ≤ s := (by decide : (2:ℕ∞ω) ≤ 32).trans (H.low.trans H.le)

omit H in
lemma gradient_neg (p : V 4) : grad (-h) p = -grad h p := by
  ext i; simp [grad, pd, fderiv_neg]

lemma solution {p} (hp : p ∈ skin m h) : Solution m.f.g (-h) p := by
  have ex := H.valid.exact_ hp.1
  have op := H.blade.optical hp
  refine ⟨⟨ex.self_of_nhds.cd_g.of_le H.sTwo, ex.mono fun _ e => e.sliced⟩,
    op.self_of_nhds.1.neg.of_le H.sTwo, ?_⟩
  filter_upwards [ex, op] with q e o
  obtain ⟨_, pos, nul⟩ := o
  change bil _ (_ *ᵥ grad h q) (_ *ᵥ grad h q) = 0 at nul
  rw [bil_raise_left e.sliced.isSymm e.sliced.det_ne] at nul
  unfold Bichar.Optical
  rw [gradient_neg, Matrix.mulVec_neg]
  exact ⟨by simpa [bil, Matrix.mulVec_neg] using nul, neg_lt_zero.mpr pos⟩

lemma reach [Eikonal.API] {p} (hp : p ∈ skin m h) :
    ∃ γ, Reach m.f.g (-h) 0 p γ ∧
      ∀ t ∈ uIcc 0 (p 0), γ t ∈ skin m h ∧ (-h) (γ t) = (-h) p := by
  apply Eikonal.API.reach H.blade.compact hp (fun _ => H.solution)
  intro y hy _ _ _ c hc dv
  have cont : Tendsto c (𝓝 (y 0)) (𝓝 y) := by have := dv.continuousAt.tendsto; rwa [hc] at this
  have loc := H.valid.local_iff hy.1 (by simp [Model.Tip, H.lens.window])
  obtain ⟨time, om, _⟩ := loc.self_of_nhds.mp hy.1
  obtain ⟨_, pos, gap⟩ := H.valid.gap hy.1 (H.blade.before hy)
  have cd := (H.valid.exact_ hy.1).self_of_nhds.cd_Ω
  have ds := (show DifferentiableAt ℝ m.f.Ω (c (y 0)) by
    rw [hc]; exact (cd.of_le H.sTwo).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ dv
  rw [hc] at ds
  have stays : ∀ᶠ t in 𝓝 (y 0), t ≤ y 0 → 0 ≤ m.f.Ω (c t) := by
    rcases om.eq_or_lt with eq|lt
    · have neg : fderiv ℝ m.f.Ω y (direction m.f.g (-h) y) < 0 := by
        unfold direction
        rw [gradient_neg, Matrix.mulVec_neg]
        dsimp only
        rw [Pi.neg_apply, inv_neg, neg_smul, smul_neg, neg_neg, map_smul]
        exact mul_neg_of_pos_of_neg
          (inv_pos.mpr (H.blade.optical hy).self_of_nhds.2.1)
          (H.blade.scri hy eq.symm).2
      filter_upwards [eventually_nhdsWithin_iff.mp
        ((hasDerivAt_iff_tendsto_slope.mp ds).eventually (gt_mem_nhds neg))] with t ht le
      rcases le.eq_or_lt with rfl|lt
      · rw [hc]; exact eq.le
      · have slope := ht lt.ne
        rw [slope_def_field, Function.comp_apply, Function.comp_apply, hc, ← eq, sub_zero,
          div_lt_iff_of_neg (sub_neg.mpr lt), zero_mul] at slope
        exact slope.le
    · exact (cont.eventually (cd.continuousAt (lt_mem_nhds lt))).mono fun _ h _ => h.le
  filter_upwards [stays, cont.eventually loc, cont.eventually gap] with t stay loc gap ht tm level
  rw [uIcc_of_le time] at ht
  exact ⟨loc.mpr ⟨tm.symm ▸ ht.1, stay ht.2, (pos.trans gap).le⟩,
    (neg_injective level).trans hy.2⟩

lemma section_data {p} (hp : p ∈ skin m h) (hz : p 0 = 0) :
    sp p ≠ 0 ∧
    0 < fderiv ℝ (-h) p (tx 0 (- (label p).val)) ∧
    ∀ᶠ x in 𝓝 (sp p), tx 0 x ∈ m.K := by
  have loc := H.valid.local_iff hp.1 (by simp [Model.Tip, H.lens.window])
  have pos : 0 < m.f.Ω p :=
    lt_of_le_of_ne (loc.self_of_nhds.mp hp.1).2.1 fun e => (H.blade.scri hp e.symm).1.ne hz.symm
  have eq : rad (sp p) • (label p).val = sp p := by
    by_cases hx : sp p = 0
    · simp [hx]
    rw [show (label p).val = dir (sp p) from sph.incl_toSph hx, dir]
    exact smul_inv_smul₀ (rad_pos_iff.mpr hx).ne' _
  have txp : tx 0 (sp p) = p := by simpa only [hz] using tx_sp p
  have radius := (H.blade.bottom (label p) (rad (sp p)) (rad_nonneg _)).mp
    (by rw [eq, txp]; exact hp)
  refine ⟨rad_pos_iff.mp (by rw [radius]; exact H.lens.sec_pos _), ?_, ?_⟩
  · have hj := H.blade.radial (label p)
    rw [← radius, eq, txp] at hj
    have e : tx 0 (-(label p).val) = -tx 0 (label p).val := by
      ext i
      cases i using Fin.cases <;> simp [tx]
    simpa only [e, fderiv_neg, map_neg, neg_apply, neg_neg] using hj
  · have near : Tendsto (tx 0) (𝓝 (sp p)) (𝓝 p) := by
      simpa only [txp] using (continuous_const.tx continuous_id').continuousAt
        (x := sp p) (f := tx 0) |>.tendsto
    obtain ⟨_, hs, gap⟩ := H.valid.gap hp.1 (H.blade.before hp)
    have om := (H.valid.exact_ hp.1).self_of_nhds.cd_Ω.continuousAt.tendsto.comp near
    filter_upwards [near.eventually loc, near.eventually gap, om.eventually (le_mem_nhds pos)] with
      _ iff gap nonneg using iff.mpr ⟨le_rfl, nonneg, (hs.trans gap).le⟩

/-! ### Perturbing the optical function -/

def shift (sec secA : sph 2 → ℝ) (x : V 3) :=
  x + (sec (sph.toSph x) - secA (sph.toSph x)) • dir x

lemma shifted {x} (hx : x ≠ 0) :
    TendsCAt (k+32 : ℕ) uf (fun i => shift sec (@secA i)) id x := by
  have ht := H.entry x hx
  have add := tendsCAt_id.add
    ((ht.contDiffAt.tendsCAt.sub ht).smul (contDiffAt_dir hx).tendsCAt)
  simp only [sub_self, zero_smul, add_zero] at add
  exact add

/-- The actual optical function. The guess used to resolve foot ambiguity
belongs to the reference geometry. -/
def phase (m : Model) (h : V 4 → ℝ) (k : ℕ) (sec secA : sph 2 → ℝ) (f : Rig) : Phase :=
  let A := (-h) ∘ tx 0 ∘ shift sec secA
  ⟨f.g, A ∘ foot f.g 0 A (back m.f.g (-h) 0), k⟩

def model (m : Model) (h : V 4 → ℝ) (k : ℕ) : Phase :=
  ⟨m.f.g, -h, k⟩

local notation "P" => phase m h k sec secA f
local notation "new" i:max => phase m h k sec (@secA i) (@f i)
local notation "M" => model m h k

variable [Eikonal.API]

lemma tends_u {p} (hp : p ∈ skin m h) :
    TendsCAt (k+2 : ℕ) uf (fun i => (new i).u) (-h) p ∧
    ∀ᶠ y in uf ×ˢ 𝓝 p,
      Bichar.Optical (new y.1).g (new y.1).u y.2 ∧
      (y.2 0 = 0 → (new y.1).u y.2 = (-h) (tx 0 (shift sec (@secA y.1) (sp y.2)))) := by
  obtain ⟨γ, reach, tr⟩ := H.reach hp
  have hz := reach.time _ left_mem_uIcc
  have bottom := (tr 0 left_mem_uIcc).1
  have cd : ContDiffAt ℝ (((k+2 : ℕ) : ℕ∞ω)+1) ((-h) ∘ tx 0) (sp (γ 0)) := by
    apply ContDiffAt.comp _ _ (contDiffAt_const.tx contDiffAt_id)
    rw [id_eq, show tx 0 (sp (γ 0)) = γ 0 by simpa only [hz] using tx_sp (γ 0)]
    exact (H.blade.optical bottom).self_of_nhds.1.neg.of_le (by rw [← Nat.cast_add_one]; exact H.sRoom 3)
  have ta := (H.shifted (H.section_data bottom hz).1).of_le
    (show (((k+2:ℕ):ℕ∞ω)+1) ≤ (k+32:ℕ) by exact_mod_cast (by omega : k+2+1 ≤ k+32))
  have tf := Eikonal.API.perturb (k := (k+2 : ℕ)) (by exact_mod_cast (by omega : 1 ≤ k+2))
    ((H.sRoom 2).trans H.valid.high)
    reach EventuallyEq.rfl (ta.andThen cd.tendsCAt)
    (fun t ht => by rw [← Nat.cast_add_one]; exact metric_tends H.toRaySet (tr t ht).1.1 (H.sRoom 3))
    (fun t ht => sliced_eventually H.toRaySet (tr t ht).1.1)
  refine ⟨tf.tends_u, ?_⟩
  filter_upwards [tf.eventually_foot] with y foot using
    ⟨foot.optical, fun eq => congrArg ((-h) ∘ tx 0 ∘ shift sec (@secA y.1)) (foot.trace eq)⟩

lemma clear {p} (hp : p ∈ skin m h) :
    TendsCAt (k+1 : ℕ) uf (fun i => (new i).vel) (M).vel p ∧
    p ∈ interior {x | (M).Clear x} ∧
    ∀ᶠ r in uf ×ˢ 𝓝 p, r.2 ∈ interior {x | (new r.1).Clear x} := by
  obtain ⟨tu, through⟩ := H.tends_u hp
  have sol := H.solution hp
  have gradT : TendsCAt (k+1 : ℕ) uf (fun i => grad (new i).u) (grad (-h)) p :=
    .pi fun _ => (tu.fderiv_right (by rw [← Nat.cast_add_one])).clm_apply
      (tendsCAt_const tendsto_const_nhds)
  have tv : TendsCAt (k+1 : ℕ) uf (fun i => (new i).vel) (M).vel p := by
    have g := metric_tends H.toRaySet hp.1 (H.sRoom 1)
    have vs := (g.prodMk gradT).post
      ((contDiffAt_fst.matrix_inv sol.regular.sliced_near.self_of_nhds.det_ne).matrix_mulVec contDiffAt_snd)
    exact ((vs.apply 0).inv sol.optical_near.self_of_nhds.2.ne).smul vs
  refine ⟨tv, mem_interior_iff_mem_nhds.mpr ?_,
    open_prod (D := fun i => {x | (new i).Clear x}) ?_⟩
  · filter_upwards [sol.regular.sliced_near, sol.cd.eventually (by decide), sol.optical_near,
      tv.contDiffAt.eventually (by simp)] with _ sl cd op v
    exact ⟨sl, cd.differentiableAt (by decide), op, by simpa [model] using v⟩
  · filter_upwards [sliced_eventually H.toRaySet hp.1, through, tu.eventually_contDiffAt
      (show 1 ≤ _ by exact_mod_cast (by omega : 1 ≤ k+2)) (by decide),
      tv.eventually_contDiffAt le_rfl (by simp)] with _ sl th cd v
    exact ⟨sl, cd.differentiableAt (by decide), th.1, by simpa [phase] using v⟩

lemma backward {p} (hp : p ∈ skin m h) {y : Hy (V 4)} (near : Near (𝓝 p) y) :
    Ev ((P).Lives y 0) ∧
    ∃ q ∈ skin m h, q 0 = 0 ∧ Near (𝓝 q) ((P).follow y 0) := by
  obtain ⟨γ, reach, tr⟩ := H.reach hp
  rw [uIcc_comm] at tr
  have sol : (M).waves.Sol γ (uIcc (p 0) 0) := fun _ ht => ⟨(H.clear (tr _ ht).1).2.1,
    (reach.deriv _ (by rwa [uIcc_comm])).hasDerivWithinAt⟩
  have life := (M).good.lives_of_sol isPreconnected_uIcc sol left_mem_uIcc right_mem_uIcc
  have eqn := fun t ht => (M).good.eq_of_sol isPreconnected_uIcc sol left_mem_uIcc (t := t) ht
  rw [reach.here] at life eqn
  have pts (t) (ht : t ∈ uIcc (p 0) 0) : (M).waves.flow (p 0) p t ∈ skin m h :=
    by rw [eqn t ht]; exact (tr t ht).1
  obtain ⟨tend, live⟩ := (M).good.tendsCAt_flowMap (k := 1) (l := uf) life
    (Eventually.of_forall fun i => (new i).good) le_rfl (by decide)
    (fun t ht => by
      have n : Tendsto (fun w => (w.1, w.2.2)) (uf ×ˢ 𝓝 (t, (M).waves.flow (p 0) p t)) _ :=
        tendsto_fst.prodMk (continuous_snd.continuousAt.tendsto.comp tendsto_snd)
      have h := n.eventually (H.clear (pts t ht)).2.2
      exact h)
    (fun t ht => tendsCAt_id.snd.andThen ((H.clear (pts t ht)).1.of_le (by simp)))
  have n := ((tendsto_pi_nhds.mp near 0).prodMk_nhds
    (Tendsto.prodMk_nhds near (tendsto_const_nhds (x := (0:ℝ)))))
  have endpt := eqn 0 right_mem_uIcc
  refine ⟨(tendsto_id.prodMk n).eventually live, _, (tr _ right_mem_uIcc).1, reach.time _ left_mem_uIcc, ?_⟩
  rw [← endpt]
  change Near (𝓝 ((M).waves.flow (p 0) p 0)) ((P).waves.flow (y 0) y 0)
  have h : TendsCAt 1 uf (fun i => (new i).waves.flowMap) (M).waves.flowMap (p 0, p, 0) := tend
  have h' := Quiet.evalNear h n; exact h'

lemma root {q} (hq : q ∈ skin m h) (hz : q 0 = 0) {y : Hy (V 4)}
    (near : Near (𝓝 q) y)
    (facts : Ev (y ∈ L ∧ y 0 = 0 ∧ (P).u y = 0)) :
    Ev ((P).Root (f.wall μ) (-secA) y) := by
  obtain ⟨nz, pos, hood⟩ := H.section_data hq hz
  have nx : Near (𝓝 (sp q)) (sp y) := continuous_sp.continuousAt.tendsto.comp near
  have ax : Near (𝓝 (tx 0 (- (label q).val))) (tx 0 (- (label y).val)) := by
    have cd : ContinuousAt (fun w : V 3 => tx 0 (- (sph.toSph w).val)) (sp q) :=
      continuousAt_const.tx
        ((continuous_subtype_val.continuousAt.comp (sph.cdAt_toSph (k := 1) nz).continuousAt).neg)
    exact cd.tendsto.comp nx
  obtain ⟨tu, through⟩ := H.tends_u hq
  have fp := Quiet.evalNear (tu.fderiv_right (m := 0) (by
    exact_mod_cast (by omega : 1 ≤ k+2))) near
  have raised := (fp.clm_apply ax).eventually (lt_mem_nhds pos)
  have nu := Quiet.evalNear (H.shifted nz) nx
  have ht := H.entry (sp q) nz
  have diff := Quiet.evalNear (ht.contDiffAt.tendsCAt.sub ht) nx
  rw [sub_self] at diff
  have sep := (Tendsto.add (continuous_rad.continuousAt.tendsto.comp nx) diff).eventually
    (lt_mem_nhds (show 0 < rad (sp q) + 0 by rw [add_zero]; exact rad_pos_iff.mpr nz))
  filter_upwards [facts, nx.eventually (eventually_ne_nhds nz), H.stop, physical H.toRaySet, raised,
    (tendsto_id.prodMk near).eventually through, nu.eventually hood, sep]
    with i facts ny st phys rp info inside sep
  obtain ⟨ym, t0, u0⟩ := facts
  let θ := label y
  have ax : θ.val = dir (sp y) := sph.incl_toSph ny
  have rpos := rad_pos_iff.mpr ny
  have sp_eq : rad (sp y) • θ.val = sp y := by rw [ax, dir, smul_inv_smul₀ rpos.ne']
  have ski : tx 0 (shift sec secA (sp y)) ∈ skin m h :=
    ⟨inside, neg_eq_zero.mp ((info.2 t0).symm.trans u0)⟩
  have sec_eq : secA θ = rad (sp y) := by
    have eq := (H.blade.bottom θ (rad (sp y)+(sec θ - secA θ)) (le_of_lt sep)).mp
      (by rw [add_smul, sp_eq, ax]; exact ski)
    linarith
  have shape : hatch ((-secA) θ, θ) = y := by
    change tx 0 (-(-secA θ) • θ.val) = y
    rw [sec_eq, neg_neg, sp_eq]; simpa only [t0] using tx_sp y
  refine ⟨ny, ?_, shape.symm, by rw [hatch_dot]; exact rp⟩
  exact hatch_space (neg_lt_zero.mpr (sec_eq.symm ▸ rpos))
    (shape.symm ▸ st.sliced y ym) (shape.symm ▸ phys y ym)

/-! ### Solving at the marker -/

/-- Closest-root convention to avoid any gluing of implicit germs. -/
def solve (u : ℝ → ℝ) (b : ℝ) :=
  Classical.epsilon fun t => u t = 0 ∧ ∀ t', u t' = 0 → dist t b ≤ dist t' b

omit H [Eikonal.API] in
lemma closest {n : ℕ∞ω} {R : Hy (V 3 × ℝ → ℝ)} {R₀ : V 3 × ℝ → ℝ}
    {b : V 3 → ℝ} {x} (hn : 1 ≤ n)
    (hc : ContinuousAt b x)
    (ht : TendsCAt n uf (@R) R₀ (x, b x))
    (hr : ∀ᶠ y in 𝓝 x, R₀ (y, b y) = 0)
    {s : ℝ} (dv : HasDerivAt (fun t => R₀ (x, t)) s (b x)) (ds : s ≠ 0) :
    TendsCAt n uf (fun i y => solve (fun t => @R i (y, t)) (b y)) b x ∧
      ∀ᶠ r in uf ×ˢ 𝓝 x, @R r.1 (r.2, solve (fun t => @R r.1 (r.2, t)) (b r.2)) = 0 := by
  obtain ⟨g, g₀, tend, e, root, -, uniq, uniq₀⟩ := ht.exists_implicit hn hr.self_of_nhds (by
    rw [dv.hasFDerivAt.fderiv]
    exact ⟨(LinearEquiv.ofBijective (ContinuousLinearMap.toSpanSingleton ℝ s).toLinearMap
      (show Function.Bijective (· * s) from
      ⟨mul_left_injective₀ ds, fun y => ⟨y / s, div_mul_cancel₀ _ ds⟩⟩)).toContinuousLinearEquiv, rfl⟩)
  have limit : g₀ =ᶠ[𝓝 x] b := by
    filter_upwards [(tendsto_id.prodMk_nhds hc.tendsto).eventually uniq₀, hr] with _ u r using (u r).symm
  have eq : ∀ᶠ r in uf ×ˢ 𝓝 x,
      solve (fun t => @R r.1 (r.2, t)) (b r.2) = g r.1 r.2 := by
    rw [nhds_prod_eq] at uniq
    obtain ⟨_, ei, _, m, h⟩ := mem_prod_iff.mp uniq
    obtain ⟨_, mx, _, mb, h'⟩ := mem_prod_iff.mp m
    obtain ⟨r, pos, ball⟩ := Metric.mem_nhds_iff.mp mb
    have gt := tend.tendsto
    rw [e] at gt
    have bt := hc.tendsto.comp (tendsto_snd (f := uf))
    have nn := (gt.dist bt).add (bt.dist (tendsto_const_nhds (x := b x)))
    filter_upwards [root, nn.eventually (gt_mem_nhds (by simpa using pos)),
      prod_mem_prod ei mx] with ⟨i, y⟩ rt lt inb
    have same t (eq : @R i (y, t) = 0) (le : dist t (b y) ≤ dist (g i y) (b y)) :
        t = g i y :=
      h (a := (i, y, t)) ⟨inb.1, h' ⟨inb.2, ball ((dist_triangle t (b y) (b x)).trans_lt
        ((add_le_add_left le _).trans_lt lt))⟩⟩ eq
    have ok t (eq : @R i (y, t) = 0) : dist (g i y) (b y) ≤ dist t (b y) := by
      by_contra! hj
      exact hj.ne (by rw [same t eq hj.le])
    obtain ⟨zero, le⟩ := Classical.epsilon_spec
      (p := fun t => @R i (y, t) = 0 ∧ ∀ t', @R i (y, t') = 0 → dist t (b y) ≤ dist t' (b y))
      ⟨_, rt, ok⟩
    exact same _ zero (le _ rt)
  exact ⟨tend.congr (eq.mono fun _ h => h.symm) limit,
    (eq.and root).mono fun _ ⟨e, h⟩ => by rw [e, h]⟩

omit [Eikonal.API] in
lemma strip {x} (hx : x ≠ 0) :
    m.Strip a (last (sph.toSph x)) x :=
  ⟨(sub_le_self _ H.a_pos.le).trans (H.lens.early_lt _).le,
    fun _ => (H.lens.last_lt x hx).le.trans (le_add_of_nonneg_right H.a_pos.le)⟩

def cutoff (P' : Phase) (X : V 4 → V 4) (R : ℝ) (last : sph 2 → ℝ) (θ : sph 2) : ℝ :=
  solve (fun t => P'.u (top X R (t, θ))) (last θ)

local notation "C" => cutoff (P) X z.R last
local notation "C_" i:max => cutoff (new i) (@X i) (@z.R i) last

lemma cutoff_local {x} (hx : x ≠ 0) :
    TendsCAt (k+1:ℕ) uf (fun i => (C_ i) ∘ sph.toSph) (last ∘ sph.toSph) x ∧
    ∀ᶠ r in uf ×ˢ 𝓝 x,
      let θ := sph.toSph r.2
      (new r.1).u (top (@X r.1) (@z.R r.1) ((C_ r.1) θ, θ)) = 0 := by
  let b := last ∘ sph.toSph
  let q := tx (b x) x
  let R (i : UIdx) (w : V 3 × ℝ) :=
    (new i).u (top (@X i) (@z.R i) (w.2, sph.toSph w.1))
  obtain ⟨_, hp, hp'⟩ := H.blade.arrive x hx
  have tf : TendsCAt (k+1:ℕ) uf (fun i => capMap (@X i) (@z.R i)) m.track q :=
    (H.tends q (by simpa [q] using hx) (by simpa [q, b] using H.strip hx)).of_le (H.jRoom 1)
  have lo : 1 ≤ ((k+1:ℕ) : ℕ∞ω) := by simp
  have tg := tf.andThen ((H.tends_u hp).1.of_le
    (by exact_mod_cast (by omega : k+1 ≤ k+2)))
  have txT := ((contDiffAt_snd.tx contDiffAt_fst (a := (x, b x))).tendsCAt).andThen tg
  have ht : TendsCAt (k+1:ℕ) uf R (fun w => (-h) (m.track (tx w.2 w.1))) (x, b x) := by
    refine txT.congr ?_ .rfl
    filter_upwards [(continuous_fst.continuousAt.tendsto.comp tendsto_snd).eventually
      (eventually_ne_nhds hx)] with ⟨i, y, t⟩ ne
    have he : (sph.toSph y).val = dir y := sph.incl_toSph ne
    simp only [R, top, capMap, Function.comp_apply, seam, pierAt, angle, sp_tx, he, one_mul]
    rfl
  have d := ((H.tends_u hp).1.contDiffAt.differentiableAt
    (by exact_mod_cast (by omega : k+2 ≠ 0))).hasFDerivAt.comp_hasDerivAt _
      (hasDerivAt_tx_left (tf.contDiffAt.differentiableAt (ne_of_gt (lt_of_lt_of_le zero_lt_one lo))))
  have near : ∀ᶠ y in 𝓝 x, (-h) (m.track (tx (b y) y)) = 0 :=
    (eventually_ne_nhds hx).mono fun y hy => neg_eq_zero.mpr (H.blade.arrive y hy).2.1.2
  exact closest lo ((H.lens.last_cd _).continuousAt.comp (sph.cdAt_toSph (k := 1) hx).continuousAt)
    ht near d (by rw [fderiv_neg]; exact (neg_pos.mpr hp').ne')

lemma cut_tends : CutTends (k+1) (C) last :=
  fun _ hx => (H.cutoff_local hx).1

omit H [Eikonal.API] in
lemma cut_cd {n : ℕ} {u : Hy (sph 2 → ℝ)} {u₀}
    (ht : CutTends n u u₀) : Ev (Cd (sph 2) line n u) := by
  apply ev_forall.mpr
  intro θ
  obtain ⟨θ₀, hθ⟩ := exists_near_of_compactSpace θ
  have near := continuous_subtype_val.continuousAt.tendsto.comp hθ
  have th := ht _ (sph.incl_ne_zero θ₀)
  filter_upwards [(tendsto_id.prodMk near).eventually
    (th.eventually_contDiffAt le_rfl (by simp))] with i cd
  rw [show u = (u ∘ sph.toSph) ∘ sph.incl from
    funext fun x => congrArg u (sph.toSph_incl x).symm]
  exact (sph.cd_incl _ θ).andThen ((cdAt_iff_contDiffAt (flat 3) line).mpr cd)

variable [Lor.PathCalc]

/-! ### Sheet endpoints -/

lemma hit (θ : Hy (sph 2)) :
    Ev ((P).Hit (f.wall μ) L (-secA) (top X z.R) ((C) θ, θ) ∧
      Target m d a δ z.R ((C) θ, θ)) := by
  obtain ⟨θ₀, hθ⟩ := exists_near_of_compactSpace θ
  have nz := sph.incl_ne_zero θ₀
  have near : Near (𝓝 (sph.incl θ₀)) (sph.incl θ) :=
    continuous_subtype_val.continuousAt.tendsto.comp hθ
  obtain ⟨ct, through⟩ := H.cutoff_local nz
  have xu : Near (𝓝 (last θ₀)) ((C) θ) := by
    simpa only [Function.comp_apply, sph.toSph_incl] using Quiet.evalNear ct near
  let x : Hy cyl := ((C) θ, θ)
  let q := cylMap (last θ₀, θ₀)
  let y : Hy (V 4) := top X z.R x
  have zero : Ev ((P).u y = 0) := by
    have z := (tendsto_id.prodMk near).eventually through
    simp only [sph.toSph_incl] at z
    exact z
  have late : Ev (x.1 ≤ m.late x.2.1 - δ) := by
    have xn := (H.lens.last_cd _).continuousAt.tendsto.comp hθ
    filter_upwards [Tendsto.eventually_lt xu (xn.add_const δ)
      (lt_add_of_pos_right _ H.δ_pos)] with _ lt
    exact lt.le.trans (by simpa [x, le_sub_iff_add_le, two_mul, add_assoc] using H.gap θ)
  have tar := target H.toRaySet (x := x) xu (H.lens.early_lt θ₀) (late.mono fun h _ => h)

  have xn : Near (𝓝 q) (cylMap x) :=
    (continuous_fst.tx continuous_snd).continuousAt.tendsto.comp (Tendsto.prodMk_nhds xu near)
  have ha : TendsCAt (k+1:ℕ) uf (fun i => capMap (@X i) (@z.R i)) m.track q :=
    (H.tends q (by simpa [q, cylMap] using! nz)
      (by simpa [q, cylMap, sph.toSph_incl] using! H.strip nz)).of_le (H.jRoom 1)
  have ne : Near (𝓝 (m.track q)) y := by
    simp only [y, top_capMap, Function.comp_apply]; exact Quiet.evalNear ha xn
  have arr := H.blade.arrive _ nz
  dsimp only at arr
  rw [sph.toSph_incl] at arr
  have hp : m.track q ∈ skin m h := arr.2.1

  obtain ⟨life, q₀, hq₀, hz, foot⟩ := H.backward hp ne
  have path : Ev (0 < y 0 ∧ ∀ t ∈ Icc 0 (y 0), (P).follow y t ∈ L) := by
    filter_upwards [life, H.stop, physical H.toRaySet, tar] with _ l st phys tar
    exact ⟨st.pos _ tar.mark tar.rad, stays_flow st.piece phys rfl l (st.marker _ tar.mark)⟩
  have root := H.root hq₀ hz foot (by
    filter_upwards [life, path, zero] with _ l path z
    exact ⟨path.2 _ (left_mem_Icc.mpr path.1.le), l.time, l.level.trans z⟩)

  -- sign against the retarded-time derivative
  have lo : 1 ≤ ((k+1:ℕ) : ℕ∞ω) := by simp
  have pos : Ev (0 < fderiv ℝ (P).u y (pd 0 (capMap X z.R) (cylMap x))) := by
    have u := Quiet.evalNear ((H.tends_u hp).1.fderiv_right (m := 0) (by
      exact_mod_cast (by omega : 0+1 ≤ k+2))) ne
    have v := Quiet.evalNear (ha.fderiv_right (m := 0) lo) xn
    exact (u.clm_apply (v.clm_apply (a := Pi.single 0 1) tendsto_const_nhds)).eventually
      (lt_mem_nhds (by rw [fderiv_neg]; exact neg_pos.mpr arr.2.2))

  filter_upwards [tar, path, zero, life, root, pos, H.pier.ok, z.positive, H.μ_pos,
    (tendsto_id.prodMk xn).eventually (ha.eventually_contDiffAt lo (by decide))]
    with _ tar path zero life root pos ok hr hm hc
  obtain ⟨cd, space⟩ := top_ok ok (lo.trans (H.jRoom 1)) hr hm tar.gap tar.lane
  have low : (P).k + (1:ℕ∞ω) ≤ j := by
    rw [← Nat.cast_add_one]; exact H.jRoom 1
  exact ⟨⟨cd.of_le low, space, by erw [← top_dot hc] at pos; exact pos,
    path.1, zero, life, path.2, root⟩, tar⟩

theorem fold :
    ∃ cut : Hy (sph 2 → ℝ), CutTends k cut last ∧
      Ev (OnCut (2*z.R) 1 cut {p | rad (sp p) < d.cut z.R} ∧
        Sail (f.wall μ) L k hatch (-secA) (top X z.R) cut) := by
  refine ⟨(C), H.cut_tends.of_le (by omega), ?_⟩
  have hh : Ev (∀ θ, (P).Hit (f.wall μ) L (-secA) (top X z.R) ((C) θ, θ) ∧
      Target m d a δ z.R ((C) θ, θ)) := ev_forall.mpr H.hit
  filter_upwards [hh, cut_cd H.entry, cut_cd H.cut_tends, physical H.toRaySet]
    with _ all dc cd phys
  have stage : (P).Stage (f.wall μ) L (-secA) (top X z.R) (C) := {
    metric := rfl
    physical := phys
    entry := by
      intro θ
      have ng : CdAt line line 1 (fun x => -(x : ℝ)) (secA θ) :=
        (cdAt_iff_contDiffAt line line).mpr contDiffAt_id.neg
      exact ((dc θ).of_le (show 1 ≤ _ by exact_mod_cast (by omega : 1 ≤ k+32))).andThen ng
    cd := by rw [← Nat.cast_add_one]; exact cd
    hit := fun θ => (all θ).1
  }
  exact ⟨fun θ => (all θ).2.rad, stage.sail⟩

end Setting
end Fold

theorem makeCoreRayAPI [Eikonal.API] [Lor.PathCalc] [Lor.GeoAPI] : CoreRayAPI where
  quiet ready lens := Quiet.quiet ready lens
  fold ready lens gap _ _ high _ entry := by
    obtain ⟨_, blade⟩ := lens.horizon
    exact Fold.Setting.fold ⟨ready, lens, gap, blade, high, entry⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.CoreRay.makeCoreRayAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.CoreRay
