module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.CoreRay.Sheet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APICoreRay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPrimerBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManForward
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Reaching the exit marker by rays

Helpers common to both ray tasks; the quiet case.
Compare AD ray markers.

* Common: `metric_tends`, `sliced_eventually` at points of
  the model core; a marker label close to one in range satisfies
  `Target`.
* For the quiet task:
  * `follow`: stability of a geodesic,
  * `ray`: reading a link in the stopped piece,
  * `latch`: reading the stamp,
  * `landing`: a ray traced to the marker, starting with an
    actual light vector already normalized and converging,
  * `quiet`: for all launch points and light vectors.

No second crossing test:
stopping and backward closure get the entire segment into the piece.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.CoreRay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Ultra _root_.Filter _root_.Set Ray
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {m : Model} {s j : ℕ∞ω} {d : Bend} {ρ a δ : ℝ} {z : Depth}
  {f : Hy Rig} {μ : Hy ℝ} {X : Hy (V 4 → V 4)} {L : Hy (Set (V 4))}

section Common
open scoped Ultra.Grow
variable (H : RaySet m s j d ρ a δ z f μ X L)
include H

omit H in
lemma Rtop (z : Depth) : Near atTop z.R := by
  exact tendsto_atTop.mpr fun c => show Ev (c ≤ z.R) by ugrow [z.gap, z.positive]

lemma metric_tends {p : V 4} (hp : p ∈ m.K) {n : ℕ} (low : (n : ℕ∞ω) ≤ s) :
    TendsCAt n uf (fun i => (@f i).g) m.f.g p := by
  refine .of_nearJet fun y hy => ?_
  have mem : Ev (y ∈ Metric.thickening ρ m.K) :=
    hy.eventually (Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening H.ρ_pos _ hp))
  exact .of_jnorm_sub hy ((H.through.cd y mem).mono fun cd => cd.of_le low)
    ((H.valid.exact_ hp).self_of_nhds.cd_g.of_le low) (near_zero_iff.mpr (H.through.close y mem n low))

lemma sliced_eventually {p : V 4} (hp : p ∈ m.K) :
    ∀ᶠ r in uf ×ˢ 𝓝 p, Sliced ((@f r.1).g r.2) :=
  (metric_tends H hp (n := 0) (by simp)).tendsto.eventually_sliced
    ((H.valid.exact_ hp).self_of_nhds.sliced)
    (Eventually.of_forall fun _ => (isSymm_eta _).pull _)

lemma physical : Ev (∀ p ∈ L, 0 < (f.wall μ).Ω p) := by
  filter_upwards [H.stop, H.μ_pos] with _ st pos p mem using div_pos (st.mem p mem).2.2 pos

structure Target (m : Model) (d : Bend) (a δ R : ℝ) (x : cyl) : Prop where
  gap : x.1 < 2 * R
  rad : rad (sp (seam (2*R) 1 x)) < d.cut R
  lane : seam (2*R) 1 x ∈ m.Lane a R
  mark : seam (2*R) 1 x ∈ m.Marker d δ R

lemma target {x : Hy cyl} {u : ℝ} (hu : Near (𝓝 u) x.1)
    (lo : m.sl.early < u)
    (hi : Ev (m.quiet = false → x.1 ≤ m.late x.2.1 - δ)) :
    Ev (Target m d a δ z.R x) := by
  have de := H.δ_pos
  have aw := H.a_pos
  have last := H.bend.cut_lim.comp (Rtop z)
  have gap : Ev (x.1 < 2 * z.R) := by
    filter_upwards [hu.eventually (gt_mem_nhds (show u < u+1 by linarith)),
      (Rtop z).eventually (eventually_ge_atTop ((u+1)/2))] with _ hx hr
    linarith
  filter_upwards [gap, hu.eventually (lt_mem_nhds lo), hi, z.positive, last.eventually_lt hu lo]
    with i gap lo hi pos short
  have shp := (seam_sp gap).1
  have ae : angle (seam (2*z.R) 1 x) = x.2.1 := by
    rw [angle, seam, sp_tx, one_mul, dir_smul (sub_pos.mpr gap), dir]
    rw [show rad x.2.1 = 1 from sph.rad_incl _, inv_one, one_smul]
  have time : seam (2*z.R) 1 x 0 = _ := show _ = 2*z.R from rfl
  have sl : slip (seam (2*z.R) 1 x) = x.1 := by rw [slip, time, shp, sub_sub_cancel]
  dsimp at short
  have rd : rad (sp (seam (2*z.R) 1 x)) < d.cut z.R := by rw [shp]; linarith
  refine ⟨gap, rd, ⟨by rw [time]; constructor <;> linarith, ?_⟩, time, rd.le, by rwa [sl, ae]⟩
  rw [sl, ae]
  exact ⟨by linarith, fun q => by linarith [hi q]⟩

end Common

lemma open_prod {E ι : Type} [TopologicalSpace E] {t : Filter ι} {x : E} {D : ι → Set E}
    (h : ∀ᶠ y in t ×ˢ 𝓝 x, y.2 ∈ D y.1) :
    ∀ᶠ y in t ×ˢ 𝓝 x, y.2 ∈ interior (D y.1) := by
  obtain ⟨S, hS, T, hT, hm⟩ := mem_prod_iff.mp h
  exact mem_prod_iff.mpr ⟨S, hS, interior T, isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hT),
    fun y hy => interior_mono (show T ⊆ D y.1 from fun w hw => hm (a:= (y.1, w)) ⟨hy.1, hw⟩) hy.2⟩

/-! ### Rays: flow through a crossing -/

namespace Quiet
open Ultra.Extensions

abbrev State := V 4 × V 4
abbrev Event := ℝ × State

def zone (f : Rig) := interior {p | ContDiffAt ℝ 2 f.g p ∧ Sliced (f.g p)}

lemma inside {f : Rig} {p} (hp : p ∈ zone f) : ContDiffAt ℝ 2 f.g p ∧ Sliced (f.g p) :=
  by have h := interior_subset hp; exact h

def accel (f : Rig) (e : Event) : State :=
  (e.2.2, -Coord.christApply f.g e.2.1 e.2.2 e.2.2)

def fly (f : Rig) := ode {e : Event | e.2.1 ∈ zone f} (accel f)

lemma accel_tends {f : Hy Rig} {g : Rig} (e : Event) (he : e.2.1 ∈ zone g)
    (h : TendsCAt 2 uf (fun i => (@f i).g) g.g e.2.1) :
    TendsCAt 1 uf (fun i => accel (@f i)) (accel g) e := by
  have hd := (tendsCAt_id (l := uf) (n := 1) (x := e)).snd
  exact hd.snd.prodMk ((hd.fst.prodMk (hd.snd.prodMk hd.snd)).andThen
    (h.christApply le_rfl (inside he).2.det_ne _ _)).neg

lemma good (g : Rig) : (fly g).Good :=
  ode_good_of_contDiffOn (isOpen_interior.preimage (continuous_fst.comp continuous_snd))
    fun e he => (accel_tends (f := g) e he (inside he).1.tendsCAt).contDiffAt.contDiffWithinAt

variable (H : RaySet m s j d ρ a δ z f μ X L)
include H

lemma reg {p} (hp : p ∈ m.K) :
    p ∈ zone m.f ∧
    TendsCAt 2 uf (fun i => (@f i).g) m.f.g p ∧
    ∀ᶠ r in uf ×ˢ 𝓝 p, r.2 ∈ zone (@f r.1) := by
  have lo : 2 ≤ s := (by decide : (2:ℕ∞ω) ≤ 32).trans (H.low.trans H.le)
  have ht := metric_tends H hp (n := 2) lo
  exact ⟨mem_interior_iff_mem_nhds.mpr ((H.valid.exact_ hp).mono fun _ h => ⟨h.cd_g.of_le lo, h.sliced⟩),
    ht, open_prod (D := fun i => {q | ContDiffAt ℝ 2 (@f i).g q ∧ Sliced ((@f i).g q)})
       ((ht.eventually_contDiffAt le_rfl (by decide)).and (sliced_eventually H hp))⟩

def path (g : Rig) (y : State) := (fly g).flow 0 y

lemma follow [Lor.GeoAPI] {γ : ℝ → Tangent (flat 4)} {T : ℝ} (ht : 0 < T)
    (hγ : (Lor.ofSlice m.f.g).GeoOn γ (Icc 0 T))
    (mem : ∀ t ∈ Icc 0 T, (γ t).base ∈ m.K)
    {y₀ : State} (start : γ 0 = ⟨y₀.1, y₀.2⟩) {y : Hy State} (hy : Near (𝓝 y₀) y) :
    path m.f y₀ T = ((γ T).base, (γ T).vec) ∧
    HasDerivAt (fun t => (path m.f y₀ t).1) (γ T).vec T ∧
    TendsCAt 1 uf (fun i => path (@f i) (@y i)) (path m.f y₀) T ∧
    ∀ᶠ t in uf ×ˢ 𝓝 T, (fly (@f t.1)).Lives 0 (@y t.1) t.2 := by
  let v : ℝ → State := fun t => ((γ t).base, (γ t).vec)
  have vb : v 0 = y₀ := Prod.ext (congrArg Tangent.base start) (congrArg Tangent.vec start)
  rw [← uIcc_of_le ht.le] at hγ mem
  have sol : (fly m.f).Sol v (uIcc 0 T) := by
    intro t ht
    obtain ⟨a, b⟩ := (Lor.geoOn_flat_iff _).mp hγ t ht
    exact ⟨(reg H (mem t ht)).1, a.prodMk b⟩
  have life := (good m.f).lives_of_sol isPreconnected_uIcc sol left_mem_uIcc right_mem_uIcc
  have eqf := fun t ht => (good m.f).eq_of_sol isPreconnected_uIcc sol left_mem_uIcc (t := t) ht
  rw [vb] at life eqf
  have track := fun t ht => reg H (p := ((fly m.f).flow 0 y₀ t).1) (by rw [eqf t ht]; exact mem t ht)
  obtain ⟨tend, live⟩ := (good m.f).tendsCAt_flowMap life
    (l := uf) (Eventually.of_forall (fun i => good (@f i))) le_rfl (by decide)
    (fun t ht => by
      have near : Tendsto (fun x : UIdx × Event => (x.1, x.2.2.1))
          (uf ×ˢ 𝓝 (t, (fly m.f).flow 0 y₀ t)) _ :=
        tendsto_fst.prodMk (continuous_snd.fst.continuousAt.tendsto.comp tendsto_snd)
      have h := near.eventually (track t ht).2.2
      exact h)
    (fun t ht => accel_tends _ (track t ht).1 (track t ht).2.1)
  refine ⟨eqf T right_mem_uIcc, ?_,
    ((tendsCAt_const tendsto_const_nhds).prodMk ((tendsCAt_const hy).prodMk tendsCAt_id)).andThen tend,
    (tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds ((Tendsto.comp hy tendsto_fst).prodMk_nhds tendsto_snd))).eventually live⟩
  have hd := (ContinuousLinearMap.fst ℝ (V 4) (V 4)).hasFDerivAt.comp_hasDerivAt _
    ((good m.f).hasDerivAt life)
  change HasDerivAt (fun t => (path m.f y₀ t).1) ((fly m.f).flow 0 y₀ T).2 T at hd
  rwa [eqf T right_mem_uIcc] at hd

omit H

/-! ### Reading a ray -/

abbrev tan (y : State) : Tangent (flat 4) := ⟨y.1, y.2⟩

lemma ray [Lor.GeoAPI] [Lor.PathCalc] {g : Rig} {r : ℝ} {K k}
    (piece : (g.piece r K).Ok k) (phys : ∀ p ∈ K, 0 < (g.wall r).Ω p)
    {y : State} (light : Light (g.wall r) (tan y)) (init : y.1 0 = 0)
    {T} (ht : 0 < T) (life : (fly g).Lives 0 y T)
    (endpt : (path g y T).1 ∈ K) :
    Link (g.wall r) K (tan y) (tan (path g y T)) := by
  let G := Lor.ofSlice g.g
  let γ := fun t => tan (path g y t)
  have start : γ 0 = tan y := congrArg tan ((fly g).flow_self 0 y)
  have greg : G.Regular 2 (zone g) :=
    Lor.regular_ofSlice (fun _ h => (inside h).2) isOpen_interior
      fun _ h => (inside h).1.contDiffWithinAt
  have shorter (t) (hc : t ∈ Icc 0 T) : (fly g).Lives 0 y t :=
    (good g).uIcc_life life (by rwa [uIcc_of_le ht.le])
  have inZone : MapsTo (fun t => (γ t).base) (Icc 0 T) (zone g) :=
    fun _ hc => (good g).finish (shorter _ hc)
  have der (t) (hc : t ∈ Icc 0 T) :
      HasDerivAt (fun r => ((γ r).base : V 4)) (γ t).vec t :=
    (ContinuousLinearMap.fst ℝ (V 4) (V 4)).hasFDerivAt.comp_hasDerivAt _
      ((good g).hasDerivAt (shorter t hc))
  have geo : G.GeoOn γ (Icc 0 T) := by
    rw [Lor.geoOn_flat_iff]
    intro t hc
    exact ⟨(der _ hc).hasDerivWithinAt,
      ((ContinuousLinearMap.snd ℝ (V 4) (V 4)).hasFDerivAt.comp_hasDerivAt _
        ((good g).hasDerivAt (shorter t hc))).hasDerivWithinAt⟩
  have prop (t) (hc : t ∈ Icc 0 T) : G.IsCausal (γ t) ∧ 0 < (γ t).vec 0 := by
    have seg : uIcc 0 t ⊆ Icc 0 T := by
      rw [uIcc_of_le hc.1]; exact Icc_subset_Icc le_rfl hc.2
    have vc : G.IsCausal (γ t) :=
      geo.isCausal greg inZone seg (by rw [start]; exact light.1)
    refine ⟨vc, (inside (inZone hc)).2.causal_pos vc ?_⟩
    rw [← geo.flow_sub greg inZone seg]
    exact (geo.lives inZone seg).flow_vec_ne_zero greg (by rw [start]; exact light.2.2)
  have path : G.CausalOn (fun t => (γ t).base) (Icc 0 T) :=
    .of_hasVelWithinAt fun _ hc => ⟨_, geo.hasVelWithinAt hc, (prop _ hc).1⟩
  have scalar := fun t hc => hasDerivAt_pi.mp (der t hc) 0
  have tm : StrictMonoOn (fun t => (γ t).base 0) (Icc 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun t hc => (scalar t hc).continuousAt.continuousWithinAt)
    intro t ht
    rw [(scalar t (interior_subset ht)).deriv]; exact (prop t (interior_subset ht)).2
  have stays := stays_rig piece phys path endpt (fun t hc => by
    calc
      0 = (γ 0).base 0 := by rw [start]; exact init.symm
      _ < _ := tm (left_mem_Icc.mpr ht.le) ⟨hc.1.le, hc.2⟩ hc.1)
  exact ⟨light, T, ht, γ, geo, stays, fun t hc => phys _ (stays t ⟨hc.1, hc.2.le⟩),
    start, rfl, 1, zero_lt_one, (one_smul ..).symm⟩

def pullMomentum (g : Rig) (y : State) (A : V 4 → V 4) (q : V 4) : V 4 :=
  fun i => bil (g.g y.1) y.2 (pd i A q)

lemma latch {g : Rig} {r : ℝ} {y : State} {A : V 4 → V 4} {x : cyl}
    (hc : ContDiffAt ℝ 1 A (cylMap x))
    (hs : Space (g.wall r) (A ∘ cylMap) x)
    (he : y.1 = A (cylMap x))
    (p : V 4) (hp : p = pullMomentum g y A (cylMap x)) (neg : p 0 < 0) :
    Latch (g.wall r) (A ∘ cylMap) (x, (p 0)⁻¹ • sp p) (tan y) := by
  refine ⟨hs, he, -p 0, neg_pos.mpr neg, fun v => ?_⟩
  simp only [neg_mul, neg_neg]
  rw [(cyl_cd x).jac_andThen ((cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr hc),
    ← Matrix.mulVec_mulVec, jac_flat_mulVec, ← smul_eq_mul, ← smul_dotProduct, ← tx_smul, mul_one, smul_inv_smul₀ neg.ne, tx_sp, hp]
  generalize jac cyl (flat 4) cylMap x *ᵥ v = w
  have eqn : w = ∑ i, w i • Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [eqn, map_sum, bil_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, bil_smul_right, mul_comm]
  rfl

/-! ### Transversal crossing -/

/-- The marker labels are in cylinder coordinates, but `capMap` is
defined in all four coordinates. To solve the matching problem,
use the extra radial direction in label space for a change in
arrival time; in this form `inj` says we have a transverse crossing. -/
lemma cross {A : Hy (V 4 → V 4)} {A₀} {q : V 4} {t : ℝ}
    {g : Hy (ℝ → V 4)} {g₀}
    (ha : TendsCAt 1 uf (@A) A₀ q)
    (hg : TendsCAt 1 uf (@g) g₀ t)
    (he : g₀ t = A₀ q) {v} (dv : HasDerivAt g₀ v t)
    (inj : Function.Injective (fun w => fderiv ℝ A₀ q w - (sp q ⬝ᵥ sp w) • v)) :
    ∃ y : Hy (V 4), ∃ τ : Hy ℝ, Near (𝓝 q) y ∧ Near (𝓝 t) τ ∧ Ev (A y = g τ) := by
  let d : V 4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun w => sp q ⬝ᵥ sp w
      map_add' := fun _ _ => dotProduct_add ..
      map_smul' := fun _ _ => dotProduct_smul .. }
  let b := t - d q
  let h := fun y => d y + b
  have e : h q = t := add_sub_cancel ..
  rw [← e] at hg he dv
  have cd : ContDiffAt ℝ 1 h q := d.contDiff.contDiffAt.add contDiffAt_const
  have tend := ha.sub (cd.tendsCAt.andThen hg)
  have der := (ha.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.sub
    (dv.hasFDerivAt.comp (f := h) q (d.hasFDerivAt.add_const b))
  obtain ⟨inv, _, ti, -, left, right, -⟩ := tend.exists_inverse le_rfl (by
    change (fderiv ℝ (A₀ - g₀ ∘ h) q).IsInvertible
    rw [der.fderiv]
    have aux (M : V 4 →L[ℝ] V 4) (h : Function.Injective M) : M.IsInvertible :=
      ⟨(LinearEquiv.ofBijective M.toLinearMap
        ⟨h, LinearMap.surjective_of_injective h⟩).toContinuousLinearEquiv, rfl⟩
    exact aux _ inj)
  rw [he, sub_self] at ti right
  let y : Hy (V 4) := fun [i : UIdx] => inv i 0
  have ny : Near (𝓝 q) y := by
    have le := left.self_of_nhds
    rw [he, sub_self] at le
    have hh := ti.tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)
    rwa [le] at hh
  exact ⟨y, h y, ny, e ▸ cd.continuousAt.tendsto.comp ny,
    (right.curry.mono fun _ hi => sub_eq_zero.mp hi.self_of_nhds)⟩

def Landed (g : Rig) (r : ℝ) (K : Set (V 4)) (d : Bend) (X : V 4 → V 4)
    (R c C : ℝ) (p : Tangent (flat 4)) : Prop :=
  ∃ q, Link (g.wall r) K p q ∧ ∃ z ∈ {z ∈ cap c C | rad (sp (seam (2*R) 1 z.1)) < d.cut R},
    Latch (g.wall r) (top X R) z q

variable {c : ℝ}

lemma evalNear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞ω} {f : Hy (E → F)}
    {f₀ : E → F} {x : Hy E} {x₀ : E}
    (h : TendsCAt k uf (@f) f₀ x₀) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (f₀ x₀)) (f x) :=
  h.tendsto.comp (tendsto_id.prodMk hx)

include H in
lemma landing [Lor.GeoAPI] [Lor.PathCalc]
    (lens : QuietLens m c) {u v} (hu : rad u ≤ 1) (hv : v 0 = 1)
    (hnull : bil (m.f.g (tx 0 u)) v v = 0)
    {y : Hy State} (near : Near (𝓝 (tx 0 u, v)) y)
    (light : Ev (Light (f.wall μ) (tan y) ∧ y.1 0 = 0)) :
    ∃ C : ℝ, Ev (Landed f μ L d X z.R c C (tan y)) := by
  obtain ⟨q, lo, hi, rad, γ, T, ht, hγ, start, mem, last, neg, inj⟩ := lens.follow u hu v hv hnull
  have nz : sp q ≠ 0 := rad_pos_iff.mp (by rw [rad]; norm_num)
  obtain ⟨endpt, dv, tend, life⟩ := follow H ht hγ mem start near
  have de := H.a_pos
  have one := (by decide : (1:ℕ∞ω) ≤ 32).trans H.low
  have ha : TendsCAt 1 uf (fun i => capMap (@X i) (@z.R i)) m.track q :=
    (H.tends q nz ⟨by linarith, by simp [lens.quiet]⟩).of_le one
  obtain ⟨b, τ, hb, hτ, arr⟩ := cross ha tend.fst (by rw [endpt, last]) dv inj
  let x : Hy cyl := (b 0, sph.toSph (sp b))
  have xu : Near (𝓝 (q 0)) x.1 := tendsto_pi_nhds.mp hb 0
  have cx : Ev (x.2.1 = dir (sp b)) := by
    filter_upwards [(continuous_sp.continuousAt.tendsto.comp hb).eventually (eventually_ne_nhds nz)]
      with _ hn using sph.incl_toSph hn
  have xn : Near (𝓝 q) (cylMap x) := by
    have bang : Near (𝓝 (sp q)) (dir (sp b)) := by
      simpa only [show dir (sp q) = sp q by rw [dir, rad, inv_one, one_smul]] using!
        (contDiffAt_dir (k := 1) nz).continuousAt.tendsto.comp (continuous_sp.continuousAt.tendsto.comp hb)
    have be : Near (𝓝 (sp q)) x.2.1 := Tendsto.congr' (cx.mono fun h => h.symm) bang
    have h := (continuous_fst.tx continuous_snd).continuousAt.tendsto.comp
      (Tendsto.prodMk_nhds xu be)
    rw [tx_sp] at h; exact h
  have he : Ev ((path f y τ).1 = top X z.R x) := by
    filter_upwards [cx, arr] with _ h e
    rw [← e]
    simp only [top, seam, capMap, pierAt, Function.comp_apply, h, one_mul]
    rfl
  -- Momentum convergence after normalizing the labels onto the sphere.
  let y₀ : State := ((γ T).base, (γ T).vec)
  let p := pullMomentum m.f y₀ m.track q
  let v' : Hy (V 4) := pullMomentum f (path f y τ) (capMap X z.R) (cylMap x)
  have nτ := tendsto_id.prodMk hτ
  have nx := tendsto_id.prodMk xn
  have np : Near (𝓝 p) v' := by
    have ne : Near (𝓝 y₀) (path f y τ) := by
      unfold y₀; rw [← endpt]; exact evalNear tend hτ
    have mg := evalNear (reg H (mem _ (right_mem_Icc.mpr ht.le))).2.1 ne.fst
    exact tendsto_pi_nhds.mpr fun i => Filter.Tendsto.bil mg ne.snd
      (Near.clm_apply (evalNear (ha.fderiv_right (m := 0) le_rfl) xn) (tendsto_const_nhds (x := Pi.single i 1)))
  have n0 := tendsto_pi_nhds.mp np 0
  have p0 : p 0 < 0 := by
    rw [← last] at neg; exact neg
  have nh := (n0.inv₀ p0.ne).smul (continuous_sp.continuousAt.tendsto.comp np)
  refine ⟨‖(p 0)⁻¹ • sp p‖ + 1, ?_⟩
  filter_upwards [life |> nτ.eventually, hτ.eventually (lt_mem_nhds ht),
    H.stop, physical H, light, target H (x := x) xu lo (.of_forall (by intro; simp [lens.quiet])), he,
    (Tendsto.abs xu).eventually (gt_mem_nhds hi),
    nh.norm.eventually (ge_mem_nhds (lt_add_one _)), n0.eventually (gt_mem_nhds p0),
    H.pier.ok, z.positive, H.μ_pos, nx.eventually (ha.eventually_contDiffAt le_rfl (by decide))]
    with i live ht st phys light hg he hi bound neg ok hr pos hc
  refine ⟨_, ray st.piece phys light.1 light.2 ht live (by rw [he]; exact st.marker _ hg.mark),
    (x, (v' 0)⁻¹ • sp v'), ⟨⟨le_of_lt hi, bound⟩, hg.rad⟩, ?_⟩
  have hs := (top_ok ok one hr pos hg.gap hg.lane).2
  rw [top_capMap] at hs he ⊢
  exact latch hc hs he v' rfl neg

def Works (g : Rig) (r : ℝ) (K : Set (V 4)) (d : Bend) (X : V 4 → V 4)
    (R c C : ℝ) : Prop :=
  ∀ (x : V 3) (v : V 4), rad x ≤ 1/5 → v 0 = 1 →
    Light (g.wall r) (tan (tx 0 x, v)) → Landed g r K d X R c C (tan (tx 0 x, v))

lemma feed [Lor.GeoAPI] {g r K d X R c C}
    (h : Works g r K d X R c C)
    (mem : ∀ x, rad x ≤ 1/5 → tx 0 x ∈ K ∧ Sliced (g.g (tx 0 x))) :
    Feed (g.wall r) K (tx 0) {x | rad x ≤ 1/5} (top X R)
      {z ∈ cap c C | rad (sp (seam (2*R) 1 z.1)) < d.cut R} := by
  refine ⟨fun x hx => (mem x hx).1, ?_⟩
  rintro ⟨p, v⟩ ⟨x, hx, hp⟩ li
  change tx 0 x = p at hp
  subst p
  have sl := (mem _ hx).2
  have n : bil (g.g (tx 0 x)) v v = 0 := li.2.1
  let a := v 0
  let w := a⁻¹ • v
  have pos : 0 < a := sl.causal_pos li.1 li.2.2
  have tick : w 0 = 1 := inv_mul_cancel₀ pos.ne'
  have nn : bil (g.g (tx 0 x)) w w = 0 := by rw [bil_smul_smul, n, mul_zero]
  have light : Light (g.wall r) (tan (tx 0 x, w)) :=
    ⟨sl.causal_iff.mpr ⟨nn.le, zero_le_one.trans tick.ge⟩,
     nn, fun e => one_ne_zero (tick.symm.trans (congrFun e 0))⟩
  obtain ⟨q, ⟨-, T, tpos, γ, geo, seg, inside, start, hit, b, bpos, hv⟩, lock⟩ := h x w hx tick light
  have slope : MapsTo (fun t => a*t) (Icc 0 (T/a)) (Icc 0 T) :=
    fun _ ht => ⟨mul_nonneg pos.le ht.1, (le_div_iff₀' pos).mp ht.2⟩
  refine ⟨q, ⟨li, T/a, div_pos tpos pos, _, geo.scale a slope,
    fun _ ht => seg _ (slope ht),
    fun _ ht => inside _ ⟨mul_nonneg pos.le ht.1, (lt_div_iff₀' pos).mp ht.2⟩, ?_, ?_, a*b, mul_pos pos bpos, ?_⟩, lock⟩
  · rw [mul_zero, start]
    exact Tangent.ext rfl (smul_inv_smul₀ pos.ne' v)
  · rw [mul_div_cancel₀ _ pos.ne']; exact hit
  · rw [mul_div_cancel₀ _ pos.ne', mul_smul, ← hv]
    rfl

include H in
lemma quiet [Lor.GeoAPI] [Lor.PathCalc] (lens : QuietLens m c) :
    ∃ C : ℝ, Ev (Feed (f.wall μ) L (tx 0) {x | rad x ≤ 1/5}
      (X ∘ seam (2*z.R) 1) {z' ∈ cap c C |
        rad (sp (seam (2*z.R) 1 z'.1)) < d.cut z.R}) := by
  suffices ∃ C : ℝ, Ev (Works f μ L d X z.R c C) by
    obtain ⟨C, w⟩ := this
    refine ⟨C, ?_⟩
    filter_upwards [w, H.stop,
      (H.bend.index_lim.comp (H.bend.cut_top.comp (Rtop z))).eventually (lt_mem_nhds lens.radius)]
      with _ w st gap
    refine feed w fun x hx => ?_
    have hx' := hx.trans (by norm_num : (1:ℝ)/5 ≤ 1)
    have mem := (st.bottom x).mpr ⟨lens.bottom x hx', hx'.trans gap.le⟩
    exact ⟨mem, st.sliced _ mem⟩
  by_contra! no
  obtain ⟨n, hn, bad⟩ := overspill (fun k => ¬ Works f μ L d X z.R c k) (fun k => ev_not.mpr (no k))
  unfold Works at bad
  simp only [not_forall, exists_prop] at bad
  obtain ⟨x, hx⟩ := ev_exists.mp bad
  obtain ⟨v, bad⟩ := ev_exists.mp hx
  obtain ⟨u, hu, hx⟩ := (isCompact_rad_le (1/5)).exists_near (x := x) bad.left
  have hu' := (show rad u ≤ 1/5 from hu).trans (by norm_num : (1:ℝ)/5 ≤ 1)
  have mem := lens.bottom u hu'
  have xt : Near (𝓝 (tx 0 u)) (tx 0 x) :=
    (continuous_const.tx continuous_id').continuousAt.tendsto.comp hx
  have mg := evalNear (reg H mem).2.1 xt
  obtain ⟨C, -, speed⟩ := (inside (reg H mem).1).2.eventually_speed
  have step : Ev (v 0 = 1) := bad.right.left
  have light := bad.right.right.left
  have null : Ev (bil (f.g (tx 0 x)) v v = 0) := light.mono fun h => h.2.1
  have bound : Ev (v ∈ Metric.closedBall 0 C) := by
    filter_upwards [mg.eventually speed, step, null] with _ sp hv eq
    simpa [hv] using sp v (by rw [hv]; exact zero_le_one) eq.le
  obtain ⟨w, -, hv⟩ := (isCompact_closedBall ..).exists_near bound
  have tick := tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp hv 0) tendsto_const_nhds step
  have eq := tendsto_nhds_unique_of_eventuallyEq (Filter.Tendsto.bil mg hv hv) tendsto_const_nhds null
  obtain ⟨B, land⟩ := landing H lens hu' tick eq (Tendsto.prodMk_nhds xt hv)
    (light.mono fun h => ⟨h, rfl⟩)
  apply (ev_not.mp bad.right.right.right)
  filter_upwards [land, (tendsto_natCast_atTop_atTop.comp hn).eventually (eventually_ge_atTop B)]
    with _ land hb
  obtain ⟨q, l, z, ⟨⟨hw, hc⟩, hg⟩, lat⟩ := land
  exact ⟨q, l, z, ⟨⟨hw, hc.trans hb⟩, hg⟩, lat⟩

end Quiet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.CoreRay
