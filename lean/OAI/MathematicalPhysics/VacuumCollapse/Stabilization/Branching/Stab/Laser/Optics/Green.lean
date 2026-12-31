module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.Threat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Readout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics

/-!
# Control of moving protected webs

Clearance certificates for moving transverse crossings at the red ray
(Ho, particularly protection of bridges, write-crossings, and socket
rays); tools for Hausdorff thinness and periodic cutoffs.

We test transversality of moving sets on halos by `Clear`. This approach
does not presuppose a uniform metric clearance of lane support from the
protected web: the web can contain points of the limiting lane closure
(the red ray). Instead, halo transversality excludes intersections after
perturbation against sets that approach strictly tangentially to the red
ray at scales not as small as the red displacement. For the necessary
uniformity, even the periodic compactness and transversality conditions
on the stationary web can be discharged by the same certificate.

The critical step when proving `Clear` for socket rays in the vicinity of
a red crossing (write) is `Clear.cross`. We do not need to identity-align
the crossings: they persist exactly but move. A moving secant tends to
the limiting, transverse velocity difference. The application will be to
the trajectories of a *slow* metric for which we have strong convergence;
we will then transfer the markings to the actual metric using an agreement
on a neighborhood of the new protected web (obtained via this argument).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions

section
open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab

open _root_.Set _root_.Filter MeasureTheory SmoothBranching.Ultra
open scoped Topology

/-! ### Echo reduction, norm estimates -/

lemma adjustTime {P : ℝ} (hp : 0 < P) (t : Hy ℝ) :
    ∃ (k : Hy ℤ) (t₀ : ℝ), Near (𝓝 t₀) (t + k * P) := by
  have h : Ev (∃ k : ℤ, t + k * P ∈ Icc (0:ℝ) P) := .of_forall (by
    intro _
    obtain ⟨k, h⟩ := (existsUnique_add_zsmul_mem_Ico hp t 0).exists
    rw [zero_add, zsmul_eq_mul] at h
    exact ⟨_, Ico_subset_Icc_self h⟩)
  obtain ⟨k, hk⟩ := ev_exists.mp h
  obtain ⟨t₀, -, h₀⟩ := isCompact_Icc.exists_near hk
  exact ⟨k, t₀, h₀⟩

lemma tx_echo (t : ℝ) (x : V 3) (T : ℝ) :
    tx (t + T) x = tx t x + tx T 0 := by rw [← tx_add, add_zero]

lemma nearTX {t₀ : ℝ} {t : Hy ℝ} {x₀ : V 3} {x : Hy (V 3)}
    (ht : Near (𝓝 t₀) t) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (tx t₀ x₀)) (tx t x) :=
  (ht.prodMk hx).map_nhds (continuous_fst.tx continuous_snd).continuousAt

lemma nearSP {x₀ : V 4} {x : Hy (V 4)} (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (sp x₀)) (sp x) :=
  hx.map_nhds continuous_sp.continuousAt

lemma near_norm_le {E : Type*} [SeminormedAddCommGroup E] {x₀ : E} {x : Hy E}
    (hx : Near (𝓝 x₀) x) : ‖x‖ ≲ 1 := by
  obtain ⟨C, -, h⟩ := hx.bounded
  ugrow [h]

lemma near_ne_bound {a : ℝ} {x : Hy ℝ} (hx : Near (𝓝 a) x) (ha : a ≠ 0) : 1 ≲ x := by
  have h : dist x a ≺ 1 := near_nhds_iff.mp hx
  vgrow [h, ha]

lemma echoFinite {P a b : ℝ} (hp : 0 < P) {t : Hy ℝ} {k : Hy ℤ}
    (ht : Near (𝓝 a) t) (ht' : Near (𝓝 b) (t + k * P)) : ∃ z : ℤ, Ev (k = z) := by
  have hk : Near (𝓝 ((b-a)/P)) ↑k :=
    ((ht'.sub ht).div (.const P) hp.ne').congr (.of_forall (by
      intro i
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hp.ne']))
  obtain ⟨C, -, hC⟩ := hk.bounded
  obtain ⟨B, hB⟩ := exists_int_gt C
  have hint : Ev (k ∈ Icc (-B) B) := hC.mono fun h => by
    have := abs_le.mp (h.le.trans hB.le)
    rw [mem_Icc]
    exact_mod_cast this
  obtain ⟨z, -, hz⟩ := (finite_Icc (-B) B).isCompact.exists_near hint
  exact ⟨z, hz.ev (p := (· = z)) (by simp)⟩

/-! ### Clearance

`G` is the stationary protected set. `red` contains the base red position
and normal; `r` the current red position. `t` and `x` may move.

A clear point has standard limit in `G` and (if approaching red) makes
a finite angle with the normal bounded away from tangency unless exactly
on red. For echo-periodic constructions test only at finite times.
-/

def Clear (red : ℝ → V 3 × V 3) (G : Set (V 4)) (r : Hy (ℝ → V 3))
    (t₀ : ℝ) (t : Hy ℝ) (x : Hy (V 3)) : Prop :=
  ∃ x₀, Near (𝓝 x₀) x ∧ tx t₀ x₀ ∈ G ∧
    (x₀ = (red t₀).1 → ‖x - r t‖ ≲ (red t).2 ⬝ᵥ (x - r t))

def ClearOn (red : ℝ → V 3 × V 3) (G : Set (V 4)) (r : Hy (ℝ → V 3))
    (U : Hy (Set (V 4))) : Prop :=
  ∀ ⦃t₀ : ℝ⦄ ⦃t : Hy ℝ⦄ ⦃x : Hy (V 3)⦄, Near (𝓝 t₀) t → Ev (tx t x ∈ U) →
    Clear red G r t₀ t x

variable {red : ℝ → V 3 × V 3} {G : Set (V 4)} {r : Hy (ℝ → V 3)}
  {P t₀ : ℝ} {t : Hy ℝ} {x : Hy (V 3)} {x₀ : V 3}

lemma Clear.off (hx : Near (𝓝 x₀) x) (hm : tx t₀ x₀ ∈ G) (hne : x₀ ≠ (red t₀).1) :
    Clear red G r t₀ t x :=
  ⟨_, hx, hm, fun h => (hne h).elim⟩

lemma Clear.on (hx : Near (𝓝 (red t₀).1) x) (hm : tx t₀ (red t₀).1 ∈ G)
    (he : Ev (x = r t)) : Clear red G r t₀ t x :=
  ⟨_, hx, hm, fun _ => by
    have h : Ev (‖x - r t‖ = 0) := he.mono fun he => by rw [he, sub_self, norm_zero]
    ugrow [h]⟩

lemma Clear.mono (h : Clear red G r t₀ t x) {H : Set (V 4)} (hh : G ⊆ H) :
    Clear red H r t₀ t x := by
  obtain ⟨y, hx, hm, hg⟩ := h
  exact ⟨y, hx, hh hm, hg⟩

lemma Clear.congr (h : Clear red G r t₀ t x) {t' : Hy ℝ} {x' : Hy (V 3)}
    (ht : Ev (t = t')) (hx : Ev (x = x')) : Clear red G r t₀ t' x' := by
  obtain ⟨y, hy, hm, hg⟩ := h
  refine ⟨y, hy.congr hx, hm, fun e => (hg e).congr ?_ ?_⟩ <;>
    filter_upwards [ht, hx] with _ et ex <;> rw [et, ex]

def EchoSet (P : ℝ) (U : Set (V 4)) : Prop :=
  ∀ ⦃x⦄, x ∈ U → ∀ k : ℤ, x + tx (k * P) 0 ∈ U

lemma Clear.echo (h : Clear red G r t₀ t x)
    (hG : EchoSet P G) (hp : Function.Periodic red P)
    (hr : Ev (Function.Periodic r P)) (k : ℤ) :
    Clear red G r (t₀ + k*P) (t + k*P) x := by
  obtain ⟨y, hy, hm, hg⟩ := h
  refine ⟨y, hy, (tx_echo ..).symm ▸ hG hm k, ?_⟩
  rw [hp.int_mul _]
  exact fun e => (hg e).congr
    (hr.mono fun p => by dsimp only; rw [p.int_mul _])
    (hr.mono fun p => by dsimp only; rw [hp.int_mul _, p.int_mul _])

lemma ClearOn.closed (h : ClearOn red G r G) : IsClosed G := by
  refine isClosed_iff_clusterPt.mpr fun a ha => ?_
  let : (𝓝[G] a).NeBot := ha
  obtain ⟨z, hz⟩ := exists_near (𝓝[G] a)
  have near := hz.of_within
  have mem : Ev (tx (z 0) (sp z) ∈ G) := by
    simp only [tx_sp]
    exact hz.mem_of_within
  obtain ⟨x₀, hx, hm, -⟩ := h (near.apply 0) mem
  rwa [hx.unique (nearSP near), tx_sp] at hm

lemma ClearOn.bounded (h : ClearOn red G r G) (hp : 0 < P) (hg : EchoSet P G) :
    Bornology.IsBounded (sp '' G) := by
  rw [isBounded_iff_forall_norm_le]
  have hs : ∀ᶠ C : ℝ in atTop, ∀ z ∈ G, ‖sp z‖ ≤ C := by
    refine eventually_iff_near.mpr fun C hC => ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    obtain ⟨k, a, ha⟩ := adjustTime hp (z 0)
    have hm : Ev (tx (z 0 + k * P) (sp z) ∈ G) :=
      hz.mono fun hm => by
        rw [tx_echo, tx_sp]
        exact hg hm _
    obtain ⟨_, hy, -⟩ := h ha hm
    obtain ⟨B, -, hB⟩ := hy.bounded
    exact (hB.and (hC.ev (eventually_ge_atTop B))).mono fun h => h.1.le.trans h.2
  obtain ⟨C, hC⟩ := hs.exists
  exact ⟨C, forall_mem_image.mpr hC⟩

lemma ClearOn.web (h : ClearOn red G r G) (hp : 0 < P) (hg : EchoSet P G)
    (hμ : μH[2] G = 0) : Web P G :=
  ⟨h.closed, hμ, h.bounded hp hg, hg⟩

lemma ClearOn.trans (h : ClearOn red G (fun t => (red t).1) G) (hc : Continuous red)
    (hp : 0 < P) (hg : EchoSet P G) (hr : Function.Periodic red P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t x, tx t x ∈ G → ‖x - (red t).1‖ < δ →
      δ * ‖x - (red t).1‖ ≤ |(red t).2 ⬝ᵥ (x - (red t).1)| := by
  have ha : ∀ᶠ δ : ℝ in 𝓝 0, ∀ t x, tx t x ∈ G → ‖x - (red t).1‖ < δ →
      δ * ‖x - (red t).1‖ ≤ |(red t).2 ⬝ᵥ (x - (red t).1)| := by
    refine eventually_iff_near.mpr fun d hd => ev_forall.mpr fun t => ev_forall.mpr fun x =>
      ev_imp.mpr fun hmem => ev_imp.mpr fun hlt => ?_
    obtain ⟨k, t₀, ht⟩ := adjustTime hp t
    have hm : Ev (tx (t + k * P) x ∈ G) := hmem.mono fun h => (tx_echo ..).symm ▸ hg h _
    obtain ⟨x₀, hx, -, hb⟩ := h ht hm
    have near : Near (𝓝 (red t₀).1) (red t).1 :=
      (ht.map_nhds hc.continuousAt).fst.congr (.of_forall (by intro _; rw [hr.int_mul _]))
    have eq := sub_eq_zero.mp (norm_le_zero_iff.mp ((hx.sub near).norm.le hd
      (hlt.mono fun hl => hl.le)))
    specialize hb eq
    dsimp only at hb
    simp only [show ∀ (z : ℤ) (t : ℝ), red (t + z * P) = red t from hr.int_mul] at hb
    ugrow [hb, near_zero_iff.mp hd]
  exact ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
    (ha.filter_mono nhdsWithin_le_nhds)).exists

lemma near_between {s u : Hy ℝ} (hs : Near (𝓝 t₀) s) (ht : Near (𝓝 t₀) t)
    (hu : Ev (u ∈ uIcc s t)) : Near (𝓝 t₀) u := by
  have hlo := hs.min ht
  have hhi := hs.max ht
  rw [min_self] at hlo
  rw [max_self] at hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hu.mono fun h => h.1) (hu.mono fun h => h.2)

lemma near_slope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (ℝ → E)} {f₀ : ℝ → E} (hf : TendsCAt 1 uf @f f₀ t₀)
    {s : Hy ℝ} (hs : Near (𝓝 t₀) s) (ht : Near (𝓝 t₀) t) (hne : Ev (t ≠ s)) :
    Near (𝓝 (deriv f₀ t₀)) (slope f s t) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hb : Ev (∀ u ∈ uIcc s t, DifferentiableAt ℝ f u ∧
      ‖fderiv ℝ f u - fderiv ℝ f₀ t₀‖ ≤ ε/2) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    have near := near_between hs ht hu
    have dn := (hf.fderiv_right (m := 0) (by simp)).near near
    filter_upwards [hf.ev_contDiffAt near (by simp),
      dn.mem (Metric.closedBall_mem_nhds _ (half_pos hε))] with i hi hb
    refine ⟨hi.differentiableAt one_ne_zero, ?_⟩
    rwa [← dist_eq_norm]
  filter_upwards [hb, hne] with i hb hne
  have h := (convex_uIcc s t).norm_image_sub_le_of_norm_fderiv_le'
    (fun u hu => (hb u hu).1) (fun u hu => (hb u hu).2) left_mem_uIcc right_mem_uIcc
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  have g := sub_ne_zero.mpr hne
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr g)).mp
  rwa [dist_eq_norm, mul_comm _ ‖t - s‖, ← norm_smul, smul_sub, slope_def_module,
    smul_inv_smul₀ g, ← fderiv_eq_smul_deriv]

/-- Secant form, also when the times coincide. -/
lemma near_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (ℝ → E)} {f₀ : ℝ → E} (hf : TendsCAt 1 uf @f f₀ t₀)
    {s : Hy ℝ} (hs : Near (𝓝 t₀) s) (ht : Near (𝓝 t₀) t) :
    ∃ d : Hy E, Near (𝓝 (deriv f₀ t₀)) d ∧ Ev (f t - f s = (t - s) • d) := by
  by_cases he : Ev (t = s)
  · exact ⟨_, .const _, he.mono (fun e => by rw [e, sub_self, sub_self, zero_smul])⟩
  · have hn := ev_not.mpr he
    exact ⟨_, near_slope hf hs ht hn, hn.mono (fun n => by
      rw [slope_def_module, smul_inv_smul₀ (sub_ne_zero.mpr n)])⟩

/-- The only way a transverse crossing ray can approach red is by a
transverse secant. No rate needed for convergence of trajectories. -/
lemma Clear.cross {s : Hy ℝ} {f : Hy (ℝ → V 3)} {f₀ : ℝ → V 3}
    (hs : Near (𝓝 t₀) s) (ht : Near (𝓝 t₀) t)
    (hf : TendsCAt 1 uf @f f₀ t₀)
    (hr : TendsCAt 1 uf @r (fun t => (red t).1) t₀)
    (hc : Continuous red) (hg : tx t₀ (f₀ t₀) ∈ G)
    (hmeet : Ev (f s = r s))
    (htr : (red t₀).2 ⬝ᵥ (deriv f₀ t₀ - deriv (fun t => (red t).1) t₀) ≠ 0) :
    Clear red G r t₀ t (f t) := by
  obtain ⟨u, hu, eu⟩ := near_difference hf hs ht
  obtain ⟨v, hv, ev⟩ := near_difference hr hs ht
  have decomp : Ev (f t - r t = (t - s) • (u - v)) := by
    filter_upwards [hmeet, eu, ev] with i e eu ev
    rw [smul_sub, ← eu, ← ev, e, sub_sub_sub_cancel_right]
  have dot := (((ht.map_nhds hc.continuousAt).snd).prodMk (hu.sub hv)).map_nhds
    (continuous_fst.dotProduct continuous_snd).continuousAt
  have h : 1 ≲ (red t).2 ⬝ᵥ (u - v) := near_ne_bound dot htr
  refine ⟨_, hf.near ht, hg, fun _ => Bound.congr (show
    |t - s| * ‖u - v‖ ≲ (t - s) * ((red t).2 ⬝ᵥ (u - v))
    from by ugrow [near_norm_le (hu.sub hv), h])
    (decomp.mono fun e => by rw [e, norm_smul, Real.norm_eq_abs])
    (decomp.mono fun e => by rw [e, dotProduct_smul, smul_eq_mul])⟩

/-! ### Grazing support

A set (e.g. joint with respect to parameter variations) grazes a web if,
on its halo, it lies infinitesimally near red and approaches tangentially
at distances at least of order `a`. Contrast with `Clear`, which allows
the red position to move (but we use this with red movement much less
than `a`).
-/

def Grazes (red : ℝ → V 3 × V 3) (G : Set (V 4)) (a : Hy ℝ)
    (B : Hy (Set (V 4))) : Prop :=
  ∀ ⦃t₀ : ℝ⦄ ⦃x₀ : V 3⦄ ⦃t : Hy ℝ⦄ ⦃x : Hy (V 3)⦄,
    tx t₀ x₀ ∈ G → Near (𝓝 t₀) t → Near (𝓝 x₀) x → Ev (tx t x ∈ B) →
    x₀ = (red t₀).1 ∧
    a ≲ ‖x - (red t).1‖ ∧
    (red t).2 ⬝ᵥ (x - (red t).1) ≺ ‖x - (red t).1‖

lemma dot_bound {n : ℕ} (x y : Hy (V n)) : x ⬝ᵥ y ≲ ‖x‖ * ‖y‖ := by
  apply Bound.sum
  intro i _
  have h (z : Hy (V n)) : Ev (|z i| ≤ ‖z‖) := .of_forall (norm_le_pi_norm z i)
  ugrow [h x, h y]

lemma grazing_shift {x y ν : Hy (V 3)}
    (h : ν ⬝ᵥ x ≺ ‖x‖) (he : ‖y - x‖ ≺ ‖x‖) (hb : ‖ν‖ ≲ 1) :
    ν ⬝ᵥ y ≺ ‖y‖ := by
  have e : Ev (ν ⬝ᵥ (y - x) = ν ⬝ᵥ y - ν ⬝ᵥ x) := .of_forall (dotProduct_sub ..)
  vgrow! [h, he, hb, e, dot_bound ν (y - x)]

variable {a : Hy ℝ} {B : Hy (Set (V 4))}

lemma Grazes.avoids (h : Grazes red G a B) (hc : Continuous red)
    (ht : Near (𝓝 t₀) t) (hr : ‖r t - (red t).1‖ ≺ a)
    (hx : Clear red G r t₀ t x) :
    Ev (tx t x ∉ B) := by
  obtain ⟨_, hy, hm, htr⟩ := hx
  refine ev_not.mpr fun he => ?_
  obtain ⟨e, ha, hb⟩ := h hm ht hy he
  refine grazing_shift hb ?_ (near_norm_le (ht.map_nhds hc.continuousAt).snd) (htr e)
  simp_rw [sub_sub_sub_cancel_left, norm_sub_rev (red _).1]
  ugrow [hr, ha]

lemma Grazes.disjoint {U : Hy (Set (V 4))} (h : Grazes red G a B) (hc : Continuous red)
    (hr : ∀ ⦃t₀ : ℝ⦄ ⦃t : Hy ℝ⦄, Near (𝓝 t₀) t → ‖r t - (red t).1‖ ≺ a)
    (hx : ClearOn red G r U) (hp : 0 < P)
    (he : Ev (EchoSet P (U ∩ B))) :
    Ev (Disjoint U B) := by
  simp only [Set.disjoint_left, ev_forall, ev_imp]
  intro z hm hn
  exfalso
  obtain ⟨k, b, ht⟩ := adjustTime hp (z 0)
  have hm' : Ev (tx (z 0 + k*P) (sp z) ∈ U ∩ B) := by
    filter_upwards [hm, hn, he] with i g b e
    rw [tx_echo, tx_sp]
    exact e ⟨g, b⟩ _
  have hd := h.avoids hc ht (hr ht) (hx ht (hm'.mono fun h => h.1))
  exact (ev_not.mp hd) (hm'.mono fun h => h.2)

lemma Grazes.closureSet (h : Grazes red G a B) (hc : Continuous red)
    (ha : a ≺ 1) (hp : Ev (0 < a)) :
    Grazes red G a (closure B) := by
  intro t₀ x₀ t x hm ht hx hB
  let f : V 4 → ℝ := fun z => ‖sp z - (red (z 0)).1‖
  let g : V 4 → ℝ := fun z => (red (z 0)).2 ⬝ᵥ (sp z - (red (z 0)).1)
  have rx := hc.comp (continuous_apply 0 : Continuous (fun z : V 4 => z 0))
  have cf : Continuous f := (continuous_sp.sub rx.fst).norm
  have cg : Continuous g := rx.snd.dotProduct (continuous_sp.sub rx.fst)
  have app : Ev (∃ z ∈ B, dist (tx t x) z < a^2 ∧
      |f (tx t x) - f z| < a^2 ∧ |g (tx t x) - g z| < a^2) := by
    filter_upwards [hB, hp] with i hi hp
    have ha := pow_pos hp 2
    obtain ⟨z, ⟨d, p, q⟩, m⟩ := mem_closure_iff_nhds.mp hi _ (inter_mem
      (Metric.ball_mem_nhds _ ha)
      (inter_mem (cf.continuousAt (Metric.ball_mem_nhds _ ha))
        (cg.continuousAt (Metric.ball_mem_nhds _ ha))))
    exact ⟨z, m, (dist_comm ..).trans_lt d, (abs_sub_comm ..).trans_lt p,
      (abs_sub_comm ..).trans_lt q⟩
  obtain ⟨z, m, d, p, q⟩ : ∃ z : Hy (V 4), Ev (z ∈ B) ∧ Ev (dist (tx t x) z < a^2) ∧
      Ev (|f (tx t x) - f z| < a^2) ∧ Ev (|g (tx t x) - g z| < a^2) := by
    simpa only [ev_exists, ev_and] using app
  have near := (nearTX ht hx).trans_dist (y := z)
    (near_zero_iff.mpr (by vgrow [ha, d]))
  have ht' := near.apply 0
  have hx' := nearSP near
  rw [tx_zero] at ht'
  rw [sp_tx] at hx'
  obtain ⟨e, hz, hw⟩ := h hm ht' hx' (m.mono fun h => by rw [tx_sp]; exact h)
  simp only [f, g, sp_tx, tx_zero] at p q
  exact ⟨e, by ugrow [ha, hp, hz, p], by ugrow [ha, hp, hz, p, q, hw]⟩

/-! ### Hausdorff thinness -/

def Thin (U : Set (V 4)) : Prop := μH[2] U = 0

variable {U V' : Set (V 4)}

lemma Thin.subset (h : Thin U) (hsub : V' ⊆ U) : Thin V' :=
  measure_mono_null hsub h

lemma Thin.union (h : Thin U) (h' : Thin V') : Thin (U ∪ V') :=
  measure_union_null h h'

lemma Thin.iUnion {ι : Type*} [Countable ι] {f : ι → Set (V 4)}
    (h : ∀ i, Thin (f i)) : Thin (⋃ i, f i) :=
  measure_iUnion_null h

lemma Thin.translate (h : Thin U) (z : V 4) : Thin ((· + z) '' U) := by
  simpa only [Thin, (isometry_add_right z).hausdorffMeasure_image
    (Or.inl (by norm_num : (0:ℝ) ≤ 2))] using h

lemma Thin.curve {D : Set ℝ} {f : ℝ → V 4}
    (_hc : Convex ℝ D) (hf : ContDiffOn ℝ 1 f D) :
    Thin (f '' D) := by
  refine hausdorffMeasure_of_dimH_lt (d := 2) (((hf.differentiableOn (by decide)).dimH_image_le).trans_lt ?_)
  refine (dimH_mono (subset_univ D)).trans_lt ?_
  rw [Real.dimH_univ_eq_finrank]
  norm_num

/-! ### Periodic cutoffs

Employ smooth separation *after* winding the time coordinate.
-/

open scoped _root_.ContDiff

lemma EchoSet.add_mem (h : EchoSet P U) (z : V 4) (k : ℤ) :
    z + tx (k*P) 0 ∈ U ↔ z ∈ U := by
  refine ⟨fun hz => ?_, fun hz => h hz k⟩
  simpa only [add_assoc, ← tx_add, Int.cast_neg, neg_mul, add_neg_cancel,
    add_zero, tx_zero_zero] using h hz (-k)

lemma EchoSet.compl (h : EchoSet P U) : EchoSet P Uᶜ :=
  fun z hz k hm => hz ((h.add_mem z k).mp hm)

lemma EchoSet.closureSet (h : EchoSet P U) : EchoSet P (closure U) :=
  fun _ hz k => (Set.MapsTo.closure (fun _ hz => h hz k)
    (continuous_id.add continuous_const)) hz

lemma EchoSet.interiorSet (h : EchoSet P U) : EchoSet P (interior U) := by
  simpa only [closure_compl, compl_compl] using h.compl.closureSet.compl

lemma EchoSet.inter (h : EchoSet P U) (h' : EchoSet P V') : EchoSet P (U ∩ V') :=
  fun _ hz k => ⟨h hz.1 k, h' hz.2 k⟩

private def wound (P : ℝ) (z : V 4) : ℂ × V 3 :=
  (Complex.exp ((↑(z 0/P) : ℂ) * (2 * Real.pi * Complex.I)), sp z)

private lemma wound_cd : ContDiff ℝ ∞ (wound P) := by
  apply ContDiff.prodMk _ contDiff_sp
  exact ((Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ 0).div_const _)).mul
    contDiff_const).cexp

private lemma wound_shift (hp : 0 < P) (z : V 4) (k : ℤ) :
    wound P (z + tx (k*P) 0) = wound P z := by
  unfold wound
  rw [sp_add, sp_tx, add_zero, Pi.add_apply, tx_zero, add_div, mul_div_cancel_right₀ _ hp.ne',
    Prod.mk.injEq]
  exact ⟨Complex.exp_eq_exp_iff_exists_int.mpr
    ⟨k, by rw [Complex.ofReal_add, Complex.ofReal_intCast, add_mul]⟩, rfl⟩

private lemma wound_match (hp : 0 < P) {z w : V 4} (h : wound P z = wound P w) :
    ∃ k : ℤ, z = w + tx (k*P) 0 := by
  obtain ⟨e, hs⟩ := Prod.mk.inj h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  have hn : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [← add_mul] at hk
  have ht : z 0 / P = w 0 / P + k := by exact_mod_cast mul_right_cancel₀ hn hk
  rw [div_eq_iff hp.ne', add_mul, div_mul_cancel₀ _ hp.ne'] at ht
  exact ⟨k, by rw [← tx_sp z, ht, hs, tx_echo, tx_sp]⟩

private lemma wound_closed (hp : 0 < P) (hc : IsClosed U) (he : EchoSet P U) :
    IsClosed (wound P '' U) := by
  refine isClosed_iff_clusterPt.mpr fun a ha => ?_
  let : (𝓝[wound P '' U] a).NeBot := ha
  obtain ⟨y, hy⟩ := exists_near (𝓝[wound P '' U] a)
  obtain ⟨z, hz⟩ := ev_exists.mp hy.mem_of_within
  obtain ⟨k, t, ht⟩ := adjustTime hp (z 0)
  have hs : Near (𝓝 a.2) (sp z) := hy.of_within.snd.congr (hz.mono fun h =>
    congrArg Prod.snd h.2.symm)
  have near : Near (𝓝 (tx t a.2)) (z + tx (k*P) 0) :=
    (nearTX ht hs).congr (.of_forall (by intro i; rw [tx_echo, tx_sp]))
  refine ⟨_, near.closed hc (hz.mono fun h => he h.1 _),
    (near.map_nhds wound_cd.continuous.continuousAt).eq_of_eq hy.of_within ?_⟩
  exact hz.mono fun h => (wound_shift hp z k).trans h.2

theorem echo_separate (hp : 0 < P)
    (hc : IsClosed U) (he : EchoSet P U) (hc' : IsClosed V') (he' : EchoSet P V')
    (hd : Disjoint U V') :
    ∃ f : V 4 → ℝ, ContDiff ℝ ∞ f ∧ Function.Periodic f (tx P 0) ∧
      (∀ z, f z ∈ Icc 0 1) ∧
      (∀ z ∈ U, ∀ᶠ w in 𝓝 z, f w = 0) ∧
      (∀ z ∈ V', ∀ᶠ w in 𝓝 z, f w = 1) := by
  have dd : Disjoint (wound P '' U) (wound P '' V') := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    obtain ⟨k, rfl⟩ := wound_match hp h
    exact hd.notMem_of_mem_left (he hz k) hw
  obtain ⟨f, h₀, h₁, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ (ℂ × V 3)) (wound_closed hp hc he) (wound_closed hp hc' he') dd
  refine ⟨f ∘ wound P, (contMDiff_iff_contDiff.mp f.contMDiff).comp wound_cd, ?_, fun z => hf _,
    fun z hz => ?_, fun z hz => ?_⟩
  · intro z
    exact congrArg f (by simpa using wound_shift hp z 1)
  · exact wound_cd.continuous.continuousAt.eventually
      (h₀.filter_mono (nhds_le_nhdsSet (mem_image_of_mem _ hz)))
  · exact wound_cd.continuous.continuousAt.eventually
      (h₁.filter_mono (nhds_le_nhdsSet (mem_image_of_mem _ hz)))

end

/-!
# Clearance of the protected set

We protect source, bridges and the half-lines of marked arms and links
between the event and the bridge. Also a finite extension of those
half-lines when needed (through a sheet-crossing). See Ho2.3.

We include all echoes. The central result (`Renew.clear_green`) handles
nearby markings, before transferring back to the fast metric, thus without
a DAG at the new system. We get both:

* no new limit points upon taking echoes and varying times, even going
  to infinity;
* if a protected ray approaches red, its displacement from the current
  red ray satisfies a quantitative transversality assertion.
-/

open SmoothBranching SmoothBranching.Stab

open _root_.Set _root_.Filter Topology SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Hb SmoothBranching.Code

/-- Metric and marked program. -/
structure Cast where
  g : Met
  p : Program

namespace Cast

section
variable (a : Cast)

def red : ℝ → Bichar.Phase := pRay a.g 0 a.p.source

def pos (t : ℝ) : V 3 := (a.red t).1
def bridge (n : Node) (t : ℝ) : V 3 := (pRay a.g 0 (a.p.bridge n) t).1
def event (i : Socket) : ℝ := a.p.time i.cord
def path (i : Socket) (t : ℝ) : V 3 := (a.p.along a.g i.cord t).1

def half (w : Socket → ℝ) (i : Socket) : Set ℝ :=
  {t | - w i ≤ signed i.side (t - a.event i)}

def bridges (c : Circuit) : Set (V 4) :=
  {x | ∃ n ∈ c.nodes, sp x = a.bridge n (x 0)}

def green (c : Circuit) (P : ℝ) (w : Socket → ℝ) : Set (V 4) :=
  {x | sp x = a.pos (x 0) ∨ x ∈ a.bridges c ∨
    ∃ i ∈ c.sockets, ∃ k : ℤ,
      x 0 + k * P ∈ a.half w i ∧ sp x = a.path i (x 0 + k * P)}

end

/-- Write end. -/
def IsInk (c : Circuit) (i : Socket) : Prop :=
  ∃ j ∈ c.terms, i = .arm (.into j) ∧ j.gate.kind = .write

/-- Minimal properties of being marked needed here at the new system. -/
structure Mark (a : Cast) (c : Circuit) (P : ℝ) : Prop where
  shifted (k : ℤ) : shift (k * P) a.g = a.g
  red_period : Function.Periodic a.red P
  bridge_period {n} : n ∈ c.nodes → Function.Periodic (a.bridge n) P
  ink {i} : IsInk c i → a.path i (a.event i) = a.pos (a.event i)

structure Guide (a : Cast) (c : Circuit) (P : ℝ) (w : Socket → ℝ) : Prop
    extends a.Mark c P where
  ends {i} : i ∈ c.sockets → i.bridge c ∈ c.nodes
  period : 0 < P
  width {i} : i ∈ c.sockets → 0 ≤ w i
  red {t} : Lives a.g 0 a.p.source t
  bridge {n t} : n ∈ c.nodes → Lives a.g 0 (a.p.bridge n) t
  off {n t} : n ∈ c.nodes → a.bridge n t ≠ a.pos t
  path {i t} : i ∈ c.sockets → t ∈ a.half w i → a.p.followsTo a.g i.cord t
  meet {i t} : i ∈ c.sockets → t ∈ a.half w i → a.path i t = a.pos t →
    t = a.event i ∧ IsInk c i ∧
      (a.red t).2 ⬝ᵥ (deriv (a.path i) t - deriv a.pos t) ≠ 0

structure Renew (a : Cast) (c : Circuit) (P : ℝ) (w : Socket → ℝ) (b : Hy Cast) :
    Prop extends a.Guide c P w where
  mark : Ev (b.Mark c P)
  tends : Near (𝓝 a.p) b.p
  tail {i} : i ∈ c.sockets → Bundle P i.side uf (fun _ => b.g)
    (fun _ => b.event i) (fun _ => b.p.ray i.cord) (a.p.bridge (i.bridge c))

  rays {s e t} {s' : Hy ℝ} {e' : Hy Bichar.Phase} {t' : Hy ℝ} :
    Through a.g (a.green c P w) s e t →
    Near (𝓝 s) s' → Near (𝓝 e) e' → Near (𝓝 t) t' →
    Ev (Lives b.g s' e' t') ∧
    TendsCAt 1 uf (fun _ => pRay b.g s' e') (pRay a.g s e) t

variable {a : Cast} {c : Circuit} {P : ℝ} {w : Socket → ℝ} {b : Hy Cast}
  {i : Socket} {n : Node} {t₀ : ℝ} {t : Hy ℝ}

lemma green_tx (t : ℝ) (x : V 3) :
    tx t x ∈ a.green c P w ↔ x = a.pos t ∨ tx t x ∈ a.bridges c ∨
      ∃ i ∈ c.sockets, ∃ k : ℤ, t + k * P ∈ a.half w i ∧ x = a.path i (t + k * P) := by
  simp [green]

lemma bridges_tx (t : ℝ) (x : V 3) :
    tx t x ∈ a.bridges c ↔ ∃ n ∈ c.nodes, x = a.bridge n t := by
  simp [bridges]

lemma sub : a.bridges c ⊆ a.green c P w := fun _ hx => Or.inr (Or.inl hx)

lemma red_mem : tx t₀ (a.pos t₀) ∈ a.green c P w := (green_tx ..).2 (.inl rfl)

lemma bridge_mem (hn : n ∈ c.nodes) : tx t₀ (a.bridge n t₀) ∈ a.bridges c :=
  (bridges_tx ..).2 ⟨_, hn, rfl⟩

lemma path_mem (hi : i ∈ c.sockets) (ht : t₀ ∈ a.half w i) :
    tx t₀ (a.path i t₀) ∈ a.green c P w :=
  (green_tx ..).2 (.inr (.inr ⟨_, hi, 0, by simpa using ht, by simp⟩))

lemma convex_half : Convex ℝ (a.half w i) := by
  unfold half
  cases i.side
  · simp only [signed, le_sub_iff_add_le]
    exact convex_Ici (- w i + a.event i)
  · simp only [signed, neg_le_neg_iff, sub_le_iff_le_add]
    exact convex_Iic (w i + a.event i)

lemma event_mem (h : 0 ≤ w i) : a.event i ∈ a.half w i := by
  change - w i ≤ _
  cases i.side <;> simpa [signed] using h

lemma protects (hw : ∀ i ∈ c.sockets, 0 ≤ w i) :
    protectedRays c a.g a.p ⊆ a.green c P w := by
  refine union_subset (union_subset (range_subset_iff.mpr fun _ => red_mem)
    (iUnion₂_subset fun _ hn => range_subset_iff.mpr fun _ => sub (bridge_mem hn))) ?_
  exact iUnion₂_subset fun _ hi => image_subset_iff.mpr fun _ ht =>
    path_mem hi ((neg_nonpos.mpr (hw _ hi)).trans ht)

lemma Mark.pos_period (h : a.Mark c P) : Function.Periodic a.pos P :=
  fun _ => congrArg Prod.fst (h.red_period _)

lemma Mark.bridgeEcho (h : a.Mark c P) : EchoSet P (a.bridges c) := by
  rintro x ⟨n, hn, hx⟩ k
  refine ⟨n, hn, ?_⟩
  simp [sp_add, hx, (h.bridge_period hn).int_mul _ _]

lemma Mark.greenEcho (h : a.Mark c P) : EchoSet P (a.green c P w) := by
  rintro x (hx|hx|⟨i, hi, j, ht, hx⟩) k
  · left
    simp [sp_add, hx, h.pos_period.int_mul _ _]
  · exact sub (h.bridgeEcho hx k)
  · right; right
    refine ⟨i, hi, j - k, ?_⟩
    simpa [sub_mul, sp_add, add_assoc] using And.intro ht hx

lemma Guide.redThrough (h : a.Guide c P w) :
    Through a.g (a.green c P w) 0 a.p.source t₀ :=
  ⟨h.red, fun _ _ => red_mem⟩

lemma Guide.bridgeThrough (h : a.Guide c P w) (hn : n ∈ c.nodes) :
    Through a.g (a.green c P w) 0 (a.p.bridge n) t₀ :=
  ⟨h.bridge hn, fun _ _ => sub (bridge_mem hn)⟩

lemma Guide.pathThrough (h : a.Guide c P w) (hi : i ∈ c.sockets)
    (ht : t₀ ∈ a.half w i) :
    Through a.g (a.green c P w) (a.event i) (a.p.ray i.cord) t₀ :=
  ⟨h.path hi ht, fun _ hu => path_mem hi (convex_half.ordConnected.uIcc_subset
    (event_mem (h.width hi)) ht hu)⟩

namespace Renew

variable (h : a.Renew c P w b)
include h

lemma event_near : Near (𝓝 (a.event i)) (b.event i) := by
  unfold event
  cases i.cord <;> exact (Program.tendsto_iff.mp h.tends).1 _

lemma tends_red : TendsCAt 1 uf (fun _ => b.red) a.red t₀ :=
  (h.rays h.redThrough (.const _) (Program.tendsto_iff.mp h.tends).2.2.2 (.const _)).2

lemma tends_pos : TendsCAt 1 uf (fun _ => b.pos) a.pos t₀ := h.tends_red.fst

lemma continuous_red : Continuous a.red :=
  continuous_iff_continuousAt.mpr fun _ => h.tends_red.contDiffAt.continuousAt

lemma tends_bridge (hn : n ∈ c.nodes) : TendsCAt 1 uf (fun _ => b.bridge n) (a.bridge n) t₀ :=
  (h.rays (h.bridgeThrough hn) (.const _) ((Program.tendsto_iff.mp h.tends).2.1 n)
    (.const _)).2.fst

lemma tends_path (hi : i ∈ c.sockets) (ht : t₀ ∈ a.half w i) :
    TendsCAt 1 uf (fun _ => b.path i) (a.path i) t₀ :=
  (h.rays (h.pathThrough hi ht) h.event_near ((Program.tendsto_iff.mp h.tends).2.2.1 _)
    (.const _)).2.fst

lemma finite_clear (hi : i ∈ c.sockets) (ht : Near (𝓝 t₀) t)
    (hw : Ev (t ∈ b.half w i)) :
    Clear a.red (a.green c P w) b.pos t₀ t (b.path i t) := by
  have ht₀ : t₀ ∈ a.half w i :=
    (Near.const (-w i)).le (by
      change Near (𝓝 (signed i.side (t₀ - a.event i))) (signed i.side (t - b.event i))
      cases i.side
      · exact ht.sub h.event_near
      · exact (ht.sub h.event_near).neg) hw
  have hpath := h.tends_path hi ht₀
  by_cases he : a.path i t₀ = a.pos t₀
  · obtain ⟨rfl, hw', htr⟩ := h.meet hi ht₀ he
    exact Clear.cross h.event_near ht hpath h.tends_pos h.continuous_red
      (path_mem hi ht₀) (h.mark.mono fun m => m.ink hw') htr
  · exact .off (hpath.near ht) (path_mem hi ht₀) he

lemma goes {k : Hy ℤ} (ht : Near (𝓝 t₀) t)
    (hw : Ev (t + k * P ∈ b.half w i)) (hn : ¬ ∃ z, Ev (k = z)) (R : ℝ) :
    Ev (R ≤ signed i.side k) := by
  by_contra hh
  have hl : Ev (signed i.side k < R) := (ev_not.mpr hh).mono fun h => not_le.mp h
  obtain ⟨B, -, hb⟩ := (ht.sub (h.event_near (i := i))).bounded
  have hm : Ev (signed i.side k ∈ Icc ((- w i - B) / P) R) := by
    filter_upwards [hb, hw, hl] with j hb hw hl
    refine ⟨(div_le_iff₀ h.period).mpr ?_, hl.le⟩
    change - w i ≤ signed i.side (t + k * P - b.event i) at hw
    rw [Real.norm_eq_abs, abs_lt] at hb
    cases e : i.side <;> simp only [e, signed] at hw ⊢ <;> linarith only [hb, hw]
  obtain ⟨z, -, hz⟩ := isCompact_Icc.exists_near hm
  have finite : Near (𝓝 (signed i.side z)) ↑k := by
    cases e : i.side
    · simpa only [e, signed, neg_neg] using hz
    · simpa only [e, signed, neg_neg] using hz.neg
  exact hn (echoFinite h.period ht (ht.add (finite.mul (.const P))))

lemma infinite_clear (hi : i ∈ c.sockets) (ht : Near (𝓝 t₀) t)
    {k : Hy ℤ} (hk : ∀ R : ℝ, Ev (R ≤ signed i.side k)) :
    Clear a.red (a.green c P w) b.pos t₀ t (b.path i (t + k * P)) := by
  let f : Hy Bichar.Phase := pRay b.g (b.event i) (b.p.ray i.cord) (k * P)
  have hf : Near (𝓝 (a.p.bridge (i.bridge c))) f := by
    intro U hU
    obtain ⟨r, hr⟩ := h.tail hi U hU
    exact (hr.and (hk r)).mono fun _ hh => (hh.1 _ hh.2).2
  have lives : Ev (Lives b.g (b.event i) (b.p.ray i.cord) (k * P)) := by
    obtain ⟨r, hr⟩ := h.tail hi _ univ_mem
    exact (hr.and (hk r)).mono fun _ hh => (hh.1 _ hh.2).1
  have hn := h.ends hi
  obtain ⟨hl, hnear⟩ := h.rays (h.bridgeThrough hn) (.const _) hf ht
  refine .off ((hnear.near ht).fst.congr ?_) (sub (bridge_mem hn)) (h.off hn)
  filter_upwards [lives, hl, h.mark] with j hi hl m
  have e := pRay_shift (k * P) b.g 0 f t
  have l := lives_shift (g := b.g) (s := 0) (e := f) (t := t) (k * P)
  rw [m.shifted, zero_add] at e l
  rw [e]
  exact congrArg Prod.fst (hi.p_comp (hi.p_iff.mp (l.mp hl)))

lemma echo_clear (hi : i ∈ c.sockets) (ht : Near (𝓝 t₀) t)
    {k : Hy ℤ} (hw : Ev (t + k * P ∈ b.half w i)) :
    Clear a.red (a.green c P w) b.pos t₀ t (b.path i (t + k * P)) := by
  by_cases hf : ∃ z, Ev (k = z)
  · obtain ⟨z, hz⟩ := hf
    have ht' := ht.add (((Near.const (z:ℝ)).congr
      (hz.mono (fun e => congrArg (Int.cast : ℤ → ℝ) e.symm))).mul (.const P))
    have hc := (h.finite_clear hi ht' hw).echo h.greenEcho h.red_period
      (h.mark.mono fun m => m.pos_period) (-z)
    simp only [Int.cast_neg, neg_mul, ← sub_eq_add_neg, add_sub_cancel_right] at hc
    exact hc.congr (hz.mono fun e => by rw [e, add_sub_cancel_right])
      (.of_forall rfl)
  · exact h.infinite_clear hi ht (h.goes ht hw hf)

omit h in
lemma pick {α : Type*} {s : Finset α} {p : Hy (α → Prop)}
    (hex : Ev (∃ i ∈ s, p i)) : ∃ i ∈ s, Ev (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hex.exists
  | insert i s _ ih =>
    simp only [Finset.exists_mem_insert, ev_or] at hex ⊢
    exact hex.imp_right ih

lemma clear_bridges : ClearOn a.red (a.bridges c) b.pos (b.bridges c) := by
  intro t₀ t x ht hm
  simp only [bridges_tx] at hm
  obtain ⟨n, hn, he⟩ := pick hm
  exact .off (((h.tends_bridge hn).near ht).congr (he.mono fun e => e.symm))
    (bridge_mem hn) (h.off hn)

lemma clear_green : ClearOn a.red (a.green c P w) b.pos (b.green c P w) := by
  intro t₀ t x ht hm
  simp only [green_tx, ev_or] at hm
  rcases hm with hm | hm | hm
  · exact .on ((h.tends_pos.near ht).congr (hm.mono fun e => e.symm)) red_mem hm
  · exact (h.clear_bridges ht hm).mono sub
  · obtain ⟨i, hi, he⟩ := pick hm
    obtain ⟨k, hk⟩ := ev_exists.mp he
    obtain ⟨hw, he⟩ := ev_and.mp hk
    exact (h.echo_clear hi ht hw).congr (.of_forall rfl) (he.mono fun e => e.symm)

lemma bridges_thin : Thin (a.bridges c) := by
  have hs : a.bridges c ⊆ ⋃ n : c.nodes, (fun t => tx t (a.bridge n t)) '' univ := by
    rintro x ⟨n, hn, hx⟩
    exact mem_iUnion.mpr ⟨⟨n, hn⟩, x 0, trivial, by simp [← hx]⟩
  exact (Thin.iUnion fun n => Thin.curve convex_univ (fun _ _ =>
    (contDiffAt_id.tx (h.tends_bridge n.prop).contDiffAt).contDiffWithinAt)).subset hs

lemma green_thin : Thin (a.green c P w) := by
  let R := (fun t => tx t (a.pos t)) '' univ
  let F (i : c.sockets) (k : ℤ) :=
    (fun t => tx (t - k * P) (a.path i t)) '' (a.half w i)
  have hs : a.green c P w ⊆ R ∪ (a.bridges c ∪ ⋃ i, ⋃ k, F i k) := by
    rintro x (hx|hx|⟨i, hi, k, ht, hx⟩)
    · left
      exact ⟨x 0, trivial, by simp [← hx]⟩
    · right; left; exact hx
    · right; right
      exact mem_iUnion₂.mpr ⟨⟨i, hi⟩, k, _, ht, by simp [← hx]⟩
  have hr : Thin R := Thin.curve convex_univ fun _ _ =>
    (contDiffAt_id.tx h.tends_pos.contDiffAt).contDiffWithinAt
  exact (hr.union (h.bridges_thin.union (Thin.iUnion fun i => Thin.iUnion fun _ =>
    Thin.curve convex_half fun _ ht => ((contDiffAt_id.sub contDiffAt_const).tx
      (h.tends_path i.prop ht).contDiffAt).contDiffWithinAt))).subset hs

end Renew

/-! ### Obtaining the hypotheses -/

lemma makeMark [EndAPI] (hm : RayMarks c P a.g a.p)
    (hp : 0 < P) (hg : Function.Periodic a.g (tx P 0)) :
    a.Mark c P := by
  have hs : shift P a.g = a.g := funext hg
  have hper : Function.Periodic (Lives a.g 0 a.p.source) P := by
    intro t
    have e := lives_shift (g := a.g) (s := 0) (e := a.p.source) (t := t) P
    rw [zero_add, hs] at e
    exact propext (hm.red_lives.p_iff.symm.trans (by rw [hm.red_fixed]; exact e.symm))
  constructor
  · intro k
    have he : tx (k * P) 0 = k • tx P (0 : V 3) := by
      rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero]
    exact funext (by intro x; unfold shift; rw [he]; exact hg.zsmul k x)

  · intro t
    have life : Lives a.g 0 a.p.source (t + P) := by
      obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hp (t + P) 0).exists
      rw [zero_add, zsmul_eq_mul] at hk
      rw [← hper.int_mul k (t + P)]
      exact hm.red_lives.sub (Icc_subset_uIcc (Ico_subset_Icc_self hk))
    have e := pRay_shift P a.g 0 a.p.source t
    rw [hs, zero_add] at e
    unfold red
    rw [← hm.red_lives.p_comp life, hm.red_fixed, ← e]
  · intro n hn
    have h : ClosedRay P a.g (a.p.bridge n) := ⟨hm.trip n hn, hp, hg⟩
    exact fun _ => congrArg Prod.fst (h.periodic_pRay _)
  · rintro _ ⟨i, hi, rfl, hw⟩
    change (pRay a.g _ (a.p.ray (inCord i)) _).1 = _
    rw [event, pRay_self]
    exact hm.write i hi hw

open SmoothBranching.Geometry

private lemma crossVel {h : Sheet} {g : Met} {s : ℝ} {x : V 3} (hv : h.Valid g)
    {f r : ℝ → V 3} (hf : DifferentiableAt ℝ f s) (hr : DifferentiableAt ℝ r s)
    (he : f s = r s) (her : r s = (h.phase s x).1)
    (hfr : ∀ t, h.gap (tx t (r t)) = 0)
    (htr : deriv (fun t => h.gap (tx t (f t))) s ≠ 0) :
    (h.phase s x).2 ⬝ᵥ (deriv f s - deriv r s) ≠ 0 := by
  let L := fderiv ℝ h.gap (h.pt s x)
  have normal y : (h.phase s x).2 ⬝ᵥ y = h.facing s x * L (tx 0 y) := by
    have e := hv.conormal s x (tx 0 y)
    rw [dot_tx_zero] at e
    simpa [Sheet.cov, cov] using e
  have hd : HasFDerivAt h.gap L (h.pt s x) := by
    apply DifferentiableAt.hasFDerivAt
    by_contra hh
    have e : L = 0 := fderiv_zero_of_not_differentiableAt hh
    apply hv.facing_ne s x
    have := normal (angle x)
    rw [e, zero_apply, mul_zero] at this
    exact this

  have calcD (F : ℝ → V 3) (hF : DifferentiableAt ℝ F s)
      (e : F s = (h.phase s x).1) :
      deriv (fun t => h.gap (tx t (F t))) s = L (tx 1 (deriv F s)) := by
    rw [Sheet.pt, ← e] at hd
    exact (hd.comp_hasDerivAt (f := fun t => tx t (F t)) s
      ((hasDerivAt_id' _).tx hF.hasDerivAt)).deriv
  rw [normal, ← sub_self (1:ℝ), tx_sub, map_sub,
    ← calcD f hf (he.trans her), ← calcD r hr her]
  simp only [hfr, deriv_const', sub_zero, sub_self]
  exact mul_ne_zero (hv.facing_ne s x) htr

/-- Width chosen from crossings of the input rays. -/
def width (a : Cast) (h : Sheet) : Socket → ℝ
  | .arm (.into j) => a.p.crossTime a.g h j - a.p.gateTime j.gate
  | _ => 0

structure SetUp (a : Cast) (c : Circuit) (P R : ℝ) (h : Sheet) (src sink : ℝ → V 3) :
    Prop extends MarkedGeo c P R a.g h src sink a.p

namespace SetUp

variable {R : ℝ} {h : Sheet} {src sink : ℝ → V 3} (d : a.SetUp c P R h src sink)
    [DAGAPI]
include d

lemma width_nonneg (hi : i ∈ c.sockets) : 0 ≤ a.width h i := by
  unfold width
  split
  · simp at hi
    exact sub_nonneg.mpr (d.behavior hi).le
  · exact le_rfl

lemma red_phase : a.red t₀ = h.phase t₀ (src t₀) := (d.red_all _).2

lemma pos_phase : a.pos t₀ = (h.phase t₀ (src t₀)).1 := congrArg Prod.fst d.red_phase

lemma gap_red (t₀) : h.gap (tx t₀ (a.pos t₀)) = 0 := by
  rw [d.pos_phase]
  exact d.dag.setting.valid.gap_pt _ _

omit d [DAGAPI] in
lemma half_input {j : Terminal} :
    t₀ ∈ a.half (a.width h) (.arm (.into j)) ↔ t₀ ≤ a.p.crossTime a.g h j := by
  change -(_ - _) ≤ - (t₀ - a.p.gateTime j.gate) ↔ _
  rw [neg_le_neg_iff, sub_le_sub_iff_right]

lemma path_info (hi : i ∈ c.sockets) (ht : t₀ ∈ a.half (a.width h) i) :
    a.p.followsTo a.g i.cord t₀ ∧ h.gap (tx t₀ (a.path i t₀)) ≤ 0 ∧
    (a.path i t₀ = a.pos t₀ → ∃ j ∈ c.terms, i = .arm (.into j) ∧
      j.gate.kind = .write ∧ t₀ = a.p.crossTime a.g h j) := by
  by_cases hin : ∃ j, i = .arm (.into j)
  · obtain ⟨j, rfl⟩ := hin
    simp at hi
    have b := d.behavior hi
    rw [half_input] at ht
    have l := (b.through ht).lives
    refine ⟨l, ?_, fun e => ⟨_, hi, rfl, ?_, ?_⟩⟩
    · rcases ht.lt_or_eq with hl | rfl
      · exact (b.gap_before hl).le
      · exact b.crossing.gap.le
    · by_contra hw
      exact b.avoids hw l (e.trans d.pos_phase)
    · exact b.onSheet.mp ⟨l, show h.gap (tx t₀ (a.path (.arm (.into j)) t₀)) = 0 by rw [e, d.gap_red]⟩
  · have e : a.width h i = 0 := by
      unfold width
      split
      · exact (hin ⟨_, rfl⟩).elim
      · rfl
    have hs : signed i.side (a.event i) ≤ signed i.side t₀ := by
      change - a.width h i ≤ _ at ht
      rw [e] at ht
      cases he : i.side <;> simp only [he, signed] at ht ⊢ <;> linarith only [ht]
    have s := d.socket hi
    refine ⟨(s.through hs).lives, s.gap hs, fun he => ?_⟩
    have hg : h.gap (tx t₀ (a.path i t₀)) = 0 := by rw [he, d.gap_red]
    obtain ⟨-, j, hj, -⟩ := s.write_only hs hg
    exact (hin ⟨j, hj⟩).elim

lemma guide [EndAPI] : a.Guide c P (a.width h) where
  toMark := makeMark d.marks d.dag.pos d.dag.per
  ends hi := d.valid.socket_bridge hi
  period := d.dag.pos
  width hi := d.width_nonneg hi
  red := (d.red_all _).1
  bridge hn := (d.dag.closedRay hn).complete _
  off {n t} hn he :=
    (d.dag.inside _ hn t).ne (show h.gap (tx t (a.bridge n t)) = 0 by rw [he, d.gap_red])
  path hi ht := (d.path_info hi ht).1
  meet hi ht he := by
    obtain ⟨l, _, h⟩ := d.path_info hi ht
    obtain ⟨j, hj, rfl, hw, rfl⟩ := h he
    have b := d.behavior hj
    refine ⟨b.write hw, ⟨j, hj, rfl, hw⟩, ?_⟩
    rw [d.red_phase]
    exact crossVel d.dag.setting.valid
      (Lives.deriv l).differentiableAt.fst
      (d.red_all _).1.deriv.differentiableAt.fst
      he d.pos_phase d.gap_red b.transverse.ne'

omit [DAGAPI] in
lemma gap_bridges {x} (hx : x ∈ a.bridges c) : h.gap x < 0 := by
  obtain ⟨n, hn, he⟩ := hx
  rw [← tx_sp x, he]
  exact d.dag.inside _ hn _

omit [DAGAPI] in
lemma gap_period (x) : Function.Periodic (fun t => h.gap (tx t x)) P := by
  intro t
  dsimp only
  rw [Sheet.gap, RadGraph.gap_tx, RadGraph.gap_tx]
  exact congrArg (fun h : Sheet => rad x - h.r t (angle x)) d.dag.setting.periodic.sheet

lemma gap_green {x} (hx : x ∈ a.green c P (a.width h)) : h.gap x ≤ 0 := by
  rcases hx with he | hx | ⟨i, hi, k, ht, he⟩
  · rw [← tx_sp x, he, d.gap_red]
  · exact (d.gap_bridges hx).le
  · have h := (d.gap_period (sp x)).int_mul k (x 0)
    rw [← tx_sp x, ← h, he]
    exact (d.path_info hi ht).2.1

omit d [DAGAPI] in
lemma input_green {j} (hj : j ∈ c.terms) (ht : t₀ ≤ a.p.crossTime a.g h j) :
    tx t₀ (a.p.along a.g (inCord j) t₀).1 ∈ a.green c P (a.width h) :=
  path_mem (i := .arm (.into j)) (by simpa) (half_input.mpr ht)

end SetUp

private lemma constBundle [EndAPI] {g : Met} {b : Bichar.Phase} (hb : ClosedRay P g b)
    {s : End} {t : ℝ} {e : Bichar.Phase} (he : EndsAt g s b t e) :
    Bundle P s uf (fun _ => g) (fun _ => t) (fun _ => e) b := by
  intro U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨R, hR⟩ : ∃ R, ∀ u, R ≤ signed s u →
      dist (pRay g t e u) (pRay g 0 b u) < ε := by
    have h := he.tends.eventually (gt_mem_nhds hε)
    cases s
    · exact eventually_atTop.mp h
    · obtain ⟨R, hR⟩ := eventually_atBot.mp h
      exact ⟨-R, fun _ h => hR _ (neg_le_neg_iff.mp h)⟩
  exact ⟨max R (signed s t) / P, .of_forall fun _ j hj => by
    have h : max R (signed s t) ≤ signed s (j * P) := by
      rw [div_le_iff₀ hb.pos] at hj
      cases s <;> simpa only [signed, neg_mul] using hj
    refine ⟨he.lives _ ((le_max_right ..).trans h), hsub ?_⟩
    have := hR _ ((le_max_left ..).trans h)
    rwa [hb.seam] at this⟩

namespace SetUp

open scoped Matrix.Norms.Elementwise

variable {R : ℝ} {h : Sheet} {src sink : ℝ → V 3} (d : a.SetUp c P R h src sink)
  [DAGAPI] [EndAPI]
include d

lemma renew (hm : Ev (RayMarks c P b.g b.p))
    (hp : Ev (Function.Periodic b.g (tx P 0)))
    (ht : Near (𝓝 a.p) b.p)
    (hb : ∀ i ∈ c.sockets, Bundle P i.side uf (fun _ => b.g)
      (fun _ => b.event i) (fun _ => b.p.ray i.cord) (a.p.bridge (i.bridge c)))
    (hf : ∀ z ∈ a.green c P (a.width h), Regular a.g z →
      TendsCAt 2 uf (fun _ => b.g) a.g z ∧
        ∀ᶠ y in uf ×ˢ 𝓝 z, Regular ((@b y.1).g) y.2) :
    a.Renew c P (a.width h) b where
  toGuide := d.guide
  mark := (hm.and hp).mono fun h => makeMark h.1 d.dag.pos h.2
  tends := ht
  tail := hb _
  rays ht hs he hu := by
    obtain ⟨ft, lt⟩ := ht.lives.tends le_rfl (by simp)
      (fun _ hx => (hf _ (ht.mem _ hx) (ht.lives.sub hx).finish.1).1)
      (fun _ hx => (hf _ (ht.mem _ hx) (ht.lives.sub hx).finish.1).2)
    refine ⟨(tendsto_id.prodMk (hs.prodMk (he.prodMk hu))).eventually lt, ?_⟩
    exact (((tendsCAt_const hs).prodMk ((tendsCAt_const he).prodMk tendsCAt_id)).andThen ft
      ).andThen (cd_normed ht.lives.finish.2).tendsCAt

lemma original : a.Renew c P (a.width h) a :=
  d.renew (.of_forall d.marks) (.of_forall d.dag.per) (.const _)
    (fun _ hi => constBundle (d.dag.closedRay (d.valid.socket_bridge hi))
      (d.marks.socket _ hi).toEndsAt)
    (fun _ _ h => ⟨h.cd.tendsCAt, tendsto_snd.eventually h.eventually⟩)

lemma valid_threat {port} (hp : Web P port) :
    Threat.Valid P a.red ⟨a.green c P (a.width h), a.bridges c, port⟩ where
  green := d.original.clear_green.web d.dag.pos d.guide.greenEcho d.original.green_thin
  bridge := d.original.clear_bridges.web d.dag.pos d.guide.bridgeEcho d.original.bridges_thin
  port := hp
  sub := sub
  contains _ := red_mem
  off t hm := (d.gap_bridges hm).ne (d.gap_red t)
  trans := d.original.clear_green.trans d.original.continuous_red d.dag.pos
    d.guide.greenEcho d.guide.red_period

end SetUp
end Cast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics
