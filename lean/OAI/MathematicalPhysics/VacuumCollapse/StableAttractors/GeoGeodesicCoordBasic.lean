module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoord
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Coordinate geodesics and parallel fields

Conservation and existence/uniqueness in a single chart.
Parallel and Jacobi equations are linear with continuous coefficients
and can be solved along a whole curve, allowing endpoints. For geodesics,
use the spray for local existence and uniqueness. No Lorentz assumption
except the future orientation result for parallel fields.

For the manifold story (including the maximal interval), see `Basic`,
`Shoot`, `Transport`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Function Set Filter Topology

/-! ## Interval utilities

For the linear ODE lemmas we wrap `Ode` to allow continuity merely on
the interval: extend coefficients a bit by freezing at included endpoints.
-/

namespace PathInt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set ℝ} {s t : ℝ} {A : ℝ → E →L[ℝ] E}

lemma const (f : ℝ → E) (hI : OrdConnected I) (hs : s ∈ I) (ht : t ∈ I)
    (hf : ∀ r ∈ I, HasDerivWithinAt f 0 I r) : f t = f s := /-impl-/ by
  have z := hI.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => 0)
    (C := 0) hf (by simp) hs ht
  simpa [sub_eq_zero] using z

-- begin internal

private lemma lowerCut {α : Type} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    (S : Set α) :
    ∃ f, Continuous f ∧ Monotone f ∧ EqOn f id S ∧
      ∀ t ∈ S, ∀ᶠ r in 𝓝 t, ∃ a ∈ S, a ≤ f r := by
  by_cases h : ∃ a, IsLeast S a
  · obtain ⟨a, ha⟩ := h
    exact ⟨max a, continuous_const.max continuous_id, fun _ _ h => max_le_max le_rfl h,
      fun _ ht => max_eq_right (ha.2 ht), fun _ _ => .of_forall fun _ => ⟨a, ha.1, le_max_left ..⟩⟩
  · refine ⟨id, continuous_id, monotone_id, fun _ _ => rfl, fun t ht => ?_⟩
    have : ∃ a ∈ S, a < t := by
      by_contra! hz
      exact h ⟨t, ht, hz⟩
    obtain ⟨a, ha, hat⟩ := this
    exact (eventually_ge_nhds hat).mono fun _ hr => ⟨a, ha, hr⟩

private lemma clamp (hI : OrdConnected I) :
    ∃ f, Continuous f ∧ EqOn f id I ∧ ∀ t ∈ I, f ⁻¹' I ∈ 𝓝 t := by
  obtain ⟨f, cf, mf, ef, hf⟩ := lowerCut I
  obtain ⟨g, cg, -, eg, hg⟩ : ∃ g : ℝ → ℝ, Continuous g ∧ (Monotone (α := ℝᵒᵈ) (β := ℝᵒᵈ) g) ∧
      EqOn g id I ∧ ∀ t ∈ I, ∀ᶠ r in 𝓝 t, ∃ b ∈ I, g r ≤ b := lowerCut (α := ℝᵒᵈ) I
  refine ⟨f ∘ g, cf.comp cg, fun t ht => (congrArg f (eg ht)).trans (ef ht), fun t ht => ?_⟩
  have ht' : g t ∈ I := (eg ht).symm ▸ ht
  filter_upwards [cg.continuousAt.eventually (hf _ ht'), hg _ ht] with r hl hu
  obtain ⟨a, ha, hla⟩ := hl
  obtain ⟨b, hb, hub⟩ := hu
  exact hI.out ha hb ⟨hla, (mf hub).trans_eq (ef hb)⟩

private lemma coeff (hA : ContinuousOn A I) (hI : OrdConnected I) (hs : s ∈ I) :
    ∃ B, EqOn B A I ∧ ∀ t ∈ I, Ode.Coeff B s t := by
  obtain ⟨f, cf, ef, hf⟩ := clamp hI
  refine ⟨A ∘ f, fun _ ht => congrArg A (ef ht), fun t ht r hr => ?_⟩
  exact contDiffAt_zero.mpr ⟨_, hf _ (hI.uIcc_subset hs ht hr),
    hA.comp cf.continuousOn (fun _ hz => hz)⟩

-- end internal

variable [CompleteSpace E]

lemma lin_exists (hA : ContinuousOn A I) (hI : OrdConnected I) (hs : s ∈ I) (x : E) :
    ∃ f : ℝ → E, (∀ r ∈ I, HasDerivWithinAt f (A r (f r)) I r) ∧ f s = x := /-impl-/ by
  obtain ⟨B, hB, h⟩ := coeff hA hI hs
  refine ⟨fun t => Ode.prop B s t x, fun t ht => ?_, by simp⟩
  rw [← hB ht]
  exact ((h _ ht).hasDerivAt_apply x).hasDerivWithinAt

lemma lin_unique (hA : ContinuousOn A I) (hI : OrdConnected I) (hs : s ∈ I) {f g : ℝ → E}
    (hf : ∀ r ∈ I, HasDerivWithinAt f (A r (f r)) I r)
    (hg : ∀ r ∈ I, HasDerivWithinAt g (A r (g r)) I r)
    (he : f s = g s) : EqOn f g I := /-impl-/ by
  obtain ⟨B, hB, h⟩ := coeff hA hI hs
  intro t ht
  have sub := hI.uIcc_subset hs ht
  have aux (y : ℝ → E) (hy : ∀ r ∈ I, HasDerivWithinAt y (A r (y r)) I r) :
      y t = Ode.prop B s t (y s) := by
    refine (h _ ht).eq_prop_apply (fun r hr => ?_)
    rw [hB (sub hr)]
    exact (hy _ (sub hr)).mono sub
  rw [aux f hf, aux g hg, he]

end PathInt

namespace Coord
open scoped Est

variable {d : ℕ} {G : X d → Mat d}
variable {x y v w A B : ℝ → X d} {I J : Set ℝ} {s t : ℝ}

/-! ## Parallel fields -/

namespace Parallel

lemma mono (h : Parallel G x v A I) (hJI : J ⊆ I) : Parallel G x v A J := /-impl-/
  fun _ ht => (h _ (hJI ht)).mono hJI

lemma congr (h : Parallel G x v A I)
    (hx : EqOn x y I) (hv : EqOn v w I) (ha : EqOn A B I) : Parallel G y w B I := /-impl-/ by
  intro t ht
  rw [← hx ht, ← hv ht]
  exact (h _ ht).congr ht (eventually_mem_nhdsWithin.mono fun _ hr => ha hr)

lemma continuousOn (h : Parallel G x v A I) : ContinuousOn A I := /-impl-/
  fun _ ht => (h _ ht).continuousWithinAt

lemma comp (h : Parallel G x v A I) {f g : ℝ → ℝ} (hm : MapsTo f J I)
    (hf : ∀ t ∈ J, HasDerivWithinAt f (g t) J t) :
    Parallel G (x ∘ f) (fun t => g t • v (f t)) (A ∘ f) J := /-impl-/ by
  intro t ht
  simpa using (h _ (hm ht)).comp (hf _ ht) hm

lemma bil (h : Parallel G x v A I) (hb : Parallel G x v B I)
    (hg : ∀ t ∈ I, MetricAt 1 G (x t))
    (hx : ∀ t ∈ I, HasDerivWithinAt x (v t) I t)
    (hI : OrdConnected I) (hs : s ∈ I) (ht : t ∈ I) :
    (G (x t)).bil (A t) (B t) = (G (x s)).bil (A s) (B s) := /-impl-/ by
  refine PathInt.const (fun r => (G (x r)).bil (A r) (B r)) hI hs ht (fun r hr => ?_)
  simpa using (h _ hr).bil (hb _ hr) (hg _ hr) (hx _ hr)

-- begin internal

private lemma coeff_cont (hg : ∀ t ∈ I, MetricAt 1 G (x t))
    (hx : ContinuousOn x I) (hv : ContinuousOn v I) :
    ContinuousOn (fun t => -(conn G (x t) (v t)).clm) I := by
  intro t ht
  have z := (conn_reg (k := 0) (hg _ ht) (v t)).continuousAt
  exact (Mat.clmEquiv.continuous.continuousAt.comp_continuousWithinAt
    (z.comp_continuousWithinAt (f := fun r => (x r, v r)) ((hx _ ht).prodMk (hv _ ht)))).neg

private lemma iff_lin : Parallel G x v A I ↔ ∀ t ∈ I,
    HasDerivWithinAt A ((-(conn G (x t) (v t)).clm) (A t)) I t := by
  simp [Parallel, CovAt]

-- end internal

lemma unique (h : Parallel G x v A I) (hb : Parallel G x v B I)
    (hg : ∀ t ∈ I, MetricAt 1 G (x t))
    (hx : ContinuousOn x I) (hv : ContinuousOn v I)
    (hI : OrdConnected I) (hs : s ∈ I) (he : A s = B s) : EqOn A B I := /-impl-/ by
  exact PathInt.lin_unique (coeff_cont hg hx hv) hI hs (iff_lin.mp h) (iff_lin.mp hb) he

lemma ne_zero (h : Parallel G x v A I) (hg : ∀ t ∈ I, MetricAt 1 G (x t))
    (hx : ContinuousOn x I) (hv : ContinuousOn v I)
    (hI : OrdConnected I) (hs : s ∈ I) (ht : t ∈ I) (he : A s ≠ 0) : A t ≠ 0 := /-impl-/ by
  intro hz
  exact he (h.unique (B := fun _ => 0) (fun _ _ => .zero) hg hx hv hI ht hz hs)

lemma future (h : Parallel G x v A I) (hg : ∀ t ∈ I, MetricAt 1 G (x t))
    (hx : ∀ t ∈ I, HasDerivWithinAt x (v t) I t) (hv : ContinuousOn v I)
    {τ : ℝ → X d} (hc : ContinuousOn τ I) (ho : ∀ t ∈ I, Oriented (G (x t)) (τ t))
    (hI : OrdConnected I) (hs : s ∈ I) (ht : t ∈ I)
    (hf : Future (G (x s)) (τ s) (A s)) : Future (G (x t)) (τ t) (A t) := /-impl-/ by
  have b (r) (hr : r ∈ I) := (h.bil h hg hx hI hs hr).trans_le hf.1
  refine ⟨b t ht, ?_⟩
  by_contra! hz
  have hne : A t ≠ 0 := fun e => by simp [e] at hz
  have ca := h.continuousOn
  have ct : ContinuousOn (fun r => τ r ⬝ᵥ A r) I := by unfold dotProduct; fun_prop
  obtain ⟨r, hr, er⟩ := hI.convex.isPreconnected.intermediate_value ht hs ct ⟨hz.le, hf.2⟩
  exact ((ho _ hr).dot_pos ⟨b r hr, er.ge⟩
    (h.ne_zero hg (fun _ h => (hx _ h).continuousWithinAt) hv hI ht hr hne)).ne er.symm

end Parallel

lemma exists_parallel (hg : ∀ t ∈ I, MetricAt 1 G (x t))
    (hx : ContinuousOn x I) (hv : ContinuousOn v I)
    (hI : OrdConnected I) (hs : s ∈ I) (a : X d) :
    ∃ A, Parallel G x v A I ∧ A s = a := /-impl-/ by
  obtain ⟨A, h, e⟩ := PathInt.lin_exists (Parallel.coeff_cont hg hx hv) hI hs a
  exact ⟨A, Parallel.iff_lin.mpr h, e⟩

/-! ## Geodesics -/

def spray (G : X d → Mat d) (q : X d × X d) : X d × X d :=
  (q.2, -(conn G q.1 q.2).mv q.2)

lemma spray_reg {k : ℕ∞} {q : X d × X d} (h : MetricAt (k+1) G q.1) :
    CAt k (spray G) q := /-impl-/ by
  have hc : CAt k (fun p : X d × X d => conn G p.1 p.2) q := conn_reg h _
  unfold spray
  est

lemma geodesic_iff : Geodesic G x v I ↔ ∀ t ∈ I,
    HasDerivWithinAt (fun s => (x s, v s)) (spray G (x t, v t)) I t := /-impl-/ by
  constructor
  · intro h t ht
    have hv := h.parallel t ht
    rw [CovAt, zero_sub] at hv
    exact (h.deriv _ ht).prodMk hv
  · intro h
    refine ⟨fun _ ht => (h _ ht).fst, fun _ ht => ?_⟩
    rw [CovAt, zero_sub]
    exact (h _ ht).snd

namespace Geodesic

lemma continuousOn (h : Geodesic G x v I) : ContinuousOn x I := /-impl-/
  fun _ ht => (h.deriv _ ht).continuousWithinAt

lemma continuousOn_vel (h : Geodesic G x v I) : ContinuousOn v I := /-impl-/
  h.parallel.continuousOn

lemma mono (h : Geodesic G x v I) (hJI : J ⊆ I) : Geodesic G x v J := /-impl-/
  ⟨fun _ ht => (h.deriv _ (hJI ht)).mono hJI, h.parallel.mono hJI⟩

lemma congr (h : Geodesic G x v I)
    (hx : EqOn x y I) (hv : EqOn v w I) : Geodesic G y w I := /-impl-/ by
  refine ⟨fun _ ht => ?_, h.parallel.congr hx hv hv⟩
  rw [← hv ht]
  exact (h.deriv _ ht).congr hx.symm (hx ht).symm

lemma comp (h : Geodesic G x v I) {f : ℝ → ℝ} {a : ℝ} (hm : MapsTo f J I)
    (hf : ∀ t ∈ J, HasDerivWithinAt f a J t) :
    Geodesic G (x ∘ f) (fun t => a • v (f t)) J := /-impl-/ by
  refine ⟨fun _ ht => (h.deriv _ (hm ht)).scomp _ (hf _ ht) hm, fun _ ht => ?_⟩
  have z := (h.parallel.comp (g := fun _ => a) hm hf _ ht).const_smul a
  simpa using z

lemma bil (h : Geodesic G x v I) (hg : ∀ t ∈ I, MetricAt 1 G (x t))
    (hI : OrdConnected I) (hs : s ∈ I) (ht : t ∈ I) :
    (G (x t)).bil (v t) (v t) = (G (x s)).bil (v s) (v s) := /-impl-/
  h.parallel.bil h.parallel hg h.deriv hI hs ht

-- begin internal

private lemma regular (t : ℝ) {q : X d × X d} (h : MetricAt 2 G q.1) :
    Ode.Regular (fun _ => spray G) t q := by
  have hz : CAt 1 (spray G) q := spray_reg h
  have ha : CAt 1 (fun p : ℝ × (X d × X d) => spray G p.2) (t, q) := by est
  exact Ode.regular_of_contDiffAt ha (by simp)

-- end internal

lemma unique (h : Geodesic G x v I) (h' : Geodesic G y w I)
    (hg : ∀ t ∈ I, MetricAt 2 G (x t))
    (hI : OrdConnected I) (hs : s ∈ I) (hx : x s = y s) (hv : v s = w s) :
    EqOn x y I ∧ EqOn v w I := /-impl-/ by
  have hsx : Ode.Sol (fun _ => spray G) (fun t => (x t, v t)) I :=
    fun t ht => ⟨regular t (hg _ ht), geodesic_iff.mp h _ ht⟩
  have e := hsx.unique' (geodesic_iff.mp h') hI hs (Prod.ext hx hv)
  exact ⟨fun _ ht => congrArg Prod.fst (e ht), fun _ ht => congrArg Prod.snd (e ht)⟩

end Geodesic

lemma exists_geodesic (s : ℝ) {p : X d} (hg : MetricAt 2 G p) (a : X d) :
    ∃ I ∈ 𝓝 s, ∃ x v, Geodesic G x v I ∧ x s = p ∧ v s = a := /-impl-/ by
  let F := fun _ : ℝ => spray G
  let z := (p, a)
  let q t := Ode.flow F s t z
  have hf : Ode.Regular F s z := Geodesic.regular s hg
  exact ⟨_, Ode.isOpen_flows.mem_nhds hf.flows, fun t => (q t).1, fun t => (q t).2,
    geodesic_iff.mpr (fun _ ht => (Ode.sol_flow _ ht).2), by simp [q, z], by simp [q, z]⟩

/-! ## Jacobi fields -/

namespace Jacobi

lemma mono (h : Jacobi G x v A B I) (hJI : J ⊆ I) : Jacobi G x v A B J := /-impl-/ by
  exact ⟨fun _ ht => (h.first _ (hJI ht)).mono hJI, fun _ ht => (h.second _ (hJI ht)).mono hJI⟩

-- begin internal

open Mat

private def rhs (G : X d → Mat d) (p u : X d) :
    X d × X d →L[ℝ] X d × X d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ab =>
        (ab.2 - (conn G p u).mv ab.1, (curvOp G p u ab.1).mv u - (conn G p u).mv ab.2)
      map_add' := by intros; simp [← tidalOp_mv, mv_add, add_sub_add_comm]
      map_smul' := by intros; simp [← tidalOp_mv, smul_sub] }

private lemma iff_lin : Jacobi G x v A B I ↔ ∀ t ∈ I,
    HasDerivWithinAt (fun s => (A s, B s)) (rhs G (x t) (v t) (A t, B t)) I t := by
  constructor
  · intro h t ht
    exact HasDerivWithinAt.prodMk (h.first t ht) (h.second t ht)
  · exact fun h => ⟨fun _ ht => (h _ ht).fst, fun _ ht => (h _ ht).snd⟩

private lemma continuous_rhs (hg : ∀ t ∈ I, MetricAt 2 G (x t))
    (hx : ContinuousOn x I) (hv : ContinuousOn v I) :
    ContinuousOn (fun t => rhs G (x t) (v t)) I := by
  rw [continuousOn_clm_apply]
  intro a t ht
  have hc : CAt 0 (fun q : X d × X d => conn G q.1 q.2) (x t, v t) :=
    conn_reg ((hg t ht).lower (by decide)) _
  have hk : CAt 0 (fun q : X d × X d => curvOp G q.1 q.2 a.1) (x t, v t) :=
    (curvOp_reg (k := 0) (hg t ht) (v t) a.1).comp
      (f := fun q => (q.1, q.2, a.1)) (x t, v t)
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
  have z : CAt 0 (fun q : X d × X d =>
      (a.2 - (conn G q.1 q.2).mv a.1,
        (curvOp G q.1 q.2 a.1).mv q.2 - (conn G q.1 q.2).mv a.2)) (x t, v t) := by est
  exact z.continuousAt.comp_continuousWithinAt (f := fun s => (x s, v s))
    ((hx _ ht).prodMk (hv _ ht))

-- end internal

lemma unique {A' B' : ℝ → X d} (h : Jacobi G x v A B I) (h' : Jacobi G x v A' B' I)
    (hg : ∀ t ∈ I, MetricAt 2 G (x t))
    (hx : ContinuousOn x I) (hv : ContinuousOn v I)
    (hI : OrdConnected I) (hs : s ∈ I) (ha : A s = A' s) (hb : B s = B' s) :
    EqOn A A' I ∧ EqOn B B' I := /-impl-/ by
  have e := PathInt.lin_unique (continuous_rhs hg hx hv) hI hs
    (iff_lin.mp h) (iff_lin.mp h') (Prod.ext ha hb)
  exact ⟨fun _ ht => congrArg Prod.fst (e ht), fun _ ht => congrArg Prod.snd (e ht)⟩

lemma pair_vel (h : Jacobi G x v A B I) (hx : Geodesic G x v I)
    (hg : ∀ t ∈ I, MetricAt 2 G (x t))
    (hI : OrdConnected I) (hs : s ∈ I) (ht : t ∈ I) :
    (G (x t)).bil (v t) (B t) = (G (x s)).bil (v s) (B s) ∧
    (G (x t)).bil (v t) (A t) =
      (G (x s)).bil (v s) (A s) + (t-s) * (G (x s)).bil (v s) (B s) := /-impl-/ by
  let f r := (G (x r)).bil (v r) (B r)
  let g r := (G (x r)).bil (v r) (A r)
  have hf r (hr : r ∈ I) : HasDerivWithinAt f 0 I r := by
    have z := (hx.parallel r hr).bil (h.second r hr) ((hg r hr).lower (by decide)) (hx.deriv r hr)
    refine z.congr_deriv ?_
    rw [bil_zero_left, zero_add, ← tidalOp_mv, tidalOp_orth (hg r hr)]
  have e r hr := PathInt.const f hI hs (t := r) hr hf
  have gd r (hr : r ∈ I) : HasDerivWithinAt g (f s) I r := by
    rw [← e r hr]
    simpa using (hx.parallel r hr).bil (h.first r hr) ((hg r hr).lower (by decide)) (hx.deriv r hr)
  have ee := PathInt.const (fun r => g r - (r-s) * f s) hI hs ht (fun r hr => by
    simpa using! (gd r hr).sub (((hasDerivWithinAt_id r I).sub_const s).mul_const (f s)))
  exact ⟨e _ ht, sub_eq_iff_eq_add.mp (by simpa using ee)⟩

end Jacobi

lemma exists_jacobi (hg : ∀ t ∈ I, MetricAt 2 G (x t))
    (hx : ContinuousOn x I) (hv : ContinuousOn v I)
    (hI : OrdConnected I) (hs : s ∈ I) (a b : X d) :
    ∃ A B, Jacobi G x v A B I ∧ A s = a ∧ B s = b := /-impl-/ by
  obtain ⟨f, h, e⟩ := PathInt.lin_exists (Jacobi.continuous_rhs hg hx hv) hI hs (a, b)
  exact ⟨fun r => (f r).1, fun r => (f r).2, Jacobi.iff_lin.mpr h,
    congrArg Prod.fst e, congrArg Prod.snd e⟩

end Coord

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
