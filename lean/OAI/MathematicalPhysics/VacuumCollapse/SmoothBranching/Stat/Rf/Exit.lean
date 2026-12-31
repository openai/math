module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Closure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Regularity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.RenderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Readings
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Schauder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Ticket
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.EnergyOpenAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearPath

/-!
# Coupled exit, completing the bootstrap, and the slab theorem (Rf8–9)

We use a Peano argument with exit conditions for the *coupled*
Galerkin system plus statistical fields ODE. The vector field only
needs to be continuous on the finite-dimensional space `Exit.state`
and defined for all states. `rest`, the quantity used as the history
for rendering, is obtained linearly from the state; we impose exit
conditions on it as well as on the Galerkin solution. At zero we need
the position and remainder bounds but not yet the velocities. We can
even have exit right at zero a priori; at that point the derivative
estimate requirement for admissible histories can be met by passing a
zero formal derivative.

`Exit.Prepared` data (high probability rendering success, good
deterministic parameters and data) then forces the full interval
(`Exit.run`), using the closure calculation in `Rf.Closure`.
Then release the Galerkin cutoff *internally* at fixed N. The limiting
solution is still close to some finite Galerkin solution; this lets us
keep a decomposition of it (with small error), without passing the
fields or the rendering properties through limits. `Seed.resolve`.

Finally we transfer the short moments from the leading wave to the
solution. The deterministic-scale remainder only shifts readings in
a slowly varying way, by Sobolev control, and the other pieces are
small thanks to peak bounds.

`evolution` provides `SlabAnalyticAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

noncomputable section
open scoped FilterAll

section

open Set
open scoped Topology

/-! ## Peano with exit

A continuous vector field has an integral curve up to exit from a domain. -/

section

variable {E : Type}

open Filter in
set_option backward.isDefEq.respectTransparency.types false in
private theorem peano [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : ℝ × E → E} (hf : Continuous f) {M : ℝ} (hb : ∀ p, ‖f p‖ ≤ M) (a : E) :
    ∃ x : ℝ → E, x 0 = a ∧ ∀ t, HasDerivAt x (f (t, x t)) t := by
  classical
  let K := {x : ℝ → E | x 0 = a ∧ ∀ s t, ‖x s - x t‖ ≤ M * ‖s - t‖}
  have hn : K.Nonempty := by
    have hM := (norm_nonneg _).trans (hb (0, a))
    exact ⟨fun _ => a, rfl, fun s t => by rw [sub_self, norm_zero]; positivity⟩
  have hc : Convex ℝ K := by
    intro x hx y hy u v hu hv h
    simp only [K, mem_ofPred, Pi.add_apply, Pi.smul_apply, hx.1, hy.1, ← add_smul, h, one_smul]
    refine ⟨trivial, fun s t => ?_⟩
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul_of_nonneg hu, norm_smul_of_nonneg hv]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hx.2 s t) hu)
        (mul_le_mul_of_nonneg_left (hy.2 s t) hv)).trans (by rw [← add_mul, h, one_mul]))
  have hk : IsCompact K := by
    refine (isCompact_pi_infinite fun t => isCompact_closedBall a (M * ‖t - 0‖)).of_isClosed_subset ?_ ?_
    · simp only [K, ofPred_and]
      refine (isClosed_eq (continuous_apply 0) continuous_const).inter ?_
      simp only [ofPred_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun t =>
        isClosed_le ((continuous_apply s).sub (continuous_apply t)).norm continuous_const
    · intro x hx t
      rw [Metric.mem_closedBall, dist_eq_norm, ← hx.1]
      exact hx.2 t 0
  let := isCompact_iff_compactSpace.mp hk
  let path (t) : C(↥K, E) := ⟨fun x => x.val t,
    (continuous_apply t).comp continuous_subtype_val⟩
  have hp : Continuous path := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨M, (norm_nonneg _).trans (hb (0, a))⟩)
      fun s t => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    exact fun x => x.property.2 s t
  let field (t : ℝ) : C(↥K, E) := ⟨fun x => f (t, path t x),
    hf.comp (continuous_const.prodMk (path t).continuous)⟩
  have cf : Continuous field :=
    ContinuousMap.continuous_of_continuous_uncurry _ (hf.comp (continuous_fst.prodMk
      (continuous_eval.comp ((hp.comp continuous_fst).prodMk continuous_snd))))
  let next (t : ℝ) : C(↥K, E) := ContinuousMap.const _ a + ∫ s in 0..t, field s
  let g (x : ℝ → E) := if h : x ∈ K then fun t => next t ⟨x, h⟩ else x
  have dg {x} (hx : x ∈ K) (t) : HasDerivAt (g x) (f (t, x t)) t := by
    simp only [g, dite_eq_left hx]
    have d : HasDerivAt next (field t) t :=
      (cf.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
    exact (ContinuousMap.evalCLM ℝ (⟨x, hx⟩ : K)).hasFDerivAt.comp_hasDerivAt _ d
  have cg : ContinuousOn g K := by
    refine continuousOn_iff_continuous_domRestrict.mpr (continuous_pi fun t =>
      (next t).continuous.congr fun x => ?_)
    simp [domRestrict, g, x.property]
  have mg : MapsTo g K K := by
    intro x hx
    exact ⟨by simp [g, hx, next], fun s t =>
      convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r _ => (dg hx r).hasDerivWithinAt) (fun r _ => hb _)
        (mem_univ t) (mem_univ s)⟩
  obtain ⟨x, hx, eq⟩ := schauder hn hc hk cg mg
  exact ⟨x, hx.1, fun t => by simpa only [eq] using dg hx t⟩

private theorem first_exit {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ T ∈ Icc (0 : ℝ) 1, (0 < T → ∀ t ∈ Icc 0 T, g t ≤ 0) ∧ (g T < 0 → T = 1) := by
  let S := Icc (0 : ℝ) 1 ∩ ({t | 0 ≤ g t} ∪ {1})
  have hc : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_le continuous_const hg).union isClosed_singleton)
  obtain ⟨T, ⟨ht, h⟩, low⟩ := hc.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, Or.inr rfl⟩
  refine ⟨T, ht, fun p => ?_, fun n => h.resolve_left (not_le.mpr n)⟩
  rw [← closure_Ico p.ne]
  refine closure_minimal ?_ (isClosed_le hg continuous_const)
  intro t ht'
  exact le_of_not_ge fun h : 0 ≤ g t => not_le.mpr ht'.2
    (low ⟨⟨ht'.1, ht'.2.le.trans ht.2⟩, Or.inl h⟩)

private theorem exit [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hk : IsCompact K) {f : ℝ × E → E} (hf : Continuous f)
    {ψ : ℝ × E → ℝ} (hc : Continuous ψ) (a : E) :
    ∃ T ∈ Icc (0 : ℝ) 1, ∃ x : ℝ → E, x 0 = a ∧ Continuous x ∧
    (∀ t ∈ Icc 0 T, ∀ L : E →ₗ[ℝ] ℂ, HasDerivAt (L ∘ x) (L (f (t, x t))) t) ∧
    (0 < T → ∀ t ∈ Icc 0 T, ψ (t, x t) ≤ 0) ∧
    (ψ (T, x T) < 0 → x T ∈ K → T = 1) := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := .ofFinrankEq (by simp)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (hk.insert a)).exists_bound_of_continuousOn (e.continuous.comp hf).continuousOn
  let M := max C 0 + 1
  have c : C < M := lt_add_of_le_of_pos (le_max_left ..) zero_lt_one
  have m : 0 < M := by unfold M; positivity
  let field p := e (f p)
  let g p := (M / max M ‖field p‖) • field p
  have cf : Continuous field := e.continuous.comp hf
  have cg : Continuous g := (continuous_const.div (continuous_const.max cf.norm)
    (fun p => (m.trans_le (le_max_left ..)).ne')).smul cf
  have b (p) : ‖g p‖ ≤ M := by
    unfold g
    rw [norm_smul_of_nonneg (show 0 ≤ M / max M ‖field p‖ by positivity), div_mul_eq_mul_div]
    exact (div_le_iff₀ (m.trans_le (le_max_left ..))).mpr
      (mul_le_mul_of_nonneg_left (le_max_right ..) m.le)
  obtain ⟨y, i, d⟩ := peano (cg.comp (continuous_fst.prodMk
    (e.symm.continuous.comp continuous_snd))) (fun _ => b _) (e a)
  let x t := e.symm (y t)
  have ini : x 0 = a := by simp [x, i]
  have cx : Continuous x := e.symm.continuous.comp
    (continuous_iff_continuousAt.mpr (fun t => (d t).continuousAt))
  obtain ⟨T, hT, low, endpt⟩ := first_exit (g := fun t =>
    max (ψ (t, x t)) (‖field (t, x t)‖ - M)) ((hc.max (cf.norm.sub continuous_const)).comp
      (continuous_id.prodMk cx))
  simp only [max_le_iff, max_lt_iff, sub_nonpos, sub_neg] at low endpt
  refine ⟨T, hT, x, ini, cx, ?_, fun p t ht => (low p t ht).1,
    fun h h' => endpt ⟨h, (hC _ ⟨hT, Or.inr h'⟩).trans_lt c⟩⟩
  intro t ht L
  have b : ‖field (t, x t)‖ ≤ M := by
    rcases ht.1.eq_or_lt with rfl|p
    · rw [ini]
      exact (hC _ ⟨⟨le_rfl, zero_le_one⟩, Or.inl rfl⟩).trans c.le
    · exact (low (p.trans_le ht.2) t ht).2
  have der : HasDerivAt y (field (t, x t)) t := by
    have dy : HasDerivAt y (g (t, x t)) t := d t
    simpa only [g, max_eq_left b, div_self m.ne', one_smul] using dy
  rw [← e.symm_apply_apply (f _)]
  exact (L.toContinuousLinearMap.comp e.symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt _ der

end

open Micro Ultra
open scoped FastInstances

variable {I : Type} {X : Indices}

namespace Exit

variable {K : Type} {N L : ℝ}

/-! ## Coupled system

The Galerkin field and statistical fields live on a finite-dimensional state space.
The frequency support conditions differ. -/

private def shell (S : Set (Λ 3 × I)) : Submodule ℝ (FSeq 3 I) where
  carrier := {x | vflipConj x = x ∧ Supported S x}
  zero_mem' := ⟨map_zero _, supported_zero⟩
  add_mem' hx hy := ⟨by rw [map_add, hx.1, hy.1], hx.2.add hy.2⟩
  smul_mem' c _ hx := ⟨by rw [map_smul, hx.1],
    fun k hk => by rw [Pi.smul_apply, hx.2 _ hk, smul_zero]⟩

private def state (I K : Type) (N L : ℝ) : Submodule ℝ (FSeq 3 I × Blocks I K) where
  carrier := {x | x.1 ∈ shell (fball (3 * L)) ∧ ∀ b i, x.2 b i ∈ shell (cap N)}
  zero_mem' := ⟨(shell _).zero_mem, fun _ _ => (shell _).zero_mem⟩
  add_mem' hx hy := ⟨(shell _).add_mem hx.1 hy.1,
    fun b i => (shell _).add_mem (hx.2 b i) (hy.2 b i)⟩
  smul_mem' c _ hx := ⟨(shell _).smul_mem c hx.1, fun b i => (shell _).smul_mem c (hx.2 b i)⟩

variable [Fintype K]
local notation "E" => state I K N L

private theorem fd [Fintype I] : FiniteDimensional ℝ E := by
  let A := fball (I := I) (3 * L)
  let B := cap (I := I) N
  have : Finite A := finite_fball _
  have : Finite B := finite_fball _
  let f : E →ₗ[ℝ] (A → ℂ) × ((b : Grade) → b.lbl K → B → ℂ) :=
    { toFun := fun x => (fun k => x.val.1 k, fun b i k => x.val.2 b i k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective f (LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr fun x hx => Subtype.ext (Prod.ext ?_ ?_)))
  · funext k
    by_cases h : k ∈ A
    · exact congrArg (fun y => y.1 ⟨k, h⟩) hx
    · exact x.property.1.2 _ h
  · funext b i k
    by_cases h : k ∈ B
    · exact congrArg (fun y => y.2 b i ⟨k, h⟩) hx
    · exact (x.property.2 b i).2 _ h

local notation "P" => N ^ (10002 : ℝ)

private theorem box [Fintype I] :
    IsCompact {x : E | Ball (vsob 10000) x.val.1 P ∧ ∀ b i k, ‖x.val.2 b i k‖ ≤ N ^ 100} := by
  have : FiniteDimensional ℝ E := fd
  have c : IsCompact {z : ℂ | ‖z‖ ≤ N ^ 100} := by
    simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : ℂ) (N ^ 100)
  exact (E).closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((isCompact_ball _ _).prod (isCompact_pi_infinite fun _ =>
      isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => c))

private def pos : E →ₗ[ℝ] FSeq 3 I :=
  LinearMap.fst .. |>.comp (E).subtype

private def fields : E →ₗ[ℝ] Blocks I K :=
  LinearMap.snd .. |>.comp (E).subtype

variable (g : K → ℝ)

private def rest : E →ₗ[ℝ] FSeq 3 I :=
  ((lpLow (N ^ 2)).restrictScalars ℝ).comp pos - (value g).comp fields

private theorem rest_ok (hN : 1 ≤ N) (x : E) :
    vflipConj (rest g x) = rest g x ∧ Capped N (rest g x) := by
  change vflipConj (lpLow (N ^ 2) x.val.1 - value g x.val.2) = _ ∧ _
  rw [map_sub, vflipConj_lpLow, x.property.1.1,
    real_value g (fun b i => (x.property.2 b i).1)]
  exact ⟨rfl, (capped_lpLow hN x.val.1).sub (supported_value g
    (fun b i => (x.property.2 b i).2))⟩

variable {s : Sys I X} (d : GalData s) (hN : 1 ≤ N) (hL : 1 ≤ L)

include d hN hL in
private def rhs (p : ℝ × E) : E := ⟨(s.gal L p.1 p.2.val.1,
    s.fieldRhs N p.1 (rest g p.2) p.2.val.2),
  ⟨(d.flip_gal ..).trans (congrArg _ p.2.property.1.1), s.supported_gal hL _ _⟩,
  fun b i => ⟨(d.genBase hN).real_fieldRhs _ (rest_ok g hN _).1
    (fun b i => (p.2.property.2 b i).1) b i,
    s.capped_fieldRhs hN _ _ (fun b i => (p.2.property.2 b i).2) b i⟩⟩

private theorem rhs_cont [Fintype I] : Continuous (rhs g d hN hL) := by
  have : FiniteDimensional ℝ E := fd
  exact Continuous.subtype_mk (((d.gal hL).comp (continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).fst))).prodMk
    (continuousOn_univ.mp ((d.genBase hN).fieldRhs_on continuous_fst.continuousOn
      (((rest g).continuous_of_finiteDimensional.comp continuous_snd).continuousOn)
      (continuous_subtype_val.comp continuous_snd).snd.continuousOn))) _

private theorem gauge [Fintype I] {A : Type} [TopologicalSpace A] {x : A → FSeq 3 I}
    (hc : Continuous x) {r : ℝ} (hs : ∀ a, Supported (fball r) (x a)) (j : ℝ) :
    Continuous (fun a => wnorm (vsob j) (x a)) := by
  have sq : Continuous (fun a => wnorm (vsob j) (x a) ^ 2) := by
    let hf := finite_fball (I := I) r
    have eq (a) := wnorm_proj_sq (vsob j) hf.toFinset (x a)
    simp only [Finite.coe_toFinset, (hs _).proj] at eq
    simp only [eq]
    exact continuous_finsetSum _ fun k _ =>
      (continuous_const.mul ((continuous_apply k).comp hc).norm).pow 2
  exact sq.sqrt.congr fun _ => Real.sqrt_sq (wnorm_nonneg ..)

include hN in
private theorem hist {T : ℝ} (ht : T ∈ Icc 0 1) {r y : ℝ → FSeq 3 I}
    (hd : PathDerivOn (Icc 0 T) r y) (hc : ContinuousOn y (Icc 0 T))
    (hr : ∀ t, vflipConj (r t) = r t ∧ Capped N (r t))
    (hy : ∀ t, vflipConj (y t) = y t ∧ Capped N (y t))
    (b : BallOn (Icc 0 T) (vsob 0.505) r (radius N / N))
    (b' : 0 < T → BallOn (Icc 0 T) (vsob (-0.495)) y (radius N ^ 2 / N)) :
    ∃ r', StrongHist N T r r' ∧
      ∀ t ∈ Icc 0 T, r' t = y t ∨ (T = 0 ∧ r' t = 0) := by
  have make {r'} (d : PathDerivOn (Icc 0 T) r r') (c : ContinuousOn r' (Icc 0 T))
      (h : ∀ t, vflipConj (r' t) = r' t ∧ Capped N (r' t))
      (bd : BallOn (Icc 0 T) (vsob (-0.495)) r' (radius N ^ 2 / N)) :
      StrongHist N T r r' :=
    ⟨⟨ht, fun t _ => (hr t).1, b, fun _ hm _ hn => d.mean (convex_Icc ..) bd hn hm⟩,
      d, c, fun _ => (hr _).2, fun _ => (h _).2, fun _ => (h _).1, bd _⟩
  rcases ht.1.lt_or_eq with p|p
  · exact ⟨y, make hd hc hy (b' p), fun _ _ => Or.inl rfl⟩
  · have hn : 0 ≤ N := zero_le_one.trans hN
    have de : PathDerivOn (Icc 0 T) r 0 :=
      (PathDerivOn.const _ (r 0)).congr
        (fun _ hm => congrArg r (hm.1.antisymm (hm.2.trans p.ge))) (fun _ _ => rfl)
    exact ⟨0, make de continuousOn_const (fun _ => ⟨map_zero _, supported_zero⟩)
      (BallOn.zero.mono (by positivity)), fun _ _ => Or.inr ⟨p.symm, rfl⟩⟩

private structure Trail (I K : Type) where
  u : ℝ → FSeq 3 I
  r : ℝ → FSeq 3 I
  r' : ℝ → FSeq 3 I
  y : ℝ → FSeq 3 I
  F : ℝ → Blocks I K

omit [Fintype K] in
private instance : Inhabited (Trail I K) := ⟨⟨0, 0, 0, 0, 0⟩⟩

private structure Coupled (s : Sys I X) (N L : ℝ) (g : K → ℝ) (u₀ : FSeq 3 I)
    (F₀ : Blocks I K) (T : ℝ) (z : Trail I K) : Prop where
  init : z.u 0 = u₀
  sol : GalSolution s L T z.u
  seed : z.F 0 = F₀
  fields : IsFields s N T z.r z.F
  split : ∀ t, lpLow (N^2) (z.u t) - value g (z.F t) = z.r t
  split_vel : ∀ t, lpLow (N^2) (s.gal L t (z.u t)) -
    value g (s.fieldRhs N t (z.r t) (z.F t)) = z.y t
  hist : StrongHist N T z.r z.r'
  deriv : PathDerivOn (Icc 0 T) z.r z.y
  cont : ContinuousOn z.y (Icc 0 T)
  agree : ∀ t ∈ Icc 0 T, z.r' t = z.y t ∨ (T = 0 ∧ z.r' t = 0)
  pos : ∀ t ∈ Icc 0 T, Ball (vsob 10000) (z.u t) (N ^ (10002 : ℝ))
  vel : 0 < T → ∀ t ∈ Icc 0 T, Ball (vsob 10000) (s.gal L t (z.u t)) (N ^ (10002 : ℝ))
  stop : Improved N (z.u T) (s.gal L T (z.u T)) (z.r T) (z.y T) →
    (∀ b i k, ‖z.F T b i k‖ ≤ N ^ 100) → T = 1

variable [Fintype I]

include d hN hL in
private theorem coupled {u₀ : FSeq 3 I} {F₀ : Blocks I K}
    (a : (u₀, F₀) ∈ E)
    (pu : wnorm (vsob 10000) u₀ < P)
    (pr : wnorm (vsob 0.505) (lpLow (N^2) u₀ - value g F₀) < radius N / N) :
    ∃ T z, Coupled s N L g u₀ F₀ T z := by
  have : FiniteDimensional ℝ E := fd
  let f := rhs g d hN hL
  let ψ (p : ℝ × E) := max
    (max (wnorm (vsob 10000) (pos p.2) - P)
      (wnorm (vsob 10000) (pos (f p)) - P))
    (max (wnorm (vsob 0.505) (rest g p.2) - radius N / N)
      (wnorm (vsob (-0.495)) (rest g (f p)) - radius N ^ 2 / N))
  have cf : Continuous f := rhs_cont ..
  have cr : Continuous (fun x : E => rest g x) := (rest g).continuous_of_finiteDimensional
  have cc : Continuous ψ := by
    have cp := gauge pos.continuous_of_finiteDimensional
      (fun x : E => x.property.1.2) 10000
    have rr := gauge cr (fun x => (rest_ok g hN x).2)
    exact (((cp.comp continuous_snd).sub continuous_const).max
      ((cp.comp cf).sub continuous_const)).max
      ((((rr _).comp continuous_snd).sub continuous_const).max
        (((rr _).comp cf).sub continuous_const))
  obtain ⟨T, ht, x, ini, cx, de, low, last⟩ := exit box cf cc ⟨_, a⟩
  simp only [ψ, max_le_iff, sub_nonpos] at low
  have initial {t} (hm : t ∈ Icc 0 T) (hn : ¬0 < T) :=
    (congrArg x (hm.1.antisymm (hm.2.trans (not_lt.mp hn))).symm).trans ini
  have fp (z : E) : Fits (vsob 10000) (pos z) := (z.property.1.2.finSupp (finite_fball _)).fits _
  have p (t) (hm : t ∈ Icc 0 T) : Ball (vsob 10000) (pos (x t)) P := by
    rw [(fp _).ball_iff]
    by_cases h : 0 < T
    · exact (low h t hm).1.1
    · rw [initial hm h]; exact pu.le
  have dx (π : E →ₗ[ℝ] FSeq 3 I) :
      PathDerivOn (Icc 0 T) (fun t => π (x t)) (fun t => π (f (t, x t))) :=
    fun k t hm => (de t hm ((LinearMap.proj k).comp π)).hasDerivWithinAt
  have cy := (cr.comp (cf.comp (continuous_id.prodMk cx))).continuousOn (s := Icc 0 T)
  have fr (z : E) := ((rest_ok g hN z).2.finSupp (finite_fball _)).fits
  obtain ⟨r', hist, ag⟩ := hist hN ht (dx (rest g)) cy (fun _ => rest_ok g hN _)
    (fun _ => rest_ok g hN _) (fun t hm => (fr (x t) _).ball_iff.mpr (by
      by_cases h : 0 < T
      · exact (low h t hm).2.1
      · rw [initial hm h]; exact pr.le))
    (fun h t hm => (fr _ _).ball_iff.mpr (low h t hm).2.2)
  refine ⟨T, ⟨fun t => pos (x t), fun t => rest g (x t), r', fun t => rest g (f (t, x t)),
    fun t => fields (x t)⟩, congrArg pos ini,
    ⟨fun _ => (x _).property.1.1, fun _ => (x _).property.1.2, dx pos⟩,
    congrArg fields ini,
    ⟨fun b i => dx ((LinearMap.proj i).comp ((LinearMap.proj b).comp fields)),
      fun _ b i => ((x _).property.2 b i).1, fun _ b i => ((x _).property.2 b i).2⟩,
    fun _ => rfl, fun _ => rfl, hist, dx (rest g), cy, ag, p,
    fun h t hm => (fp (f (t, x t))).ball_iff.mpr (low h t hm).1.2,
    fun imp h => last ?_ ⟨p _ ⟨ht.1, le_rfl⟩, h⟩⟩
  simp only [ψ, max_lt_iff, sub_neg]
  exact ⟨⟨imp.pos, imp.vel⟩, imp.rest, imp.speed⟩

end Exit

/-! ## Use rendering and remove the cutoff -/

open Freq (N)
variable [Freq] [Fintype I] {K : Hy Type} [∀ [UIdx], Fintype K]

namespace Exit

variable [Engine] {s : Hy (Sys I X)} {q : Hy (Spectrum I)} {Q : Hy (Query I)}
  {g : Family (K → ℝ)} {w : Hy (FSeq 3 I)} {F₀ : Family (Blocks I K)}
  {L T : Hy ℝ} {z : Family (Trail I K)}

variable (s q Q g w F₀) in
private structure Prepared : Prop where
  good : Good s
  ok : ProjectOK s
  render : RenderOK s q Q g F₀
  act : Active w
  real : Ev (vflipConj w = w)
  gain : InitialGain (w - value g F₀)
  fields : Ev (∀ b i, F₀ b i ∈ shell (fball (N^2/2)))

variable (h : Prepared s q Q g w F₀)
include h

private theorem low_gain (cut : Ev (N^3 ≤ L)) :
    InitialGain (lpLow (N^2) (lpLow L w) - value g F₀) := by
  obtain ⟨j, jg, b⟩ := h.gain
  refine ⟨j, jg, ((b.via_lpLow L).via_lpLow (N^2)).congr ?_⟩
  have gap : Ev (N^2 ≤ L) := by fgrow [Freq.huge.one_lt, cut]
  filter_upwards [h.fields, gap, Freq.huge.pos] with _ f gl p
  have hs := (supported_value g (fun b i => (f b i).2)).mono
    (fball_mono (half_le_self (sq_nonneg _)))
  rw [map_sub, map_sub, lpLow_eq ((sq_pos_of_pos p).trans_le gl) (hs.mono (fball_mono gl)),
    lpLow_eq (sq_pos_of_pos p) hs]

local notation "Coupled(" L "," T "," z ")" =>
  Ev (Coupled s N L g (lpLow L w) F₀ T z)

private theorem start [Later] [GalAPI] (cut : Ev (N^3 ≤ L)) :
    ∃ (T : Hy ℝ) (z : Family (Trail I K)), Coupled(L,T,z) := by
  suffices Ev (∃ T z, Coupled s N L g (lpLow L w) F₀ T z) by
    obtain ⟨T, ht⟩ := ev_exists.mp this
    exact ⟨T, ev_exists'.mp ht⟩
  have gl : Ev (1 ≤ L) := by fgrow [Freq.huge.one_lt, cut]
  have b : Ev (N^2/2 ≤ 3*N^2) := by fgrow []
  filter_upwards [gl, b, h.real, h.fields, Freq.huge.one_lt, h.good.galData,
    (h.act.lpLow L).start, (low_gain h cut).start] with _ l b r f n d p u
  refine coupled g d n.le l ?_ p u
  exact ⟨⟨(vflipConj_lpLow ..).trans (congrArg _ r), supported_lpLow l _⟩,
    fun b' i => ⟨(f b' i).1, (f b' i).2.mono (fball_mono b)⟩⟩

private theorem report (c : Coupled(L,T,z)) : Report s q Q g T z.r z.r' z.F :=
  h.render (c.mono Coupled.hist) (c.mono Coupled.fields) (c.mono Coupled.seed)

private theorem boot (cut : Ev (N^3 ≤ L)) (c : Coupled(L,T,z)) :
    Bootstrap s L T z.u z.r z.r' z.y (fun t => pieces g (z.F t))
      (fun t => pieces g (s.fieldRhs N t (z.r t) (z.F t))) := by
  have m := report h c
  refine ⟨h.good, cut, c.mono Coupled.sol,
    (h.act.lpLow L).congr (c.mono (fun a => a.init.symm)), ?_,
    c.mono Coupled.hist, c.mono Coupled.deriv, c.mono Coupled.cont,
    c.mono Coupled.agree, c.mono Coupled.pos, c.mono Coupled.vel,
    m.run, fun ht => m.amp ht, m.posted,
    c.mono (fun a t _ => by rw [combine_pieces, a.split]),
    c.mono (fun a t _ => by rw [combine_pieces, a.split_vel])⟩
  obtain ⟨j, jg, b⟩ := low_gain h cut
  exact ⟨j, jg, b.congr (c.mono (fun a => by rw [← a.split, a.init, a.seed]))⟩

variable [Later] [VertexAPI] [RawAPI] [PassAPI] [EnergyAPI] [GalAPI] [ResidualAPI]

private theorem run (cut : Ev (N^3 ≤ L)) :
    Ev (∃ z, Coupled s N L g (lpLow L w) F₀ 1 z) := by
  obtain ⟨T, z, c⟩ := start h cut
  filter_upwards [c, (boot h cut c).improve h.ok, (report h c).coeff] with _ a i b
  have hm : T ∈ Icc 0 T := ⟨a.hist.time.1, le_rfl⟩
  rw [← a.stop (i T hm) (b T hm)]
  exact ⟨z, a⟩

private theorem limit :
    ∃ v : Hy (ℝ → FSeq 3 I), Ev (v 0 = w) ∧ Solution s v ∧ Ev (InheritsGal s N w v) ∧
    ∃ L : Hy ℝ, Ev (N^3 ≤ L) ∧ ∃ z : Family (Trail I K), Coupled(L,1,z) ∧
      Ev (∀ t ∈ Icc 0 1, Ball (vsob 4) (v t - z.u t) ((N^3)⁻¹)) := by
  have allL : Ev (∀ L, ∃ z, N^3 ≤ L → Coupled s N L g (lpLow L w) F₀ 1 z) := by
    refine ev_forall.mpr fun L => ?_
    have one : Ev (N^3 ≤ L → ∃ z, Coupled s N L g (lpLow L w) F₀ 1 z) :=
      ev_imp.mpr (run h)
    filter_upwards [one] with _ h
    by_cases hl : N^3 ≤ L
    · obtain ⟨z, hz⟩ := h hl
      exact ⟨z, fun _ => hz⟩
    · exact ⟨default, fun hh => (hl hh).elim⟩
  obtain ⟨z, hz⟩ := ev_exists'.mp (allL.mono (fun g => Classical.skolem.mp g))
  have c (L : Hy ℝ) (cut : Ev (N^3 ≤ L)) : Coupled(L,1,z L) :=
    filter_all _i => (¡hz) L ¡cut
  have full : Ev (∀ L, N^3 ≤ L → FullGal s N L w (z L).u) := by
    filter_upwards [hz] with _ H L hl
    have a := H L hl
    exact ⟨a.sol, a.init, fun ht => (a.pos _ ht).wmono (vsob_mono (by norm_num)),
      fun ht => (a.vel zero_lt_one _ ht).wmono (vsob_mono (by norm_num))⟩
  obtain ⟨v, i, hv, inh, L, cut, near⟩ := h.good.gal_limit (u := fun L => (z L).u) full
    (fun L cut _ ht => (boot h cut (c L cut)).profile ht)
  exact ⟨v, i, hv, inh, L, cut, z L, c L cut, near⟩

end Exit

/-- Solution with a decomposition suitable for transferring the moments
calculation from the leading wave. We do not need to transfer any dynamical
information about the statistical fields through the Galerkin limit. -/
public structure Resolved (s : Hy (Sys I X)) (u r : Hy (ℝ → FSeq 3 I))
    (v v' : Hy (ℝ → Piece → FSeq 3 I)) : Prop where
  solution : Solution s u
  rest : Ev (Admissible N (radius N) 1 r)
  active {t : Hy ℝ} : Ev (t ∈ Icc 0 1) → Active (r t)
  pieces : Ev (RunPieces N 1 v v')
  amp {t : Hy ℝ} : Ev (t ∈ Icc 0 1) → Amp s t (v t) (v' t)
  error {t : Hy ℝ} : Ev (t ∈ Icc 0 1) →
    OBall subpow (vsob 4) (u t - (r t + combine (v t))) ((N^3)⁻¹)

open Exit in
public theorem Seed.resolve [Engine] [Later]
    [VertexAPI] [RawAPI] [PassAPI] [EnergyAPI] [GalAPI] [ResidualAPI]
    {P : Hy Type} {F : Family (P → Blocks I K)} {p : Family P}
    {s : Hy (Sys I X)} {q : Hy (Spectrum I)} {Q : Hy (Query I)}
    {g : Family (K → ℝ)} {w : Hy (FSeq 3 I)}
    (hF : Seed F) (hs : Good s) (ok : ProjectOK s)
    (hg : RenderOK s q Q g (F p)) (hw : Ev (vflipConj w = w))
    (hit : Hit (qsum q 0) g w (F p)) :
    ∃ (u r : Hy (ℝ → FSeq 3 I)) (v v' : Hy (ℝ → Piece → FSeq 3 I)),
      Ev (u 0 = w) ∧ Ev (InheritsGal s N w u) ∧
      MeasuredWave s q Q (fun t => v t .a) (fun t => v' t .a) ∧ Resolved s u r v v' := by
  have prep : Prepared s q Q g w (F p) :=
    ⟨hs, ok, hg, hit.active, hw, hit.rest,
      filter_all _i => fun b i => ⟨(¡hF.real) p b i, (¡hF.supp) p b i⟩⟩
  obtain ⟨u, init, sol, inh, _, cut, z, c, near⟩ := limit prep
  have b := boot prep cut c
  refine ⟨u, z.r, _, _, init, inh, (report prep c).measuredWave, sol,
    b.hist.mono StrongHist.toAdmissible, fun ht => b.rest_active ht, b.run, fun ht => b.amp ht, ?_⟩
  intro t ht
  refine ((RBall.of_ball (filter_all _i => (¡near) t ¡ht)).add
    (((b.profile ht).active.cap_cut 4).tiny_big (Freq.tame.pow 3).inv)).congr
    (filter_all _i => by beta_reduce; rw [← (¡b.split) t ¡ht, sub_add_cancel, sub_add_sub_cancel])

end

section
namespace Resolved

open Micro Ultra Set
open Freq (N)
open scoped FastInstances

/-! ## Transferring the short moments -/

variable [Freq] [Later] [QTAPI] {I J : Type} [Fintype I] [Fintype J] {X : Indices}
    {s : Hy (Sys I X)} {u r : Hy (ℝ → FSeq 3 I)}
    {v v' : Hy (ℝ → Piece → FSeq 3 I)}
    (h : Resolved s u r v v')
    {S : Hy (Slot I J)} {x y : Hy (V 4)}

include h

omit [Later] [QTAPI] [Fintype I] in
private theorem rest_low (hx : Ev (x ∈ Short.domain)) :
    OBall subpow (vsob 0.505) (r (x 0)) N⁻¹ :=
  (RBall.of_ball (filter_all _i => (¡h.rest).ball (x 0) ¡hx)).trans (by fgrow [radius_soft])

variable {m : ℝ}

section

variable {paint : Paint} [paint.Law]

private theorem step_L (hs : SmoothSlot paint (-1) S) (i : J) (hx : Ev (x ∈ Short.domain))
    (hy : Ev (y ∈ Short.domain)) (d : ‖x - y‖ ≺ₛ 1) :
    S.watch N (-1) i r x - S.watch N (-1) i r y ≺ₛ 1 := by
  have lip : OBall subpow (vsob (0.505 + -1)) (r (x 0) - r (y 0)) (N⁻¹ * ‖x-y‖) :=
    ((RBall.of_ball (filter_all _i => (¡h.rest).lip _ ¡hx _ ¡hy)).vsob_weak
      (by norm_num)).trans (by fgrow [time_gap x y, radius_soft])
  have g := hs.step_read ((h.rest_low hx).vsob_weak (by norm_num))
    ((h.rest_low hy).vsob_weak (by norm_num)) lip i
  simp only [Slot.watch_def, Slot.atPt, ← mul_sub, ← Complex.sub_re]
  have abs_re (z : Hy ℂ) : z.re ≲ₛ ‖z‖ := by
    have b : Ev (|z.re| ≤ ‖z‖) := filter_all _i => Complex.abs_re_le_norm _
    fgrow [b]
  fgrow [(abs_re _).trans g, d, Freq.huge.pos]

private theorem rest_U (hs : SmoothSlot paint 0 S) (i : J) (hx : Ev (x ∈ Short.domain)) :
    S.watch N 0 i r x ≺ₛ 1 := by
  have b := h.active (t := x 0) hx 1000
  rw [Nat.cast_ofNat] at b
  have a := (read_interpolate (θ := 0.000998) (h.rest_low hx) b
    ⟨by norm_num, by norm_num⟩).vsob_weak (a' := 1.501+0) (by norm_num)
  have g := observe_price (x := x) (hs.read_cost (by norm_num) a (x 0) (sp x) i) 0
  unfold Slot.watch
  fgrow [g, Freq.large, Freq.huge.pos]

private theorem side (hs : SmoothSlot paint m S) (hm : m = -1 ∨ m = 0) (i : J)
    (hx : Ev (x ∈ Short.domain)) {j : Piece} (hj : j ≠ .a) :
    S.observe N m i x (v (x 0) j) ≲ₛ N ^ (-0.73 : ℝ) := by
  have a := h.amp (t := x 0) hx
  refine linear_dyads (filter_all _i => (¡h.pieces).capped ¡hx j) (fun p hp => ?_)
  by_cases bj : j.InBand p
  · refine (hs.observe_peak hp (a.small hj hp) i x).trans ?_
    rcases hm with rfl|rfl <;> fgrow [bj.upper, Freq.huge.pos, hp.pos]
  · refine (hs.observe_peak hp ((a.tail j hp bj).shelled_peak (.band hp _)
      (Freq.tame.pow 3).inv) i x).trans ?_
    rcases hm with rfl|rfl <;> fgrow [Freq.huge.one_lt, hp.one_le]

private theorem delta (hs : SmoothSlot paint m S) (hm : m = -1 ∨ m = 0) (i : J)
    (hx : Ev (x ∈ Short.domain)) :
    S.watch N m i u x - S.watch N m i (fun t => v t .a) x - S.watch N m i r x ≺ₛ 1 := by
  let A : Hy (FSeq 3 I →ₗ[ℝ] ℝ) := S.observe N m i x
  have g : A (combine (v (x 0)) - v (x 0) .a) ≲ₛ N ^ (-0.73 : ℝ) := by
    simp only [combine_eq, add_assoc, add_sub_cancel_left, map_add]
    have b {j} (hj : j ≠ Piece.a) : A (v (x 0) j) ≲ₛ N ^ (-0.73 : ℝ) := h.side hs hm i hx hj
    exact (b (by decide)).add ((b (by decide)).add ((b (by decide)).add (b (by decide))))
  have e : A (u (x 0) - (r (x 0) + combine (v (x 0)))) ≲ₛ N ^ (-0.73 : ℝ) := by
    have err := (h.error (t := x 0) hx).vsob_weak (a' := 2+m) (by rcases hm with rfl|rfl <;> norm_num)
    refine (observe_price (hs.read_cost (by norm_num) err (x 0) (sp x) i) m).trans ?_
    rcases hm with rfl|rfl <;> fgrow [Freq.huge.one_lt]
  have b := e.add g
  simp only [map_sub, sub_add_eq_sub_sub, sub_add_sub_cancel] at b
  suffices A (u (x 0)) - A (r (x 0)) - A (v (x 0) .a) ≺ₛ 1 by
    simpa only [Slot.watch, A, sub_right_comm] using this
  fgrow [b, Freq.large, Freq.huge.pos]

public theorem slow (hs : SmoothSlot paint m S) (hm : m = -1 ∨ m = 0) (i : J) :
    Short.SlowDiff (S.watch N m i (fun t => v t .a)) (S.watch N m i u) := by
  intro x y hx hy d
  have step : S.watch N m i r x - S.watch N m i r y ≺ₛ 1 := by
    rcases hm with rfl | rfl
    · exact h.step_L hs i hx hy d
    · fgrow [h.rest_U hs i hx, h.rest_U hs i hy]
  have aux (a b c e : Hy ℝ) (p : a - c ≺ₛ 1) (q : b - e ≺ₛ 1)
      (g : c - e ≺ₛ 1) : a - b ≺ₛ 1 := by
    have eq : Ev (a - b = (a - c) + (c - e) - (b - e)) := filter_all _i => by ring
    fgrow [p,q,g,eq]
  exact aux _ _ _ _ (h.delta hs hm i hx) (h.delta hs hm i hy) step

end

variable (moments : Moments s (fun t => v t .a))
include moments

private theorem transfer (hs : Good s) (sig : ∀ i, Short.Signal (s.readout N u i)) :
    Moments s u := by
  obtain ⟨σ, hp, hl, g⟩ := moments
  obtain ⟨τ, p, l, b, d⟩ : ∃ τ : Hy ℝ, Ev (0 < τ) ∧ 1 ≺ₛ τ ∧ Ev (τ ≤ σ) ∧ τ ≺ₛ N := by
    rcases ev_or.mp (filter_all _i => le_total σ (N ^ (0.5 : ℝ))) with e|e
    · exact ⟨σ, hp, hl, filter_all _i => le_rfl, by fgrow [hp, e, Freq.large, Freq.huge.pos]⟩
    · exact ⟨_, by fgrow [Freq.huge.pos], by fgrow [Freq.large, Freq.huge.pos], e,
        by fgrow [Freq.large, Freq.huge.pos]⟩
  refine ⟨τ, p, l, g.shift sig ?_ b d⟩
  intro j
  simp only [Sys.readout_eq]
  cases j with
  | inl i => exact h.slow hs.L.weak (.inl rfl) i
  | inr i => exact h.slow hs.U₀.weak (.inr rfl) i

omit moments h [Later] [QTAPI] in
private theorem signal_reg (hu : RegularSolution s u)
    (hs : SlotGood m S) (hm : -1 ≤ m) (i : J) : Short.Signal (S.watch N m i u) := by
  let f : Hy (ℝ × V 3 → ℝ) :=
    fun y => (S.read y.1 (u y.1) y.2 i).re
  have jet (z : Hy (ℝ × V 3)) :
      AllJetAt subpow (N ^ m) (fun w => f (z + N⁻¹ • w)) 0 :=
    ((hu.jet hm hs.smooth z).apply i).map Complex.reCLM
  change Short.Signal (fun z => N ^ (-m) * f (z 0, sp z))
  constructor
  · have c : Ev (∀ z, ContinuousAt f z) := by
      refine ev_forall.mpr fun z => ?_
      filter_upwards [(jet z 0).cd, Freq.huge.pos] with _ h p
      have e := h.continuousAt.comp_of_eq (x := z) (f := fun w => N • (w - z))
        (by fun_prop) (by simp)
      simpa only [Function.comp_def, inv_smul_smul₀ p.ne', add_sub_cancel] using e
    have coord : Continuous (fun z : V 4 => ((z 0, sp z) : ℝ × V 3)) :=
      (continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)
    exact c.mono fun c => (continuous_const.mul ((continuous_iff_continuousAt.mpr c).comp
      coord)).continuousOn
  · intro z _
    have b : ‖f (z 0, sp z)‖ ≲ₛ N ^ m := by
      simpa using (jet (z 0, sp z)).val
    simp only [Real.norm_eq_abs] at b
    fgrow [b, Freq.huge.pos]

private theorem finishes [RegularityAPI] (hs : Good s) : Moments s u := by
  obtain ⟨w, e, hw⟩ := RegularityAPI.extend hs.coat h.solution
  have all (i) : Short.Signal (s.readout N w i) := by
    simp only [Sys.readout_eq]
    cases i with
    | inl i => exact signal_reg hw hs.L le_rfl i
    | inr i => exact signal_reg hw hs.U₀ (by norm_num) i
  refine h.transfer moments hs fun i => (all i).congrOn (e.mono fun e x hx => ?_)
  have d : w (x 0) = u (x 0) := e hx
  cases i <;> simp only [Sys.readout, d]

end Resolved
end

open Micro Ultra

public theorem evolution [QTAPI] [WaveMomentAPI] [RenderAPI] [RegularityAPI]
    [VertexAPI] [RawAPI] [PassAPI] [EnergyAPI] [GalAPI] [ResidualAPI] :
    SlabAnalyticAPI where
  evolve hs hq hF hK := by
    rename_i s q F
    have ok : ProjectOK s := fun hk t _ prof re =>
      (RegularityAPI.taylor hs.coat prof re hk t).vsob_weak (by norm_num)
    obtain ⟨Q, hQ, avg⟩ := WaveMomentAPI.averages hs hq
    filter_upwards [RenderAPI.render hs hq hQ hF hK] with g hg p w hw hit
    obtain ⟨u, _, _, _, init, _, wave, h⟩ := hF.resolve hs ok (hg p hit.toPassed) hw hit
    exact ⟨u, init, h.solution, h.finishes (avg wave) hs⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.evolution

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
