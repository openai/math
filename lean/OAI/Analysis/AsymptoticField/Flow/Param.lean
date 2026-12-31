module

public import OAI.Analysis.AsymptoticField.Flow.Linear
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import OAI.Analysis.AsymptoticField.Flow.Chart
import OAI.Analysis.AsymptoticField.RegularOn.KLinear
import Mathlib.Analysis.Normed.Group.Ultra

/-!
# The fixed-time flow problem with parameters

This formulation is closed under linearization; it will power the
induction for smooth dependence.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace Flow

open Set Function
open scoped FastNormed

/-- A parameterized system on `X`, on a nondegenerate oriented time interval
(`a` and `b` may be in either order). Jointly regular in time, parameter and state,
with a mild boundary assumption on the parameter set `S` for calculus. -/
structure ParamODE [Scale] (P X : Type) {P₀ X₀ : ℕ → Type} [Model P P₀] [Model X X₀]
    [NormedAddCommGroup P] [NormedSpace 𝓡 P] [NormedAddCommGroup X] [NormedSpace 𝓡 X] where
  S : Set P
  star : StarLocal S
  unique : UniqueDiffOn 𝓡 S
  a : 𝓡
  b : 𝓡
  ne : a ≠ b
  v : P → 𝓡 → X → X
  reg : RegularOn (fun q => v q.2.1 q.1 q.2.2) (uIcc a b ×ˢ S ×ˢ univ)

namespace ParamODE

variable [Scale] {P X : Type} {P₀ X₀ : ℕ → Type} [Model P P₀] [Model X X₀]
  [NormedAddCommGroup P] [NormedSpace 𝓡 P] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

variable (w : ParamODE P X)

abbrev I := uIcc w.a w.b
abbrev region : Set (𝓡 × P × X) := w.I ×ˢ w.S ×ˢ univ
abbrev field (q : 𝓡 × P × X) := w.v q.2.1 q.1 q.2.2
abbrev D := fderivWithin 𝓡 w.field w.region

def endpoint (q : P × X) := cflow (w.v q.1) w.a w.b q.2

def dom : Set (P × X) :=
  {q | q.1 ∈ w.S ∧ StableFlow (w.v q.1) w.a w.b q.2}

/-- A stable reference trajectory. -/
structure Ref (p : P) (y : 𝓡 → X) (M : ℝ) : Prop where
  par : p ∈ w.S
  traj : CTraj (w.v p) y w.I
  lin : LinStable (clin (w.v p) y) w.a w.b M

theorem reg' : RegularOn w.field w.region := w.reg

theorem unique_region : UniqueDiffOn 𝓡 w.region :=
  (col_uniqueDiffOn_uIcc w.ne).prod (w.unique.prod uniqueDiffOn_univ)

theorem regD : RegularOn (fun q => w.D q.1 q.2) (w.region ×ˢ univ) :=
  w.reg'.tangent w.unique_region

variable {p : P} {t : 𝓡} {y : 𝓡 → X}

theorem reg_slice (hp : p ∈ w.S) :
    RegularOn (uncurry (w.v p)) (w.I ×ˢ univ) :=
  w.reg'.comp (RegularOn.id.fst.prod ((RegularOn.const p).prod RegularOn.id.snd))
    (fun _ h => ⟨h.1, hp, h.2⟩)

theorem fderiv_eq (hp : p ∈ w.S) (ht : t ∈ w.I) (x d : X) :
    fderiv 𝓡 (w.v p t) x d = w.D (t, p, x) (0, 0, d) := by
  have i := (hasFDerivAt_prodMk_right (𝕜 := 𝓡) t (p, x)).comp x
    (hasFDerivAt_prodMk_right p x)
  have e := (w.reg'.diff (t, p, x) ⟨ht, hp, trivial⟩).hasFDerivWithinAt.comp_hasFDerivAt
    (f := fun z => (t, p, z)) x i (Filter.Eventually.of_forall (fun _ => ⟨ht, hp, trivial⟩))
  exact DFunLike.congr_fun e.fderiv d

theorem clin_eq (hp : p ∈ w.S) (ht : t ∈ w.I) (d : X) :
    clin (w.v p) y t d = w.D (t, p, y t) (0, 0, d) := w.fderiv_eq hp ht _ d

theorem niD (hp : p ∈ w.S) (hy : NearlyInternalOn y w.I) :
    NearlyInternalOn (fun q => w.D (q.1, p, y q.1) q.2) (w.I ×ˢ univ) :=
  w.regD.ni.comp
    ((NearlyInternalOn.id.fst.prod ((NearlyInternalOn.const p).prod
      (hy.comp NearlyInternalOn.id.fst fun _ h => h.1))).prod NearlyInternalOn.id.snd)
    (fun _ h => ⟨⟨h.1, hp, trivial⟩, trivial⟩)

theorem clin_ni (hp : p ∈ w.S) (hy : NearlyInternalOn y w.I) :
    NearlyInternalOn (uncurry (clin (w.v p) y)) (w.I ×ˢ univ) :=
  ((w.niD hp hy).comp
    (NearlyInternalOn.id.fst.prod ((NearlyInternalOn.const 0).prod
      ((NearlyInternalOn.const 0).prod NearlyInternalOn.id.snd)))
    (fun _ h => ⟨h.1, trivial⟩)).congr (fun _ h => w.clin_eq hp h.1 _)

variable [ModelVectorSpace P P₀] [ModelVectorSpace X X₀]

theorem d_bound (hp : p ∈ w.S) (hy : NearlyInternalOn y w.I) :
    ∃ C ≥ 0, ∀ t ∈ w.I, ‖w.D (t, p, y t)‖ ≤ C :=
  kSet_uIcc.op_bound (w.niD hp hy)

/-- Quantitative uniform linearization along an NI reference path. -/
theorem approx (hp : p ∈ w.S) (hy : NearlyInternalOn y w.I) {ε : ℝ} (he : 0 < ε) :
    ∃ R > 0, ∀ q ∈ w.S, ‖q - p‖ ≤ R → ∀ t ∈ w.I, ∀ z, ‖z - y t‖ ≤ R →
      ‖w.D (t, q, z) - w.D (t, p, y t)‖ ≤ ε ∧
      ‖w.v q t z - w.v p t (y t) - w.D (t, p, y t) (0, q - p, z - y t)‖ ≤
        ε * max ‖q - p‖ ‖z - y t‖ := by
  let K := (fun t => (t, p, y t)) '' w.I
  have k : KSet K := kSet_uIcc.image (NearlyInternalOn.id.prod ((NearlyInternalOn.const p).prod hy))
  have s : K ⊆ w.region := by rintro _ ⟨_, ht, rfl⟩; exact ⟨ht, hp, trivial⟩
  obtain ⟨r₁, h₁, g₁⟩ := w.regD.ni.op_kuniform k s he
  obtain ⟨r₂, h₂, g₂⟩ := w.reg'.klinear w.unique_region k s he
  obtain ⟨r₃, h₃, g₃⟩ := Metric.mem_nhdsWithin_iff.mp (w.star p hp)
  obtain ⟨R, hR, h⟩ := exists_between (lt_min (lt_min h₁ h₂) h₃)
  rw [lt_min_iff, lt_min_iff] at h
  refine ⟨R, hR, fun q hq d t ht z dz => ?_⟩
  have m : dist (t, q, z) (t, p, y t) ≤ R := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_eq_norm, dist_eq_norm]
    exact max_le hR.le (max_le d dz)
  have hk : (t, p, y t) ∈ K := ⟨t, ht, rfl⟩
  refine ⟨(g₁ _ hk _ ⟨ht, hq, trivial⟩ (m.trans_lt h.1.1)).le, ?_⟩
  have q3 : q ∈ Metric.ball p r₃ := by
    rw [Metric.mem_ball, dist_eq_norm]; exact d.trans_lt h.2
  specialize g₂ _ hk _ (m.trans_lt h.1.2) (fun c hc =>
    ⟨by simpa using ht, g₃ ⟨q3, hq⟩ c hc, trivial⟩)
  simpa [Prod.norm_def] using g₂

/-- Separate parameter changes (controlled with some fixed loss here) from
state changes (for which we need a small coefficient). -/
theorem tube (hp : p ∈ w.S) (hy : NearlyInternalOn y w.I) {ε : ℝ} (he : 0 < ε) :
    ∃ R > 0, ∃ C ≥ 0, ∀ q ∈ w.S, ‖q - p‖ ≤ R → ∀ t ∈ w.I, ∀ z, ‖z - y t‖ ≤ R →
      (∀ d, ‖fderiv 𝓡 (w.v q t) z d - clin (w.v p) y t d‖ ≤ ε * ‖d‖) ∧
      ‖w.v q t z - w.v p t (y t) - clin (w.v p) y t (z - y t)‖ ≤
        max (C * ‖q - p‖) (ε * ‖z - y t‖) := by
  obtain ⟨C, _, hC⟩ := w.d_bound hp hy
  obtain ⟨R, hR, g⟩ := w.approx hp hy he
  refine ⟨R, hR, max C ε, le_max_of_le_right he.le, fun q hq e t ht z d => ?_⟩
  obtain ⟨n, l⟩ := g q hq e t ht z d
  constructor
  · intro v
    rw [w.fderiv_eq hq ht, w.clin_eq hp ht]
    simpa [Prod.norm_def] using
      (w.D (t, q, z) - w.D (t, p, y t)).le_of_opNorm_le n (0, 0, v)
  · let L := w.D (t, p, y t)
    rw [w.clin_eq hp ht]
    rw [show L (0, 0, z - y t) = L (0, q - p, z - y t) - L (0, q - p, 0) by
      rw [← map_sub]; simp, ← sub_add]
    have : IsUltrametricDist X := ModelVectorSpace.ultraDist
    apply (IsUltrametricDist.norm_add_le_max ..).trans
    apply max_le
    · rw [mul_max_of_nonneg _ _ he.le] at l
      exact l.trans (max_le_max
        (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)) le_rfl)
    · apply le_max_of_le_left
      simpa [Prod.norm_def] using L.le_of_opNorm_le
        ((hC _ ht).trans (le_max_left C ε)) (0, q - p, 0)

open LinStable Filter
open scoped Topology

variable {w} {M : ℝ}

/-- Around any stable trajectory, nearby trajectories exist and remain stable
and Lipschitz-close. The latter bound holds for arbitrary solutions on prefixes,
giving uniqueness as well (take the same initial data). -/
theorem Ref.compare (h : w.Ref p y M) :
    ∃ K ≥ 1, ∀ᶠ q in 𝓝[w.S ×ˢ univ] (p, y w.a),
      q ∈ w.dom ∧
      ∀ t ∈ w.I, ∀ z, CTraj (w.v q.1) z (uIcc w.a t) → z w.a = q.2 →
        ‖z t - y t‖ ≤ K * ‖q - (p, y w.a)‖ := by
  let G := gain w.a w.b M
  obtain ⟨ε, he, hsmall⟩ := exists_pos_mul_lt zero_lt_one G
  obtain ⟨R, hR, C, hC, g⟩ := w.tube h.par h.traj.ni he
  let K := max 1 (max M (G * C))
  have K1 := le_max_left 1 (max M (G * C))
  have K0 : 0 < K := zero_lt_one.trans_le K1
  refine ⟨K, K1, Metric.mem_nhdsWithin_iff.mpr ⟨R / K, div_pos hR K0, ?_⟩⟩
  rintro q ⟨d, hq, _⟩
  rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀' K0] at d
  let D := ‖q - (p, y w.a)‖
  have dp : ‖q.1 - p‖ ≤ D := le_max_left _ _
  specialize g _ hq ((dp.trans (le_mul_of_one_le_left (norm_nonneg _) K1)).trans d.le)

  -- The key bound: small perturbations absorbed by stability.
  have comp t (ht : t ∈ w.I) z (hz : CTraj (w.v q.1) z (uIcc w.a t))
      (i : z w.a = q.2) : ‖z t - y t‖ ≤ K * D := by
    have s := uIcc_subset_uIcc_left ht
    have l := h.lin.gain_mono s
    have bound :
        max (M * ‖z w.a - y w.a‖) (gain w.a t M * (C * ‖q.1 - p‖)) ≤ K * D := by
      rw [i, ← mul_assoc]
      apply max_le
      · exact mul_le_mul (le_max_of_le_right (le_max_left ..)) (le_max_right ..)
          (norm_nonneg _) K0.le
      · exact mul_le_mul ((mul_le_mul_of_nonneg_right l hC).trans
          (le_max_of_le_right (le_max_right ..))) dp (norm_nonneg _) K0.le
    refine le_trans ((h.lin.left ht).absorb_local
      (f := fun r => w.v q.1 r (z r) - w.v p r (y r) -
        clin (w.v p) y r (z r - y r))
      (hz.ni.sub (h.traj.ni.mono s)) ?_ he.le
      ((mul_le_mul_of_nonneg_right l he.le).trans_lt hsmall)
      (mul_nonneg hC (norm_nonneg _)) (fun _ hr e => (g _ (s hr) _ e).2)
      (bound.trans_lt d) t right_mem_uIcc) bound
    intro r hr
    rw [add_sub_cancel]
    exact (hz.deriv r hr).sub ((h.traj.deriv r (s hr)).mono s)

  -- This gives the a priori bound needed by Peano. The resulting trajectory
  -- is again stable since inside our tube the linearization varies little.
  obtain ⟨B, hB⟩ := h.traj.ni.interval_bounded
  obtain ⟨z, hz, i⟩ := NearlyInternalOn.exists_traj_of_bound (w.reg_slice hq).ni
    (x := q.2) (B := R + B) (fun t ht z hz i =>
      (norm_le_norm_sub_add ..).trans (add_le_add
        ((comp t ht z hz i).trans d.le) (hB t ht)))
  refine ⟨⟨hq, z, hz, i, M, h.lin.perturb he.le hsmall (w.clin_ni hq hz.ni)
    (fun _ _ => ⟨_, rfl⟩) ?_⟩, comp⟩
  intro t ht
  exact (g _ ht _ ((comp t ht z (hz.mono (uIcc_subset_uIcc_left ht)) i).trans d.le)).1

theorem Ref.good (h : w.Ref p y M) : GoodFlow (w.v p) w.a w.b (y w.a) := by
  obtain ⟨_, _, g⟩ := h.compare
  have r := (g.self_of_nhdsWithin ⟨h.par, trivial⟩).2
  exact .of_traj h.traj rfl (fun t ht z hz i => by
    simpa [sub_eq_zero] using r t ht z hz i)

variable (w)

omit [ModelVectorSpace P P₀] [ModelVectorSpace X X₀] in
theorem has_ref {q} (hq : q ∈ w.dom) :
    ∃ y M, w.Ref q.1 y M ∧ y w.a = q.2 :=
  let ⟨hp, y, hy, i, M, l⟩ := hq
  ⟨y, M, ⟨hp, hy, l⟩, i⟩

theorem good {q} (hq : q ∈ w.dom) : GoodFlow (w.v q.1) w.a w.b q.2 :=
  let ⟨_, _, h, i⟩ := w.has_ref hq
  i ▸ h.good

theorem dom_nhds {q} (hq : q ∈ w.dom) :
    w.dom ∈ 𝓝[w.S ×ˢ univ] q := by
  obtain ⟨_, _, h, i⟩ := w.has_ref hq
  obtain ⟨_, _, g⟩ := h.compare
  rw [i] at g
  exact g.mono (fun _ r => r.1)

theorem ni : NearlyInternalOn w.endpoint w.dom :=
  NearlyInternalOn.cflow (v := fun q => w.v q.1)
    (w.reg'.ni.comp (NearlyInternalOn.id.snd.fst.prod
      (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd.snd))
      (fun _ h => ⟨h.2, h.1.1, trivial⟩))
    (NearlyInternalOn.const _) (NearlyInternalOn.const _) NearlyInternalOn.id.snd (fun _ => w.good)

end ParamODE

/-! ## Stability and uniqueness; a criterion via charts -/

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]

theorem StableFlow.good {v : 𝓡 → X → X} {a b} {x}
    (hs : StableFlow v a b x) (hv : RegularOn (uncurry v) (uIcc a b ×ˢ univ)) :
    GoodFlow v a b x := by
  obtain rfl | ne := eq_or_ne a b
  · exact .of_traj (y := fun _ => x) cTraj_self rfl
      (by simp)
  let w : ParamODE 𝓡 X :=
    ⟨univ, StarLocal.of_isOpen isOpen_univ, uniqueDiffOn_univ, a, b, ne, fun _ => v,
     hv.comp (RegularOn.id.fst.prod RegularOn.id.snd.snd) (fun _ h => ⟨h.1, trivial⟩)⟩
  exact w.good (q := (0, x)) ⟨trivial, hs⟩

/-- Check stability using a chart of neighboring trajectories. -/
theorem StableFlow.of_chart [FiniteDimensional 𝓡 X]
    {v : 𝓡 → X → X} {a b}
    (hv : RegularOn (uncurry v) (uIcc a b ×ˢ univ))
    {y : 𝓡 → X → X} {U : Set X} (hu : IsOpen U)
    (hy : RegularOn (uncurry y) (uIcc a b ×ˢ U))
    (hd : ∀ z ∈ U, ∀ t ∈ uIcc a b,
      HasDerivWithinAt (fun s => y s z) (v t (y t z)) (uIcc a b) t)
    {z} (hz : z ∈ U) (hj : ∀ t ∈ uIcc a b, Bijective (fderiv 𝓡 (y t) z)) :
    StableFlow v a b (y a z) ∧ cflow v a b (y a z) = y b z := by
  have c := RegOn.chart hv hy hu hd
  have s := c.stable (RegOn.toNIDiff hv isOpen_univ) hz hj
  exact ⟨s, ((s.good hv).eq (c.traj hz) rfl right_mem_uIcc).symm⟩

end Flow

end

end OAI.Analysis.AsymptoticField
