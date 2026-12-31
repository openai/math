module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Spaces
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CylLocUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SpaceFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant

/-!
# Nonlinear estimates in two-level uniformly local Sobolev gauges

The metric iteration uses pairs of Sobolev levels: low plus discounted high
(weights allowed to be asymptotically small). We give an asymptotic API for these
gauges, including composition bounds, Lipschitz estimates via secant factorization,
and small-Lipschitz estimates in the case of derivative cancellation.

See manuscript Zb, Ma2 (C-method remainder and regularity preservation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl Ultra Filter Set
open scoped ContDiff FastInstances FastInstances.Normed
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

variable {δ A D : Hy ℝ} {a s : ℝ} {R : Hy ℝ → Hy ℝ → Prop}

namespace Render

/-- Range of parameters for nonlinear estimates. The weight may even be zero. -/
structure Mixing (δ : Hy ℝ) (a s : ℝ) : Prop where
  low : 4 ≤ a
  high : a ≤ s
  small : δ ≲ 1

theorem Mixing.margin (h : Mixing δ a s) : 1 + (4 : ℕ) / (2 : ℝ) < a :=
  lt_of_lt_of_le (by norm_num) h.low

theorem Mixing.emb (h : Mixing δ a s) : (4 : ℕ) / (2 : ℝ) < a :=
  lt_of_lt_of_le (by norm_num) h.low

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev hMix (δ a s : ℝ) : Gauge (V 4 → E) :=
  mixG δ (hLoc a) (hLoc s)

theorem hMix_valid (δ a s : ℝ) : (hMix (E := E) δ a s).Valid :=
  mixG_valid (loc_valid _) (loc_valid _)

theorem hMix_ev (δ : Hy ℝ) (a s : ℝ) : EvValid (hMix (E := E) δ a s) :=
  Ev.of_forall (hMix_valid ..)

theorem hMix_iff {x : Hy (V 4 → E)} {B : Budget} [hR : GRel R B] :
    GBound R (hMix δ a s) x A ↔
      GBound R (hLoc a) x A ∧ GBound R (hLoc s) (δ • x) A :=
  gbound_mixG (loc_evValid _) (loc_evValid _)

end Render

open Render

/-! ## Elementary estimates -/

attribute [local irreducible] GBound

namespace Ultra
open scoped FilterAll

section Weight

variable {X : Hy (Type*)} [∀ [UIdx], AddCommGroup X] [∀ [UIdx], Module ℝ X]
  {p : [UIdx] → Gauge X} {x : [UIdx] → X} {B : Budget} [hR : GRel R B]
include hR

theorem EvValid.smul_inv_iff (hp : EvValid p) (hd : Ev (δ ≠ 0)) :
    GBound R p (δ • x) A ↔ GBound R p x (δ⁻¹ * A) := by
  constructor
  · exact fun h => (hp.smul (.refl _) h).congr (filter_all _ => inv_smul_smul₀ ¡hd _)
  · intro h
    refine (hp.smul (.refl _) h).trans_base ?_
    exact (Bound.refl _).congr (.of_forall rfl) (filter_all _ => mul_inv_cancel_left₀ ¡hd _)

theorem EvValid.of_smul_inv (hp : EvValid p) (h : Ev (δ ≠ 0) → GBound R p x (δ⁻¹ * A)) :
    GBound R p (δ • x) A := by
  by_cases h0 : Ev (δ = 0)
  · refine hp.zero.congr ?_
    filter_upwards [h0] with _ h0
    rw [h0, zero_smul]
  · exact (hp.smul_inv_iff (ev_not.mpr h0)).mpr (h (ev_not.mpr h0))

end Weight

namespace GBound

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : Hy (V 4 → E)}

theorem mix_low (h : GBound R (hMix δ a s) x A) : GBound R (hLoc a) x A :=
  h.map (.of_forall fun _ hx => hx.1)

theorem mix_high (h : GBound R (hMix δ a s) x A) : GBound R (hLoc s) (δ • x) A :=
  h.map (.of_forall fun _ hx => hx.2)

theorem mix_of_le {a' s' : ℝ} (h : GBound R (hMix δ a s) x A)
    (ha : a' ≤ a) (hs : s' ≤ s) : GBound R (hMix δ a' s') x A :=
  h.map (.of_forall fun _ hx => ⟨LocBall.of_le hx.1 ha, LocBall.of_le hx.2 hs⟩)

variable {B : Budget} [hR : GRel R B]
include hR

theorem mix_prod {y : Hy (V 4 → F)} (hx : GBound R (hMix δ a s) x A)
    (hy : GBound R (hMix δ a s) y A) :
    GBound R (hMix δ a s) (fun t => (x t, y t)) A :=
  hMix_iff.mpr ⟨hx.mix_low.loc_prod hy.mix_low, hx.mix_high.loc_prod hy.mix_high⟩

theorem mix_pi {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    {y : Hy (V 4 → (i : ι) → G i)}
    (h : ∀ i, GBound R (hMix δ a s) (fun t => y t i) A) :
    GBound R (hMix δ a s) y A :=
  hMix_iff.mpr ⟨loc_pi (fun i => (h i).mix_low), loc_pi (fun i => (h i).mix_high)⟩

theorem mix_clm (hx : GBound R (hMix δ a s) x A) (L : E →L[ℝ] F) :
    GBound R (hMix δ a s) (fun t => L (x t)) A :=
  hMix_iff.mpr ⟨hx.mix_low.loc_clm L, (hx.mix_high.loc_clm L).congr
    (.of_forall (funext fun _ => map_smul L _ _))⟩

theorem mix_of_high (hx : GBound R (hLoc s) x A) (hs : a ≤ s) (hd : δ ≲[B] 1) :
    GBound R (hMix δ a s) x A :=
  hMix_iff.mpr ⟨hx.loc_of_le hs,
    by simpa only [one_mul] using (loc_evValid _).smul hd hx⟩

end

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x y : Hy (V 4 → E)}

theorem mix_rpd [DilationAPI] {B : Budget} [GRel R B]
    (hx : GBound R (hMix δ a s) x A) (hc : Ev (IsCd 1 x)) (i : Fin 4) :
    GBound R (hMix δ (a - 1) (s - 1)) (rpd i x) A :=
  hMix_iff.mpr ⟨hx.mix_low.loc_rpd hc i,
    (hx.mix_high.loc_rpd (filter_all _ => (¡hc).const_smul δ) i).congr
      (.of_forall (rpd_const_smul ..))⟩

/-! ## Nonlinear estimates -/

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

theorem mix_bilin [DilationAPI] [Micro.TorBoxAPI] {B : Budget} [GRel R B]
    {y : Hy (V 4 → F)}
    (hx : GBound R (hMix δ a s) x A) (hy : y ≲g[B, hMix δ a s] D)
    (L : E →L[ℝ] F →L[ℝ] G) (h : Mixing δ a s) :
    GBound R (hMix δ a s) (fun t => L (x t) (y t)) (A * D) := by
  refine hMix_iff.mpr ⟨hx.mix_low.loc_bilin hy.mix_low L (.self h.emb),
    (loc_evValid _).of_smul_inv fun hn => ?_⟩
  refine hx.mix_low.loc_bilin_tame
    (((loc_evValid _).smul_inv_iff hn).mp hx.mix_high) hy.mix_low
    (((loc_evValid _).smul_inv_iff hn).mp hy.mix_high) L h.emb h.high ?_ ?_
  · simp only [mul_assoc]; exact .refl _
  · simp only [mul_left_comm]; exact .refl _

-- At base budget we can always reduce from closed to compact.

theorem loc_comp_closed [DilationAPI] [Micro.MoserAPI] {K : Set E} {P : E → F}
    (hx : x ≲g[hLoc a] 1) (hx' : x ≲g[hLoc s] A)
    (ha : 4 ≤ a) (hs : a ≤ s) (hA : 1 ≲[Budget.base] A)
    (hK : IsClosed K) (hP : ∀ v ∈ K, ContDiffAt ℝ ⌈s⌉₊ P v)
    (hm : Ev (∀ t, t ≠ 0 → x t ∈ K)) :
    puncture (fun t => P (x t)) ≲g[hLoc s] A := by
  obtain ⟨M, _, hb⟩ := (cdGauge_evValid _).bound_one.mp
    (hx.loc_cd (k := 0) (lt_of_lt_of_le (by norm_num) ha))
  refine hx.loc_comp_compact hx' (lt_of_lt_of_le (by norm_num) ha) hs hA
    ((isCompact_closedBall 0 M).inter_right hK) (fun v hv => hP v hv.2) ?_
  filter_upwards [hb, hm] with _ hb hm t ht
  exact ⟨by simpa using CdBall.eval hb t, hm t ht⟩

variable [DilationAPI] [Micro.MoserAPI] {K : Set E} {P : E → F}

private theorem loc_comp_rel [GRel R Budget.base]
    (hx : x ≲g[hLoc a] 1) (hx' : GBound R (hLoc s) x A)
    (ha : 4 ≤ a) (hs : a ≤ s) (hA : R 1 A)
    (hK : IsClosed K) (hP : ∀ v ∈ K, ContDiffAt ℝ ⌈s⌉₊ P v)
    (hm : Ev (∀ t, t ≠ 0 → x t ∈ K)) :
    GBound R (hLoc s) (puncture (fun t => P (x t))) A := by
  have hn : x ≲g[hLoc s] (hLoc s).norm x :=
    (loc_evValid _).iff.mpr ⟨hx'.mem, .refl _⟩
  rcases Budget.base.total ((hLoc s).norm x) 1 with h | h
  · exact (hx.loc_comp_closed (hn.trans h) ha hs (.refl _) hK hP hm).trans_rel hA
  · exact (hx.loc_comp_closed hn ha hs h hK hP hm).trans_rel ((loc_evValid _).norm hx')

theorem mix_comp_high [GRel R Budget.base]
    (hx : x ≲g[hLoc a] 1) (hx' : GBound R (hLoc s) (δ • x) A)
    (ha : 4 ≤ a) (hs : a ≤ s) (hd : R δ A)
    (hK : IsClosed K) (hP : ∀ v ∈ K, ContDiffAt ℝ ⌈s⌉₊ P v)
    (hm : Ev (∀ t, t ≠ 0 → x t ∈ K)) :
    GBound R (hLoc s) (δ • puncture (fun t => P (x t))) A := by
  refine (loc_evValid _).of_smul_inv fun hn =>
    loc_comp_rel hx (((loc_evValid _).smul_inv_iff hn).mp hx') ha hs ?_ hK hP hm
  refine GRel.pre (Budget.base.of_bound ?_) (GRel.mul_right (.refl _) hd)
  exact (Bound.refl _).congr (filter_all _ => inv_mul_cancel₀ ¡hn) (.of_forall rfl)

theorem mix_comp (hx : x ≲g[hMix δ a s] 1) (h : Mixing δ a s)
    (hK : IsClosed K) (hP : ∀ v ∈ K, ContDiffAt ℝ ⌈s⌉₊ P v)
    (hm : Ev (∀ t, t ≠ 0 → x t ∈ K)) :
    puncture (fun t => P (x t)) ≲g[hMix δ a s] 1 :=
  hMix_iff.mpr
    ⟨hx.mix_low.loc_comp_closed hx.mix_low h.low le_rfl (.refl _) hK
      (fun v hv => (hP v hv).of_le (by exact_mod_cast Nat.ceil_mono h.high)) hm,
     hx.mix_low.mix_comp_high hx.mix_high h.low h.high (Budget.base.of_bound h.small) hK hP hm⟩

omit [DilationAPI] [Micro.MoserAPI] in
private theorem closed_secant {k : ℕ} (hK : IsClosed K)
    (hP : ∀ v ∈ K, ContDiffAt ℝ (k + 1 : ℕ) P v) :
    ∃ S : E × E → E →L[ℝ] F, ContDiff ℝ k S ∧
      (∀ u ∈ K, ∀ v ∈ K, P u - P v = S (u, v) (u - v)) ∧
      (∀ u ∈ K, S (u, u) = fderiv ℝ P u) := by
  rw [Nat.cast_add, Nat.cast_one] at hP
  have ho : IsOpen {v | ContDiffAt ℝ ((k : ℕ∞ω) + 1) P v} :=
    isOpen_iff_mem_nhds.mpr fun _ hv => ContDiffAt.eventually hv (by simp)
  exact PDE.exists_secant_on (n := (k : ℕ∞)) hK ho (fun _ hv => hP _ hv)
    (fun _ hv => ContDiffAt.contDiffWithinAt hv)

variable [Micro.TorBoxAPI]

theorem mix_comp_diff [GRel R Budget.base]
    (hx : x ≲g[hMix δ a s] 1) (hy : y ≲g[hMix δ a s] 1)
    (hd : GBound R (hMix δ a s) (x - y) A) (h : Mixing δ a s)
    (hK : IsClosed K) (hP : ∀ v ∈ K, ContDiffAt ℝ (⌈s⌉₊ + 1 : ℕ) P v)
    (hkx : Ev (∀ t, t ≠ 0 → x t ∈ K)) (hky : Ev (∀ t, t ≠ 0 → y t ∈ K)) :
    GBound R (hMix δ a s) (fun t => P (x t) - P (y t)) A := by
  obtain ⟨S, hS, he, -⟩ := closed_secant hK hP
  have hb := (hx.mix_prod hy).mix_comp h isClosed_univ (fun _ _ => hS.contDiffAt)
    (.of_forall fun _ _ => trivial)
  have hh := hd.mix_bilin hb (.apply ℝ F) h
  simp only [mul_one] at hh
  refine hh.congr ?_
  filter_upwards [hkx, hky, hx.mix_low.loc_at_zero, hy.mix_low.loc_at_zero] with _ hkx hky hx0 hy0
  funext t
  change puncture (fun v => S (x v, y v)) t (x t - y t) = _
  by_cases ht : t = 0
  · rw [ht, hx0, hy0, sub_self, sub_self, map_zero]
  · rw [puncture_eq _ ht, he _ (hkx t ht) _ (hky t ht)]

/-- Small Lipschitz constant under derivative cancellation at the base point. -/
theorem mix_comp_cancel {z : Hy (V 4 → E)}
    (hz : z ≲g[hMix δ a s] 1)
    (hx : x - z ≺₀g[hMix δ a s] 1) (hy : y - z ≺₀g[hMix δ a s] 1)
    (hd : x - y ≲g[hMix δ a s] A) (h : Mixing δ a s)
    (hK : IsClosed K) (hP : ∀ v ∈ K, ContDiffAt ℝ (⌈s⌉₊ + 2 : ℕ) P v)
    (hkz : Ev (∀ t, t ≠ 0 → z t ∈ K))
    (hkx : Ev (∀ t, t ≠ 0 → x t ∈ K)) (hky : Ev (∀ t, t ≠ 0 → y t ∈ K))
    (hc : Ev (∀ t, t ≠ 0 → fderiv ℝ P (z t) (x t - y t) = 0)) :
    (fun t => P (x t) - P (y t)) ≺₀g[hMix δ a s] A := by
  obtain ⟨S, hS, he, hf⟩ := closed_secant (k := ⌈s⌉₊ + 1) hK hP
  have hx' : x ≲g[hMix δ a s] 1 := by
    simpa only [sub_add_cancel] using (hMix_ev _ _ _).add hx.bound hz
  have hy' : y ≲g[hMix δ a s] 1 := by
    simpa only [sub_add_cancel] using (hMix_ev _ _ _).add hy.bound hz
  have hb := (hx'.mix_prod hy').mix_comp_diff (hz.mix_prod hz) (hx.mix_prod hy)
    h isClosed_univ (fun _ _ => hS.contDiffAt)
    (.of_forall fun _ _ => trivial) (.of_forall fun _ _ => trivial)
  have hh := hb.mix_bilin hd (ContinuousLinearMap.apply ℝ F).flip h
  simp only [one_mul] at hh
  refine hh.congr ?_
  filter_upwards [hkz, hkx, hky, hc, hx'.mix_low.loc_at_zero, hy'.mix_low.loc_at_zero]
    with _ hkz hkx hky hc hx0 hy0
  funext t
  change (S (x t, y t) - S (z t, z t)) (x t - y t) = _
  by_cases ht : t = 0
  · rw [ht, hx0, hy0, sub_self, sub_self, map_zero]
  · rw [hf _ (hkz t ht), sub_apply, hc t ht, sub_zero,
      he _ (hkx t ht) _ (hky t ht)]

end GBound
end Ultra

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
