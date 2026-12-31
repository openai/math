module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierUltraDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeRaise
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SobProd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Nonlinear estimates in torus Sobolev spaces

Asymptotic wrappers (`Ultra.GBound.tor_*`, `box_tor_*`) and contracts
`TorBoxAPI`, `MoserAPI` for tame composition, multiplication and embedding estimates.
In particular we use ordinary (not paraproduct) composition on **boxes**.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll

open scoped FastInstances FastInstances.Normed
open Filter Set Topology Ultra Micro

variable {n : ℕ}

/-! ## Smooth growth conditions -/

namespace Micro
open SmoothBranching.Extensions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Periodic smooth function with jets controlled at all inputs of allowed size.
In particular polynomial growth is fine (and the jets can depend on external parameters,
encoded by varying the whole function in the Hy type). -/
structure TorGrowth (B : Budget) (m : ℕ) (G : Hy (V n × E → F)) : Prop where
  per : Ev (∀ v, TPer (fun x => G (x, v)))
  jet (x : Hy (V n)) (v : Hy E) (hv : ‖v‖ ≲[B] 1) : JetAt B m 1 G (x, v)

theorem TorGrowth.of_le {B : Budget} {m m' : ℕ} {G : Hy (V n × E → F)}
    (h : TorGrowth B m G) (hm : m' ≤ m) : TorGrowth B m' G :=
  ⟨h.per, fun x v hv => (h.jet x v hv).of_le (.of_forall hm)⟩

theorem TorGrowth.of_bounded (B : Budget) {m : ℕ} {G : V n × E → F}
    (hp : ∀ v, TPer (fun x => G (x, v))) (hc : ContDiff ℝ m G)
    (h : ∃ C, ∀ z, jnorm m G z ≤ C) : TorGrowth B m G :=
  let ⟨C, hC⟩ := h
  ⟨.of_forall hp, fun x v _ => .of_bound (B.of_bound (.const C))
    (.of_forall ⟨hc.contDiffAt, hC (x, v)⟩)⟩

private theorem tor_growth_shift_mem (x : V n) : ∃ k, x + grid k ∈ Icc 0 1 := by
  refine ⟨-fun i => ⌊x i⌋, ?_⟩
  rw [grid_neg]
  exact ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩

variable {m : ℕ} {G : V n × E → F}

omit [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
private theorem shift_eq (hp : ∀ v, TPer (fun x => G (x, v))) (k : Λ n) :
    (fun z => G (z + (grid k, 0))) = G := by
  funext ⟨x, v⟩
  rw [Prod.mk_add_mk, add_zero]
  exact hp v x k

theorem tper_fderiv_joint (hp : ∀ v, TPer (fun x => G (x, v))) (v : E) :
    TPer (fun x => fderiv ℝ G (x, v)) := by
  intro x k
  have h := fderiv_comp_add_right (f := G) (grid k, 0) (x := (x, v)) (𝕜 := ℝ)
  rw [shift_eq hp, Prod.mk_add_mk, add_zero] at h
  exact h.symm

theorem TorGrowth.fderiv {B : Budget} {G : Hy (V n × E → F)}
    (h : TorGrowth B (m + 1) G) : TorGrowth B m (fderiv ℝ G) :=
  ⟨h.per.mono (by intro _; exact tper_fderiv_joint), fun x v hv => (h.jet x v hv).fderiv⟩

theorem TorGrowth.map {B : Budget} {G : Hy (V n × E → F)}
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (h : TorGrowth B m G) (L : F →L[ℝ] F') : TorGrowth B m (fun z => L (G z)) :=
  ⟨h.per.mono (by intro _ hp v x k; exact congrArg L (hp v x k)),
    fun x v hv => (h.jet x v hv).map L⟩

theorem TorGrowth.autonomous (n : ℕ) {B : Budget} {G : Hy (E → F)}
    (h : ∀ v : Hy E, ‖v‖ ≲[B] 1 → JetAt B m 1 G v) :
    TorGrowth B m (fun z : V n × E => G z.2) where
  per := .of_forall (fun _ _ _ => rfl)
  jet x v hv := by
    have hp : JetAt B m 1 (fun z => z.2) (x, v) :=
      JetAt.of_clm (L := ContinuousLinearMap.snd ℝ (V n) E) (.const _) hv
    exact hp.comp_left (h v hv) (.const _)

theorem TorGrowth.vertical {B : Budget} {G : Hy (V n × E → F)}
    (h : TorGrowth B m G) (x : Hy (V n)) (v : Hy E) (hv : ‖v‖ ≲[B] 1) :
    JetAt B m 1 (fun w => G (x, w)) v := by
  refine JetAt.comp_centered (f := fun w => (x, w)) (h.jet x v hv) ?_ (.const _)
  simp only [Prod.mk_sub_mk, sub_self]
  exact JetAt.zero.prodMk ((JetAt.id hv).sub (.const hv))

theorem tper_jnorm_joint (m : ℕ) (hp : ∀ v, TPer (fun x => G (x, v))) (v : E) :
    TPer (fun x => jnorm m G (x, v)) := by
  intro x k
  have h := jnorm_comp_add_right m G (grid k, 0) (x, v)
  rw [shift_eq hp, Prod.mk_add_mk, add_zero] at h
  exact h.symm

private theorem exists_tor_neighborhood {K : Set E}
    (hp : ∀ v, TPer (fun x => G (x, v))) (hK : IsCompact K)
    (h : ∀ x, ∀ v ∈ K, ContDiffAt ℝ m G (x, v)) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∀ x, ∀ v ∈ U, ContDiffAt ℝ m G (x, v) := by
  have ho : IsOpen {z | ContDiffAt ℝ m G z} :=
    isOpen_iff_mem_nhds.mpr fun z hz =>
      (show ContDiffAt ℝ m G z from hz).eventually (by simp)
  obtain ⟨_, U, -, ho, hs, hKU, hU⟩ := generalized_tube_lemma
    (isCompact_Icc (a := 0) (b := 1)) hK ho (fun ⟨_, _⟩ hx => h _ _ hx.2)
  refine ⟨U, ho, hKU, fun x v hv => ?_⟩
  obtain ⟨k, hk⟩ := tor_growth_shift_mem x
  rw [← shift_eq hp k]
  apply ContDiffAt.comp (f := fun z => z + (grid k, 0)) _ _ (contDiffAt_id.add contDiffAt_const)
  rw [Prod.mk_add_mk, add_zero]
  exact hU ⟨hs hk, hv⟩

theorem exists_tor_jet_bound {K : Set E}
    (hp : ∀ v, TPer (fun x => G (x, v))) (hK : IsCompact K)
    (h : ∀ x, ∀ v ∈ K, ContDiffAt ℝ m G (x, v)) :
    ∃ C : ℝ, ∀ x, ∀ v ∈ K, jnorm m G (x, v) ≤ C := by
  have hc : ContinuousOn (jnorm m G) (Icc 0 1 ×ˢ K) :=
    fun ⟨_, _⟩ hz => (h _ _ hz.2).continuousAt_jnorm.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).bddAbove_image hc
  refine ⟨C, fun x v hv => ?_⟩
  obtain ⟨k, hk⟩ := tor_growth_shift_mem x
  exact hC ⟨(x + grid k, v), ⟨hk, hv⟩, tper_jnorm_joint m hp v x k⟩

variable [FiniteDimensional ℝ E]

theorem TorGrowth.of_contDiff (hp : ∀ v, TPer (fun x => G (x, v))) (hc : ContDiff ℝ m G) :
    TorGrowth Budget.base m G where
  per := .of_forall hp
  jet x v hv := by
    obtain ⟨r, hr⟩ := bound_one_iff.mp (Budget.bound_base.mp hv)
    obtain ⟨C, hC⟩ := exists_tor_jet_bound hp (isCompact_closedBall 0 r)
      (fun _ _ _ => hc.contDiffAt)
    refine JetAt.of_bound (.const C) ?_
    filter_upwards [hr] with _ hr
    exact ⟨hc.contDiffAt, hC x v (by simpa using hr)⟩

/-- Cut off in the value variable, for applications near compact ranges. -/
theorem exists_tor_extend {K : Set E}
    (hp : ∀ v, TPer (fun x => G (x, v))) (hK : IsCompact K)
    (h : ∀ x, ∀ v ∈ K, ContDiffAt ℝ m G (x, v)) :
    ∃ H, (∀ v, TPer (fun x => H (x, v))) ∧ ContDiff ℝ m H ∧
      (∃ C, ∀ z, jnorm m H z ≤ C) ∧ (∀ x, ∀ v ∈ K, H =ᶠ[𝓝 (x, v)] G) := by
  obtain ⟨U, ho, hKU, hU⟩ := exists_tor_neighborhood hp hK h
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK ho hKU
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ E) (n := m) hK.isClosed hKL
  have hχ : ContDiff ℝ m χ := χ.contMDiff.contDiff
  let H (z : V n × E) := χ z.2 • G z
  have hPH (v) : TPer (fun x => H (x, v)) :=
    fun x k => congrArg (χ v • ·) (hp v x k)
  have hZ (x : V n) (v) (hv : v ∉ L) : H =ᶠ[𝓝 (x, v)] 0 := by
    filter_upwards [continuousAt_snd (hL.isClosed.isOpen_compl.mem_nhds hv)] with z hz
    exact (congrArg (· • G z) (h0 z.2 hz)).trans (zero_smul _ _)
  have hC (x) (v) : ContDiffAt ℝ m H (x, v) := by
    by_cases hv : v ∈ L
    · exact (hχ.comp contDiff_snd).contDiffAt.smul (hU x v (hLU hv))
    · exact contDiffAt_const.congr_of_eventuallyEq (hZ x v hv)
  refine ⟨H, hPH, contDiff_iff_contDiffAt.mpr fun ⟨_, _⟩ => hC _ _, ?_, fun x v hv => ?_⟩
  · obtain ⟨C, hC⟩ := exists_tor_jet_bound hPH hL (fun x v _ => hC x v)
    refine ⟨max C 0, fun ⟨x, v⟩ => ?_⟩
    by_cases hv : v ∈ L
    · exact (hC x v hv).trans (le_max_left ..)
    · rw [jnorm_congr (hZ x v hv), jnorm_zero_fun]
      exact le_max_right ..
  · filter_upwards [continuousAt_snd.eventually (h1.filter_mono (nhds_le_nhdsSet hv))]
      with z hz
    exact (congrArg (· • G z) hz).trans (one_smul _ _)

end Micro

-- Prefer pointwise instances on function spaces.

attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

/-! ## Elementary asymptotic estimates -/

namespace Ultra.GBound

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {w w' : Hy (Wt (Λ n))} {B : Budget} {R : Hy ℝ → Hy ℝ → Prop}
variable {f : Hy (V n → E)} {A D : Hy ℝ} {b : Hy Box} {g : HC (V n → E)}

theorem tor_per (h : GBound R (torGauge w) f A) : Ev (TPer f) :=
  h.mem.mono fun ⟨_, hf⟩ => hf.per

theorem tor_continuous (h : GBound R (torGauge w) f A) : Ev (Continuous f) :=
  h.mem.mono fun ⟨_, hf⟩ => hf.continuous

theorem tor_wmono (h : GBound R (torGauge w) f A) (hw : Ev (w' ≤ w)) :
    GBound R (torGauge w') f A :=
  h.map (filter_all _ => fun _ hf => TorBall.wmono hf ¡hw)

theorem box_tor_wmono (h : GBound R ((torGauge w).box b) g A) (hw : Ev (w' ≤ w)) :
    GBound R ((torGauge w').box b) g A :=
  h.map (filter_all _ => fun _ hg i hi => TorBall.wmono (hg i hi) ¡hw)

theorem tor_of_le {s t : ℝ} (h : GBound R (torGauge (sob s)) f A) (ht : t ≤ s) :
    GBound R (torGauge (sob t)) f A :=
  h.tor_wmono (.of_forall (sob_mono ht))

theorem box_tor_of_le {s t : ℝ} (h : GBound R ((torGauge (sob s)).box b) g A) (ht : t ≤ s) :
    GBound R ((torGauge (sob t)).box b) g A :=
  h.box_tor_wmono (.of_forall (sob_mono ht))

variable [hR : GRel R B]
include hR

theorem tor_clm_mul (h : GBound R (torGauge w) f A)
    {L : Hy (E →L[ℝ] F)} (hL : ‖L‖ ≲[B] D) :
    GBound R (torGauge w) (fun x => L (f x)) (D * A) :=
  let ⟨_, hf, ha⟩ := h
  ⟨_, filter_all _ => TorBall.clm ¡hf L, GRel.mul_right hL ha⟩

theorem box_tor_clm_mul (h : GBound R ((torGauge w).box b) g A)
    {L : Hy (E →L[ℝ] F)} (hL : ‖L‖ ≲[B] D) :
    GBound R ((torGauge w).box b) (fun x => L (g x)) (D * A) :=
  h.box_map (torGauge_evValid _) (L.toLinearMap.compLeft (V n))
    fun _ hz => hz.tor_clm_mul hL

theorem tor_clm (h : GBound R (torGauge w) f A) (L : E →L[ℝ] F) :
    GBound R (torGauge w) (fun x => L (f x)) A := by
  simpa only [one_mul] using h.tor_clm_mul (L := L) (B.of_bound (.const _))

theorem box_tor_clm (h : GBound R ((torGauge w).box b) g A) (L : E →L[ℝ] F) :
    GBound R ((torGauge w).box b) (fun x => L (g x)) A := by
  simpa only [one_mul] using h.box_tor_clm_mul (L := L) (B.of_bound (.const _))

open ContinuousLinearMap

theorem tor_prod {g : Hy (V n → F)} (hf : GBound R (torGauge w) f A)
    (hg : GBound R (torGauge w) g A) :
    GBound R (torGauge w) (fun x => (f x, g x)) A :=
  ((torGauge_evValid _).add
    (hf.tor_clm (inl ℝ E F)) (hg.tor_clm (inr ℝ E F))).congr
      (.of_forall (by intro _; funext x; exact Prod.ext (add_zero _) (zero_add _)))

theorem box_tor_prod {f : HC (V n → E)} {g : HC (V n → F)}
    (hf : GBound R ((torGauge w).box b) f A) (hg : GBound R ((torGauge w).box b) g A) :
    GBound R ((torGauge w).box b) (fun x => (f x, g x)) A :=
  (((torGauge_evValid _).box _).add
    (hf.box_tor_clm (inl ℝ E F)) (hg.box_tor_clm (inr ℝ E F))).congr
      (.of_forall (by intro _; funext i x; exact Prod.ext (add_zero _) (zero_add _)))

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GRel.rpow_pos {x y : Hy ℝ} (h : R x y) {θ : ℝ}
    (hθ : 0 < θ) (hx : Ev (0 ≤ x)) : R (x ^ θ) (|y| ^ θ) := by
  have hB : B.StdPowers 0 := by
    intro d hd
    obtain ⟨k, hk⟩ := std_zero_iff.mp hd
    exact (Budget.PowClosed.const k).of_le (hk.mono Eq.le)
  have h := GRel.post h (B.of_bound (abs_same y).2)
  have hy : Ev (0 ≤ |y|) := .of_forall (abs_nonneg _)
  rcases hR.either with rfl | rfl
  · exact (Budget.bound_rpow_iff hB (.const θ) (.of_forall hθ) hx hy).mpr h
  · rcases h with h | h
    · left
      filter_upwards [h] with _ h
      rw [h, Real.zero_rpow hθ.ne']
    · exact .inr (fun he => h ((Budget.bound_rpow_iff hB (.const θ) (.of_forall hθ) hy hx).mp he))

theorem tor_interp {s t : Hy ℝ}
    (hs : GBound R (torGauge (sob s)) f A) (ht : f ≲g[B, torGauge (sob t)] D)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    GBound R (torGauge (sob ((1 - θ) * s + θ * t))) f (|A| ^ (1 - θ) * |D| ^ θ) := by
  obtain ⟨u, hu, hu'⟩ := hs
  obtain ⟨v, hv, hv'⟩ := ht
  refine ⟨_, ?_, GRel.mul_left (GRel.rpow_pos hu' (sub_pos.mpr hθ.2) (hu.mono TorBall.nonneg))
    (GRel.rpow_pos hv' hθ.1 (hv.mono TorBall.nonneg))⟩
  filter_upwards [hu, hv] with _ hu hv
  rw [← mix_sob]
  exact TorBall.interp hu hv (Ioo_subset_Icc_self hθ)

theorem box_tor_interp {s t : Hy ℝ}
    (hs : GBound R ((torGauge (sob s)).box b) g A)
    (ht : g ≲g[B, (torGauge (sob t)).box b] D)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    GBound R ((torGauge (sob ((1 - θ) * s + θ * t))).box b) g (|A| ^ (1 - θ) * |D| ^ θ) :=
  (torGauge_evValid _).box_iff.mpr fun _ he =>
    (hs.face_coeff he).tor_interp (ht.face_coeff he) hθ

end Ultra.GBound

/-! ## Contract -/

local notation:max "H[" s "]" => torGauge (sob s)
local notation:max "H[" s ";" b "]" => Gauge.box (torGauge (sob s)) b

namespace Micro

class TorBoxAPI : Prop where
  -- Embeddings
  tor_jetAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n k : ℕ} {s : ℝ} {B : Budget} {f : Hy (V n → E)} {A : Hy ℝ}
    (hf : f ≲g[B, H[s]] A) (hs : (k : ℝ) + n / 2 < s) (x : Hy (V n)) :
    JetAt B k A f x

  tor_of_jetAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n k : ℕ} {B : Budget} {f : Hy (V n → E)} {A : Hy ℝ}
    (hp : Ev (TPer f)) (hf : ∀ x : Hy (V n), JetAt B k A f x) :
    f ≲g[B, H[k]] A

  -- First-order characterization
  box_tor_pd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {s : ℝ} {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} [GRel R B]
    {b : Hy Box} {f : HC (V n → E)} {A : Hy ℝ}
    (hf : GBound R H[s;b] f A) (hc : Ev (b.At (ContDiff ℝ 1 f))) (i : Fin n) :
    GBound R H[s-1;b] (pd i f) A

  box_tor_of_pd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {s : ℝ} {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} [GRel R B]
    {b : Hy Box} {f : HC (V n → E)} {A : Hy ℝ}
    (hf : GBound R H[s-1;b] f A) (hc : Ev (b.At (ContDiff ℝ 1 f)))
    (hp : ∀ i, GBound R H[s-1;b] (pd i f) A) :
    GBound R H[s;b] f A

  -- Bilinear estimates
  box_tor_bilin {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {n : ℕ} {s t u : ℝ} {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} [GRel R B]
    {b : Hy Box} {f : HC (V n → E)} {g : HC (V n → F)} {A D : Hy ℝ}
    (hf : GBound R H[s;b] f A) (hg : g ≲g[B, H[t;b]] D) (L : E →L[ℝ] F →L[ℝ] G)
    (h : SobProd n s t u) (hd : B.PowClosed b.dim) :
    GBound R H[u;b] (fun x => L (f x) (g x)) (A * D)

  box_tor_bilin_tame {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {n : ℕ} {r s : ℝ} {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} [GRel R B]
    {b : Hy Box} {f : HC (V n → E)} {g : HC (V n → F)} {A a D d C : Hy ℝ}
    (hf : GBound R H[r;b] f a) (hf' : GBound R H[s;b] f A)
    (hg : g ≲g[B, H[r;b]] d) (hg' : g ≲g[B, H[s;b]] D)
    (L : E →L[ℝ] F →L[ℝ] G)
    (hr : (n : ℝ) / 2 < r) (hs : r ≤ s) (hd : B.PowClosed b.dim)
    (h : A * d ≲[B] C) (h' : a * D ≲[B] C) :
    GBound R H[s;b] (fun x => L (f x) (g x)) C

class MoserAPI : Prop where
  /-- Composition estimate (ordinary composition, with explicit dependence on position).
  Through standard order s it suffices to assume smooth growth through order ⌈s⌉ + d,
  d a bound on box dimension. -/
  box_tor_comp {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {n d : ℕ} {r s : ℝ} {B : Budget}
    {b : Hy Box} {f : HC (V n → E)} {G : Hy (V n × E → F)} {A : Hy ℝ}
    (hf : f ≲g[B, H[r;b]] 1) (hf' : f ≲g[B, H[s;b]] A)
    (hr : 1 + (n : ℝ) / 2 < r) (hs : r ≤ s) (hA : 1 ≲[B] A)
    (hd : Ev (b.dim ≤ d)) (hG : TorGrowth B (⌈s⌉₊ + d) G) :
    (fun x => G (x, f x)) ≲g[B, H[s;b]] A

end Micro

/-! ## Derived estimates -/

namespace Ultra.GBound

-- Guard against costly unfolding in failed definitional equality attempts.

attribute [local irreducible] Ultra.GBound Gauge.box

export Micro.TorBoxAPI (tor_jetAt tor_of_jetAt box_tor_pd box_tor_of_pd
  box_tor_bilin box_tor_bilin_tame)
export Micro.MoserAPI (box_tor_comp)

variable {B : Budget} {r s : ℝ} {A : Hy ℝ} {b : Hy Box}
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

section
variable [TorBoxAPI]

theorem tor_cd {k : ℕ} {f : Hy (V n → E)}
    (hf : f ≲g[B, H[s]] A) (hs : (k : ℝ) + n / 2 < s) :
    Ev (ContDiff ℝ k f) := by
  simp only [contDiff_iff_contDiffAt, ev_forall]
  exact fun x => (hf.tor_jetAt hs x).cd

theorem box_tor_cd {k : ℕ} {f : HC (V n → E)}
    (hf : f ≲g[B, H[s;b]] A) (hs : (k : ℝ) + n / 2 < s) :
    Ev (b.At (ContDiff ℝ k f)) := by
  simp only [Box.At, onCube_iff, ev_forall, ev_imp]
  exact fun _ ht => (hf.vertex ht).tor_cd hs

theorem tor_eval {f : Hy (V n → E)}
    (hf : f ≲g[B, H[s]] A) (hs : (n : ℝ) / 2 < s) (x : Hy (V n)) :
    ‖f x‖ ≲[B] A :=
  (hf.tor_jetAt (k := 0) (by simpa using hs) x).val

theorem box_tor_eval {f : HC (V n → E)}
    (hf : f ≲g[B, H[s;b]] A) (hs : (n : ℝ) / 2 < s) (x : Hy (V n)) :
    f x ≲g[B, Gauge.ofNorm.box b] A :=
  hf.box_map Gauge.ofNorm_valid.evValid (LinearMap.proj x)
    fun _ hz => gbound_ofNorm_iff.mpr (hz.tor_eval hs x)

theorem tor_const (n : ℕ) (s : ℝ) {v : Hy E} (hv : ‖v‖ ≲[B] A) :
    (fun _ : V n => v) ≲g[B, H[s]] A :=
  (tor_of_jetAt (k := ⌈s⌉₊) (.of_forall (fun _ _ => rfl)) (fun _ => JetAt.const hv)).tor_of_le
    (Nat.le_ceil s)

theorem box_tor_const {v : HC E} (hv : v ≲g[B, Gauge.ofNorm.box b] A) (n : ℕ) (s : ℝ) :
    (fun _ : V n => v) ≲g[B, H[s;b]] A :=
  hv.box_map (torGauge_evValid _) (LinearMap.pi (fun _ => LinearMap.id))
    fun _ hz => tor_const n s (gbound_ofNorm_iff.mp hz)

theorem tor_of_eval {f : Hy (V n → E)}
    (hp : Ev (TPer f)) (hc : Ev (Continuous f))
    (h : ∀ x : Hy (V n), ‖f x‖ ≲[B] A) :
    f ≲g[B, H[0]] A := by
  simpa only [Nat.cast_zero] using tor_of_jetAt (k := 0) hp (fun x =>
    JetAt.of_order_zero (hc.mono (by intro _ hc; exact (contDiff_zero.mpr hc).contDiffAt)) (h x))

theorem box_tor_of_eval {f : HC (V n → E)}
    (hp : Ev (b.At (TPer f))) (hc : Ev (b.At (Continuous f)))
    (h : ∀ x : Hy (V n), f x ≲g[B, Gauge.ofNorm.box b] A) :
    f ≲g[B, H[0;b]] A := by
  refine (torGauge_evValid _).box_iff.mpr fun F hF => tor_of_eval ?_ ?_ fun x => ?_
  · exact filter_all _ => (¡hF).coeff_closure TPer
      (fun _ _ hu hv y k => congrArg₂ (· - ·) (hu y k) (hv y k))
      (fun a _ hu y k => congrArg (a • ·) (hu y k)) ¡hp
  · exact filter_all _ => (¡hF).coeff_closure Continuous
      (fun _ _ => Continuous.sub) (fun a _ hu => hu.const_smul a) ¡hc
  · simp only [Box.coeff, Pi.smul_apply, Ultra.cdif_apply]
    exact gbound_ofNorm_iff.mp ((h x).face_coeff hF)

variable {R : Hy ℝ → Hy ℝ → Prop} [hR : GRel R B] {f : Hy (V n → E)}
include hR

theorem tor_pd (hf : GBound R H[s] f A) (hc : Ev (ContDiff ℝ 1 f)) (i : Fin n) :
    GBound R H[s-1] (pd i f) A :=
  ((hf.const_box (torGauge_evValid _) (Box.unit ∅)).box_tor_pd
    (filter_all _ => fun _ _ => ¡hc) i).of_const_box

theorem tor_of_pd (hf : GBound R H[s-1] f A) (hc : Ev (ContDiff ℝ 1 f))
    (hp : ∀ i, GBound R H[s-1] (pd i f) A) :
    GBound R H[s] f A :=
  ((hf.const_box (torGauge_evValid _) (Box.unit ∅)).box_tor_of_pd
    (filter_all _ => fun _ _ => ¡hc)
    (fun i => (hp i).const_box (torGauge_evValid _) _)).of_const_box

theorem tor_bilin {t u : ℝ} {g : Hy (V n → F)} {D : Hy ℝ}
    (hf : GBound R H[s] f A) (hg : g ≲g[B, H[t]] D) (L : E →L[ℝ] F →L[ℝ] G)
    (h : SobProd n s t u) :
    GBound R H[u] (fun x => L (f x) (g x)) (A * D) :=
  ((hf.const_box (torGauge_evValid _) (Box.unit ∅)).box_tor_bilin
    (hg.const_box (torGauge_evValid _) _) L h (.const _)).of_const_box

theorem tor_bilin_tame {g : Hy (V n → F)} {a D d C : Hy ℝ}
    (hf : GBound R H[r] f a) (hf' : GBound R H[s] f A)
    (hg : g ≲g[B, H[r]] d) (hg' : g ≲g[B, H[s]] D)
    (L : E →L[ℝ] F →L[ℝ] G) (hr : (n : ℝ) / 2 < r) (hs : r ≤ s)
    (h : A * d ≲[B] C) (h' : a * D ≲[B] C) :
    GBound R H[s] (fun x => L (f x) (g x)) C :=
  ((hf.const_box (torGauge_evValid _) (Box.unit ∅)).box_tor_bilin_tame
    (hf'.const_box (torGauge_evValid _) _)
    (hg.const_box (torGauge_evValid _) _)
    (hg'.const_box (torGauge_evValid _) _) L hr hs (.const _) h h').of_const_box

end

/-! ## Composition wrappers -/

variable [MoserAPI]

theorem tor_comp {f : Hy (V n → E)} {G : Hy (V n × E → F)}
    (hf : f ≲g[B, H[r]] 1) (hf' : f ≲g[B, H[s]] A)
    (hr : 1 + (n : ℝ) / 2 < r) (hs : r ≤ s) (hA : 1 ≲[B] A)
    (hG : TorGrowth B ⌈s⌉₊ G) :
    (fun x => G (x, f x)) ≲g[B, H[s]] A :=
  ((hf.const_box (torGauge_evValid _) (Box.unit ∅)).box_tor_comp
    (hf'.const_box (torGauge_evValid _) _) hr hs hA (d := 0)
    (.of_forall le_rfl) hG).of_const_box

theorem box_tor_comp_compact {d : ℕ} {f : HC (V n → E)} {G : V n × E → F} {K : Set E}
    (hf : f ≲g[B, H[r;b]] 1) (hf' : f ≲g[B, H[s;b]] A)
    (hr : 1 + (n : ℝ) / 2 < r) (hs : r ≤ s) (hA : 1 ≲[B] A)
    (hd : Ev (b.dim ≤ d)) (hp : ∀ v, TPer (fun x => G (x, v))) (hK : IsCompact K)
    (hG : ∀ x, ∀ v ∈ K, ContDiffAt ℝ (⌈s⌉₊ + d : ℕ) G (x, v))
    (hmem : Ev (b.At (∀ x, f x ∈ K))) :
    (fun x => G (x, f x)) ≲g[B, H[s;b]] A := by
  obtain ⟨G', hp', hC', hB', he⟩ := exists_tor_extend hp hK hG
  exact (hf.box_tor_comp hf' hr hs hA hd (.of_bounded _ hp' hC' hB')).box_congr
    (filter_all _ => fun _ hi => funext fun x => (he _ _ ((¡hmem) hi x)).self_of_nhds)

theorem tor_comp_compact {f : Hy (V n → E)} {G : V n × E → F} {K : Set E}
    (hf : f ≲g[B, H[r]] 1) (hf' : f ≲g[B, H[s]] A)
    (hr : 1 + (n : ℝ) / 2 < r) (hs : r ≤ s) (hA : 1 ≲[B] A)
    (hp : ∀ v, TPer (fun x => G (x, v))) (hK : IsCompact K)
    (hG : ∀ x, ∀ v ∈ K, ContDiffAt ℝ ⌈s⌉₊ G (x, v)) (hmem : Ev (∀ x, f x ∈ K)) :
    (fun x => G (x, f x)) ≲g[B, H[s]] A :=
  ((hf.const_box (torGauge_evValid _) (Box.unit ∅)).box_tor_comp_compact
    (hf'.const_box (torGauge_evValid _) _) hr hs hA (d := 0) (.of_forall le_rfl)
      hp hK hG (filter_all _ => fun _ _ => ¡hmem)).of_const_box

theorem box_tor_comp_sub {d : ℕ} {f g : HC (V n → E)} {G : Hy (V n × E → F)} {δ : Hy ℝ}
    (hf : f ≲g[B, H[r;b]] 1) (hf' : f ≲g[B, H[s;b]] A)
    (hdiff : g - f ≲g[B, H[r;b]] δ) (hdiff' : g - f ≲g[B, H[s;b]] A * δ)
    (hr : 1 + (n : ℝ) / 2 < r) (hs : r ≤ s) (hA : 1 ≲[B] A)
    (hδ : δ ≲[B] 1) (hne : Ev (δ ≠ 0))
    (hd : Ev (b.dim ≤ d)) (hG : TorGrowth B (⌈s⌉₊ + d + 1) G) :
    (fun x => G (x, g x) - G (x, f x)) ≲g[B, H[s;b]] A * δ := by
  have hd' : Ev ((b.raise δ).dim ≤ d + 1) := by
    simpa only [Box.dim_raise, Nat.add_le_add_iff_right] using hd
  have hx := hf.box_raise (torGauge_evValid _) (y := g) (by simpa only [one_mul] using hdiff) hδ
  have hx' := hf'.box_raise (torGauge_evValid _) (y := g) hdiff' hδ
  exact (hx.box_tor_comp hx' hr hs hA hd' hG).delta_of_box_raise_map
    (x := f) (y := g) (fun v x => G (x, v x)) (torGauge_evValid _) hne

theorem box_tor_comp_sub_compact {d : ℕ} {f g : HC (V n → E)}
    {G : V n × E → F} {K : Set E} {δ : Hy ℝ}
    (hf : f ≲g[B, H[r;b]] 1) (hf' : f ≲g[B, H[s;b]] A)
    (hdiff : g - f ≲g[B, H[r;b]] δ) (hdiff' : g - f ≲g[B, H[s;b]] A * δ)
    (hr : 1 + (n : ℝ) / 2 < r) (hs : r ≤ s) (hA : 1 ≲[B] A)
    (hδ : δ ≲[B] 1) (hne : Ev (δ ≠ 0))
    (hd : Ev (b.dim ≤ d)) (hp : ∀ v, TPer (fun x => G (x, v))) (hK : IsCompact K)
    (hG : ∀ x, ∀ v ∈ K, ContDiffAt ℝ (⌈s⌉₊ + d + 1 : ℕ) G (x, v))
    (hfK : Ev (b.At (∀ x, f x ∈ K))) (hgK : Ev (b.At (∀ x, g x ∈ K))) :
    (fun x => G (x, g x) - G (x, f x)) ≲g[B, H[s;b]] A * δ := by
  obtain ⟨G', hp', hC', hB', he⟩ := exists_tor_extend hp hK hG
  refine (hf.box_tor_comp_sub hf' hdiff hdiff' hr hs hA hδ hne hd
    (.of_bounded _ hp' hC' hB')).box_congr ?_
  filter_upwards [hfK, hgK] with _ hfK hgK _ hi
  exact funext fun x => congrArg₂ (· - ·) (he _ _ (hgK hi x)).self_of_nhds
    (he _ _ (hfK hi x)).self_of_nhds

end Ultra.GBound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
