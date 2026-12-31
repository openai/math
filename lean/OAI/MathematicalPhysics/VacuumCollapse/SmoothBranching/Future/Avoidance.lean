module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Baire.CompleteMetrizable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Baire.BaireMeasurable

/-!
# Avoiding coincidences

Abstract projection/transversality argument used to distinguish smooth futures.

* `isMeagre_hits`: Under a rank hypothesis for `F c p`, generic `c` avoid
  `F c p = 0` simultaneously for all `p` in an open (possibly `c`-dependent)
  domain. Instead of differentiability in controls `c`, we use a quantitative
  slope hypothesis along selected directions. Telescoping this estimate along
  coordinates gives local anti-Lipschitz control along finite-dimensional
  slices; projections of the local zero set cannot have interior because then
  the slice would locally be parametrized by a lower-dimensional space in a
  Lipschitz way.
* `select_cube`: select affine Hilbert cubes of controls simultaneously
  avoiding infinitely many coincidences at pairs of distinct labels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future

set_option autoImplicit false

noncomputable section

open Filter Set Topology TopologicalSpace Module
open scoped NNReal

section Calculus

variable {E X Y : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]

@[expose] public section

/-- Slopes in directions from `B` can approximate `y` at `x`, stably under a
small change of base point. -/
def Attain (B : Submodule ℝ E) (F : E → Y) (x : E) (y : Y) : Prop :=
  ∀ U ∈ 𝓝 y, ∃ w ∈ B, ∀ᶠ z : E × ℝ in 𝓝 x ×ˢ 𝓝[≠] 0,
    z.2⁻¹ • (F (z.1 + z.2 • w) - F z.1) ∈ U

/-- A Hadamard-type strict directional derivative. -/
structure Moves (F : X → Y) (x a : X) (b : Y) : Prop where
  continuousAt : ContinuousAt F x
  sec {ι : Type} {l : Filter ι} {u v : ι → X} {t : ι → ℝ} :
    Tendsto u l (𝓝 x) → Tendsto v l (𝓝 x) →
    Tendsto t l (𝓝 0) → (∀ᶠ i in l, t i ≠ 0) →
    Tendsto (fun i => (t i)⁻¹ • (v i - u i)) l (𝓝 a) →
    Tendsto (fun i => (t i)⁻¹ • (F (v i) - F (u i))) l (𝓝 b)

/-- Continuity and stability against changes of order `o(t)`. -/
abbrev StableAt (F : X → Y) (x : X) : Prop := Moves F x 0 0

abbrev Cube := ℕ → unitInterval

/-- Preserves affine interpolations given in coordinates. -/
def CubeAffine {A : Type*} [AddCommGroup A] [Module ℝ A] (f : Cube → A) : Prop :=
  ∀ (x y z : Cube) (t : ℝ),
    (∀ i, (z i : ℝ) = t * x i + (1 - t) * y i) →
      f z = t • f x + (1 - t) • f y

/-- Stable observations with finite-dimensional targets of unbounded size. -/
structure Readout (X : Type) [TopologicalSpace X] [AddCommGroup X] [Module ℝ X] where
  dom : Set X
  open_dom : IsOpen dom
  value : (n : ℕ) → X → V (n + 1)
  stable (n) : ∀ x ∈ dom, StableAt (value n) x

def vertical (E P : Type) [AddCommGroup E] [Module ℝ E]
    [AddCommGroup P] [Module ℝ P] : Submodule ℝ (E × P) :=
  LinearMap.ker (LinearMap.snd ..)

/-- A readout whose input is a control and a finite-dimensional phase,
and for which control slopes give all output directions in a primary region. -/
structure Marker (E P : Type) [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace P] [AddCommGroup P] [Module ℝ P] extends Readout (E × P) where
  primary : Set (E × P)
  open_primary : IsOpen primary
  sub : primary ⊆ dom
  attain (n) : ∀ x ∈ primary, ∀ y, Attain (vertical E P) (value n) x y

end

public section

namespace Moves

variable {f g : E → X} {h : X → Y} {k : E → Y} {p a : E} {b b' : X} {c : Y}

lemma id : Moves (fun x => x) p a a :=
  ⟨continuousAt_id, fun _ _ _ _ hs => hs⟩

lemma clm (L : E →L[ℝ] X) : Moves L p a (L a) where
  continuousAt := L.continuous.continuousAt
  sec _ _ _ _ hs := by
    simpa [Function.comp_def] using (L.continuous.tendsto _).comp hs

lemma comp (hh : Moves h (f p) b c) (hf : Moves f p a b) : Moves (fun x => h (f x)) p a c :=
  ⟨hh.continuousAt.comp hf.continuousAt, fun hu hv ht hn hs =>
    hh.sec (hf.continuousAt.tendsto.comp hu) (hf.continuousAt.tendsto.comp hv) ht hn
      (hf.sec hu hv ht hn hs)⟩

lemma fst {r : E → X × Y} {v} (hr : Moves r p a v) : Moves (fun x => (r x).1) p a v.1 :=
  (clm (.fst ..)).comp hr

lemma snd {r : E → X × Y} {v} (hr : Moves r p a v) : Moves (fun x => (r x).2) p a v.2 :=
  (clm (.snd ..)).comp hr

lemma prod (hf : Moves f p a b) (hk : Moves k p a c) :
    Moves (fun x => (f x, k x)) p a (b, c) :=
  ⟨hf.continuousAt.prodMk_nhds hk.continuousAt, fun hu hv ht hn hs =>
    (hf.sec hu hv ht hn hs).prodMk_nhds (hk.sec hu hv ht hn hs)⟩

lemma const (x : X) : Moves (fun _ => x) p a 0 :=
  ⟨continuousAt_const, fun _ _ _ _ _ => by simp [tendsto_const_nhds]⟩

variable [IsTopologicalAddGroup X]

lemma add (hf : Moves f p a b) (hg : Moves g p a b') :
    Moves (fun x => f x + g x) p a (b + b') :=
  (clm ((ContinuousLinearMap.fst ..) + (.snd ..))).comp (hf.prod hg)

lemma sub (hf : Moves f p a b) (hg : Moves g p a b') :
    Moves (fun x => f x - g x) p a (b - b') :=
  (clm ((ContinuousLinearMap.fst ..) - (.snd ..))).comp (hf.prod hg)

lemma smul [ContinuousSMul ℝ X] {q : E → ℝ} {s} (hq : Moves q p a s) (hf : Moves f p a b) :
    Moves (fun x => q x • f x) p a (q p • b + s • f p) where
  continuousAt := hq.continuousAt.smul hf.continuousAt
  sec hu hv ht hn hs := by
    have h₁ := (hq.continuousAt.tendsto.comp hv).smul (hf.sec hu hv ht hn hs)
    have h₂ := (hq.sec hu hv ht hn hs).smul (hf.continuousAt.tendsto.comp hu)
    refine (h₁.add h₂).congr fun i => ?_
    rw [smul_comm, smul_assoc, ← smul_add, sub_smul, smul_sub]
    simp [← add_sub_assoc]

end Moves

namespace StableAt

variable {f g : E → X} {h : X → Y} {p : E}

lemma clm (L : E →L[ℝ] X) : StableAt L p := by
  simpa using Moves.clm (p := p) (a := 0) L

lemma comp (hh : StableAt h (f p)) (hf : StableAt f p) : StableAt (fun x => h (f x)) p :=
  Moves.comp hh hf

variable [IsTopologicalAddGroup X]

lemma add (hf : StableAt f p) (hg : StableAt g p) : StableAt (fun x => f x + g x) p := by
  simpa using Moves.add hf hg

lemma sub (hf : StableAt f p) (hg : StableAt g p) : StableAt (fun x => f x - g x) p := by
  simpa using Moves.sub hf hg

lemma smul [ContinuousSMul ℝ X] {q : E → ℝ}
    (hq : StableAt q p) (hf : StableAt f p) : StableAt (fun x => q x • f x) p := by
  simpa using Moves.smul hq hf

end StableAt

private lemma sec_shift {ι : Type} {l : Filter ι} {u : ι → E} {t : ι → ℝ}
    (hn : ∀ᶠ i in l, t i ≠ 0) (a : E) :
    Tendsto (fun i => (t i)⁻¹ • ((u i + t i • a) - u i)) l (𝓝 a) :=
  tendsto_const_nhds.congr' (hn.mono fun i hi => by simp [hi])

lemma Attain.comp
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [ContinuousAdd Y]
    {A : Submodule ℝ E} {B : Submodule ℝ X}
    {F : X → Y} {G : E → X} {p : E} {y : Y}
    (h : Attain B F (G p) y) (hF : StableAt F (G p))
    (hlift : ∀ b ∈ B, ∃ a ∈ A, Moves G p a b) :
    Attain A (fun z => F (G z)) p y := by
  intro U hU
  have ht : {z : Y × Y | z.1 + z.2 ∈ U} ∈ 𝓝 0 ×ˢ 𝓝 y := by
    apply tendsto_fst.add tendsto_snd
    rwa [zero_add]
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_prod_iff.mp ht
  obtain ⟨b, hb, hs⟩ := h W hW
  obtain ⟨a, ha, hG⟩ := hlift b hb
  refine ⟨a, ha, ?_⟩
  let l := 𝓝 p ×ˢ 𝓝[≠] (0 : ℝ)
  have hp : Tendsto Prod.fst l (𝓝 p) := tendsto_fst
  have ht : Tendsto Prod.snd l (𝓝 0) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hn : ∀ᶠ z in l, z.2 ≠ 0 := tendsto_snd.eventually self_mem_nhdsWithin
  have hp' : Tendsto (fun z => z.1 + z.2 • a) l (𝓝 p) := by
    simpa using hp.add (ht.smul_const a)
  have hu : Tendsto (fun z => G z.1) l (𝓝 (G p)) := hG.continuousAt.tendsto.comp hp
  have hu' : Tendsto (fun z => G z.1 + z.2 • b) l (𝓝 (G p)) := by
    simpa using hu.add (ht.smul_const b)
  have hv : Tendsto (fun z => G (z.1 + z.2 • a)) l (𝓝 (G p)) := hG.continuousAt.tendsto.comp hp'
  have hdiff : Tendsto (fun z =>
      z.2⁻¹ • (G (z.1 + z.2 • a) - (G z.1 + z.2 • b))) l (𝓝 0) := by
    simpa only [← smul_sub, sub_sub_sub_cancel_right, sub_self] using
      (hG.sec hp hp' ht hn (sec_shift hn a)).sub (sec_shift (u := fun z => G z.1) hn b)
  filter_upwards [(hF.sec hu' hv ht hn hdiff) hV, (hu.prodMk tendsto_snd).eventually hs]
    with z h₁ h₂
  have hadd : ∀ {v w}, v ∈ V → w ∈ W → v + w ∈ U :=
    fun {v w} hv hw => hVW (a := (v, w)) ⟨hv, hw⟩
  simpa [← smul_add] using hadd h₁ h₂

end
end Calculus

variable {E P Y : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

section Slice

/-- Approximate slice increments. Additive by telescoping. -/
private def reachable (B : Submodule ℝ E) (F : E → Y) (x : E) : AddSubmonoid (Y → Y) where
  carrier := {A | ∀ ε : ℝ, 0 < ε → ∃ L : Y →L[ℝ] E, (∀ y, L y ∈ B) ∧
    ∀ᶠ z in 𝓝 (x, (0 : Y)), ‖F (z.1 + L z.2) - F z.1 - A z.2‖ ≤ ε * ‖z.2‖}
  zero_mem' ε hε := ⟨0, by simp, .of_forall fun _ => by simp; positivity⟩
  add_mem' {A A'} h h' ε hε := by
    obtain ⟨L, hL, h⟩ := h _ (half_pos hε)
    obtain ⟨M, hM, h'⟩ := h' _ (half_pos hε)
    refine ⟨L + M, fun y => B.add_mem (hL y) (hM y), ?_⟩
    have ht : Tendsto (fun z => (z.1 + L z.2, z.2)) (𝓝 (x, (0 : Y))) (𝓝 (x, (0 : Y))) := by
      have hc : Continuous (fun z : E × Y => (z.1 + L z.2, z.2)) := by fun_prop
      simpa using hc.tendsto (x, (0 : Y))
    filter_upwards [h, ht.eventually h']
    rintro ⟨b, d⟩ h₁ h₂
    simp only [add_apply, Pi.add_apply] at h₁ h₂ ⊢
    have split (u v w a b : Y) : u - w - (a + b) = v - w - a + (u - v - b) := by abel
    rw [← add_assoc, split _ (F (b + L d))]
    exact (norm_add_le_of_le h₁ h₂).trans (by rw [← add_mul, add_halves])

variable {B : Submodule ℝ E} {F : E → Y} {x : E}

private lemma rank_one {a : Y} (h : Attain B F x a) (f : Y →L[ℝ] ℝ) :
    (fun y => f y • a) ∈ reachable B F x := by
  intro ε hε
  obtain ⟨r, hr⟩ := exists_gt ‖f‖
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hr
  obtain ⟨w, hw, h⟩ := h _ (Metric.closedBall_mem_nhds _ (div_pos hε hr0))
  have h' : ∀ᶠ z : E × ℝ in 𝓝 x ×ˢ 𝓝 0,
      ‖F (z.1 + z.2 • w) - F z.1 - z.2 • a‖ ≤ ε / r * ‖z.2‖ := by
    obtain ⟨U, hU, V, hV, h⟩ := mem_prod_iff.mp h
    filter_upwards [prod_mem_prod hU (mem_nhdsWithin_iff_eventually.mp hV)]
    rintro ⟨b, t⟩ ⟨hb, ht⟩
    dsimp only
    by_cases h0 : t = 0
    · simp [h0]
    have he : dist (t⁻¹ • (F (b + t • w) - F b)) a ≤ ε / r := h (a := (b, t)) ⟨hb, ht h0⟩
    rw [dist_eq_norm] at he
    rw [mul_comm]
    have hh := mul_le_mul_of_nonneg_left he (norm_nonneg t)
    rwa [← norm_smul, smul_sub, smul_inv_smul₀ h0] at hh
  refine ⟨f.smulRight w, fun _ => B.smul_mem _ hw, ?_⟩
  have ht : Tendsto (fun z => (z.1, f z.2)) (𝓝 (x, (0 : Y))) (𝓝 x ×ˢ 𝓝 0) := by
    rw [nhds_prod_eq]
    exact tendsto_fst.prodMk ((show Tendsto f (𝓝 0) (𝓝 0) by
      simpa using f.continuous.tendsto 0).comp tendsto_snd)
  filter_upwards [ht.eventually h'] with z hz
  exact hz.trans (calc
    ε / r * ‖f z.2‖ ≤ ε / r * (r * ‖z.2‖) :=
      mul_le_mul_of_nonneg_left (f.le_of_opNorm_le hr.le _) (by positivity)
    _ = ε * ‖z.2‖ := by rw [← mul_assoc, div_mul_cancel₀ _ hr0.ne'])

private lemma reach_id [FiniteDimensional ℝ Y] {R : Set Y}
    (hs : Submodule.span ℝ R = ⊤) (h : ∀ y ∈ R, Attain B F x y) :
    id ∈ reachable B F x := by
  let b := Basis.ofSpan hs.ge
  let := FiniteDimensional.fintypeBasisIndex b
  have he : id = ∑ i, (fun y => b.repr y i • b i) := by
    funext y
    rw [Finset.sum_apply, b.sum_repr]; rfl
  rw [he]
  refine sum_mem fun i _ =>
    rank_one (h (b i) (Basis.ofSpan_subset hs.ge (mem_range_self i)))
      (b.coord i).toContinuousLinearMap

/-- If attainable slopes span, one can choose a linear slice on which increments
approximate the identity (uniformly, even after moving the base point). -/
public theorem slice_of_span [FiniteDimensional ℝ Y] {R : Set Y}
    (hs : Submodule.span ℝ R = ⊤) (h : ∀ y ∈ R, Attain B F x y) :
    ∃ L : Y →L[ℝ] E, (∀ y, L y ∈ B) ∧
      ∀ᶠ z in 𝓝 (x, (0 : Y)), ‖F (z.1 + L z.2) - F z.1 - z.2‖ ≤ ‖z.2‖ / 2 := by
  simpa [div_eq_inv_mul] using reach_id hs h (2:ℝ)⁻¹ (by norm_num)

public theorem attain_of_span [FiniteDimensional ℝ Y] {R : Set Y}
    (hs : Submodule.span ℝ R = ⊤) (h : ∀ y ∈ R, Attain B F x y) :
    ∀ y, Attain B F x y := by
  intro y U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  obtain ⟨r, hr⟩ := exists_gt ‖y‖
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hr
  obtain ⟨L, hL, h⟩ := reach_id hs h _ (div_pos hε hr0)
  refine ⟨L y, hL y, ?_⟩
  have ht : Tendsto Prod.snd (𝓝 x ×ˢ 𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  filter_upwards [(tendsto_fst.prodMk_nhds (by simpa using ht.smul_const y)).eventually h,
    tendsto_snd.eventually self_mem_nhdsWithin]
  rintro ⟨b, t⟩ h (hne : t ≠ 0)
  apply hεU
  rw [Metric.mem_closedBall, dist_eq_norm]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hne)
  dsimp only [id] at h ⊢
  rw [← norm_smul, smul_sub, smul_inv_smul₀ hne, ← map_smul]
  refine h.trans ?_

  rw [norm_smul, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left hr.le (div_pos hε hr0).le).trans
    (div_mul_cancel₀ ε hr0.ne').le

end Slice

section Projection

variable {F : E × P → Y} {c : E} {p : P}

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
private lemma local_lipschitz (hf : StableAt F (c, p)) {V : Set P} (hV : V ∈ 𝓝 p) :
    ∃ K ∈ 𝓝 p, IsCompact K ∧ K ⊆ V ∧
      ∃ L : ℝ≥0, ∀ᶠ b in 𝓝 c, LipschitzOnWith L (fun q => F (b, q)) K := by
  suffices h : ∀ᶠ z : (E × P × P) × ℝ in ((𝓝 c ×ˢ 𝓝 p ×ˢ 𝓝 p) ×ˢ 𝓝[>] 0),
      dist (F (z.1.1, z.1.2.1)) (F (z.1.1, z.1.2.2)) ≤ z.2⁻¹ * dist z.1.2.1 z.1.2.2 by
    obtain ⟨D, hD, T, hT, h⟩ := mem_prod_iff.mp h
    obtain ⟨ε, hε, hε0⟩ := Filter.nonempty_of_mem (inter_mem hT self_mem_nhdsWithin)
    obtain ⟨U, hU, W, hW, hD⟩ := mem_prod_iff.mp hD
    obtain ⟨A, hA, B, hB, hW⟩ := mem_prod_iff.mp hW
    obtain ⟨K, ⟨hK, hc⟩, hsub⟩ := compact_basis_nhds p |>.mem_iff.mp
      (inter_mem hV (inter_mem hA hB))
    refine ⟨K, hK, hc, hsub.trans inter_subset_left,
      ⟨ε⁻¹, inv_nonneg.mpr (le_of_lt hε0)⟩, ?_⟩
    filter_upwards [hU] with b hb
    exact LipschitzOnWith.of_dist_le_mul fun q hq r hr =>
      h (a := ((b, q, r), ε))
        ⟨hD ⟨hb, hW ⟨(hsub hq).2.1, (hsub hr).2.2⟩⟩, hε⟩
  by_contra! h
  let d (z : (E × P × P) × ℝ) := dist (F (z.1.1, z.1.2.1)) (F (z.1.1, z.1.2.2))
  let l := (𝓝 c ×ˢ 𝓝 p ×ˢ 𝓝 p) ×ˢ 𝓝[>] (0 : ℝ)
  let k := l ⊓ 𝓟 {z | z.2⁻¹ * dist z.1.2.1 z.1.2.2 < d z}
  have : k.NeBot := frequently_iff_neBot.mp h
  have h₁ : Tendsto Prod.fst k _ := (tendsto_fst (f := 𝓝 c ×ˢ 𝓝 p ×ˢ 𝓝 p)).mono_left inf_le_left
  have hε : Tendsto Prod.snd k (𝓝[>] 0) := tendsto_snd.mono_left inf_le_left
  have hb : ∀ᶠ z in k, 0 < z.2 ∧ dist z.1.2.1 z.1.2.2 < z.2 * d z := by
    filter_upwards [hε self_mem_nhdsWithin, mem_inf_of_right (mem_principal_self _)]
      with z hz hz'
    exact ⟨hz, (inv_mul_lt_iff₀ hz).mp hz'⟩
  have hp : ∀ᶠ z in k, 0 < d z :=
    hb.mono fun _ hz => pos_of_mul_pos_right (dist_nonneg.trans_lt hz.2) hz.1.le
  have hv : Tendsto (fun z => (z.1.1, z.1.2.1)) k (𝓝 (c, p)) :=
    h₁.fst.prodMk_nhds h₁.snd.fst
  have hu : Tendsto (fun z => (z.1.1, z.1.2.2)) k (𝓝 (c, p)) :=
    h₁.fst.prodMk_nhds h₁.snd.snd
  have hd : Tendsto d k (𝓝 0) := by
    simpa using (hf.continuousAt.tendsto.comp hv).dist (hf.continuousAt.tendsto.comp hu)
  have hdif : Tendsto (fun z =>
      (d z)⁻¹ • ((z.1.1, z.1.2.1) - (z.1.1, z.1.2.2))) k (𝓝 0) := by
    simp only [Prod.mk_sub_mk, sub_self, Prod.smul_mk, smul_zero]
    refine tendsto_const_nhds.prodMk_nhds
      (squeeze_zero_norm' ?_ (hε.mono_right nhdsWithin_le_nhds))
    filter_upwards [hb, hp] with z hz hp
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, ← dist_eq_norm, inv_mul_le_iff₀ hp,
      mul_comm]
    exact hz.2.le
  have hn := (hf.sec hu hv hd (hp.mono fun _ => ne_of_gt) hdif).norm
  obtain ⟨z, hp, hz⟩ := (hp.and (hn.eventually (gt_mem_nhds (by simp : ‖(0 : Y)‖ < 1)))).exists
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, ← dist_eq_norm] at hz
  exact hz.ne (inv_mul_cancel₀ hp.ne')

variable [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ P] in
private theorem anti_slice (h : ∀ y, Attain (vertical E P) F (c, p) y) :
    ∃ m : Y → E, Tendsto m (𝓝 0) (𝓝 c) ∧
    ∀ᶠ z in 𝓝 (((0 : Y), (0 : Y)), p),
      dist z.1.1 z.1.2 ≤ 2 * dist (F (m z.1.1, z.2)) (F (m z.1.2, z.2)) := by
  obtain ⟨L, hL, h⟩ := slice_of_span Submodule.span_univ (fun y _ => h y)
  change ∀ y, (L y).2 = 0 at hL
  let m (y) := c + (L y).1
  have hm : Tendsto m (𝓝 0) (𝓝 c) := by
    simpa using (L.continuous.fst.tendsto 0).const_add c
  refine ⟨m, hm, ?_⟩
  have ht : Tendsto (fun z => ((m z.1.2, z.2), z.1.1 - z.1.2)) (𝓝 (((0 : Y), (0 : Y)), p))
      (𝓝 ((c, p), (0 : Y))) := by
    have hz : Tendsto id (𝓝 (((0 : Y), (0 : Y)), p)) _ := tendsto_id
    refine ((hm.comp hz.fst_nhds.snd_nhds).prodMk_nhds hz.snd_nhds).prodMk_nhds ?_
    simpa using hz.fst_nhds.fst_nhds.sub hz.fst_nhds.snd_nhds
  filter_upwards [ht.eventually h]
  rintro ⟨⟨u, w⟩, q⟩ h
  dsimp only at h ⊢
  have he : (m w, q) + L (u - w) = (m u, q) := by
    ext <;> simp [m, add_assoc, hL]
  rw [he, norm_sub_rev] at h
  rw [dist_eq_norm, dist_eq_norm]
  linarith only [h, norm_sub_norm_le (u - w) (F (m u, q) - F (m w, q))]

private lemma no_roots_on_slice {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [PseudoMetricSpace Z] [Zero Z]
    (hdim : finrank ℝ P < finrank ℝ X)
    {H : X → P → Z} {K : Set P} {L : ℝ≥0}
    (hlip : ∀ᶠ u in 𝓝 0, LipschitzOnWith L (H u) K)
    (hanti : ∀ᶠ z in 𝓝 0 ×ˢ 𝓝 0, ∀ q ∈ K, dist z.1 z.2 ≤ 2 * dist (H z.1 q) (H z.2 q)) :
    ¬ ∀ᶠ u in 𝓝 0, ∃ p ∈ K, H u p = 0 := by
  intro h
  obtain ⟨U, hU, V, hV, hanti⟩ := mem_prod_iff.mp hanti
  obtain ⟨W, hW, good⟩ : ∃ W ∈ 𝓝 0, ∀ u ∈ W,
      u ∈ U ∩ V ∧ LipschitzOnWith L (H u) K ∧ ∃ p ∈ K, H u p = 0 :=
    ⟨_, (eventually_mem_set.mpr (inter_mem hU hV)).and (hlip.and h), fun _ hw => hw⟩
  choose r hr hr0 using fun u : W => (good u u.2).2.2
  have hr_anti : AntilipschitzWith (2 * L) r := by
    refine AntilipschitzWith.of_le_mul_dist fun u w => ?_
    obtain ⟨⟨hu, _⟩, hlip, _⟩ := good u u.2
    have hw := (good w w.2).1.2
    push_cast
    calc
      _ ≤ 2 * dist (H u (r w)) (H w (r w)) :=
        hanti (a := (u, w)) ⟨hu, hw⟩ _ (hr w)
      _ = 2 * dist (H u (r u)) (H u (r w)) := by rw [hr0, hr0, dist_comm]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hlip.dist_le_mul _ (hr _) _ (hr _)) (by norm_num)
  have smaller := (isometry_subtype_coe (s := W)).lipschitzWith.dimH_range_le.trans
    (hr_anti.dimH_preimage_le univ)
  rw [Subtype.range_coe, Real.dimH_of_mem_nhds hW, Real.dimH_univ_eq_finrank] at smaller
  exact hdim.not_ge (Nat.cast_le.mp smaller)

open TopologicalSpace

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
/-- Meagreness via a family of anti-Lipschitz slices. -/
public theorem isMeagre_hits_of_anti (hdim : finrank ℝ P < finrank ℝ Y)
    {A : Set (E × P)} (hA : IsOpen A)
    (hf : ∀ z ∈ A, StableAt F z)
    (hanti : ∀ z ∈ A, ∃ m : Y → E, Tendsto m (𝓝 0) (𝓝 z.1) ∧
      ∀ᶠ t in 𝓝 (((0 : Y), (0 : Y)), z.2),
        dist t.1.1 t.1.2 ≤ 2 * dist (F (m t.1.1, t.2)) (F (m t.1.2, t.2))) :
    IsMeagre {b | ∃ q, (b, q) ∈ A ∧ F (b, q) = 0} := by
  -- For each basic open set of parameters, consider all controls
  -- admitting a zero there. Boundaries of their closures are harmless.
  let D (B : Set P) := {b | ∃ q ∈ B, F (b, q) = 0}
  have h : IsMeagre (⋃ B ∈ countableBasis P, frontier (closure (D B))) := by
    refine isMeagre_biUnion (countable_countableBasis P)
      fun _ _ => IsNowhereDense.isMeagre ?_
    rw [IsNowhereDense, isClosed_frontier.closure_eq, interior_frontier isClosed_closure]
  refine h.mono ?_
  rintro c ⟨p, hp, h0⟩
  obtain ⟨m, hm, hanti⟩ := hanti _ hp
  rw [nhds_prod_eq, nhds_prod_eq] at hanti
  obtain ⟨T, hT, W, hW, hanti⟩ := mem_prod_iff.mp hanti
  have ha := hA.mem_nhds hp
  rw [nhds_prod_eq] at ha
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.mp ha
  obtain ⟨K, hKp, hK, hsub, L, hlip⟩ := local_lipschitz (hf _ hp) (inter_mem hV hW)
  obtain ⟨B, hB, hBp, hBK⟩ := (isBasis_countableBasis P).mem_nhds_iff.mp hKp
  refine mem_iUnion₂.mpr ⟨B, hB, subset_closure (subset_closure ⟨p, hBp, h0⟩), ?_⟩
  intro hint
  -- If interior to the closure, zeros (on K) persist along the slice,
  -- by compactness. Impossible by the dimensional inequality.
  have hpersist {b} (hb : b ∈ U) (hd : b ∈ closure (D B)) : ∃ q ∈ K, F (b, q) = 0 := by
    by_contra! hn
    have he : ∀ᶠ b' in 𝓝 b, ∀ q ∈ K, F (b', q) ≠ 0 := by
      refine hK.eventually_forall_of_forall_eventually fun q hq => ?_
      exact (hf (b, q) (hUV ⟨hb, (hsub hq).1⟩)).continuousAt.tendsto.eventually_ne (hn q hq)
    exact mem_closure_iff_frequently.mp hd (he.mono fun _ hb' ⟨q, hq, heq⟩ => hb' q (hBK hq) heq)
  refine no_roots_on_slice (X := Y) (H := fun u q => F (m u, q))
    hdim (hm.eventually hlip) ?_ ?_
  · filter_upwards [hT] with z hz q hq
    exact hanti (a := (z, q)) ⟨hz, (hsub hq).2⟩
  · exact hm.eventually ((eventually_mem_set.mpr (inter_mem hU
      (mem_interior_iff_mem_nhds.mp hint))).mono fun _ hb => hpersist hb.1 hb.2)

/-- The controls for which a hit occurs form a meagre set provided
that, near each permitted point, target increments can be approximated
by slopes in suitable control directions, and parameter dimension is
strictly less than target dimension. -/
public theorem isMeagre_hits (hdim : finrank ℝ P < finrank ℝ Y)
    {A : Set (E × P)} (hA : IsOpen A)
    (hf : ∀ z ∈ A, StableAt F z)
    (hslope : ∀ z ∈ A, ∀ y, Attain (vertical E P) F z y) :
    IsMeagre {b | ∃ q, (b, q) ∈ A ∧ F (b, q) = 0} :=
  isMeagre_hits_of_anti hdim hA hf (fun _ hz => anti_slice (hslope _ hz))

end Projection

namespace Candidate

/- The Baire space of candidates: compact-open limits of finite-dimensional
affine families. -/

@[expose] public def finiteCandidates (E : Type) [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] :
    Set C(Cube, E) :=
  {f | CubeAffine f ∧
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : FiniteDimensional ℝ X)
      (L : X →L[ℝ] E), ∀ x, f x ∈ range L}

public abbrev Candidates (E : Type) [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] :=
  ↥(closure (finiteCandidates E))

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
public lemma nonempty_candidates : Nonempty (Candidates E) := by
  let f := ContinuousMap.const Cube (0 : E)
  exact ⟨f, subset_closure ⟨fun _ _ _ _ _ => by simp [f],
    ℝ, inferInstance, inferInstance, inferInstance, 0, fun _ => ⟨0, rfl⟩⟩⟩

variable [IsCompletelyMetrizableSpace E]

public lemma affine (f : Candidates E) : CubeAffine f.val := by
  intro x y z t he
  have hc : IsClosed {g : C(Cube, E) | g z = t • g x + (1 - t) • g y} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  exact closure_minimal (fun g hg => hg.1 x y z t he) hc f.property

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
public instance : IsCompletelyMetrizableSpace (Candidates E) := by
  let := upgradeIsCompletelyMetrizable E
  exact isClosed_closure.isCompletelyMetrizableSpace

public lemma gδ_forall {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [SigmaCompactSpace Y] {U : Set (X × Y)} (h : IsGδ U) :
    IsGδ {x | ∀ y, (x, y) ∈ U} := by
  obtain ⟨W, hW, rfl⟩ := h.eq_iInter_nat
  let D (i j : ℕ) := {x | ∀ y ∈ compactCovering Y j, (x, y) ∈ W i}
  have hD i j : IsOpen (D i j) :=
    isOpen_iff_mem_nhds.mpr fun x hx =>
      (isCompact_compactCovering Y j).eventually_forall_of_forall_eventually
        fun y hy => (hW i).mem_nhds (hx y hy)
  have he : {x | ∀ y, (x, y) ∈ ⋂ i, W i} = ⋂ i, ⋂ j, D i j := by
    ext x
    simp only [mem_ofPred, mem_iInter, D]
    refine ⟨fun h _ _ _ _ => h _ _, fun h y i => ?_⟩
    obtain ⟨j, hj⟩ := exists_mem_compactCovering y
    exact h i j y hj
  rw [he]
  exact .iInter fun _ => .iInter fun _ => (hD ..).isGδ

/- A challenge reads two values in E. We need a full-rank hypothesis only
in the first slot. -/

private def succeeds (R : Readout (E × E × P)) (k : ℕ) : Set (Candidates E) :=
  {f | ∀ z : Cube × Cube × P, z.1 k ≠ z.2.1 k →
    (f.val z.1, f.val z.2.1, z.2.2) ∈ R.dom →
      ∃ n, R.value n (f.val z.1, f.val z.2.1, z.2.2) ≠ 0}

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
private lemma gδ_succeeds (R : Readout (E × E × P)) (k : ℕ) : IsGδ (succeeds R k) := by
  let G (z : Candidates E × Cube × Cube × P) := (z.1.val z.2.1, z.1.val z.2.2.1, z.2.2.2)
  have hG : Continuous G := by unfold G; fun_prop
  let D := {z : Candidates E × Cube × Cube × P | z.2.1 k ≠ z.2.2.1 k} ∩ G ⁻¹' R.dom
  have hD : IsOpen D :=
    (isOpen_ne_fun (by fun_prop) (by fun_prop)).inter (R.open_dom.preimage hG)
  let U := D ∩ {z | ∃ n, R.value n (G z) ≠ 0}
  have hU : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro z ⟨hz, n, hn⟩
    refine inter_mem (hD.mem_nhds hz) ?_
    filter_upwards [((R.stable n _ hz.2).continuousAt.comp hG.continuousAt).eventually_ne hn]
      with w hw
    exact ⟨n, hw⟩
  have he : succeeds R k = {f | ∀ z, (f, z) ∈ Dᶜ ∪ U} := by
    ext f
    refine ⟨fun h z => ?_, fun h z h₁ h₂ => ((h z).resolve_left (not_not_intro ⟨h₁, h₂⟩)).2⟩
    by_cases hd : (f, z) ∈ D
    · exact .inr ⟨hd, h z hd.1 hd.2⟩
    · exact .inl hd
  rw [he]
  exact gδ_forall (hD.isClosed_compl.isGδ.union hU.isGδ)

omit [IsCompletelyMetrizableSpace E] in
/-- Good perturbations `f(x) ↦ f(x) + a + t(x)b` testing against a
finite-dimensional space that includes the range of `f`. The challenge compares
the perturbed values at two labels; treat `t,t'` as parameters too. -/
private lemma perturb_coefficients [FiniteDimensional ℝ Y]
    {F : E × E × P → Y} {U : Set (E × E × P)} (hU : IsOpen U)
    (hF : ∀ z ∈ U, StableAt F z)
    (ha : ∀ z ∈ U, ∀ y, Attain (vertical E (E × P)) F z y)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (L : X →L[ℝ] E)
    (hdim : finrank ℝ ((X × ℝ) × (X × ℝ) × P) < finrank ℝ Y) :
    ∀ᶠ c in residual (E × E), ∀ (x y : X) (s t : ℝ) (p : P), s ≠ t →
      (L x + c.1 + s • c.2, L y + c.1 + t • c.2, p) ∈ U →
        F (L x + c.1 + s • c.2, L y + c.1 + t • c.2, p) ≠ 0 := by
  let A := (X × ℝ) × (X × ℝ) × P
  let G (z : (E × E) × A) :=
    (L z.2.1.1 + z.1.1 + z.2.1.2 • z.1.2,
     L z.2.2.1.1 + z.1.1 + z.2.2.1.2 • z.1.2, z.2.2.2)
  have hm (z) (a b : E) : Moves G z ((a, b), 0)
      (a + z.2.1.2 • b, a + z.2.2.1.2 • b, 0) := by
    have h := Moves.id (p := z) (a := ((a, b), 0))
    have h₁ := (((Moves.clm L).comp h.snd.fst.fst).add h.fst.fst).add
      (h.snd.fst.snd.smul h.fst.snd)
    have h₂ := (((Moves.clm L).comp h.snd.snd.fst.fst).add h.fst.fst).add
      (h.snd.snd.fst.snd.smul h.fst.snd)
    simpa [A] using h₁.prod (h₂.prod h.snd.snd.snd)
  have hg z : StableAt G z := by simpa using! hm z 0 0
  let D := G ⁻¹' U ∩ {z | z.2.1.2 ≠ z.2.2.1.2}
  have hD : IsOpen D :=
    (hU.preimage (continuous_iff_continuousAt.mpr fun _ => (hg _).continuousAt)).inter
      (isOpen_ne_fun continuous_snd.fst.snd continuous_snd.snd.fst.snd)
  have hs z (hz : z ∈ D) y :
      Attain (vertical (E × E) A) (fun z => F (G z)) z y := by
    refine (ha _ hz.1 y).comp (hF _ hz.1) ?_
    rintro ⟨v, w⟩ (rfl : w = 0)
    let s := z.2.1.2
    let t := z.2.2.1.2
    let b := (s - t)⁻¹ • v
    refine ⟨((-(t • b), b), 0), rfl, ?_⟩
    have h := hm z (-(t • b)) b
    have he : -(t • b) + s • b = v := by
      rw [neg_add_eq_sub, ← sub_smul, smul_inv_smul₀ (sub_ne_zero.mpr hz.2)]
    rw [he, neg_add_cancel] at h
    exact h
  have hbad := isMeagre_hits hdim hD (fun z hz => (hF _ hz.1).comp (hg z)) hs
  exact mem_of_superset hbad fun c hc x y s t p hne h he =>
    hc ⟨((x, s), (y, t), p), ⟨h, hne⟩, he⟩

private def perturb (k : ℕ) : C(C(Cube, E) × (E × E), C(Cube, E)) :=
  ContinuousMap.curry
    ⟨fun z => z.1.1 z.2 + z.1.2.1 + (z.2 k : ℝ) • z.1.2.2, by fun_prop⟩

private lemma perturb_finite {f} (hf : f ∈ finiteCandidates E)
    (k : ℕ) (c : E × E) : perturb k (f, c) ∈ finiteCandidates E := by
  obtain ⟨haff, X, _, _, _, L, hL⟩ := hf
  have ge x : perturb k (f, c) x = f x + c.1 + (x k : ℝ) • c.2 := rfl
  constructor
  · intro x y z t he
    rw [ge, ge, ge, he, haff _ _ _ _ he]
    module
  · let m (v : E) := (ContinuousLinearMap.id ℝ ℝ).smulRight v
    refine ⟨(X × ℝ) × ℝ, inferInstance, inferInstance, inferInstance,
      (L.coprod (m c.1)).coprod (m c.2), fun x => ?_⟩
    obtain ⟨u, hu⟩ := hL x
    refine ⟨((u, 1), x k), ?_⟩
    change L u + (1 : ℝ) • c.1 + _ = _
    rw [hu, one_smul]
    rfl

private lemma dense_succeeds (R : Readout (E × E × P))
    (hR : ∀ n, ∀ z ∈ R.dom, ∀ y, Attain (vertical E (E × P)) (R.value n) z y)
    (k : ℕ) : Dense (succeeds R k) := by
  refine dense_iff_inter_open.mpr ?_
  rintro _ ⟨O, hO, rfl⟩ ⟨⟨f₀, hf₀⟩, hf⟩
  obtain ⟨f, hf, hfin⟩ := mem_closure_iff.mp hf₀ O hO hf
  obtain ⟨X, _, _, _, L, hL⟩ := hfin.2
  let g c := perturb k (f, c)
  have hg : Continuous g := by unfold g; fun_prop
  have ge c x : g c x = f x + c.1 + (x k : ℝ) • c.2 := rfl
  have g0 : g 0 = f := by ext; simp [ge]
  let n := finrank ℝ ((X × ℝ) × (X × ℝ) × P)
  have hd := dense_of_mem_residual
    (perturb_coefficients R.open_dom (R.stable n) (hR n) L (by simp [V, n]))
  obtain ⟨c, hc, hgood⟩ := hd.inter_open_nonempty _
    (hO.preimage hg) ⟨0, show g 0 ∈ O by rwa [g0]⟩
  refine ⟨⟨g c, subset_closure (perturb_finite hfin k c)⟩, hc, ?_⟩
  rintro ⟨x, y, p⟩ hne
  obtain ⟨u, hu⟩ := hL x
  obtain ⟨v, hv⟩ := hL y
  have h := hgood u v (x k) (y k) p (fun he => hne (Subtype.ext he))
  rw [hu, hv] at h
  exact fun h' => ⟨n, h h'⟩

public lemma generic (R : Readout (E × E × P))
    (hR : ∀ n, ∀ z ∈ R.dom, ∀ y, Attain (vertical E (E × P)) (R.value n) z y) :
    ∀ᶠ f in residual (Candidates E), ∀ x y, x ≠ y → ∀ p, (f.val x, f.val y, p) ∈ R.dom →
      ∃ n, R.value n (f.val x, f.val y, p) ≠ 0 := by
  have h : ∀ᶠ f in residual (Candidates E), ∀ k, f ∈ succeeds R k :=
    eventually_countable_forall.mpr fun k =>
      residual_of_dense_Gδ (gδ_succeeds R k) (dense_succeeds R hR k)
  filter_upwards [h] with f hf x y hne p hp
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  exact hf k (x, y, p) hk hp

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

omit [IsCompletelyMetrizableSpace E] [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
private lemma attain_pair {f : E × P → Y} {g : E × Q → Y} {z : E × E × P × Q} {v : Y}
    (hf : StableAt f (z.1, z.2.2.1)) (h : Attain (vertical E P) f (z.1, z.2.2.1) v) :
    Attain (vertical E _) (fun t => f (t.1, t.2.2.1) - g (t.2.1, t.2.2.2)) z v := by
  have ha : Attain (vertical E _) (fun t => f (t.1, t.2.2.1)) z v := by
    refine h.comp (p := z) (G := fun t => (t.1, t.2.2.1)) hf ?_
    rintro ⟨a, b⟩ (rfl : b = 0)
    exact ⟨(a, 0), rfl, Moves.id.fst.prod Moves.id.snd.snd.fst⟩
  intro U hU
  obtain ⟨w, hw, h⟩ := ha U hU
  refine ⟨w, hw, ?_⟩
  filter_upwards [h] with s hs
  simpa [show w.2 = 0 from hw] using hs

omit [IsCompletelyMetrizableSpace E] in
/-- Compare two points on a line in the control space using readings of fixed
dimension (the analogue of `generic_pair` below for the cube). -/
public theorem generic_line [FiniteDimensional ℝ Y]
    {f : E × P → Y} {D : Set (E × P)} (hD : IsOpen D)
    (hf : ∀ z ∈ D, StableAt f z)
    (ha : ∀ z ∈ D, ∀ y, Attain (vertical E P) f z y)
    (hdim : 2 + (finrank ℝ P + finrank ℝ P) < finrank ℝ Y) :
    ∀ᶠ c in residual (E × E), ∀ (s t : ℝ) (p q : P), s ≠ t →
      (c.1 + s • c.2, p) ∈ D → (c.1 + t • c.2, q) ∈ D →
      f (c.1 + s • c.2, p) ≠ f (c.1 + t • c.2, q) := by
  let F (z : E × E × P × P) := (z.1, z.2.2.1)
  let G (z : E × E × P × P) := (z.2.1, z.2.2.2)
  have hD' : IsOpen (F ⁻¹' D ∩ G ⁻¹' D) :=
    (hD.preimage (by unfold F; fun_prop)).inter (hD.preimage (by unfold G; fun_prop))
  have hh := perturb_coefficients (X := V 0) (F := fun z => f (F z) - f (G z)) hD'
    (fun _ hz => ((hf _ hz.1).comp (Moves.id.fst.prod Moves.id.snd.snd.fst)).sub
      ((hf _ hz.2).comp (Moves.id.snd.fst.prod Moves.id.snd.snd.snd)))
    (fun _ hz y => attain_pair (hf _ hz.1) (ha _ hz.1 y)) 0
    (by simp [V, Module.finrank_prod]; omega)
  filter_upwards [hh] with c hc s t p q hne hp hq
  specialize hc 0 0 s t (p, q) hne
  rw [map_zero, zero_add] at hc
  exact sub_ne_zero.mp (hc ⟨hp, hq⟩)

private lemma generic_pair (M : Marker E P) (B : Readout (E × Q)) :
    ∀ᶠ f in residual (Candidates E),
      ∀ x p, (f.val x, p) ∈ M.primary → ∀ y q, (f.val y, q) ∈ B.dom → x ≠ y →
        ∃ n, M.value n (f.val x, p) ≠ B.value n (f.val y, q) := by
  let F (z : E × E × P × Q) := (z.1, z.2.2.1)
  let G (z : E × E × P × Q) := (z.2.1, z.2.2.2)
  have hF z v : Moves F z v (F v) := Moves.id.fst.prod Moves.id.snd.snd.fst
  have hG z : StableAt G z := Moves.id.snd.fst.prod Moves.id.snd.snd.snd
  let R : Readout (E × E × P × Q) := {
    dom := F ⁻¹' M.primary ∩ G ⁻¹' B.dom
    open_dom := (M.open_primary.preimage (by unfold F; fun_prop)).inter
      (B.open_dom.preimage (by unfold G; fun_prop))
    value := fun n z => M.value n (F z) - B.value n (G z)
    stable := fun n z hz =>
      ((M.stable n _ (M.sub hz.1)).comp (hF z 0)).sub ((B.stable n _ hz.2).comp (hG z))
  }
  have hR n z (hz : z ∈ R.dom) v :
      Attain (vertical E _) (R.value n) z v := by
    exact attain_pair (M.stable _ _ (M.sub hz.1)) (M.attain n _ hz.1 v)
  filter_upwards [generic R hR] with f hf x p hp y q hq hne
  obtain ⟨n, hn⟩ := hf x y hne (p, q) ⟨hp, hq⟩
  exact ⟨n, sub_ne_zero.mp hn⟩

private lemma generic_obs (M : Marker E P) (B : Readout Q) :
    ∀ᶠ f in residual (Candidates E),
      ∀ x p, (f.val x, p) ∈ M.primary → ∀ q ∈ B.dom,
        ∃ n, M.value n (f.val x, p) ≠ B.value n q := by
  let R : Readout (E × Q) := {
    dom := Prod.snd ⁻¹' B.dom
    open_dom := B.open_dom.preimage continuous_snd
    value := fun n z => B.value n z.2
    stable := fun n _ hz => (B.stable n _ hz).comp Moves.id.snd
  }
  filter_upwards [generic_pair M R] with f hf x p hp q hq
  obtain ⟨y, hy⟩ := exists_ne x
  exact hf x p hp y q hq hy.symm

private lemma line :
    Tendsto (fun f : Candidates E => (f.val 0, f.val 1 - f.val 0))
      (residual _) (residual _) := by
  apply tendsto_residual_of_isOpenMap (by fun_prop)
  rw [isOpenMap_iff_nhds_le]
  intro f
  let z := (f.val 0, f.val 1 - f.val 0)
  let g x := perturb 0 (f.val, x - z)
  let e x : Candidates E :=
    ⟨g x, map_mem_closure (f := fun a => perturb 0 (a, x-z)) (by fun_prop)
      f.property (fun _ h => perturb_finite h _ _)⟩
  have ce : Continuous e := by unfold e g; fun_prop
  have he x y : (e x).val y = f.val y + (x-z).1 + (y 0 : ℝ) • (x-z).2 := rfl
  have ez : e z = f := Subtype.ext (ContinuousMap.ext fun y => by simp [he])
  have sec x : ((e x).val 0, (e x).val 1 - (e x).val 0) = x := by
    apply Prod.ext <;> simp [he, z]
    abel
  intro S hS
  filter_upwards [ce.continuousAt (x := z) (ez.symm ▸ (mem_map.mp hS))] with x hx
  exact sec x ▸ hx

end Candidate

open Candidate

section Selection

/-- Give a marker scaled and projected inputs; scaling allows
the final selection of families meeting size constraints in each component. -/
private def scale {X : Type}
    [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (M : Marker X P) (L : E →L[ℝ] X) (hL : Function.Surjective L) :
    Marker E (ℝ × P) :=
  let F (z : E × ℝ × P) := (z.2.1 • L z.1, z.2.2)
  have hc : Continuous F := by unfold F; fun_prop
  have hF z a : Moves F z (a, 0) (z.2.1 • L a, 0) := by
    have h := Moves.id (p := z) (a := (a, 0))
    simpa using (h.snd.fst.smul ((Moves.clm L).comp h.fst)).prod h.snd.snd
  have hg z : StableAt F z := by simpa using! hF z 0
  { dom := F ⁻¹' M.dom
    open_dom := M.open_dom.preimage hc
    value := fun n z => M.value n (F z)
    stable := fun n z hz => (M.stable n _ hz).comp (hg z)
    primary := F ⁻¹' M.primary ∩ {z | z.2.1 ≠ 0}
    open_primary := (M.open_primary.preimage hc).inter
      (isOpen_ne_fun continuous_snd.fst continuous_const)
    sub := fun _ hz => M.sub hz.1
    attain := fun n z hz v => (M.attain n _ hz.1 v).comp (M.stable n _ (M.sub hz.1)) (by
      rintro ⟨b, c⟩ (rfl : c = 0)
      obtain ⟨a, ha⟩ := hL (z.2.1⁻¹ • b)
      refine ⟨(a, 0), rfl, ?_⟩
      have h := hF z a
      rwa [ha, smul_inv_smul₀ hz.2] at h)
  }

omit [IsTopologicalAddGroup E] in
private lemma small_scale (f : Cube → E) (hf : Continuous f) {U : Set E} (hU : U ∈ 𝓝 0)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
    ∃ n, ∀ x, s n • f x ∈ U := by
  have h : ∀ᶠ s : ℝ in 𝓝 0, ∀ x ∈ univ, s • f x ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually fun _ _ =>
      (continuous_fst.smul (hf.comp continuous_snd)).continuousAt (by simpa)
  simpa using (hs.eventually h).exists

/-- Select affine Hilbert cubes of controls simultaneously for countably
many markers, with separation at every pair of distinct labels (also across
different markers) and avoidance against countably many obstacles.
Also satisfy generic constraints on the coefficients of the diagonal line. -/
public theorem select_cube
    {I J P : Type} [Countable I] [Countable J]
    {C : I → Type} [∀ i, TopologicalSpace (C i)] [∀ i, AddCommGroup (C i)]
      [∀ i, Module ℝ (C i)] [∀ i, IsTopologicalAddGroup (C i)]
      [∀ i, ContinuousSMul ℝ (C i)] [∀ i, IsCompletelyMetrizableSpace (C i)]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {Q : J → Type} [∀ j, NormedAddCommGroup (Q j)] [∀ j, NormedSpace ℝ (Q j)]
      [∀ j, FiniteDimensional ℝ (Q j)]
    (M : ∀ i, Marker (C i) P) (B : ∀ j, Readout (Q j)) {U : ∀ i, Set (C i)}
    (hU : ∀ i, U i ∈ 𝓝 0)
    (D : ∀ i, Set (C i × C i)) (hD : ∀ i, D i ∈ residual _) :
    ∃ f : ∀ i, Cube → C i,
      (∀ i, Continuous (f i)) ∧ (∀ i, CubeAffine (f i)) ∧ (∀ i x, f i x ∈ U i) ∧
      (∀ i x p, (f i x, p) ∈ (M i).primary → ∀ i' y q, (f i' y, q) ∈ (M i').dom →
        x ≠ y → ∃ n, (M i).value n (f i x, p) ≠ (M i').value n (f i' y, q)) ∧
      (∀ i x p, (f i x, p) ∈ (M i).primary → ∀ j q, q ∈ (B j).dom →
        ∃ n, (M i).value n (f i x, p) ≠ (B j).value n q) ∧
      (∀ i, (f i 0, f i 1 - f i 0) ∈ D i) := by
  classical
  let L (i : I) : (∀ i, C i) →L[ℝ] C i := ContinuousLinearMap.proj i
  have hL i : Function.Surjective (L i) := fun x =>
    ⟨Pi.single i x, by simp [L]⟩
  let R i := scale (M i) (L i) (hL i)
  have hp := eventually_countable_forall.mpr fun z : I × I =>
    generic_pair (R z.1) (R z.2).toReadout
  have hb := eventually_countable_forall.mpr fun z : I × J =>
    generic_obs (R z.1) (B z.2)
  have : Nonempty (Candidates (∀ i, C i)) := nonempty_candidates
  let a (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn n : a n ≠ 0 := by unfold a; positivity
  have hd : ∀ᶠ f in residual (Candidates (∀ i, C i)), ∀ i n,
      a n • (L i (f.val 0), L i (f.val 1 - f.val 0)) ∈ D i := by
    refine eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun n => ?_
    let e := Homeomorph.smulOfNeZero (α := C i × C i) (a n) (hn n)
    exact Candidate.line (tendsto_residual_of_isOpenMap
      ((L i).continuous.prodMap (L i).continuous)
      ((isOpenMap_eval i).prodMap (isOpenMap_eval i))
      (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap (hD i)))
  obtain ⟨f, hp, hb, hd⟩ := (dense_of_mem_residual (hp.and (hb.and hd))).nonempty
  have hc i : Continuous (fun x => L i (f.val x)) := (L i).continuous.comp f.val.continuous
  choose n hu using fun i => small_scale _ (hc i) (hU i) ha
  let s i := a (n i)
  have hs i : s i ≠ 0 := hn _
  refine ⟨fun i x => s i • L i (f.val x), fun i => continuous_const.smul (hc i), ?_, hu, ?_, ?_, ?_⟩
  · intro i x y z t he
    dsimp only
    rw [affine f _ _ _ _ he, map_add, map_smul, map_smul]
    module
  · exact fun i x p h i' y q h' => hp (i, i') x (s i, p) ⟨h, hs i⟩ y (s i', q) h'
  · exact fun i x p h j => hb (i, j) x (s i, p) ⟨h, hs i⟩
  · intro i
    dsimp only
    rw [← smul_sub, ← map_sub]
    exact hd i _

end Selection

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future
