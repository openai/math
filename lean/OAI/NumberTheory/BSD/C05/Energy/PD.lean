module
public import OAI.NumberTheory.BSD.C05.Energy.PaintNorm
public import OAI.NumberTheory.BSD.C05.Energy.Hypograph
public import OAI.NumberTheory.BSD.Prob.Degree.RegularUSC

/-!
# PD views and closed hypographs

Closed matrix hypograph is equivalent to closed hypograph for all PD views,
by order detection and compactness of a slice under a uniform PSD ceiling.
`RUSC` implies regular upper semicontinuity even at singular views; this need
not follow just from closedness.

Also convergence and compactness with moving tests at a PD test.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints
open HeckeWeil.AR Filter Topology

variable {ι : Type*} {l : Filter ι} {P : Paint}

namespace Paint

variable {x y : ι → P.Swatch} {X Y : P.Swatch}

lemma pd_dot_eq_of_le (h : P.PD X) {Z : P.Swatch}
    (hle : Y ≤ Z) (hge : X ⬝ₘ Z ≤ X ⬝ₘ Y) : Y = Z := by
  by_contra hne
  have k := h.dot_pos (sub_nonneg.mpr hle) (sub_ne_zero.mpr (Ne.symm hne))
  rw [dot_sub_right] at k
  exact (sub_nonpos.mpr hge).not_gt k

variable (P)

lemma le_iff_dot_pd :
    X ≤ Y ↔ ∀ Z, P.PD Z → Z ⬝ₘ X ≤ Z ⬝ₘ Y := by
  refine ⟨fun h _ hp => P.dot_mono_right hp.nonneg h, fun h => P.le_of_unit_probe ?_⟩
  intro i v _
  have t : Tendsto (fun s : ℝ => P.probe i v + s • 1) (𝓝[>] 0) (𝓝 (P.probe i v)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using tendsto_const_nhds (x := P.probe i v) |>.add
      ((tendsto_id (x := 𝓝 (0 : ℝ))).smul_const (1 : P.Swatch))
  apply le_of_tendsto_of_tendsto (P.tendsto_dot t tendsto_const_nhds)
    (P.tendsto_dot t tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact h _ (P.pd_add_smul_one (P.probe_nonneg i v) hs)

lemma eq_of_dot_pd (h : ∀ Z, P.PD Z → Z ⬝ₘ X = Z ⬝ₘ Y) : X = Y :=
  le_antisymm (P.le_iff_dot_pd.mpr fun Z hz => (h Z hz).le)
    (P.le_iff_dot_pd.mpr fun Z hz => (h Z hz).ge)

variable {P}

/-! ### Coercivity -/

namespace PD
variable (h : P.PD X)
include h

lemma eventually_coercive :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Z in 𝓝 X, ∀ W, 0 ≤ W → ‖W‖ ≤ c * (Z ⬝ₘ W) := by
  obtain ⟨a, ha, ha'⟩ := h.exists_locally_le
  refine ⟨a⁻¹, inv_pos.mpr ha, ?_⟩
  filter_upwards [ha'] with Z hz W hw
  rw [le_inv_mul_iff₀ ha]
  apply (mul_le_mul_of_nonneg_left (P.norm_le_dot_one hw) ha.le).trans
  rw [dot_comm, ← dot_smul_left]
  exact P.dot_mono_left hz hw

/-- Uniform compactness of slices for tests near one PD test. -/
lemma compact_below (B : P.Swatch) (r : ℝ) :
    ∃ K, IsCompact K ∧ ∀ᶠ Z in 𝓝 X, ∀ W, W ≤ B → r ≤ Z ⬝ₘ W → W ∈ K := by
  obtain ⟨c, hc, k⟩ := h.eventually_coercive
  obtain ⟨t, ht⟩ := exists_gt (X ⬝ₘ B)
  refine ⟨_, isCompact_closedBall B (c * (t - r)), ?_⟩
  filter_upwards [k, (P.tendsto_dot tendsto_id tendsto_const_nhds).eventually (ge_mem_nhds ht)]
    with Z kz hz W hw hr
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  apply (kz _ (sub_nonneg.mpr hw)).trans
  rw [dot_sub_right]
  exact mul_le_mul_of_nonneg_left (sub_le_sub hz hr) hc.le

lemma isCompact_slice (B : P.Swatch) (r : ℝ) :
    IsCompact {Y : P.Swatch | Y ≤ B ∧ r ≤ X ⬝ₘ Y} := by
  obtain ⟨K, k, t⟩ := h.compact_below B r
  apply k.of_isClosed_subset
  · have c : Continuous (fun Y => X ⬝ₘ Y) :=
      continuous_iff_continuousAt.mpr fun _ => P.tendsto_dot tendsto_const_nhds tendsto_id
    have a : IsClosed {Y : P.Swatch | Y ≤ B} := by
      simpa [Set.preimage] using P.isClosed_nonneg.preimage
        (continuous_const (y := B) |>.sub continuous_id')
    exact a.inter (isClosed_le continuous_const c)
  · exact fun Y hY => t.self_of_nhds Y hY.1 hY.2

lemma ultra_compact {U : Ultrafilter ι} (hx : Tendsto x U (𝓝 X))
    {B : P.Swatch} (hb : ∀ᶠ i in (U : Filter ι), y i ≤ B)
    {r : ℝ} (hr : ∀ᶠ i in (U : Filter ι), r ≤ x i ⬝ₘ y i) :
    ∃ Y, Tendsto y U (𝓝 Y) := by
  obtain ⟨K, k, t⟩ := h.compact_below B r
  have ev : ∀ᶠ i in (U : Filter ι), y i ∈ K := by
    filter_upwards [hx.eventually t, hb, hr] with i hi b r using hi _ b r
  obtain ⟨Y, -, hy⟩ := k.ultrafilter_le_nhds' (U.map y) ev
  exact ⟨Y, hy⟩

end PD

namespace Cap
variable (hy : Cap y l Y)
include hy

lemma mono_left {g : Filter ι} (hg : g ≤ l) : Cap y g Y :=
  fun ε he => (hy ε he).filter_mono hg

/-- PD pairing convergence (or just matching lower bound) plus a cap
implies full convergence. Tests may move. -/
lemma tendsto_pd (h : P.PD X) (hx : Tendsto x l (𝓝 X))
    (ht : ∀ r, r < X ⬝ₘ Y → ∀ᶠ i in l, r ≤ x i ⬝ₘ y i) :
    Tendsto y l (𝓝 Y) := by
  rw [tendsto_iff_ultrafilter]
  intro U hu
  have k := hy.mono_left hu
  have g := hx.mono_left hu
  obtain ⟨r, hr⟩ := exists_lt (X ⬝ₘ Y)
  obtain ⟨Z, hz⟩ := h.ultra_compact g (k 1 zero_lt_one) ((ht r hr).filter_mono hu)
  have e : Z = Y :=
    pd_dot_eq_of_le h (k.limit_le hz (.of_forall fun _ => le_rfl)) <|
      le_of_forall_lt_imp_le_of_dense fun r hr =>
        ge_of_tendsto (P.tendsto_dot g hz) ((ht r hr).filter_mono hu)
  exact e ▸ hz

lemma tendsto_of_dot (h : P.PD X) (ht : Tendsto (fun i => X ⬝ₘ y i) l (𝓝 (X ⬝ₘ Y))) :
    Tendsto y l (𝓝 Y) :=
  hy.tendsto_pd h tendsto_const_nhds fun _ hr => ht.eventually (le_mem_nhds hr)

omit hy in
lemma eventually_relax {s : Set P.Swatch} (hs : s ∈ 𝓝 Y) :
    ∃ ε : ℝ, 0 < ε ∧ Y + ε • 1 ∈ s := by
  have t : Tendsto (fun ε : ℝ => Y + ε • 1) (𝓝[>] 0) (𝓝 Y) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using tendsto_const_nhds (x := Y) |>.add
      ((tendsto_id (x := 𝓝 (0 : ℝ))).smul_const (1 : P.Swatch))
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact (hp.and (t.eventually hs)).exists

/-- General monotone comparison: eventually satisfy any open
upper bound satisfied at Y. -/
lemma eventually_of_lower {s : Set P.Swatch} (hs : s ∈ 𝓝 Y) (h : IsLowerSet s) :
    ∀ᶠ i in l, y i ∈ s := by
  obtain ⟨ε,hε,hY⟩ := eventually_relax hs
  filter_upwards [hy ε hε] with i hi using h hi hY

lemma map {Q : Paint} {f : P.Swatch → Q.Swatch} (hc : ContinuousAt f Y)
    (hf : Monotone f) : Cap (fun i => f (y i)) l (f Y) := by
  intro ε he
  exact hy.eventually_of_lower (s := {z | f z ≤ f Y + ε • 1})
    (hc.tendsto.eventually_swatch_le he) (fun _ _ h hz => (hf h).trans hz)

lemma dot_lt (hx : Tendsto x l (𝓝 X)) (hp : ∀ᶠ i in l, 0 ≤ x i) {r : ℝ}
    (hr : X ⬝ₘ Y < r) : ∀ᶠ i in l, x i ⬝ₘ y i < r := by
  have h : {z | X ⬝ₘ z < r} ∈ 𝓝 Y :=
    (P.tendsto_dot tendsto_const_nhds tendsto_id).eventually (gt_mem_nhds hr)
  obtain ⟨ε,hε,hY : X ⬝ₘ (Y + ε • 1) < r⟩ := eventually_relax h
  filter_upwards [(P.tendsto_dot hx tendsto_const_nhds).eventually (gt_mem_nhds hY), hp,
    hy ε hε] with i k p t using (P.dot_mono_right p t).trans_lt k

end Cap
end Paint

namespace MatrixDegree
variable {L : Type*} [RankLat L] (D : MatrixDegree P L)

lemma ext_view_pd (E : MatrixDegree P L) (h : ∀ X, P.PD X → D.view X = E.view X) :
    D = E := by
  apply D.ext E
  · intro x
    change (D.view 1).reg x ↔ (E.view 1).reg x
    rw [h 1 P.pd_one]
  intro x _
  exact P.eq_of_dot_pd fun X hx => by
    rw [← D.d_view hx.nonneg, ← E.d_view hx.nonneg, h X hx]

variable {D} {X : P.Swatch} {x : L} {a : ι → L}

lemma Closed.view (h : D.Closed) (hx : P.PD X) : (D.view X).Closed := by
  rw [Degree.closed_iff_levels]
  intro r
  simp only [reg_view, D.d_view hx.nonneg]
  rw [isClosed_iff_ultrafilter]
  intro x U hu he
  change ∀ᶠ z in (U : Filter L), D.reg z ∧ r ≤ X ⬝ₘ D.d z at he
  obtain ⟨B,b⟩ := D.bdd_all
  obtain ⟨Y, hy⟩ := hx.ultra_compact tendsto_const_nhds
    (.of_forall b) (he.mono fun _ hz => hz.2)
  have t : Tendsto (fun z => z) U (𝓝 x) := tendsto_id'.mpr hu
  have k := (show IsClosed D.hypograph from h).mem_of_tendsto (t.prodMk_nhds hy)
    (he.mono fun _ hz => ⟨hz.1, le_rfl⟩)
  exact ⟨k.1, (ge_of_tendsto (P.tendsto_dot tendsto_const_nhds hy)
    (he.mono fun _ hz => hz.2)).trans (P.dot_mono_right hx.nonneg k.2)⟩

lemma closed_iff_view_pd : D.Closed ↔ ∀ X, P.PD X → (D.view X).Closed := by
  refine ⟨fun h _ => h.view, fun h => isClosed_iff_forall_filter.mpr ?_⟩
  intro p f _ he t
  have ht : Tendsto (fun z => z) f (𝓝 p) := tendsto_id'.mpr t
  rw [nhds_prod_eq] at ht
  have k X (hx : P.PD X) : D.reg p.1 ∧ X ⬝ₘ p.2 ≤ X ⬝ₘ D.d p.1 := by
    rw [← D.d_view hx.nonneg]
    apply (h X hx).limit ht.fst (P.tendsto_dot tendsto_const_nhds ht.snd)
    filter_upwards [le_principal_iff.mp he] with q hq
    exact ⟨hq.1, by rw [D.d_view hx.nonneg]; exact P.dot_mono_right hx.nonneg hq.2⟩
  exact ⟨(k 1 P.pd_one).1, P.le_iff_dot_pd.mpr fun X hx => (k X hx).2⟩

lemma rusc_iff : D.RUSC ↔ ∀ ⦃x⦄, D.reg x →
    Paint.Cap D.d (𝓝[{z | D.reg z}] x) (D.d x) :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => eventually_nhdsWithin_iff.symm

namespace RUSC
variable (h : D.RUSC)
include h

lemma cap (hx : D.reg x) (ha : Tendsto a l (𝓝 x)) (hr : ∀ᶠ i in l, D.reg (a i)) :
    Paint.Cap (fun i => D.d (a i)) l (D.d x) := by
  intro ε he
  filter_upwards [ha.eventually (h hx ε he), hr] with i k using k

lemma view (hX : 0 ≤ X) : (D.view X).RegularUSC := by
  intro x hx r hr
  rw [D.d_view hX] at hr
  have k := (rusc_iff.mp h hx).dot_lt tendsto_const_nhds (.of_forall fun _ => hX) hr
  filter_upwards [k] with z hz
  rwa [D.d_view hX]

lemma map {Q : Paint} (f : P.Swatch →ₗ[ℝ] Q.Swatch) (hf : Monotone f) :
    (D.map f hf).RUSC :=
  rusc_iff.mpr fun _ hx =>
    (rusc_iff.mp h hx).map f.continuous_of_finiteDimensional.continuousAt hf

lemma addRegular {g : L → P.Swatch} (hg : Continuous g) {hb hs hc} :
    (D.addRegular g hb hs hc).RUSC := by
  rw [rusc_iff]
  intro x hx
  rw [D.d_addRegular hx]
  apply ((rusc_iff.mp h hx).add ((hg.tendsto x).mono_left nhdsWithin_le_nhds).swatch_cap).mono
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [D.d_addRegular hz]

end RUSC

namespace Closed
variable (h : D.Closed) {T : ι → P.Swatch}
include h

/-- PD pairing bounded below forces regularity and subsequential convergence
(here along an ultrafilter) to a matrix dominated by the limit degree. -/
lemma ultra_pd {U : Ultrafilter ι}
    (ha : Tendsto a U (𝓝 x)) (hr : ∀ᶠ i in (U : Filter ι), D.reg (a i))
    (hx : P.PD X) (ht : Tendsto T U (𝓝 X))
    {r : ℝ} (hb : ∀ᶠ i in (U : Filter ι), r ≤ T i ⬝ₘ D.d (a i)) :
    D.reg x ∧ ∃ Y, Y ≤ D.d x ∧ Tendsto (fun i => D.d (a i)) U (𝓝 Y) := by
  obtain ⟨B,b⟩ := D.bdd_all
  obtain ⟨Y,hy⟩ := hx.ultra_compact ht (.of_forall fun i => b (a i)) hb
  have k := (show IsClosed D.hypograph from h).mem_of_tendsto (ha.prodMk_nhds hy)
    (hr.mono fun _ hz => ⟨hz, le_rfl⟩)
  exact ⟨k.1, Y, k.2, hy⟩

/-- Full degree convergence as soon as the pairing converges at one PD test. -/
lemma tendsto_pd (ha : Tendsto a l (𝓝 x)) (hr : ∀ᶠ i in l, D.reg (a i))
    (hx : P.PD X) (ht : Tendsto T l (𝓝 X))
    (hb : ∀ r, r < X ⬝ₘ D.d x → ∀ᶠ i in l, r ≤ T i ⬝ₘ D.d (a i)) :
    Tendsto (fun i => D.d (a i)) l (𝓝 (D.d x)) := by
  rw [tendsto_iff_ultrafilter]
  intro U hu
  obtain ⟨s, hs⟩ := exists_lt (X ⬝ₘ D.d x)
  obtain ⟨-, Y, hle, hy⟩ := h.ultra_pd (ha.mono_left hu) (hr.filter_mono hu)
    hx (ht.mono_left hu) ((hb s hs).filter_mono hu)
  have e := Paint.pd_dot_eq_of_le hx hle <|
    le_of_forall_lt_imp_le_of_dense fun r hr =>
      ge_of_tendsto (P.tendsto_dot (ht.mono_left hu) hy) ((hb r hr).filter_mono hu)
  rwa [← e]

lemma tendsto_of_dot (ha : Tendsto a l (𝓝 x)) (hr : ∀ᶠ i in l, D.reg (a i))
    (hx : P.PD X)
    (hd : Tendsto (fun i => X ⬝ₘ D.d (a i)) l (𝓝 (X ⬝ₘ D.d x))) :
    Tendsto (fun i => D.d (a i)) l (𝓝 (D.d x)) :=
  h.tendsto_pd ha hr hx tendsto_const_nhds fun _ hr => hd.eventually (le_mem_nhds hr)

end Closed
end MatrixDegree
end OAI.NumberTheory.BSD.Paints
