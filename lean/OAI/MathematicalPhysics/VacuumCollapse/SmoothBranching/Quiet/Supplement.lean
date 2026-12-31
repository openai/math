module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Basic operations on quiet caps

Monotonicity, narrowing, zoom and widening.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet

set_option autoImplicit false

public section
noncomputable section
open Extensions

open Cartan _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

section
variable {k l : ℕ∞ω} {m R : ℝ} {d : Data}
  {c : Cap} {K : Set (V 4)} {v : V 4} {h : V 4 → ℝ}
  {α : V 3 → ℝ} {a : ℝ}

/-! ### Weakening -/

lemma Leg.of_le (leg : Leg k m R d c K) (hl : l ≤ k) :
    Leg l m R d c K :=
  { leg with
    vacuum := fun hp => (leg.vacuum hp).mono fun _ hc =>
      { hc with cd_g := hc.cd_g.of_le hl, cd_Ω := hc.cd_Ω.of_le hl, cd_d := hc.cd_d.of_le hl } }

lemma FutureShape.of_le (s : FutureShape k c K h a) (hl : l ≤ k) :
    FutureShape l c K h a :=
  { s with optical := fun hp hh => (s.optical hp hh).mono fun _ he => ⟨he.1.of_le hl, he.2⟩ }

lemma Past.of_le (leg : Past k m R d c K v) (hl : l ≤ k) :
    Past l m R d c K v :=
  { leg with toLeg := leg.toLeg.of_le hl }

lemma Future.of_le (leg : Future k m R d α a c K h) (hl : l ≤ k) :
    Future l m R d α a c K h :=
  { leg with toLeg := leg.toLeg.of_le hl, toFutureShape := leg.toFutureShape.of_le hl }

lemma Chamber.of_le {S g} (ch : Chamber k R d K S g) (hl : l ≤ k) :
    Chamber l R d K S g :=
  { ch with vacuum := fun hx => (ch.vacuum hx).mono fun _ he => ⟨he.1.of_le hl, he.2⟩ }

lemma Leg.restrict (leg : Leg k m R d c K) {K' : Set (V 4)} (hK : K' ⊆ K) :
    Leg k m R d c K' :=
  { leg with
    vacuum := fun hp => leg.vacuum (hK hp)
    inner := fun hp => leg.inner (hK hp)
    outer := fun hp => leg.outer (hK hp) }

lemma Leg.radius_pos (leg : Leg k m R d c K) : 0 < R :=
  lt_of_le_of_lt (mul_nonneg (by norm_num) leg.mass) leg.radius

/-! ### Narrowing -/

lemma grad_sub (g : V 4 → Mat 4 4) (h : V 4 → ℝ) (b : ℝ) :
    Coord.gradUp g (fun p => h p - b) = Coord.gradUp g h := by
  ext p
  simp only [Coord.gradUp, pd, fderiv_sub_const]

namespace FutureShape
variable (s : FutureShape k c K h a) {b a' : ℝ}
include s

lemma high {p} (hp : p ∈ K) (hb : b ≤ a) (hb' : b < h p) :
    ∀ᶠ q in 𝓝 p, b < h q := by
  rcases le_or_gt (h p) a with ha|ha
  · exact (s.optical hp ha).self_of_nhds.1.continuousAt.eventually (lt_mem_nhds hb')
  · exact (s.outside hp ha).mono fun _ => lt_of_le_of_lt hb

lemma low {p} (hp : p ∈ K) (hb : b ≤ a) (hb' : h p < b) :
    ∀ᶠ q in 𝓝 p, h q < b :=
  (s.optical hp (hb'.le.trans hb)).self_of_nhds.1.continuousAt.eventually (gt_mem_nhds hb')

lemma compact_ge (hb : b ≤ a) : IsCompact (K ∩ {p | b ≤ h p}) := by
  refine s.compact.of_isClosed_subset (isClosed_iff_frequently.mpr fun p hf => ?_)
    inter_subset_left
  have hp := isClosed_iff_frequently.mp s.compact.isClosed p (hf.mono fun _ hq => hq.1)
  refine ⟨hp, mem_ofPred.mpr <| le_of_not_gt fun hbp => hf ?_⟩
  exact (s.low hp hb hbp).mono fun _ hq hq' => hq.not_ge hq'.2

lemma compact_le (hb : b ≤ a) : IsCompact (K ∩ {p | h p ≤ b}) := by
  refine s.compact.of_isClosed_subset (isClosed_iff_frequently.mpr fun p hf => ?_)
    inter_subset_left
  have hp := isClosed_iff_frequently.mp s.compact.isClosed p (hf.mono fun _ hq => hq.1)
  refine ⟨hp, mem_ofPred.mpr <| le_of_not_gt fun hbp => hf ?_⟩
  exact (s.high hp hb hbp).mono fun _ hq hq' => hq.not_ge hq'.2

lemma clip (hb : 0 ≤ b) (ha : 0 ≤ a') (hle : b + a' ≤ a) :
    FutureShape k c (K ∩ {p | b ≤ h p}) (fun p => h p - b) a' where
  compact := s.compact_ge ((le_add_of_nonneg_right ha).trans hle)
  local_iff hp := by
    filter_upwards [s.local_iff hp.1] with q hq
    rw [mem_inter_iff, mem_ofPred, hq, sub_nonneg]
    exact ⟨fun ⟨⟨ht,ho,_⟩,hb'⟩ => ⟨ht,ho,hb'⟩,
      fun ⟨ht,ho,hb'⟩ => ⟨⟨ht,ho,hb.trans hb'⟩,hb'⟩⟩
  scri hp := s.scri hp.1
  nonneg := ha
  outside hp ha' := (s.high hp.1 hle (by linarith only [ha'])).mono fun _ hb' => by
    linarith only [hb']
  optical hp hh := by
    filter_upwards [s.optical hp.1 (by linarith only [hh, hle])] with q hq
    refine ⟨hq.1.sub contDiffAt_const, ?_⟩
    rw [Outflow, grad_sub]
    exact hq.2
  transverse hp hh ho := by
    rw [grad_sub]
    exact s.transverse hp.1 (by linarith only [hh, hle]) ho

end FutureShape

namespace Future
variable (leg : Future k m R d α a c K h)
include leg

lemma on_bottom {x : V 3} (hx : tx 0 x ∈ K) :
    h (tx 0 x) = α x ∨ (a < h (tx 0 x) ∧ a < α x) := by
  rcases le_or_gt (α x) a with ha|ha
  · exact .inl (leg.band (leg.bottom.mp hx).2 ha).self_of_nhds
  · exact .inr ⟨leg.off_band hx ha, ha⟩

lemma clip {b a' : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a') (hle : b + a' ≤ a) :
    Future k m R d (fun x => α x - b) a' c (K ∩ {p | b ≤ h p}) (fun p => h p - b) where
  toLeg := leg.toLeg.restrict inter_subset_left
  toFutureShape := leg.toFutureShape.clip hb ha hle
  bottom {x} := by
    have hba : b ≤ a := (le_add_of_nonneg_right ha).trans hle
    rw [mem_inter_iff, mem_ofPred, sub_nonneg]
    constructor
    · rintro ⟨hx,hx'⟩
      refine ⟨(leg.bottom.mp hx).1, ?_⟩
      exact (leg.on_bottom hx).elim (fun he => hx'.trans_eq he) (fun he => hba.trans he.2.le)
    · rintro ⟨hr,hx'⟩
      have hx := leg.bottom.mpr ⟨hr,hb.trans hx'⟩
      refine ⟨hx, ?_⟩
      exact (leg.on_bottom hx).elim (fun he => hx'.trans_eq he.symm) (fun he => hba.trans he.1.le)
  band hb' ha' := (leg.band (hb.trans (sub_nonneg.mp hb')) (by linarith only [ha', hle])).mono
    fun _ he => by rw [he]
  off_band hx ha' := by
    rcases leg.on_bottom hx.1 with he|he
    · rwa [he]
    · linarith only [he.1, hle]
  outer_α hr := by linarith only [leg.outer_α hr, hle]

end Future
end

/-! ### Widening and zoom -/

/-- The widened band contains the original cap at and above the center label;
the center label marks exactly its original aperture-side boundary. -/
structure BandCenter (K : Set (V 4)) (h : V 4 → ℝ) (a : ℝ)
    (K' : Set (V 4)) (h' : V 4 → ℝ) : Prop where
  mem (p) : p ∈ K ↔ p ∈ K' ∧ a/2 ≤ h' p
  label {p} : p ∈ K → (h p = 0 ↔ h' p = a/2)

/-- If `α` is separated away from its zero set, then any leg extends
to both sides of the single outgoing face by a sufficiently thin band. -/
class Widen : Prop where
  centered {k m R d α c K h} (hk : 3 ≤ k)
    (leg : Future k m R d α 0 c K h)
    (below : ∀ x, α x < 0 → ∃ b < 0, ∀ᶠ y in 𝓝 x, α y < b)
    (above : ∀ x, 0 < α x → ∃ b > 0, ∀ᶠ y in 𝓝 x, b < α y)
    (outer : ∃ b > 0, ∀ x, R ≤ rad x → b < α x) :
    ∀ᶠ a in 𝓝[>] 0, ∃ K' h', Future k m R d (fun x => α x + a/2) a c K' h' ∧
      BandCenter K h a K' h'

theorem Widen.future [Widen] {k m R d α c K h} (hk : 3 ≤ k)
    (leg : Future k m R d α 0 c K h)
    (below : ∀ x, α x < 0 → ∃ b < 0, ∀ᶠ y in 𝓝 x, α y < b)
    (above : ∀ x, 0 < α x → ∃ b > 0, ∀ᶠ y in 𝓝 x, b < α y)
    (outer : ∃ b > 0, ∀ x, R ≤ rad x → b < α x) :
    ∀ᶠ a in 𝓝[>] 0, ∃ K' h', Future k m R d (fun x => α x + a/2) a c K' h' := by
  filter_upwards [Widen.centered hk leg below above outer]
  exact fun _ ⟨_, _, h, _⟩ => ⟨_, _, h⟩

class Zoom : Prop where
  past {k m R d c K v} (leg : Past k m R d c K v) (hk : 3 ≤ k)
    (hk' : k ≤ ∞) {r : ℝ} (hr : 0 < r) :
    ∃ c' K' v', Past k (r*m) (r*R)
      (fun x => (d.h (r⁻¹ • x), r⁻¹ • d.k (r⁻¹ • x))) c' K' v'
  future {k m R d α a c K h} (leg : Future k m R d α a c K h) (hk : 3 ≤ k)
    (hk' : k ≤ ∞) {r : ℝ} (hr : 0 < r) :
    ∃ c' K' h', Future k (r*m) (r*R)
      (fun x => (d.h (r⁻¹ • x), r⁻¹ • d.k (r⁻¹ • x)))
      (fun x => α (r⁻¹ • x)) a c' K' h'

/-! ### Carving a nearby compactum

We will repeatedly update caps defined by local inequalities, under
perturbations of the defining functions. Here is the topological part of
that procedure: impose new inequalities locally, retain compactness, and
verify desired properties of the new compacta by checking them eventually
near each point of the old one.
-/

section
variable {ι X : Type*} [TopologicalSpace X] {l : Filter ι} {K : Set X}

lemma tube (hK : IsCompact K) {q : ι → X → Prop}
    (hq : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, q z.1 z.2) :
    ∀ᶠ i in l, ∀ x ∈ K, q i x := by
  have h : ∀ᶠ z in l ×ˢ 𝓝ˢ K, q z.1 z.2 := hK.mem_prod_nhdsSet_of_forall hq
  exact h.curry.mono fun _ hi => hi.self_of_nhdsSet

structure Carved (l : Filter ι) (K : Set X) (p : ι → X → Prop)
    (S : ι → Set X) : Prop where
  iff {x} : x ∈ K → ∀ᶠ z in l ×ˢ 𝓝 x, z.2 ∈ S z.1 ↔ p z.1 z.2
  tight {q : ι → X → Prop} : (∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, q z.1 z.2) →
    ∀ᶠ i in l, ∀ x ∈ S i, q i x
  compact : ∀ᶠ i in l, IsCompact (S i)

lemma Carved.local_iff {p S} (c : Carved l K p S) :
    ∀ᶠ i in l, ∀ x ∈ S i, ∀ᶠ y in 𝓝 x, y ∈ S i ↔ p i y :=
  c.tight fun _ hx => (c.iff hx).eventually_snd

lemma carve [LocallyCompactSpace X] [T2Space X]
    (hK : IsCompact K) (p : ι → X → Prop)
    (upper : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∉ K → ∀ᶠ z in l ×ˢ 𝓝 y, ¬ p z.1 z.2)
    (closed : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, ¬ p z.1 z.2 → ∀ᶠ y in 𝓝 z.2, ¬ p z.1 y) :
    ∃ S, Carved l K p S := by
  have hc : ∀ᶠ z in l ×ˢ 𝓝ˢ K, ¬ p z.1 z.2 → ∀ᶠ y in 𝓝 z.2, ¬ p z.1 y :=
    hK.mem_prod_nhdsSet_of_forall closed
  obtain ⟨A,hA,U,hU,hc'⟩ := eventually_prod_iff.mp hc
  obtain ⟨L,⟨hL,hLc⟩,hsub⟩ := hK.nhdsSet_basis_isCompact.mem_iff.mp
    (inter_mem hU (mem_nhdsSet_iff_forall.mpr upper))
  refine ⟨fun i => L ∩ {x | p i x}, ?_, ?_, ?_⟩
  · intro x hx
    have h : ∀ᶠ y in 𝓝 x, y ∈ L := mem_nhdsSet_iff_forall.mp hL x hx
    exact (tendsto_snd.eventually h).mono fun _ hz => and_iff_right hz
  · intro q hq
    have h : ∀ᶠ i in l, ∀ x ∈ L, p i x → q i x := by
      apply tube hLc
      intro x hx
      by_cases hx' : x ∈ K
      · exact (hq x hx').mono fun _ hz _ => hz
      · exact ((hsub hx).2 hx').mono fun _ hz hp => (hz hp).elim
    exact h.mono fun _ hi x hx => hi x hx.1 hx.2
  · filter_upwards [hA] with i hi
    refine hLc.of_isClosed_subset (isClosed_iff_frequently.mpr fun x hf => ?_) inter_subset_left
    have hx := isClosed_iff_frequently.mp hLc.isClosed x (hf.mono fun _ hy => hy.1)
    refine ⟨hx, ?_⟩
    by_contra hp
    exact hf ((hc' hi (hsub hx).1 hp).mono fun _ hy hy' => hy hy'.2)

end

/-! ### Smoothing the designation off the band -/

lemma cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {P : E → Prop} (hK : IsCompact K)
    (hP : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, P y) :
    ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ (∀ x, u x ∈ Icc 0 1) ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, u y = 1) ∧
      (∀ x, P x ∨ ∀ᶠ y in 𝓝 x, u y = 0) := by
  obtain ⟨f,supp,hf,hfr⟩ := (isOpen_interior (s := {x | P x})).exists_contDiff_support_eq
    (n := ⊤)
  have hpos : ∀ x ∈ K, 0 < f x := fun x hx =>
    (hfr (mem_range_self x)).1.lt_of_ne' <|
      show x ∈ Function.support f by rw [supp]; exact mem_interior_iff_mem_nhds.mpr (hP x hx)
  obtain ⟨a,ha,hb⟩ := hK.exists_forall_le' hf.continuous.continuousOn hpos
  refine ⟨fun x => Real.smoothTransition (4 * f x / a - 1),
    Real.smoothTransition.contDiff.comp (((contDiff_const.mul hf).div_const _).sub contDiff_const),
    fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_⟩
  · intro x hx
    filter_upwards [(hf.continuous.tendsto x).eventually
      (le_mem_nhds ((half_lt_self ha).trans_le (hb x hx)))] with y hy
    exact Real.smoothTransition.one_of_one_le
      (le_sub_iff_add_le.mpr ((le_div_iff₀ ha).mpr (by linarith only [hy])))
  · intro x
    by_cases hx : f x = 0
    · right
      have hx' : f x < a / 4 := hx.trans_lt (by positivity)
      filter_upwards [(hf.continuous.tendsto x).eventually (ge_mem_nhds hx')] with y hy
      exact Real.smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr ((div_le_iff₀ ha).mpr (by linarith only [hy])))
    · exact .inl (interior_subset (supp ▸ show x ∈ Function.support f from hx))

variable {k : ℕ∞ω} {m R : ℝ} {d : Data}
  {c : Cap} {K : Set (V 4)} {h h' : V 4 → ℝ}
  {α : V 3 → ℝ} {a : ℝ}

lemma grad_congr (g : V 4 → Mat 4 4) {p} (he : h' =ᶠ[𝓝 p] h) :
    Coord.gradUp g h' p = Coord.gradUp g h p := by
  simp only [Coord.gradUp, pd, he.fderiv_eq]

lemma Future.mem_of_band (leg : Future k m R d α a c K h) {x}
    (h0 : 0 ≤ α x) (ha : α x ≤ a) : tx 0 x ∈ K ∧ h (tx 0 x) ≤ a := by
  have hr : rad x < R := lt_of_not_ge fun hr => (leg.outer_α hr).not_ge ha
  exact ⟨leg.bottom.mpr ⟨by linarith only [hr, leg.toLeg.radius_pos], h0⟩,
    (leg.band h0 ha).self_of_nhds.trans_le ha⟩

lemma Future.regularize (leg : Future k m R d α a c K h) (hk : k ≤ ∞) :
    ∃ g, Future k m R d α a c K g ∧ ContDiff ℝ k g ∧
      (∀ p ∈ K, h p ≤ a → g =ᶠ[𝓝 p] h) ∧
      (∀ p, a < h p → a < g p) := by
  obtain ⟨u,hu,hur,h1,h0⟩ := cutoff (P := ContDiffAt ℝ k h)
    (leg.toFutureShape.compact_le le_rfl) (fun _ hp => (leg.optical hp.1 hp.2).mono fun _ => And.left)
  let g := fun p => u p * h p + (1 - u p) * (a + 1)
  have ge (p) (hp : p ∈ K) (ha : h p ≤ a) : g =ᶠ[𝓝 p] h := by
    filter_upwards [h1 p ⟨hp,ha⟩] with q hq using by simp [g, hq]
  have ga (p) (ha : a < h p) : a < g p := by
    rcases (hur p).1.eq_or_lt with hp|hp
    · simp [g, hp.symm]
    · dsimp [g]; linarith only [mul_lt_mul_of_pos_left ha hp, (hur p).2]
  have gl {p} (ha : g p ≤ a) : h p ≤ a := le_of_not_gt fun hb => (ga p hb).not_ge ha
  have gc : ContDiff ℝ k g := by
    refine contDiff_iff_contDiffAt.mpr fun p => ?_
    rcases h0 p with hp|hp
    · have uc : ContDiffAt ℝ k u p := (hu.of_le hk).contDiffAt
      exact (uc.mul hp).add ((contDiffAt_const.sub uc).mul contDiffAt_const)
    · apply (contDiffAt_const (c := a + 1)).congr_of_eventuallyEq
      filter_upwards [hp] with q hq using by simp [g, hq]
  refine ⟨g, ?_, gc, ge, ga⟩
  exact {
    leg with
    local_iff := fun {p} hp => by
      have hi : ∀ᶠ q in 𝓝 p, 0 ≤ h q ↔ 0 ≤ g q := by
        rcases le_or_gt (h p) a with ha|ha
        · filter_upwards [ge p hp ha] with q hq using by rw [hq]
        · filter_upwards [leg.outside hp ha] with q hq
          exact iff_of_true (leg.nonneg.trans hq.le) (leg.nonneg.trans (ga q hq).le)
      filter_upwards [leg.local_iff hp, hi] with q hq hq' using by rw [hq, hq']
    outside := fun _ ha => gc.continuous.continuousAt.eventually (lt_mem_nhds ha)
    optical := fun hp ha => by
      filter_upwards [leg.optical hp (gl ha), (ge _ hp (gl ha)).eventuallyEq_nhds] with q hq he
      refine ⟨gc.contDiffAt, ?_⟩
      rw [Outflow, grad_congr _ he]
      exact hq.2
    transverse := fun hp ha ho => by
      rw [grad_congr _ (ge _ hp (gl ha))]
      exact leg.transverse hp (gl ha) ho
    band := fun {x} hα ha => by
      obtain ⟨hp,hp'⟩ := leg.mem_of_band hα ha
      exact ((ge _ hp hp').comp_tendsto ((continuous_const.tx continuous_id).tendsto x)).trans
        (leg.band hα ha)
    off_band := fun hx ha => ga _ (leg.off_band hx ha) }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet
