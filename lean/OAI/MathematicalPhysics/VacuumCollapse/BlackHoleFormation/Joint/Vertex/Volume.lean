module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Polynomial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UrysohnsLemma

/-!
# Vague volume limits of profile type

The densities needn't behave well outside the region under test. Even the
integrals are needed only eventually for each fixed compactly supported test.
A uniqueness-and-gluing lemma takes care of comparing the units chosen on
different patches.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.RealArith

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open MeasureTheory

structure Probe (S : Set X) (φ : X → ℝ) : Prop where
  cont : Continuous φ
  compact : HasCompactSupport φ
  sub : tsupport φ ⊆ S

def density (q : Coeff) (x : X) := (Q q x ^ 4)⁻¹

def mass (φ v : X → ℝ) := ∫ x, (φ * v) x

def Positive (S : Set X) (q : Coeff) := ∀ x ∈ S, 0 < Q q x

structure Vague (S : Set X) (l : Filter ℕ) (v : ℕ → X → ℝ) (q : Coeff) (u : ℕ → ℝ) : Prop where
  positive : Positive S q
  int : ∀ φ, Probe S φ → ∀ᶠ i in l, Integrable (φ * v i)
  limit : ∀ φ, Probe S φ → Tendsto (fun i => mass φ (v i) / u i) l (𝓝 (mass φ (density q)))

variable {S T : Set X} {φ f g : X → ℝ} {p q : Coeff} {x : X}

lemma Probe.mono (hφ : Probe S φ) (h : S ⊆ T) : Probe T φ :=
  ⟨hφ.cont, hφ.compact, hφ.sub.trans h⟩

lemma Probe.mem (hφ : Probe S φ) (hx : φ x ≠ 0) : x ∈ S :=
  hφ.sub (subset_closure hx)

lemma Probe.cont_mul (hφ : Probe S φ) (hf : ∀ x ∈ S, ContinuousAt f x) :
    Continuous (φ * f) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases h : x ∈ tsupport φ
  · exact hφ.cont.continuousAt.mul (hf _ (hφ.sub h))
  · refine continuousAt_const (y := (0 : ℝ)) |>.congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    rw [Pi.mul_apply, hy, Pi.zero_apply, zero_mul]

lemma Probe.int (hφ : Probe S φ) (hf : ∀ x ∈ S, ContinuousAt f x) :
    Integrable (φ * f) :=
  (hφ.cont_mul hf).integrable_of_hasCompactSupport hφ.compact.mul_right

lemma Positive.cont (h : Positive S q) (x) (hx : x ∈ S) : ContinuousAt (density q) x :=
  ((Q_continuous q).continuousAt.pow _).inv₀ (pow_ne_zero _ (h x hx).ne')

/-- Probe nonnegative, positive somewhere. -/
structure Bump (S : Set X) (φ : X → ℝ) : Prop extends Probe S φ where
  nonneg : ∀ x, 0 ≤ φ x
  pos : ∃ x, 0 < φ x

lemma bump (hs : S ∈ 𝓝 x) : ∃ φ, Bump S φ := by
  obtain ⟨φ, he, hc, ht, hp⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    isCompact_singleton isOpen_interior (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hs))
  exact ⟨φ, ⟨φ.continuous, hc, ht.trans interior_subset⟩, fun y => (hp y).1,
    x, (show φ x = 1 from he rfl).symm ▸ zero_lt_one⟩

lemma Bump.mass_pos (hφ : Bump S φ) (hf : ∀ x ∈ S, ContinuousAt f x)
    (hp : ∀ x ∈ S, 0 < f x) : 0 < mass φ f := by
  obtain ⟨x, hx⟩ := hφ.pos
  refine (hφ.cont_mul hf).integral_pos_of_hasCompactSupport_nonneg_nonzero
    hφ.compact.mul_right (fun y => ?_) (mul_pos hx (hp x (hφ.toProbe.mem hx.ne'))).ne'
  by_cases hy : φ y = 0
  · rw [Pi.mul_apply, hy, zero_mul]; exact le_rfl
  exact mul_nonneg (hφ.nonneg y) (hp y (hφ.toProbe.mem hy)).le

lemma Bump.positive (hφ : Bump S φ) (hq : Positive S q) : 0 < mass φ (density q) :=
  hφ.mass_pos hq.cont fun x hx => inv_pos.mpr (pow_pos (hq x hx) _)

private lemma density_le (hf : ∀ x ∈ S, ContinuousAt f x) (hg : ∀ x ∈ S, ContinuousAt g x)
    (h : ∀ φ, Probe S φ → mass φ f = mass φ g) (hs : S ∈ 𝓝 x) :
    f x ≤ g x := by
  have hx : x ∈ S := mem_of_mem_nhds hs
  by_contra! lt
  obtain ⟨φ, hp⟩ := bump (inter_mem hs ((hg _ hx).eventually_lt (hf _ hx) lt))
  have k := hp.toProbe.mono inter_subset_left
  have m : 0 < mass φ (f - g) :=
    hp.mass_pos (fun _ hy => (hf _ hy.1).sub (hg _ hy.1)) fun _ hy => sub_pos.mpr hy.2
  have e : mass φ (f - g) = mass φ f - mass φ g := by
    rw [mass, mul_sub]
    exact integral_sub (k.int hf) (k.int hg)
  rw [e, h φ k, sub_self] at m
  exact m.false

lemma eq_of_mass (hp : Positive S p) (hq : Positive S q)
    (h : ∀ φ, Probe S φ → mass φ (density p) = mass φ (density q)) (hs : S ∈ 𝓝 x) :
    p = q := by
  refine coeff_eq (x := x) ((eventually_eventually_nhds.mpr hs).mono fun y hy => ?_)
  have m := le_antisymm (density_le hp.cont hq.cont h hy)
    (density_le hq.cont hp.cont (fun φ t => (h φ t).symm) hy)
  have k := hy.self_of_nhds
  exact pow_left_inj₀ (hp y k).le (hq y k).le (by decide : 4 ≠ 0) |>.mp (inv_injective m)

lemma Positive.smul (h : Positive S p) {r : ℝ} (hr : 0 < r) : Positive S (r • p) :=
  fun x hx => by rw [Q_smul]; exact mul_pos hr (h x hx)

lemma mass_smul (φ : X → ℝ) (p : Coeff) (r : ℝ) :
    mass φ (density (r • p)) = mass φ (density p) / r ^ 4 := by
  unfold mass
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply, density, Q_smul, mul_pow, mul_inv_rev, div_eq_mul_inv, mul_assoc]

namespace Vague

variable {l : Filter ℕ} {v : ℕ → X → ℝ} {u w : ℕ → ℝ}

lemma mono (h : Vague S l v p u) (ts : T ⊆ S) : Vague T l v p u :=
  ⟨fun _ hx => h.positive _ (ts hx),
    fun _ hp => h.int _ (hp.mono ts), fun _ hp => h.limit _ (hp.mono ts)⟩

lemma scale (h : Vague S l v p u) {r : ℝ} (hr : 0 < r)
    (t : Tendsto (fun i => w i / u i) l (𝓝 (r ^ 4))) :
    Vague S l v (r • p) w := by
  refine ⟨h.positive.smul hr, h.int, fun φ hp => ?_⟩
  rw [mass_smul]
  refine ((h.limit _ hp).div t (pow_pos hr 4).ne').congr' ?_
  filter_upwards [t.eventually_ne (pow_pos hr 4).ne'] with i hi
  exact div_div_div_cancel_right₀ (div_ne_zero_iff.mp hi).2 _ _

lemma overlap [l.NeBot] (h : Vague S l v p u) (g : Vague T l v q w)
    (hx : S ∈ 𝓝 x) (hy : T ∈ 𝓝 x) : (∃ r : ℝ, 0 < r ∧ q = r • p) ∧ Vague S l v q w := by
  have a := h.mono (T := S ∩ T) inter_subset_left
  have b := g.mono (T := S ∩ T) inter_subset_right
  obtain ⟨φ, hp⟩ := bump (inter_mem hx hy)
  have m := hp.positive a.positive
  have n := hp.positive b.positive
  let R := mass φ (density p) / mass φ (density q)
  have k := b.limit _ hp.toProbe
  have t : Tendsto (fun i => w i / u i) l (𝓝 R) := by
    refine ((a.limit _ hp.toProbe).div k n.ne').congr' ?_
    filter_upwards [k.eventually_ne n.ne'] with i hi
    change mass φ (v i) / u i / (mass φ (v i) / w i) = w i / u i
    rw [div_div_div_comm, div_self (div_ne_zero_iff.mp hi).1, one_div, inv_div]
  let r := √(√R)
  have ro : 0 < R := div_pos m n
  have hr : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ro)
  have c : Vague S l v (r • p) w := h.scale hr (by
    rw [show r ^ 4 = R by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt ro.le]]
    exact t)
  have d := c.mono (T := S ∩ T) inter_subset_left
  have e := eq_of_mass b.positive d.positive (fun ψ hj =>
    tendsto_nhds_unique (b.limit _ hj) (d.limit _ hj)) (inter_mem hx hy)
  exact ⟨⟨r, hr, e⟩, e.symm ▸ c⟩

private lemma split (hs : IsOpen S) (ht : IsOpen T) (h : Probe (S ∪ T) φ) :
    ∃ a b, φ = a + b ∧ Probe S a ∧ Probe T b := by
  have k : IsCompact (tsupport φ \ T) := h.compact.diff ht
  obtain ⟨j, hj, kj, sj, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen k hs
    (fun _ hx => (h.sub hx.1).resolve_right hx.2)
  obtain ⟨c, hc, -, sc, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen kj hs sj
  refine ⟨φ * ⇑c, φ * (1 - ⇑c), by rw [mul_sub, mul_one, add_sub_cancel],
    ⟨h.cont.mul c.continuous, h.compact.mul_right, tsupport_mul_subset_right.trans sc⟩,
    h.cont.mul (continuous_const.sub c.continuous), h.compact.mul_right, fun x hx => ?_⟩
  by_contra hn
  have hx' : j x = 1 := hj ⟨tsupport_mul_subset_left hx, hn⟩
  apply notMem_tsupport_iff_eventuallyEq.mpr _ hx
  filter_upwards [j.continuous.continuousAt.eventually_ne (hx' ▸ one_ne_zero)] with y hy
  have : c y = 1 := hc (subset_closure hy)
  simp [this]

private lemma mass_add {a b : X → ℝ} (ha : Integrable (a * f)) (hb : Integrable (b * f)) :
    mass (a+b) f = mass a f + mass b f := by
  rw [mass, add_mul]; exact integral_add ha hb

lemma union (h : Vague S l v p u) (g : Vague T l v p u) (hs : IsOpen S) (ht : IsOpen T) :
    Vague (S ∪ T) l v p u where
  positive x hx := hx.elim (h.positive x) (g.positive x)
  int _ hp := by
    obtain ⟨a,b,rfl,ha,hb⟩ := split hs ht hp
    filter_upwards [h.int _ ha, g.int _ hb] with i hi ki
    rw [add_mul]; exact hi.add ki
  limit _ hp := by
    obtain ⟨a,b,rfl,ha,hb⟩ := split hs ht hp
    rw [mass_add (ha.int h.positive.cont) (hb.int g.positive.cont)]
    refine ((h.limit _ ha).add (g.limit _ hb)).congr' ?_
    filter_upwards [h.int _ ha, g.int _ hb] with i hi ki
    rw [mass_add hi ki, add_div]

end Vague

/-- Propagate a locally constant proposition. -/
lemma propagate (hs : IsPreconnected S) (P : X → Prop)
    (step : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, P x ↔ P y)
    (hx : x ∈ S) (hp : P x) (y) (hy : y ∈ S) : P y :=
  (hs.induction₂ (fun x y => P x ↔ P y)
    (fun x h => (step x h).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) hx hy).mp hp

lemma Vague.glue {l : Filter ℕ} [l.NeBot] {v : ℕ → X → ℝ} {u : ℕ → ℝ}
    (hs : IsPreconnected S)
    (loc : ∀ y ∈ S, ∃ T ∈ 𝓝 y, ∃ p w, Vague T l v p w)
    (hx : x ∈ S) (start : ∃ T ∈ 𝓝 x, Vague T l v q u) :
    Vague S l v q u := by
  -- First fix a single choice of units.
  have near : ∀ y ∈ S, ∃ T ∈ 𝓝 y, Vague T l v q u := by
    refine propagate hs (fun y => ∃ T ∈ 𝓝 y, Vague T l v q u) ?_ hx start
    intro y hy
    obtain ⟨T,hT,p,w,g⟩ := loc y hy
    filter_upwards [eventually_eventually_nhds.mpr hT] with z hz
    exact ⟨fun ⟨_,n,h⟩ => ⟨T,hz,(g.overlap h hT n).2⟩,
      fun ⟨_,n,h⟩ => ⟨T,hT,(g.overlap h hz n).2⟩⟩
  have open_near (y) (hy : y ∈ S) : ∃ T, IsOpen T ∧ y ∈ T ∧ Vague T l v q u := by
    obtain ⟨T,n,h⟩ := near y hy
    exact ⟨_, isOpen_interior, mem_interior_iff_mem_nhds.mpr n, h.mono interior_subset⟩
  have atProbe (φ) (hp : Probe S φ) : ∃ T, Probe T φ ∧ Vague T l v q u := by
    have : ∃ T, IsOpen T ∧ tsupport φ ⊆ T ∧ Vague T l v q u := by
      apply IsCompact.induction_on hp.compact (p := fun K =>
        ∃ T, IsOpen T ∧ K ⊆ T ∧ Vague T l v q u)
      · obtain ⟨_,o,-,h⟩ := open_near x hx
        exact ⟨_, o, empty_subset _, h⟩
      · exact fun _ _ s ⟨_,o,m,h⟩ => ⟨_,o,s.trans m,h⟩
      · exact fun _ _ ⟨_,o,m,h⟩ ⟨_,p,n,g⟩ =>
          ⟨_,o.union p,union_subset_union m n,h.union g o p⟩
      · intro y hy
        obtain ⟨T,o,m,h⟩ := open_near y (hp.sub hy)
        exact ⟨T, mem_nhdsWithin_of_mem_nhds (o.mem_nhds m), T,o,Subset.rfl,h⟩
    exact this.imp fun _ ⟨_,m,h⟩ => ⟨⟨hp.cont,hp.compact,m⟩,h⟩
  refine ⟨fun y hy => ?_, fun φ hp => ?_, fun φ hp => ?_⟩
  · obtain ⟨_,_,m,h⟩ := open_near y hy
    exact h.positive _ m
  · obtain ⟨_,p,h⟩ := atProbe φ hp
    exact h.int _ p
  · obtain ⟨_,p,h⟩ := atProbe φ hp
    exact h.limit _ p

lemma compact_integral {ι : Type} {l : Filter ι} {G : ι → X → ℝ}
    (hc : IsCompact S) (hf : ContinuousOn f S)
    (hg : ∀ᶠ i in l, IntegrableOn (G i) S)
    (h : ∀ x ∈ S, Tendsto (fun z => G z.1 z.2) (l ×ˢ 𝓝[S] x) (𝓝 (f x))) :
    Tendsto (fun i => ∫ x in S, G i x) l (𝓝 (∫ x in S, f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let r := ε / (volume.real S + 1)
  have hm : 0 < volume.real S + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  have hr : 0 < r := div_pos hε hm
  have k : ∀ᶠ i in l, ∀ x ∈ S, dist (G i x) (f x) < r := by
    apply ev_all_ultra
    intro u hu x
    rw [Ultrafilter.eventually_imp]
    intro hx
    obtain ⟨y, hy, k⟩ := compact_lim hc hx
    have hyx : Tendsto x u (𝓝[S] y) := tendsto_nhdsWithin_iff.mpr ⟨k, hx⟩
    exact (((h y hy).comp ((tendsto_id.mono_left hu).prodMk hyx)).dist
      ((hf y hy).tendsto.comp hyx)).eventually (gt_mem_nhds (by rw [dist_self]; exact hr))
  filter_upwards [k, hg] with i hi g
  rw [dist_eq_norm, ← integral_sub g (hf.integrableOn_compact hc)]
  refine (norm_setIntegral_le_of_norm_le_const hc.measure_lt_top
    (fun x hx => (dist_eq_norm (G i x) (f x) ▸ (hi x hx)).le)).trans_lt ?_
  rarith [hr, show r * (volume.real S + 1) = ε from div_mul_cancel₀ _ hm.ne']

lemma Probe.mass_eq (h : Probe S φ) (f : X → ℝ) :
    mass φ f = ∫ x in S, (φ * f) x :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx =>
    mul_eq_zero_of_left (of_not_not fun hne => hx (h.mem hne)) _).symm

lemma density_mass_cont (hφ : Probe S φ) :
    ContinuousOn (fun p => mass φ (density p)) {p | Positive S p} := by
  let K := tsupport φ
  have k : Probe K φ := ⟨hφ.cont, hφ.compact, Subset.rfl⟩
  simp_rw [k.mass_eq]
  intro p hp
  change Positive S p at hp
  refine compact_integral hφ.compact (hφ.cont_mul hp.cont).continuousOn
    (eventually_nhdsWithin_of_forall (fun q (hq : Positive S q) => (hφ.int hq.cont).integrableOn)) ?_
  intro x hx
  have h := (tendsto_snd (f := 𝓝[{q | Positive S q}] p)
    (g := 𝓝[K] x)).mono_right nhdsWithin_le_nhds
  exact ((hφ.cont.tendsto x).comp h).mul
    (((Q_tendsto p x (tendsto_fst.mono_right nhdsWithin_le_nhds) h).pow 4).inv₀
      (pow_ne_zero _ (hp _ (hφ.sub hx)).ne'))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
