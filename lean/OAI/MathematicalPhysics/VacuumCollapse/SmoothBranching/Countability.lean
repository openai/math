module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Analysis.Normed.Affine.AddTorsor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Second countability from a continuous Lorentz metric

Supplement concerning the scope of “continuous space-time extension”. Simultaneously applies to many other competitors. See
`lor_second_countable` below.

Idea: a countable Skolem hull of chart labels is enough to cover the
manifold. A hypothetical frontier in a normalized chart would also be
reached in a selected chart: gluing along a little “handle” strictly
inside the covered region, and continuing the transition via timelike
segments. Key locally quantitative step: one doesn't need a priori
control on boosts. Even a segment whose velocity becomes hugely
boosted cannot exit a large coordinate box here: a very long timelike
chord would form in the overlap in one chart, impossible in the other.
Only uses close control of the metric in C⁰.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Set Metric Topology TopologicalSpace

open scoped RealArith
namespace LorCountability

noncomputable section

local notation "K" => (100000 : ℝ)
local notation "α" => ((1 + 1 / 1000000) : ℝ)
local notation "δ" => ((1 / 1000000000) : ℝ)
local notation "I" => Icc (0 : ℝ) 1

open AffineMap (lineMap lineMap_apply_zero lineMap_apply_one)

lemma leftI : (0 : ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
lemma rightI : (1 : ℝ) ∈ I := right_mem_Icc.mpr zero_le_one

variable {E : Type*} [NormedAddCommGroup E]
local notation "V" => ℝ × E

lemma dt (a b : V) : |a.1 - b.1| ≤ dist a b := by
  rw [Prod.dist_eq, ← Real.dist_eq]
  exact le_max_left _ _

lemma ds (a b : V) : dist a.2 b.2 ≤ dist a b := by
  rw [Prod.dist_eq]
  exact le_max_right _ _

/-! ## Lorentzian estimates in a box -/

def Model (v : V) (q : ℝ) : Prop :=
  |q - (v.1 ^ 2 - ‖v.2‖ ^ 2)| ≤ δ * ‖v‖ ^ 2

lemma Model.cone {v : V} {q : ℝ} (h : Model v q) (hq : 0 < q) :
    ‖v‖ < α * |v.1| ∧ q ≤ 2 * v.1 ^ 2 := by
  have hl := (abs_le.mp h).2
  have ht := sq_nonneg v.1
  have hd := sq_abs v.1
  suffices ‖v‖ ^ 2 < (α * |v.1|) ^ 2 ∧ q ≤ 2 * v.1 ^ 2 from
    ⟨(sq_lt_sq₀ (norm_nonneg _) (mul_nonneg (by rarith) (abs_nonneg _))).mp this.1, this.2⟩
  rw [Prod.norm_def, Real.norm_eq_abs] at hl ⊢
  rcases max_choice |v.1| ‖v.2‖ with e | e <;> rw [e] at hl ⊢ <;>
    constructor <;> rarith [hl, ht, hd, hq, sq_nonneg ‖v.2‖]

def Margin (r : ℝ) (a b : V) : Prop :=
  dist b.2 a.2 + r / 2 ≤ |b.1 - a.1| ∧ dist b a ≤ 2 * K * r

lemma Margin.long {a b : V} {q r : ℝ} (h : Margin r a b)
    (hm : Model (b-a) q) (hr : 0 < r) :
    0 < q ∧ r / 4 * dist b a ≤ q := by
  obtain ⟨hl, hu⟩ := h
  have hd := dist_nonneg (x := b.2) (y := a.2)
  have hlt : 0 < |b.1 - a.1| := by rarith [hr, hd, hl]
  have hle : dist b.2 a.2 ≤ |b.1 - a.1| := by rarith [hr, hl]
  have he : dist b a = |b.1 - a.1| := by rw [Prod.dist_eq, Real.dist_eq, max_eq_left hle]
  have hb := (abs_le.mp hm).1
  rw [Prod.snd_sub, Prod.fst_sub, ← dist_eq_norm, ← dist_eq_norm] at hb
  rw [he] at hu hb ⊢
  have : r / 4 * |b.1 - a.1| ≤ q := by
    rarith [hb, sq_abs (b.1 - a.1), hl * hlt, hu * hlt, hr * hlt, hd * hle]
  exact ⟨(mul_pos (by rarith [hr]) hlt).trans_le this, this⟩

/-- Coordinate displacement bound along a timelike curve in a chart. -/
def Causal (p : ℝ → V) (τ : ℝ) : Prop :=
  ∃ σ : ℝ, |σ| = 1 ∧ ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, s ≤ t →
    dist (p t) (p s) ≤ α * (σ * ((p t).1 - (p s).1))

lemma Causal.bound {p : ℝ → V} (hc : Causal p 1) {t : ℝ} (ht : t ∈ I) :
    dist (p t) (p 0) ≤ 2 * dist (p 1) (p 0) := by
  obtain ⟨σ, hσ, h⟩ := hc
  have hd : σ * ((p 1).1 - (p 0).1) ≤ dist (p 1) (p 0) := by
    apply (le_abs_self _).trans
    rw [abs_mul, hσ, one_mul]; exact dt _ _
  rarith [h 0 leftI t ht ht.1, h t ht 1 rightI ht.2, hd,
    dist_nonneg (x := p 1) (y := p t), dist_nonneg (x := p 1) (y := p 0)]

lemma darboux_sign {f f' : ℝ → ℝ} {s : Set ℝ} (hs : s.OrdConnected)
    (h : ∀ t ∈ s, HasDerivAt f (f' t) t) (hn : ∀ t ∈ s, f' t ≠ 0) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ t ∈ s, σ * f' t = |f' t| := by
  by_cases hn' : ∀ t ∈ s, 0 ≤ f' t
  · exact ⟨1, abs_one, fun t ht => by rw [one_mul, abs_of_nonneg (hn' _ ht)]⟩
  push Not at hn'
  obtain ⟨u, hu, hu'⟩ := hn'
  refine ⟨-1, by simp, fun t ht => ?_⟩
  suffices f' t ≤ 0 by rw [abs_of_nonpos this, neg_one_mul]
  by_contra! he
  have c : (f' '' s).OrdConnected :=
    hs.image_hasDerivWithinAt fun t ht => (h _ ht).hasDerivWithinAt
  obtain ⟨x, hx, hx'⟩ :=
    c.out (mem_image_of_mem _ hu) (mem_image_of_mem _ ht) ⟨hu'.le, he.le⟩
  exact hn x hx hx'

/-- Set an anchor a little behind the initial point. The chord to it
gains timelike margin, uniformly even for quite long curves. -/
lemma Causal.anchor {p : ℝ → V} {τ r : ℝ} (hc : Causal p τ)
    (hp : ∀ t ∈ Icc 0 τ, dist (p t) (p 0) ≤ K * r) (hr : 0 < r) :
    ∃ a, dist a (p 0) ≤ r ∧ ∀ t ∈ Icc 0 τ, Margin r a (p t) := by
  obtain ⟨σ, hσ, h⟩ := hc
  let a := ((p 0).1 - σ * r, (p 0).2)
  have ha : dist a (p 0) ≤ r := by
    rw [Prod.dist_eq, Real.dist_eq]
    change max |(p 0).1 - σ * r - (p 0).1| (dist (p 0).2 (p 0).2) ≤ r
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, hσ, abs_of_pos hr,
      one_mul, dist_self]
    exact max_le le_rfl hr.le
  refine ⟨a, ha, fun t ht => ?_⟩
  constructor
  · have hc := h 0 (left_mem_Icc.mpr (ht.1.trans ht.2)) _ ht ht.1
    have hd : σ * ((p t).1 - (p 0).1) + r ≤ |(p t).1 - a.1| := by
      have he : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
      calc
        _ = σ * ((p t).1 - a.1) := by dsimp [a]; rarith [he * r]
        _ ≤ _ := by apply (le_abs_self _).trans; rw [abs_mul, hσ, one_mul]
    rarith [hc, hd, hp t ht, ds (p t) (p 0), hr]
  · rarith [dist_triangle_right (p t) a (p 0), hp t ht, ha, hr]

variable [NormedSpace ℝ E]

/-- Along a curve with timelike derivative and squared proper speed
bounded below by `m`: coordinate displacement and length estimates. -/
lemma curve {p v : ℝ → V} {m τ : ℝ}
    (hd : ∀ t ∈ Icc 0 τ, HasDerivAt p (v t) t)
    (h : ∀ t ∈ Icc 0 τ, ‖v t‖ < α * |(v t).1| ∧ m ≤ 2 * (v t).1 ^ 2) :
    Causal p τ ∧ (τ = 1 → m ≤ 2 * dist (p 1) (p 0) ^ 2) := by
  have hf : ∀ t ∈ Icc 0 τ, HasDerivAt (fun x => (p x).1) ((v t).1) t := fun t ht =>
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt _ (hd _ ht)
  constructor
  · have hn : ∀ t ∈ Icc 0 τ, (v t).1 ≠ 0 := by
      intro t ht hz
      have := (h _ ht).1
      rw [hz, abs_zero] at this
      rarith [this, norm_nonneg (v t)]
    obtain ⟨σ, hσ, he⟩ := darboux_sign ordConnected_Icc hf hn
    refine ⟨σ, hσ, fun s hs t ht hst => ?_⟩
    let B (x : ℝ) := α * (σ * ((p x).1 - (p s).1))
    have sub : Icc s t ⊆ Icc 0 τ := Icc_subset_Icc hs.1 ht.2
    have df : ∀ x ∈ Icc s t, HasDerivAt (fun x => p x - p s) (v x) x := fun x hx =>
      (hd _ (sub hx)).sub_const _
    have db : ∀ x ∈ Icc s t, HasDerivAt B (α * (σ * (v x).1)) x := fun x hx =>
      (((hf _ (sub hx)).sub_const _).const_mul σ).const_mul α
    rw [dist_eq_norm]
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (fun x hx => (df x hx).continuousAt.continuousWithinAt)
      (fun x hx => (df x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (by simp [B])
      (fun x hx => (db x hx).continuousAt.continuousWithinAt)
      (fun x hx => (db x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      ?_ (right_mem_Icc.mpr hst)
    intro x hx
    have hx' := sub (Ico_subset_Icc_self hx)
    rw [he _ hx']
    exact (h _ hx').1.le
  · rintro rfl
    obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => hf x (Ioo_subset_Icc_self hx))
    rw [sub_zero, div_one] at ht'
    apply (h _ (Ioo_subset_Icc_self ht)).2.trans
    rw [ht']
    obtain ⟨lo, up⟩ := abs_le.mp (dt (p 1) (p 0))
    rarith [sq_le_sq' lo up]

variable {M : Type*} [TopologicalSpace M]

local notation "Chart" => OpenPartialHomeomorph (ℝ × E) M

/-- Timelike segment comparison on the overlap, from the f to the g chart.
Out to any intermediate time `τ`; for the full segment we include
the length bound. -/
def Link (f g : Chart) : Prop :=
  ∀ {a b : V} {r τ : ℝ}, 0 < r → Margin r a b →
    (∀ t ∈ Icc 0 τ, lineMap a b t ∈ f.source ∧ f (lineMap a b t) ∈ g.target) →
    let p (t : ℝ) := g.symm (f (lineMap a b t))
    Causal p τ ∧ (τ = 1 → r / 4 * dist b a ≤ 2 * dist (p 1) (p 0) ^ 2)

lemma mkLink {f g : Chart} {q q' : (V) → (V) → ℝ}
    (hm : ∀ x ∈ f.source, ∀ v, Model v (q x v))
    (hm' : ∀ x ∈ g.source, ∀ v, Model v (q' x v))
    (hd : ∀ x ∈ f.source, f x ∈ g.target →
      DifferentiableAt ℝ (g.symm ∘ f) x ∧
      ∀ v, q' (g.symm (f x)) (fderiv ℝ (g.symm ∘ f) x v) = q x v) :
    Link f g := by
  intro a b r τ hr hmar h p
  apply curve (v := fun t => fderiv ℝ (g.symm ∘ f) (lineMap a b t) (b - a))
  · intro t ht
    obtain ⟨hf, hg⟩ := h t ht
    exact (hd _ hf hg).1.hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  · intro t ht
    obtain ⟨hf, hg⟩ := h t ht
    obtain ⟨hp, hl⟩ := hmar.long (hm _ hf _) hr
    rw [← (hd _ hf hg).2] at hp hl
    obtain ⟨hc, hu⟩ := (hm' _ (g.map_target hg) _).cone hp
    exact ⟨hc, hl.trans hu⟩

/-! ## Continuous induction -/

section Boxes
omit [NormedSpace ℝ E]

def Inside (f : Chart) (z : V) (R : ℝ) (p : M) : Prop :=
  p ∈ f.target ∧ dist (f.symm p) z ≤ R

lemma Inside.mk {f : Chart} {x z : V} {R : ℝ}
    (hs : x ∈ f.source) (hx : dist x z ≤ R) :
    Inside f z R (f x) :=
  ⟨f.map_source hs, by rwa [f.left_inv hs]⟩

lemma Inside.mono {f : Chart} {z : V} {R S : ℝ} {p : M}
    (h : Inside f z R p) (hle : R ≤ S) :
    Inside f z S p :=
  ⟨h.1, h.2.trans hle⟩

lemma Inside.closed [ProperSpace E] [T2Space M] {f : Chart} {z : V} {R : ℝ}
    (h : closedBall z R ⊆ f.source) :
    IsClosed {p | Inside f z R p} := by
  have e : {p | Inside f z R p} = f '' closedBall z R := by
    ext p
    constructor
    · exact fun hp => ⟨_, hp.2, f.right_inv hp.1⟩
    · rintro ⟨_, hx, rfl⟩
      exact Inside.mk (h hx) hx
  rw [e]
  exact ((isCompact_closedBall _ _).image_of_continuousOn (f.continuousOn.mono h)).isClosed

/-- If staying in the box to some time implies staying away from its
wall at that time, propagate staying in the box. Uniform in a parameter s. -/
lemma propagate [ProperSpace E] [T2Space M] {f : Chart} {z : V} {R τ : ℝ}
    (hbox : closedBall z R ⊆ f.source) (H : ℝ × ℝ → M)
    (hc : ∀ t ∈ Icc 0 τ, ∀ s ∈ I, ContinuousAt H (t, s))
    (base : ∀ s ∈ I, Inside f z R (H (0, s)))
    (step : ∀ t ∈ Icc 0 τ,
      (∀ u ∈ Icc 0 t, ∀ s ∈ I, Inside f z R (H (u, s))) →
      ∀ s ∈ I, dist (f.symm (H (t, s))) z < R) :
    ∀ t ∈ Icc 0 τ, ∀ s ∈ I, Inside f z R (H (t, s)) := by
  let A := {t | ∀ s ∈ I, Inside f z R (H (t, s))}
  have cl : IsClosed (A ∩ Icc 0 τ) := by
    refine isClosed_of_closure_subset fun t ht =>
      ⟨?_, closure_minimal inter_subset_right isClosed_Icc ht⟩
    intro s hs
    have ct : ContinuousOn (fun t => H (t, s)) (Icc 0 τ) := fun u hu =>
      ((hc u hu s hs).comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl).continuousWithinAt
    refine (closure_minimal ?_
      (ct.preimage_isClosed_of_isClosed isClosed_Icc (Inside.closed hbox)) ht).2
    exact fun u hu => ⟨hu.2, hu.1 s hs⟩
  suffices Icc 0 τ ⊆ A from fun _ ht => this ht
  apply cl.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset base
  intro t ht ih
  have ht' := Ico_subset_Icc_self ht
  let N := f.target ∩ f.symm ⁻¹' ball z R
  have hn : IsOpen N := f.symm.isOpen_inter_preimage isOpen_ball
  have sub : {t} ×ˢ I ⊆ interior (H ⁻¹' N) := by
    rintro ⟨_, s⟩ ⟨rfl : _ = _, hs⟩
    refine mem_interior_iff_mem_nhds.mpr
      ((hc _ ht' _ hs).preimage_mem_nhds (hn.mem_nhds ?_))
    exact ⟨(ih (right_mem_Icc.mpr ht.1) _ hs).1, step _ ht' (fun _ h => ih h) _ hs⟩
  obtain ⟨U, W, ho, -, htU, hW, huw⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior sub
  apply mem_nhdsWithin_of_mem_nhds
  apply Filter.mem_of_superset (ho.mem_nhds (htU rfl))
  intro u hu s hs
  have : (u, s) ∈ H ⁻¹' N := interior_subset (huw ⟨hu, hW hs⟩)
  exact ⟨this.1, (mem_ball.mp this.2).le⟩

end Boxes

/-! ## Quantitative overlap -/

section Overlap
variable [ProperSpace E] [T2Space M]
variable {f g : OpenPartialHomeomorph (ℝ × E) M} {z u : ℝ × E} {r : ℝ}

/-- Key confinement step. A causal path `p` in the big g-box is
known also to be in the small f-box, along with the whole g-handle
(ball of radius r about its initial point). Then it doesn't reach
the wall of the big g-box. Use an anchor in the handle and sweep
out chords to it. -/
lemma confinement
    (hr : 0 < r)
    (hf : closedBall z (K * r) ⊆ f.source)
    (hg : closedBall u (K * r) ⊆ g.source)
    (handle : ∀ v, dist v u ≤ r → Inside f z (17 * r) (g v))
    (hgf : Link g f)
    {τ : ℝ} (hτ : 0 ≤ τ) {p : ℝ → V} (h0 : p 0 = u)
    (c : Causal p τ)
    (cp : ∀ t ∈ Icc 0 τ, ContinuousAt p t)
    (dp : ∀ t ∈ Icc 0 τ, dist (p t) u ≤ K * r)
    (ip : ∀ t ∈ Icc 0 τ, Inside f z (17 * r) (g (p t))) :
    dist (p τ) u < K * r := by
  subst u
  obtain ⟨a, ha, hm⟩ := c.anchor dp hr
  let H (b : ℝ × ℝ) := g (lineMap a (p b.1) b.2)
  have src : ∀ t ∈ Icc 0 τ, ∀ s ∈ I, lineMap a (p t) s ∈ g.source := by
    have : dist a (p 0) ≤ K * r := by rarith [ha, hr]
    exact fun t ht s hs => hg ((convex_closedBall _ _).mapsTo_lineMap this (dp t ht) hs)
  have est : ∀ t ∈ Icc 0 τ, (∀ s ∈ I, Inside f z (K * r) (H (t, s))) →
      (∀ s ∈ I, dist (f.symm (H (t, s))) z < K * r) ∧ dist (p t) (p 0) < K * r := by
    intro t ht hh
    let q (s : ℝ) := f.symm (H (t, s))
    obtain ⟨cq, hl⟩ := hgf (τ := 1) hr (hm t ht)
      (fun s hs => ⟨src t ht s hs, (hh s hs).1⟩)
    have q0 : dist (q 0) z ≤ 17 * r := by
      simpa only [q, H, lineMap_apply_zero] using (handle _ ha).2
    have q1 : dist (q 1) z ≤ 17 * r := by
      simpa only [q, H, lineMap_apply_one] using (ip _ ht).2
    have dq : dist (q 1) (q 0) ≤ 34 * r := by
      rarith [dist_triangle_right (q 1) (q 0) z, q0, q1]
    constructor
    · intro s hs
      rarith [dist_triangle (q s) (q 0) z, q0, dq, cq.bound hs, hr]
    · have sq := (sq_le_sq₀ dist_nonneg (by rarith [hr])).mpr dq
      have short : dist (p t) a ≤ 10000 * r :=
        le_of_mul_le_mul_left (by rarith [sq, hl rfl, sq_nonneg r]) hr
      rarith [short, ha, dist_triangle (p t) a (p 0), hr]
  have tend := right_mem_Icc.mpr hτ
  refine (est _ tend (propagate hf H ?_ ?_ ?_ _ tend)).2
  · intro t ht s hs
    exact (g.continuousAt (src t ht s hs)).comp_of_eq (continuousAt_const.lineMap
      ((cp t ht).comp_of_eq continuousAt_fst rfl) continuousAt_snd) rfl
  · intro s hs
    refine (handle _ ?_).mono (by rarith [hr])
    exact (convex_closedBall _ _).mapsTo_lineMap ha (mem_closedBall_self hr.le) hs
  · exact fun t ht ih => (est _ ht (ih _ (right_mem_Icc.mpr ht.1))).1

/-- If a whole g-handle is in the small f-box, points of the small
f-box reached from the handle's center with timelike margin are in the g chart. -/
lemma overlap
    (hr : 0 < r)
    (hf : closedBall z (K * r) ⊆ f.source)
    (hg : closedBall u (K * r) ⊆ g.source)
    (handle : ∀ v, dist v u ≤ r → Inside f z (17 * r) (g v))
    (hfg : Link f g)
    (hgf : Link g f)
    {x : V} (hx : dist x z ≤ 17 * r)
    (hm : Margin r (f.symm (g u)) x) :
    f x ∈ g.target := by
  let w := f.symm (g u)
  let H (t : ℝ) := f (lineMap w x t)
  let p := g.symm ∘ H
  have hu := handle u (by rw [dist_self]; exact hr.le)
  have hu' := mem_closedBall_self (x := u) (show 0 ≤ K * r by rarith [hr])
  have h0 : H 0 = g u := by simpa only [H, w, lineMap_apply_zero] using f.right_inv hu.1
  have p0 : p 0 = u := by unfold p; rw [Function.comp_apply, h0, g.left_inv (hg hu')]
  have hd : ∀ t ∈ I, lineMap w x t ∈ closedBall z (17 * r) :=
    fun _ ht => (convex_closedBall _ _).mapsTo_lineMap hu.2 hx ht
  have src : ∀ t ∈ I, lineMap w x t ∈ f.source :=
    fun _ ht => hf (closedBall_subset_closedBall (by rarith [hr]) (hd _ ht))
  have hc : ∀ t ∈ I, ContinuousAt H t := fun _ ht =>
    (f.continuousAt (src _ ht)).comp AffineMap.hasDerivAt_lineMap.continuousAt
  suffices H 1 ∈ g.target by simpa only [H, lineMap_apply_one] using this
  refine (propagate hg (fun b => H b.1)
    (fun _ ht _ _ => (hc _ ht).comp_of_eq continuousAt_fst rfl) ?_ ?_ _ rightI _ leftI).1
  · intro s _
    change Inside _ _ _ (H 0)
    rw [h0]
    exact Inside.mk (hg hu') hu'
  · intro τ hτ ih _ _
    have sub : Icc 0 τ ⊆ I := Icc_subset_Icc le_rfl hτ.2
    have tgt : ∀ t ∈ Icc 0 τ, H t ∈ g.target := fun _ ht => (ih _ ht _ leftI).1
    have c : Causal p τ :=
      (hfg hr hm (fun _ ht => ⟨src _ (sub ht), tgt _ ht⟩)).1
    refine confinement hr hf hg handle hgf hτ.1 p0 c
      (fun _ ht => (g.symm.continuousAt (tgt _ ht)).comp (hc _ (sub ht)))
      (fun _ ht => (ih _ ht _ leftI).2) ?_
    intro t ht
    rw [show g (p t) = H t from g.right_inv (tgt _ ht)]
    exact Inside.mk (src _ (sub ht)) (hd _ (sub ht))

end Overlap

/-! ## Saturation -/

lemma countable_hull {X : Type*} (F : X → X → Set X)
    (h : ∀ x y, (F x y).Countable) (a : X) :
    ∃ D : Set X, D.Countable ∧ a ∈ D ∧
      ∀ x ∈ D, ∀ y ∈ D, F x y ⊆ D := by
  let s : ℕ → Set X := Nat.rec {a} fun _ d => d ∪ ⋃ x ∈ d, ⋃ y ∈ d, F x y
  have hc (n : ℕ) : (s n).Countable := by
    induction n with
    | zero => exact countable_singleton _
    | succ _ ih =>
      exact ih.union (ih.biUnion fun x _ => ih.biUnion fun y _ => h x y)
  have hm : Monotone s :=
    monotone_nat_of_le_succ fun _ => subset_union_left
  refine ⟨⋃ n, s n, countable_iUnion hc, mem_iUnion.mpr ⟨0, rfl⟩, ?_⟩
  intro x hx y hy z hz
  obtain ⟨m, hm'⟩ := mem_iUnion.mp hx
  obtain ⟨n, hn'⟩ := mem_iUnion.mp hy
  obtain ⟨k, l, r⟩ := hm.directed_le m n
  exact mem_iUnion.mpr ⟨k + 1, Or.inr (mem_iUnion₂.mpr
    ⟨x, l hm', mem_iUnion₂.mpr ⟨y, r hn', hz⟩⟩)⟩

variable {ι : Type*}

section
omit [NormedSpace ℝ E]

/-- The chart offers an r-handle inside W. -/
def Offers (f : Chart) (r : ℝ) (W : Set M) : Prop :=
  0 < r ∧ ∃ u, closedBall u (K * r) ⊆ f.source ∧ f '' closedBall u r ⊆ W

/-- For any open W inside U, any offer there can also be
made by a chart whose entire image is in U. -/
def Saturated (c : ι → Chart) (U : Set M) : Prop :=
  ∀ W : Set M, IsOpen W → W ⊆ U → ∀ r : ℚ,
    (∃ i, Offers (c i) r W) →
      ∃ j, Offers (c j) r W ∧ (c j).target ⊆ U

lemma saturate [ProperSpace E] (c : ι → Chart) (i₀ : ι) (hne : (c i₀).target.Nonempty) :
    ∃ U, IsOpen U ∧ U.Nonempty ∧
      (U = univ → SecondCountableTopology M) ∧ Saturated c U := by
  have hex (W : Set M) (r : ℚ) :
      ∃ j, (c j).target.Nonempty ∧
        ((∃ i, Offers (c i) r W) → Offers (c j) r W) := by
    by_cases h : ∃ i, Offers (c i) r W
    · obtain ⟨j, hj⟩ := h
      refine ⟨j, ?_, fun _ => hj⟩
      obtain ⟨hr, u, hu, -⟩ := hj
      exact ⟨_, (c j).map_source (hu (mem_closedBall_self (by rarith [hr])))⟩
    · exact ⟨i₀, hne, fun he => (h he).elim⟩
  choose pick pne po using hex
  -- Each set in D adds to D (at least) the basis of each chart it picks.
  let B := countableBasis (ℝ × E)
  let F (W W' : Set M) := insert (W ∪ W')
    (⋃ r, (fun s => c (pick W r) '' s) '' B)
  have fc (W W') : (F W W').Countable :=
    (countable_iUnion fun _ => (countable_countableBasis _).image _).insert _
  obtain ⟨D, dc, de, dh⟩ := countable_hull F fc ∅
  let U := ⋃ W ∈ D, ⋃ r, (c (pick W r)).target
  let A := {W ∈ D | IsOpen W}
  have basis (p : M) (hp : p ∈ U) (T : Set M) (pt : p ∈ T) (ot : IsOpen T) :
      ∃ S ∈ A, p ∈ S ∧ S ⊆ T := by
    obtain ⟨W, wd, hw⟩ := mem_iUnion₂.mp hp
    obtain ⟨r, hr⟩ := mem_iUnion.mp hw
    let f := c (pick W r)
    have ht : f.symm p ∈ f.source ∩ f ⁻¹' T :=
      ⟨f.map_target hr, mem_preimage.mpr (by rwa [f.right_inv hr])⟩
    obtain ⟨s, sb, ps, st⟩ := (isBasis_countableBasis _).exists_subset_of_mem_open ht
      (f.isOpen_inter_preimage ot)
    have sd : f '' s ∈ D :=
      dh W wd _ de (Or.inr (mem_iUnion.mpr ⟨r, s, sb, rfl⟩))
    have os := f.isOpen_image_of_subset_source (isOpen_of_mem_countableBasis sb)
      (fun _ h => (st h).1)
    exact ⟨_, ⟨sd, os⟩, ⟨_, ps, f.right_inv hr⟩, image_subset_iff.mpr fun _ h => (st h).2⟩
  have sub (W : Set M) (wd : W ∈ D) (r : ℚ) : (c (pick W r)).target ⊆ U :=
    fun _ h => mem_iUnion₂.mpr ⟨W, wd, mem_iUnion.mpr ⟨r, h⟩⟩
  refine ⟨U, ?_, (pne _ _).mono (sub _ de 0), ?_, ?_⟩
  · exact isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_iUnion fun _ => (c _).open_target
  · intro hu
    have : IsTopologicalBasis A := isTopologicalBasis_of_isOpen_of_nhds
      (fun _ h => h.2) (fun p => basis p (by rw [hu]; trivial))
    exact this.secondCountableTopology (dc.mono (fun _ h => h.1))
  -- Localize the offered handle inside some basis element, by
  -- compactness and closure of our basis under finite unions.
  rintro W ow wu r ⟨i, hr, u, hu, hw⟩
  have hc : IsCompact (c i '' closedBall u r) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      ((c i).continuousOn.mono ((closedBall_subset_closedBall (by rarith [hr])).trans hu))
  let T := {s ∈ A | s ⊆ W}
  have : Nonempty T := ⟨⟨∅, ⟨de, isOpen_empty⟩, empty_subset _⟩⟩
  obtain ⟨s, hs⟩ := hc.elim_directed_cover (fun s : T => s.val)
    (fun s => s.property.1.2)
    (by
      intro p hp
      obtain ⟨s, sa, ps, sw⟩ := basis p (wu (hw hp)) W (hw hp) ow
      exact mem_iUnion.mpr ⟨⟨s, sa, sw⟩, ps⟩)
    (by
      rintro ⟨s, ⟨sd, os⟩, sw⟩ ⟨t, ⟨td, ot⟩, tw⟩
      exact ⟨⟨s ∪ t, ⟨dh s sd t td (Or.inl rfl), os.union ot⟩, union_subset sw tw⟩,
        subset_union_left, subset_union_right⟩)
  obtain ⟨-, v, hv, vs⟩ := po s.val r ⟨i, hr, u, hu, hs⟩
  exact ⟨_, ⟨hr, v, hv, vs.trans s.property.2⟩, sub _ s.property.1.1 r⟩

end

/-! ## Expansion and conclusion -/

/-- Elementary room to place a handle: if x just outside an inner
box, take a little ball inside the box from which x is well timelike. -/
lemma room {r : ℝ} (hr : 0 < r) {x z : V} (hx : dist x z ≤ 17 * r) :
    ∃ y : V, dist y z ≤ 14 * r ∧
      ∀ w, dist w y ≤ 2 * r → Margin r w x := by
  obtain ⟨t, tz, xt⟩ : ∃ t : ℝ, dist t z.1 ≤ 14 * r ∧ 14 * r ≤ dist x.1 t := by
    rcases le_total z.1 x.1 with h | h
    · refine ⟨z.1 - 14 * r, ?_, ?_⟩
      · rw [Real.dist_eq, abs_le]; constructor <;> rarith [hr]
      · rw [Real.dist_eq]; exact le_trans (by rarith [h]) (le_abs_self _)
    · refine ⟨z.1 + 14 * r, ?_, ?_⟩
      · rw [Real.dist_eq, abs_le]; constructor <;> rarith [hr]
      · rw [Real.dist_eq]; exact le_trans (by rarith [h]) (neg_le_abs _)
  let y := (t, midpoint ℝ x.2 z.2)
  have yz : dist y z ≤ 14 * r := by
    rw [Prod.dist_eq]; apply max_le tz
    change dist (midpoint ℝ x.2 z.2) z.2 ≤ _
    rw [dist_midpoint_right, Real.norm_of_nonneg zero_le_two]
    rarith [hx, ds x z, hr]
  refine ⟨y, yz, fun w hw => ?_⟩
  constructor
  · rw [← Real.dist_eq]
    have h1 : dist w.1 y.1 ≤ 2 * r := (dt w y).trans hw
    have h2 : dist x.2 y.2 ≤ 9 * r := by
      change dist x.2 (midpoint ℝ x.2 z.2) ≤ _
      rw [dist_left_midpoint, Real.norm_of_nonneg zero_le_two]
      rarith [hx, ds x z, hr]
    rarith [xt, h1, dist_triangle x.1 w.1 t, h2, dist_triangle_right x.2 w.2 y.2,
      ds w y, hw, hr]
  · rarith [dist_triangle_right x w z, dist_triangle w y z, hx, yz, hw, hr]

variable [ProperSpace E] [T2Space M]

/-- At rational r: once U contains a box of radius 16r, it contains one of radius
17r (assuming enough chart room). -/
lemma expand {c : ι → Chart} (hl : ∀ i j, Link (c i) (c j))
    {U : Set M} (sat : Saturated c U) (i : ι)
    {r : ℝ} (hr : 0 < r) (rat : ∃ q : ℚ, (q : ℝ) = r) {z : V}
    (hf : closedBall z (2 * K * r) ⊆ (c i).source)
    (h : MapsTo (c i) (closedBall z (16 * r)) U) :
    MapsTo (c i) (closedBall z (17 * r)) U := by
  intro x hx
  let f := c i
  obtain ⟨y, hy, hm⟩ := room hr hx
  have sub : ball y (2 * r) ⊆ closedBall z (16 * r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall' (by rarith [hy]))
  have hs : ball y (2 * r) ⊆ f.source :=
    sub.trans ((closedBall_subset_closedBall (by rarith [hr])).trans hf)
  let W := f '' ball y (2 * r)
  have ow : IsOpen W := f.isOpen_image_of_subset_source isOpen_ball hs
  have wu : W ⊆ U := image_subset_iff.mpr (fun _ hw => h (sub hw))
  have offer : Offers f r W :=
    ⟨hr, y, (closedBall_subset_closedBall' (by rarith [hy, hr])).trans hf,
     image_mono (closedBall_subset_ball (by rarith [hr]))⟩
  obtain ⟨q, hq⟩ := rat
  have pick := sat W ow wu q
  rw [hq] at pick
  obtain ⟨j, ⟨-, u, hg, hw⟩, hU⟩ := pick ⟨i, offer⟩
  refine hU (overlap hr ((closedBall_subset_closedBall (by rarith [hr])).trans hf)
    hg ?_ (hl i j) (hl j i) hx ?_)
  · intro v hv
    obtain ⟨w, wy, eq⟩ := hw (mem_image_of_mem _ hv)
    rw [← eq]
    exact (Inside.mk (hs wy) (sub wy)).mono (by rarith [hr])
  · obtain ⟨w, wy, eq⟩ := hw (mem_image_of_mem _ (mem_closedBall_self hr.le))
    change Margin _ (f.symm _) _
    rw [← eq, f.left_inv (hs wy)]
    exact hm _ (mem_ball.mp wy).le

lemma closed {c : ι → Chart} (cover : ∀ p, ∃ i, p ∈ (c i).target)
    (hl : ∀ i j, Link (c i) (c j)) {U : Set M}
    (sat : Saturated c U) (ho : IsOpen U) :
    IsClosed U := by
  refine isClosed_of_closure_subset fun p hp => ?_
  by_contra hpu
  obtain ⟨i, hi⟩ := cover p
  let f := c i
  let b := f.symm p
  let T := (f.source ∩ f ⁻¹' U)ᶜ
  have fb : f b = p := f.right_inv hi
  have bt : b ∈ T := by
    rintro ⟨-, hb : f b ∈ U⟩
    exact hpu (fb ▸ hb)
  have ct : IsClosed T := (f.isOpen_inter_preimage ho).isClosed_compl
  obtain ⟨R, hR, hbox⟩ := nhds_basis_closedBall.mem_iff.mp
    (f.open_source.mem_nhds (f.map_target hi))
  have sub : ball b (R / K) ⊆ f.source :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by rarith [hR]))).trans hbox
  obtain ⟨_, ⟨z, hz, rfl⟩, zu⟩ := _root_.mem_closure_iff.mp hp _
    (f.isOpen_image_of_subset_source isOpen_ball sub)
    ⟨b, mem_ball_self (by rarith [hR]), fb⟩
  have dz := mem_ball.mp hz
  have znt : z ∉ T := fun h => h ⟨sub hz, zu⟩
  -- x nearest uncovered point; it would be reached by expansion
  obtain ⟨x, xt, dx⟩ := ct.exists_infDist_eq_dist ⟨_, bt⟩ z
  have dpos : 0 < dist z x := dist_pos.mpr (by rintro rfl; exact znt xt)
  have dmax : dist z x ≤ dist z b := dx ▸ infDist_le_dist_of_mem bt
  obtain ⟨r, lo, up⟩ := exists_rat_btwn (show dist z x / 17 < dist z x / 16 by rarith [dpos])
  have hr : 0 < (r : ℝ) := by rarith [lo, dpos]
  have hx : dist x z ≤ 17 * r := by rw [dist_comm]; rarith [lo]
  have hbig : closedBall z (2 * K * r) ⊆ f.source :=
    (closedBall_subset_closedBall' (by rarith [dz, hR, dmax, up])).trans hbox
  have hsm : MapsTo f (closedBall z (16 * r)) U := by
    intro y hy
    by_contra he
    have yt : y ∈ T := fun h => he h.2
    have : infDist z T ≤ dist z y := infDist_le_dist_of_mem yt
    rw [dist_comm] at this
    rarith [this, mem_closedBall.mp hy, dx, up]
  exact xt ⟨hbig (hx.trans (by rarith [hr])), expand hl sat i hr ⟨r, rfl⟩ hbig hsm hx⟩

end
end LorCountability

open LorCountability

/-- A connected Hausdorff manifold admitting normalized Lorentz
charts is automatically second countable. Here Q is the proper time
form (positive on timelike vectors; i.e. minus the Lorentz metric on
a repeated vector). It's within 10⁻⁹ of Minkowski in these charts,
which are an open cover, with differentiable transitions preserving Q.

Such charts are available for **any continuous Lorentz metric** on a
C¹ manifold: use Euclidean E, center-normalize by a choice of frame,
then restrict the chart; see `lor_second_countable` below. -/
theorem LorCountability.normalized
    {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} (c : ι → OpenPartialHomeomorph (ℝ × E) M)
    (Q : ι → ℝ × E → ℝ × E → ℝ)
    (cover : ∀ p, ∃ i, p ∈ (c i).target)
    (close : ∀ i, ∀ x ∈ (c i).source, ∀ v,
      |Q i x v - (v.1 ^ 2 - ‖v.2‖ ^ 2)| ≤ 1 / 1000000000 * ‖v‖ ^ 2)
    (compat : ∀ i j, ∀ x ∈ (c i).source, c i x ∈ (c j).target →
      let f := (c j).symm ∘ c i
      DifferentiableAt ℝ f x ∧ ∀ v, Q j (f x) (fderiv ℝ f x v) = Q i x v) :
    SecondCountableTopology M := by
  have := FiniteDimensional.proper_real E
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨i, hi⟩ := cover p
  obtain ⟨U, ho, hn, done', sat⟩ := saturate c i ⟨p, hi⟩
  have hc : IsClosed U := closed cover
    (fun i j => mkLink (close i) (close j) (compat i j)) sat ho
  exact done' (IsClopen.eq_univ ⟨hc, ho⟩ hn)

/-! ## Making normalized charts -/

lemma LorCountability.op
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A B : F →L[ℝ] F →L[ℝ] ℝ) (L : G →L[ℝ] F) (v : G)
    {ε : ℝ} (h : dist A B * ‖L‖ ^ 2 < ε) :
    |- B (L v) (L v) - - A (L v) (L v)| ≤ ε * ‖v‖ ^ 2 := by
  rw [show - B (L v) (L v) - - A (L v) (L v) = A (L v) (L v) - B (L v) (L v) by rarith]
  apply ((A-B).le_opNorm₂ (L v) (L v)).trans
  have sq := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm v) 2
  have e : dist A B = ‖A - B‖ := dist_eq_norm A B
  rw [e] at h
  rarith [sq * norm_nonneg (A-B), h * sq_nonneg ‖v‖]

lemma LorCountability.cdist {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {x : X} (hc : ContinuousAt f x) (a : ℝ) :
    ContinuousAt (fun y => dist (f x) (f y) * a) x :=
  (((continuous_const.dist continuous_id).continuousAt).comp hc).mul continuousAt_const

/-- A connected Hausdorff manifold with continuous Lorentz metric
is automatically second countable. In chart language; pointwise
signature expressed via a frame L, with E the spatial model (think
Euclidean); the metric is continuous and compatible on overlaps.
In fact we only require differentiable transitions and need not
assume symmetry. -/
public theorem lor_second_countable
    {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (c : ι → OpenPartialHomeomorph F M)
    (g : ι → F → F →L[ℝ] F →L[ℝ] ℝ)
    (cover : ∀ p, ∃ i, p ∈ (c i).target)
    (cont : ∀ i, ContinuousOn (g i) (c i).source)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (frame : ∀ i, ∀ x ∈ (c i).source, ∃ L : (ℝ × E) ≃L[ℝ] F,
      ∀ v, - g i x (L v) (L v) = v.1 ^ 2 - ‖v.2‖ ^ 2)
    (compat : ∀ i j, ∀ x ∈ (c i).source, c i x ∈ (c j).target →
      let f := (c j).symm ∘ c i
      DifferentiableAt ℝ f x ∧ ∀ v,
        g j (f x) (fderiv ℝ f x v) (fderiv ℝ f x v) = g i x v v) :
    SecondCountableTopology M := by
  choose i hi using cover
  let z p := (c (i p)).symm p
  have hz (p) : z p ∈ (c (i p)).source := (c _).map_target (hi p)
  choose L hL using fun p => frame _ _ (hz p)
  let w p y := dist (g (i p) (z p)) (g (i p) y) * ‖(L p).toContinuousLinearMap‖ ^ 2
  let U p := w p ⁻¹' Iio (1 / 1000000000)
  let d p := (L p).toHomeomorph.toOpenPartialHomeomorph.trans ((c (i p)).restr (U p))
  let Q p x v := - g (i p) (L p x) (L p v) (L p v)
  apply normalized d Q
  · intro p
    have cg := (cont _).continuousAt ((c _).open_source.mem_nhds (hz p))
    have cw : ContinuousAt (w p) (z p) :=
      cdist (f := g (i p)) cg _
    have hw : w p (z p) < 1 / 1000000000 := by
      unfold w; rw [dist_self, zero_mul]; rarith
    have hu : z p ∈ interior (U p) :=
      mem_interior_iff_mem_nhds.mpr (cw.preimage_mem_nhds (Iio_mem_nhds hw))
    exact ⟨p, ⟨hi p, hu⟩, trivial⟩
  · intro p x hx v
    have hu : L p x ∈ U p := interior_subset hx.2.2
    rw [← hL p v]
    exact op _ _ (L p).toContinuousLinearMap v hu
  · intro p q x hx ht f
    let k := (c (i q)).symm ∘ c (i p)
    obtain ⟨dk, hk⟩ := compat (i p) (i q) (L p x) hx.2.1 ht.1.1
    have df : HasFDerivAt f
        ((L q).symm.toContinuousLinearMap.comp
          ((fderiv ℝ k (L p x)).comp (L p).toContinuousLinearMap)) x :=
      (L q).symm.hasFDerivAt.comp x (dk.hasFDerivAt.comp x (L p).hasFDerivAt)
    refine ⟨df.differentiableAt, fun v => ?_⟩
    rw [df.fderiv]
    let y := k (L p x)
    let a := fderiv ℝ k (L p x) (L p v)
    change - g (i q) (L q ((L q).symm y)) (L q ((L q).symm a)) (L q ((L q).symm a)) = _
    rw [(L q).apply_symm_apply, (L q).apply_symm_apply]
    exact congrArg Neg.neg (hk (L p v))

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
