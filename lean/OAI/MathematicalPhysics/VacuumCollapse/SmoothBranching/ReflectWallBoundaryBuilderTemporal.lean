module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallBoundaryBuilderMoreAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Constructing temporal functions on compacta

Used e.g. for joining compact pieces across spacelike seams, where we have
control of causal propagation including at the conformal boundary (ADd3,
ADj2.2–2.3).

We prove directly that absence of imprisoned rays in a compact subset gives
a temporal function there, to the same differentiability order as the atlas.
No thickening, stability, or smoothing theorem required. The argument:

1. Choose a minimal compact obstruction. Every weak clock is constant there,
   since otherwise it defines a transition function by which we can glue
   temporal functions on two proper parts.
2. In a chamber (small compact neighborhood relative to this obstruction)
   consider the order defined by all weak clocks there. They separate,
   and an ordinary chart time T increases strictly. The order has successors
   locally, up through all slightly greater times — otherwise a clock could
   separate a point from the upper cut and define a nonconstant clock on
   the obstruction.
3. Hence there is a short increasing path, parametrized by T.
   Local clocks extend as germs to the chamber. By testing also linearizations
   of C¹ clocks we deduce the path is causal.
4. Starting at a causal maximum (maximal element), this is impossible.

Finally, we do basic clock constructions, past transport and
grade/parametrization for compact pieces in wall developments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

section
namespace Lor.TemporalChoice
open scoped RealArith

open Filter Set
open scoped Topology ContDiff Matrix FastInstances

attribute [local irreducible] CdWithinAt HasJacWithinAt

variable {M : Mfd 4} {g : Lor M} {k : ℕ∞ω} {x : M} {f h u : M → ℝ} {v : V 4}

@[expose] public section
/-! ## Clock calculus -/

def grade (k : ℕ∞ω) : ℕ∞ω := min (max k 1) ∞

lemma one_le_grade : 1 ≤ grade k := le_min (le_max_right _ _) (by simp)

lemma grade_eq (l : 1 ≤ k) (h : k ≤ ∞) : grade k = k := by
  rw [grade, max_eq_left l, min_eq_left h]

def Smooth (k : ℕ∞ω) (f : M → ℝ) (x : M) : Prop :=
  ∀ᶠ y in 𝓝 x, CdAt M line (grade k) f y

lemma Smooth.eventually (s : Smooth k f x) : ∀ᶠ y in 𝓝 x, Smooth k f y :=
  eventually_eventually_nhds.mpr s

lemma Smooth.congr (s : Smooth k f x) (e : h =ᶠ[𝓝 x] f) : Smooth k h x := by
  filter_upwards [s, eventually_eventually_nhds.mpr e] with _ hs he
  exact hs.congr_of_eventuallyEq he

lemma smooth_near {C : Set M} (l : 1 ≤ k) (hi : k ≤ ∞) :
    (∀ x ∈ C, Smooth k f x) ↔ ADS.CdNear M line k f C := by
  simp only [Smooth, grade_eq l hi]
  constructor
  · intro h
    exact ⟨interior {x | CdAt M line k f x}, isOpen_interior,
      fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx),
      fun x hx => CdAt.cdWithinAt (interior_subset hx)⟩
  · rintro ⟨O, o, sub, cd⟩ x hx
    exact (o.eventually_mem (sub hx)).mono fun _ hy => cd.cdAt (o.mem_nhds hy)

lemma Smooth.cd (s : Smooth k f x) : CdAt M line 1 f x :=
  (mem_of_mem_nhds s).of_le one_le_grade

lemma Smooth.ct (s : Smooth k f x) : ContinuousAt f x := s.cd.continuousAt

def D (f : M → ℝ) (x : M) (v : V 4) : ℝ := (jac M line f x *ᵥ v) 0

lemma Smooth.const (a : ℝ) : Smooth k (fun _ => a) x :=
  Eventually.of_forall fun _ => cdAt_const

lemma d_const (a : ℝ) : D (fun _ => a) x v = 0 := by
  rw [D, jac_const, Matrix.zero_mulVec]
  rfl

lemma d_congr (e : f =ᶠ[𝓝 x] h) : D f x v = D h x v := by
  rw [D, D, jac_congr e]

lemma Smooth.add (s : Smooth k f x) (t : Smooth k h x) : Smooth k (fun y => f y + h y) x :=
  (s.and t).mono fun _ a => a.1.add a.2

lemma Smooth.d_add (s : Smooth k f x) (t : Smooth k h x) :
    D (fun y => f y + h y) x v = D f x v + D h x v := by
  rw [D, ((s.cd.hasJacAt le_rfl).add (t.cd.hasJacAt le_rfl)).jac,
    Matrix.add_mulVec]
  rfl

lemma Smooth.sub (s : Smooth k f x) (t : Smooth k h x) : Smooth k (fun y => f y - h y) x :=
  (s.and t).mono fun _ a => a.1.sub a.2

lemma Smooth.d_sub (s : Smooth k f x) (t : Smooth k h x) :
    D (fun y => f y - h y) x v = D f x v - D h x v := by
  rw [D, ((s.cd.hasJacAt le_rfl).sub (t.cd.hasJacAt le_rfl)).jac,
    Matrix.sub_mulVec]
  rfl

lemma Smooth.mul (s : Smooth k f x) (t : Smooth k h x) : Smooth k (fun y => f y * h y) x :=
  (s.and t).mono fun _ a => a.1.mul a.2

lemma Smooth.d_mul (s : Smooth k f x) (t : Smooth k h x) :
    D (fun y => f y * h y) x v = f x * D h x v + h x * D f x v := by
  rw [D, ((s.cd.hasJacAt le_rfl).mul (t.cd.hasJacAt le_rfl)).jac,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  rfl

/-- Weak clock germ. -/
structure Nice (g : Lor M) (k : ℕ∞ω) (f : M → ℝ) (x : M) : Prop where
  sm : Smooth k f x
  nn : ∀ {v}, g.causal x v → 0 ≤ D f x v

/-- Temporal clock germ. -/
structure Hot (g : Lor M) (k : ℕ∞ω) (f : M → ℝ) (x : M) : Prop where
  sm : Smooth k f x
  pos : ∀ {v}, g.causal x v → v ≠ 0 → 0 < D f x v

lemma Hot.temporal (p : Hot g k f x) : g.TemporalAt f x :=
  ⟨p.sm.cd, fun _ => p.pos⟩

lemma Hot.nice (p : Hot g k f x) : Nice g k f x :=
  ⟨p.sm, fun {v} => p.temporal.wTimeAt.nonneg v⟩

lemma Nice.congr (p : Nice g k f x) (e : h =ᶠ[𝓝 x] f) : Nice g k h x := by
  refine ⟨p.sm.congr e, fun hv => ?_⟩
  rw [d_congr e]
  exact p.nn hv

lemma Hot.congr (p : Hot g k f x) (e : h =ᶠ[𝓝 x] f) : Hot g k h x := by
  refine ⟨p.sm.congr e, fun hv hn => ?_⟩
  rw [d_congr e]
  exact p.pos hv hn

lemma Hot.eventually [PathTheory] {C : Set M}
    (p : Hot g k f x) (good : g.GoodOn C) (hx : x ∈ C) :
    ∀ᶠ y in 𝓝[C] x, Hot g k f y := by
  filter_upwards [p.temporal.eventually good hx,
    p.sm.eventually.filter_mono nhdsWithin_le_nhds] with _ a b
  exact ⟨b, a.pos _⟩

lemma Nice.const (a : ℝ) : Nice g k (fun _ => a) x :=
  ⟨.const _, fun _ => (d_const _).ge⟩

lemma Nice.mul (p : Nice g k f x) (q : Nice g k h x) (a : 0 ≤ f x) (b : 0 ≤ h x) :
    Nice g k (fun y => f y * h y) x := by
  refine ⟨p.sm.mul q.sm, fun hv => ?_⟩
  rw [p.sm.d_mul q.sm]
  exact add_nonneg (mul_nonneg a (q.nn hv)) (mul_nonneg b (p.nn hv))

lemma Hot.shift (p : Hot g k f x) (a : ℝ) : Hot g k (fun y => f y + a) x := by
  refine ⟨p.sm.add (.const a), fun hv hn => ?_⟩
  rw [p.sm.d_add (.const a), d_const, add_zero]
  exact p.pos hv hn

def blend (u f h : M → ℝ) (x : M) : ℝ :=
  f x + u x * (h x - f x)

lemma blend_zero (e : ∀ᶠ y in 𝓝 x, u y = 0) : blend u f h =ᶠ[𝓝 x] f := by
  filter_upwards [e] with y hy
  rw [blend, hy, zero_mul, add_zero]

lemma blend_one (e : ∀ᶠ y in 𝓝 x, u y = 1) : blend u f h =ᶠ[𝓝 x] h := by
  filter_upwards [e] with y hy
  rw [blend, hy, one_mul, add_sub_cancel]

lemma Smooth.blend (s : Smooth k f x) (t : Smooth k h x) (r : Smooth k u x) :
    Smooth k (blend u f h) x :=
  s.add (r.mul (t.sub s))

lemma d_blend (s : Smooth k f x) (t : Smooth k h x) (r : Smooth k u x) :
    D (blend u f h) x v =
      ((1 - u x) * D f x v + u x * D h x v) + (h x - f x) * D u x v := by
  unfold blend
  rw [s.d_add (r.mul (t.sub s)), r.d_mul (t.sub s), t.d_sub s]
  rarith

lemma Nice.blend (p : Nice g k f x) (q : Nice g k h x) (r : Nice g k u x)
    (b : u x ∈ Icc 0 1) (le : f x ≤ h x) :
    Nice g k (blend u f h) x := by
  refine ⟨p.sm.blend q.sm r.sm, fun hv => ?_⟩
  rw [d_blend p.sm q.sm r.sm]
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr b.2) (p.nn hv))
    (mul_nonneg b.1 (q.nn hv)))
    (mul_nonneg (sub_nonneg.mpr le) (r.nn hv))

lemma Hot.blend' (p : Hot g k f x) (q : Hot g k h x) (r : Smooth k u x)
    (b : u x ∈ Icc 0 1) (ok : ∀ v, g.causal x v → 0 ≤ (h x - f x) * D u x v) :
    Hot g k (blend u f h) x := by
  refine ⟨p.sm.blend q.sm r, fun hv hn => ?_⟩
  rw [d_blend p.sm q.sm r]
  apply add_pos_of_pos_of_nonneg _ (ok _ hv)
  rcases b.2.lt_or_eq with l|e
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr l) (p.pos hv hn))
      (mul_nonneg b.1 (q.pos hv hn).le)
  · rw [e, sub_self, zero_mul, zero_add, one_mul]
    exact q.pos hv hn

lemma Hot.blend (p : Hot g k f x) (q : Hot g k h x) (r : Nice g k u x)
    (b : u x ∈ Icc 0 1) (le : f x ≤ h x) :
    Hot g k (blend u f h) x :=
  p.blend' q r.sm b fun _ hv => mul_nonneg (sub_nonneg.mpr le) (r.nn hv)

lemma Nice.comp {φ : ℝ → ℝ} (p : Nice g k f x)
    (cd : ContDiff ℝ ∞ φ) (mono : Monotone φ) : Nice g k (φ ∘ f) x := by
  have c : Cd line line (grade k) φ :=
    (cd_iff_contDiff line line).mpr (cd.of_le (min_le_right ..))
  refine ⟨?_, fun {v} hv => ?_⟩
  · filter_upwards [p.sm] with y hy
    exact (c _).comp y hy
  · have vel : HasVelAt line φ (fun _ => deriv φ (f x)) (f x) :=
      hasVelAt_line_iff.mpr ((cd.differentiable (by simp)) _).hasDerivAt
    rw [D, jac_comp x ((c _).of_le one_le_grade) p.sm.cd, vel.hasJacAt.jac, ← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.replicateCol_apply]
    exact mul_nonneg mono.deriv_nonneg (p.nn hv)

structure Ramp (a b : ℝ) (φ : ℝ → ℝ) : Prop where
  cd : ContDiff ℝ ∞ φ
  mono : Monotone φ
  bound : ∀ t, φ t ∈ Icc 0 1
  low : ∀ t ≤ a, ∀ᶠ s in 𝓝 t, φ s = 0
  high : ∀ t, b ≤ t → ∀ᶠ s in 𝓝 t, φ s = 1

open Real Real.smoothTransition in
lemma ramp {a b : ℝ} (lt : a < b) : ∃ φ, Ramp a b φ := by
  obtain ⟨c, ac, cb⟩ := exists_between lt
  obtain ⟨d, cd, db⟩ := exists_between cb
  have pos := sub_pos.mpr cd
  refine ⟨fun t => smoothTransition ((t - c) / (d - c)), ?_, ?_,
    fun t => ⟨nonneg _, le_one _⟩, ?_, ?_⟩
  · exact smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  · exact fun _ _ le =>
      smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right le _) pos.le)
  · intro t ta
    filter_upwards [gt_mem_nhds (ta.trans_lt ac)] with s sc
    exact zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr sc.le) pos.le)
  · intro t bt
    filter_upwards [lt_mem_nhds (db.trans_le bt)] with s ds
    exact one_of_one_le ((one_le_div pos).mpr (sub_le_sub_right ds.le _))

end

/-! ## A minimal obstruction -/

variable {K C : Set M} {y z : M}

def Warm (g : Lor M) (k : ℕ∞ω) (K : Set M) : Prop :=
  ∃ f, ∀ x ∈ K, Hot g k f x

structure Obstruction (g : Lor M) (k : ℕ∞ω) (K : Set M) : Prop where
  compact : IsCompact K
  bad : ¬ Warm g k K
  proper : ∀ C ⊂ K, IsCompact C → Warm g k C

lemma Obstruction.nonempty (o : Obstruction g k K) : K.Nonempty :=
  by_contradiction fun h => o.bad ⟨0, fun x hx => (h ⟨x, hx⟩).elim⟩

lemma compact_filter {X : Type} [TopologicalSpace X] [T2Space X] {A : Set X} {P : X → Prop}
    (c : IsCompact A) (h : ∀ x ∈ A, (∃ᶠ y in 𝓝[A] x, P y) → P x) :
    IsCompact {x ∈ A | P x} := by
  refine c.of_isClosed_subset (isClosed_iff_frequently.mpr fun x f => ?_) inter_subset_left
  have hx := isClosed_iff_frequently.mp c.isClosed x (f.mono fun _ hx => hx.1)
  exact ⟨hx, h x hx (frequently_nhdsWithin_iff.mpr (f.mono fun _ hx => ⟨hx.2, hx.1⟩))⟩

lemma obstruction [PathTheory] (good : g.GoodOn C) (cc : IsCompact C) (bad : ¬ Warm g k C) :
    ∃ K ⊆ C, Obstruction g k K := by
  refine (zorn_superset_nonempty {K | K ⊆ C ∧ IsClosed K ∧ ¬ Warm g k K}
    ?_ C ⟨Subset.rfl, cc.isClosed, bad⟩).imp ?_
  swap
  · rintro K ⟨sub, ⟨_, cl, fail⟩, min⟩
    refine ⟨sub, cc.of_isClosed_subset cl sub, fail, fun A s ac => ?_⟩
    exact by_contradiction fun h => s.2 (min ⟨s.1.trans sub, ac.isClosed, h⟩ s.1)
  intro c h chain ne
  obtain ⟨A, ha⟩ := ne
  have : Nonempty c := ⟨⟨A, ha⟩⟩
  refine ⟨⋂₀ c, ⟨(sInter_subset_of_mem ha).trans (h ha).1,
    isClosed_sInter fun _ hs => (h hs).2.1, ?_⟩, fun _ => sInter_subset_of_mem⟩
  rintro ⟨f, hf⟩
  have fc : IsCompact {x ∈ C | ¬ Hot g k f x} :=
    compact_filter cc fun _ hx fr hot => fr ((hot.eventually good hx).mono fun _ p => not_not.mpr p)
  refine (fc.elim_directed_cover (fun i : c => i.valᶜ)
    (fun i => (h i.2).2.1.isOpen_compl) ?_ ?_).elim fun i hi =>
    (h i.2).2.2 ⟨f, fun _ hx => by_contradiction fun hh => hi ⟨(h i.2).1 hx, hh⟩ hx⟩
  · intro x hx
    by_contra n
    exact hx.2 (hf x fun B hb => by_contradiction fun nb => n (mem_iUnion.mpr ⟨⟨B, hb⟩, nb⟩))
  · intro i j
    rcases chain.total i.2 j.2 with e|e
    · exact ⟨i, Subset.rfl, compl_subset_compl.mpr e⟩
    · exact ⟨j, compl_subset_compl.mpr e, Subset.rfl⟩

lemma Obstruction.rigid (o : Obstruction g k K) (p : ∀ x ∈ K, Nice g k f x)
    (hx : x ∈ K) (hy : y ∈ K) : f y ≤ f x := by
  by_contra! lt
  obtain ⟨a, xa, ay⟩ := exists_between lt
  obtain ⟨b, ab, by'⟩ := exists_between ay
  have ct : ContinuousOn f K := fun _ hz => (p _ hz).sm.ct.continuousWithinAt
  have cl : IsCompact {z ∈ K | f z ≤ b} :=
    compact_filter o.compact fun _ hz => le_of_tendsto_of_frequently (ct _ hz)
  have cr : IsCompact {z ∈ K | a ≤ f z} :=
    compact_filter o.compact fun _ hz => ge_of_tendsto_of_frequently (ct _ hz)
  obtain ⟨l, hl⟩ := o.proper _ ⟨inter_subset_left, fun s => by'.not_ge (s hy).2⟩ cl
  obtain ⟨r, hr⟩ := o.proper _ ⟨inter_subset_left, fun s => xa.not_ge (s hx).2⟩ cr
  obtain ⟨L, hL⟩ := cl.bddAbove_image (f := l) fun _ hz => (hl _ hz).sm.ct.continuousWithinAt
  obtain ⟨R, hR⟩ := cr.bddBelow_image (f := r) fun _ hz => (hr _ hz).sm.ct.continuousWithinAt
  obtain ⟨φ, ramp⟩ := ramp ab
  refine o.bad ⟨blend (φ ∘ f) l (fun z => r z + (L - R)), fun z hz => ?_⟩
  rcases le_total (f z) a with low|az
  · exact (hl z ⟨hz, low.trans ab.le⟩).congr
      (blend_zero ((p z hz).sm.ct.eventually (ramp.low _ low)))
  have high := (hr z ⟨hz, az⟩).shift (L - R)
  rcases le_total b (f z) with bz|zb
  · exact high.congr (blend_one ((p z hz).sm.ct.eventually (ramp.high _ bz)))
  refine (hl z ⟨hz, zb⟩).blend high ((p z hz).comp ramp.cd ramp.mono) (ramp.bound _) ?_
  have bl : l z ≤ L := hL (mem_image_of_mem _ ⟨hz, zb⟩)
  have br : R ≤ r z := hR (mem_image_of_mem _ ⟨hz, az⟩)
  rarith [bl, br]

/-! ## The clock order -/

/-- The order defined by weak clocks on C. Used with x, y in C. -/
def Early (g : Lor M) (k : ℕ∞ω) (C : Set M) (x y : M) : Prop :=
  ∀ f, (∀ z ∈ C, Nice g k f z) → f x ≤ f y

lemma Early.refl (x : M) : Early g k C x x := fun _ _ => le_rfl

lemma Early.trans (p : Early g k C x y) (q : Early g k C y z) : Early g k C x z :=
  fun f h => (p f h).trans (q f h)

lemma early_limit {I : Type} {l : Filter I} {u v : I → M}
    (hx : x ∈ C) (hy : y ∈ C) (ux : Tendsto u l (𝓝 x)) (vy : Tendsto v l (𝓝 y))
    (fr : ∃ᶠ i in l, Early g k C (u i) (v i)) :
    Early g k C x y := fun f p =>
  le_of_tendsto_of_tendsto_of_frequently
    ((p _ hx).sm.ct.tendsto.comp ux) ((p _ hy).sm.ct.tendsto.comp vy)
    (fr.mono fun _ h => h f p)

lemma separate {A : Set M} (ca : IsCompact A) (sub : A ⊆ C) (hx : x ∈ C)
    (no : ∀ y ∈ A, ¬ Early g k C x y) :
    ∃ u, (∀ z, u z ∈ Icc 0 1) ∧ (∀ z ∈ C, Nice g k u z) ∧
      (∀ᶠ w in 𝓝 x, u w = 1) ∧ ∀ y ∈ A, ∀ᶠ w in 𝓝 y, u w = 0 := by
  refine ca.induction_on (p := fun B => ∃ u, (∀ z, u z ∈ Icc 0 1) ∧ (∀ z ∈ C, Nice g k u z) ∧
    (∀ᶠ w in 𝓝 x, u w = 1) ∧ ∀ y ∈ B, ∀ᶠ w in 𝓝 y, u w = 0) ?_ ?_ ?_ ?_
  · exact ⟨fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ => .const _, by simp, by simp⟩
  · rintro _ _ s ⟨u, b, p, h, l⟩
    exact ⟨u, b, p, h, fun _ hy => l _ (s hy)⟩
  · rintro _ _ ⟨u, b, p, h, l⟩ ⟨v, c, q, i, m⟩
    refine ⟨fun z => u z * v z, ?_, fun z hz => (p z hz).mul (q z hz) (b z).1 (c z).1, ?_, ?_⟩
    · exact fun z => ⟨mul_nonneg (b z).1 (c z).1,
        (mul_le_of_le_one_left (c z).1 (b z).2).trans (c z).2⟩
    · filter_upwards [h, i] with w uw vw
      rw [uw, vw, one_mul]
    · rintro y (hy|hy)
      · filter_upwards [l y hy] with w hw
        rw [hw, zero_mul]
      · filter_upwards [m y hy] with w hw
        rw [hw, mul_zero]
  · intro y hy
    have h := no y hy
    unfold Early at h
    push Not at h
    obtain ⟨f, p, lt⟩ := h
    obtain ⟨φ, r⟩ := ramp lt
    have e := (p _ (sub hy)).sm.ct.eventually (r.low _ le_rfl)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr e), φ ∘ f,
      fun _ => r.bound _, fun z hz => (p z hz).comp r.cd r.mono,
      (p x hx).sm.ct.eventually (r.high _ le_rfl), fun _ h => h⟩

variable {T : M → ℝ}

/-- Compact patch with a strict clock T. -/
structure Chamber (g : Lor M) (k : ℕ∞ω) (C : Set M) (T : M → ℝ) : Prop where
  compact : IsCompact C
  hot : ∀ x ∈ C, Hot g k T x
  strict : ∀ x ∈ C, ∀ y ∈ C, Early g k C x y → x ≠ y → T x < T y

namespace Chamber

lemma ct (d : Chamber g k C T) : ContinuousOn T C :=
  fun _ hx => (d.hot _ hx).sm.ct.continuousWithinAt

/-- Short time forward from x stays inside any neighborhood. -/
lemma short {U : Set M} (d : Chamber g k C T) (hx : x ∈ C) (hu : U ∈ 𝓝 x) :
    ∃ b, T x < b ∧ ∀ y ∈ C, Early g k C x y → T y ≤ b → y ∈ U := by
  let A := {y ∈ C | Early g k C x y}
  have ca : IsCompact A := compact_filter d.compact fun _ hy =>
    early_limit hx hy tendsto_const_nhds nhdsWithin_le_nhds
  have cb := ca.inter_right (isOpen_interior (s := U)).isClosed_compl
  by_cases e : (A ∩ (interior U)ᶜ).Nonempty
  · obtain ⟨z, ⟨⟨hz, r⟩, nz⟩, m⟩ := cb.exists_isMinOn e (d.ct.mono fun _ h => h.1.1)
    have ne : x ≠ z := ne_of_mem_of_not_mem (mem_interior_iff_mem_nhds.mpr hu) nz
    obtain ⟨b, l, h⟩ := exists_between (d.strict _ hx _ hz r ne)
    refine ⟨b, l, fun y hy s t => interior_subset <| by_contradiction fun n =>
      h.not_ge ((m ⟨⟨hy, s⟩, n⟩).trans t)⟩
  · obtain ⟨b, l⟩ := exists_gt (T x)
    exact ⟨b, l, fun y hy s _ => interior_subset <| by_contradiction fun n => e ⟨y, ⟨hy, s⟩, n⟩⟩

lemma compact_le (d : Chamber g k C T) (b : ℝ) : IsCompact {y ∈ C | T y ≤ b} :=
  compact_filter d.compact fun _ hy => le_of_tendsto_of_frequently (d.ct _ hy)

/-- Extend a weak clock defined locally to the chamber. -/
lemma extend (d : Chamber g k C T) (hx : x ∈ C) (loc : ∀ᶠ y in 𝓝[C] x, Nice g k f y) :
    ∃ F, (∀ y ∈ C, Nice g k F y) ∧ F =ᶠ[𝓝 x] f := by
  obtain ⟨l, lx⟩ := exists_lt (f x)
  obtain ⟨r, xr⟩ := exists_gt (f x)
  have bd : ∀ᶠ y in 𝓝[C] x, f y ∈ Ioo l r :=
    (mem_of_mem_nhdsWithin hx loc).sm.ct.continuousWithinAt (Ioo_mem_nhds lx xr)
  obtain ⟨U, op, xu, ok⟩ := mem_nhdsWithin.mp (loc.and bd)
  obtain ⟨b, lx', short⟩ := d.short hx (op.mem_nhds xu)
  obtain ⟨φ, ramp⟩ := ramp lx'
  obtain ⟨α, bound, p, a1, a0⟩ := separate ((d.compact_le b).inter_right op.isClosed_compl)
    (fun _ h => h.1.1) hx
    (fun y hy e => hy.2 (short y hy.1.1 e hy.1.2))
  let F := blend α (fun _ => l) f
  refine ⟨blend (φ ∘ T) F (fun _ => r), ?_, ?_⟩
  · intro y hy
    rcases le_total b (T y) with high|low
    · exact (Nice.const r).congr (blend_one ((d.hot _ hy).sm.ct.eventually (ramp.high _ high)))
    have hF : Nice g k F y ∧ F y ≤ r := by
      by_cases h : y ∈ U
      · obtain ⟨q, lfy, fyr⟩ := ok ⟨h, hy⟩
        refine ⟨(Nice.const l).blend q (p _ hy) (bound _) lfy.le, ?_⟩
        unfold F blend
        rarith [(bound y).2 * lfy, fyr]
      · have e : F =ᶠ[𝓝 y] fun _ => l := blend_zero (a0 _ ⟨⟨hy, low⟩, h⟩)
        exact ⟨(Nice.const l).congr e, e.eq_of_nhds.le.trans (lx.trans xr).le⟩
    exact hF.1.blend (.const r) ((d.hot _ hy).nice.comp ramp.cd ramp.mono) (ramp.bound _) hF.2
  · exact (blend_zero ((d.hot _ hx).sm.ct.eventually (ramp.low _ le_rfl))).trans (blend_one a1)

/-! ## Constructing increasing paths -/

lemma exit (d : Chamber g k C T) (o : Obstruction g k K)
    {U : Set M} (room : K ∩ closure U ⊆ C) (hx : x ∈ K) (xu : x ∈ U) :
    ∃ y ∈ K ∩ frontier U, Early g k C x y := by
  by_contra! no
  obtain ⟨f, _, p, one, zero⟩ := separate (o.compact.inter_right isClosed_frontier)
    (fun _ h => room ⟨h.1, h.2.1⟩) (room ⟨hx, subset_closure xu⟩) no
  have q : ∀ z ∈ K, Nice g k (U.indicator f) z := by
    intro z hz
    by_cases i : z ∈ interior U
    · refine (p _ (room ⟨hz, subset_closure (interior_subset i)⟩)).congr ?_
      filter_upwards [mem_interior_iff_mem_nhds.mp i] with _ h using indicator_of_mem h f
    refine (Nice.const 0).congr ?_
    by_cases c : z ∈ closure U
    · filter_upwards [zero z ⟨hz, c, i⟩] with w fw
      by_cases hw : w ∈ U
      · exact (indicator_of_mem hw f).trans fw
      · exact indicator_of_notMem hw f
    · filter_upwards [isClosed_closure.isOpen_compl.eventually_mem c] with _ h
      exact indicator_of_notMem (fun hw => h (subset_closure hw)) f
  have ku : K ⊆ U := by
    intro y hy
    by_contra n
    have r := o.rigid q hy hx
    rw [indicator_of_mem xu, indicator_of_notMem n, one.self_of_nhds] at r
    exact not_le_of_gt zero_lt_one r
  exact o.bad ⟨T, fun _ hy => d.hot _ (room ⟨hy, subset_closure (ku hy)⟩)⟩

lemma successors (d : Chamber g k C T) (o : Obstruction g k K) (sub : C ⊆ K)
    (hx : x ∈ C) (room : C ∈ 𝓝[K] x) :
    ∃ b, T x < b ∧ ∀ y ∈ C, Early g k C x y → ∀ t ∈ Icc (T y) b,
      ∃ z ∈ C, Early g k C y z ∧ T z = t := by
  obtain ⟨_, nh, s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp room
  obtain ⟨U, nu, cl, su⟩ := exists_mem_nhds_isClosed_subset nh
  obtain ⟨b, l, h⟩ := d.short hx (interior_mem_nhds.mpr nu)
  refine ⟨b, l, fun y hy e t ht => ?_⟩
  have sc : K ∩ closure (U ∩ {z | T z ≤ t}) ⊆ C := fun _ hw =>
    s ⟨su (closure_minimal inter_subset_left cl hw.2), hw.1⟩
  obtain ⟨z, ⟨zk, zc, zn⟩, yz⟩ := d.exit o sc (sub hy)
    ⟨interior_subset (h _ hy e (ht.1.trans ht.2)), ht.1⟩
  have hz := sc ⟨zk, zc⟩
  have ct := (d.hot _ hz).sm.ct.tendsto
  have le : T z ≤ t := le_of_tendsto_of_frequently ct
    ((mem_closure_iff_frequently.mp zc).mono fun _ a => a.2)
  have zu := h _ hz (e.trans yz) (le.trans ht.2)
  exact ⟨z, hz, yz, le.eq_or_lt.resolve_right fun lt => zn
    (mem_interior_iff_mem_nhds.mpr (inter_mem
      (mem_interior_iff_mem_nhds.mp zu) (ct (Iic_mem_nhds lt))))⟩

lemma path (d : Chamber g k C T) (o : Obstruction g k K) (sub : C ⊆ K)
    (hx : x ∈ C) (room : C ∈ 𝓝[K] x) :
    ∃ b, T x < b ∧ ∃ p : ℝ → M,
      (∀ t, p t ∈ C) ∧ (∀ s t, s ≤ t → Early g k C (p s) (p t)) ∧
      (∀ t ∈ Icc (T x) b, T (p t) = t) ∧ p (T x) = x := by
  obtain ⟨b, l, step⟩ := d.successors o sub hx room
  have fin (F : Finset (Icc (T x) b)) : ∃ p : ℝ → M,
      (∀ t, p t ∈ C) ∧ (∀ t, Early g k C x (p t)) ∧ (∀ t ≥ T x, T (p t) ≤ t) ∧
      (∀ s t, s ≤ t → Early g k C (p s) (p t)) ∧ (∀ t ∈ F, T (p t) = t) := by
    induction F using Finset.induction_on_max with
    | empty =>
      exact ⟨fun _ => x, fun _ => hx, fun _ => .refl _, fun _ h => h,
        fun _ _ _ => .refl _, by simp⟩
    | insert a F lt ih =>
      obtain ⟨p, mem, e, lag, mono, eq⟩ := ih
      obtain ⟨z, hz, pz, tz⟩ := step _ (mem a) (e a) a ⟨lag _ a.2.1, a.2.2⟩
      refine ⟨fun t => if t < a then p t else z, ?_, ?_, ?_, ?_, ?_⟩
      all_goals dsimp only
      · intro t
        split
        · exact mem _
        · exact hz
      · intro t
        split
        · exact e _
        · exact (e a).trans pz
      · intro t ht
        split
        · exact lag _ ht
        · exact tz.le.trans (le_of_not_gt ‹_›)
      · intro s t le
        by_cases h : t < a
        · rw [ite_eq_left h, ite_eq_left (le.trans_lt h)]
          exact mono _ _ le
        · rw [ite_eq_right h]
          split
          · rename_i hs
            exact (mono _ _ hs.le).trans pz
          · exact .refl _
      · intro t ht
        rcases Finset.mem_insert.mp ht with e|hf
        · rw [e, ite_eq_right (lt_irrefl _)]
          exact tz
        · rw [ite_eq_left (show t.val < a.val from lt _ hf)]
          exact eq _ hf
  choose p mem e lag mono hit using fin
  let lmt := Ultrafilter.of (atTop (α := Finset (Icc (T x) b)))
  have conv (t : ℝ) : ∃ y ∈ C, Tendsto (fun i => p i t) (lmt : Filter _) (𝓝 y) := by
    refine d.compact.ultrafilter_le_nhds (lmt.map (fun i => p i t)) (le_principal_iff.mpr ?_)
    change ∀ᶠ i in (lmt : Filter _), p i t ∈ C
    exact Eventually.of_forall fun i => mem i t
  choose q m c using conv
  have eq (t) (ht : t ∈ Icc (T x) b) : T (q t) = t := by
    refine tendsto_nhds_unique_of_eventuallyEq
      ((d.hot _ (m t)).sm.ct.tendsto.comp (c t)) tendsto_const_nhds ?_
    let u : Icc (T x) b := ⟨t, ht⟩
    filter_upwards [(eventually_ge_atTop ({u} : Finset _)).filter_mono (Ultrafilter.of_le _)]
      with i hi using hit i u (hi (Finset.mem_singleton.mpr rfl))
  refine ⟨b, l, q, m, ?_, eq, ?_⟩
  · exact fun s t st => early_limit (m s) (m t) (c s) (c t)
      (Eventually.of_forall fun i => mono i s t st).frequently
  · have h := early_limit hx (m (T x)) tendsto_const_nhds (c (T x))
      (Eventually.of_forall fun i => e i (T x)).frequently
    by_contra n
    exact (d.strict _ hx _ (m _) h (Ne.symm n)).ne' (eq _ ⟨le_rfl, l.le⟩)

end Chamber

/-! ## Seeing causality in the order -/

variable {p : M}

def Framed (k : ℕ∞ω) (p x : M) :=
  x ∈ (M.chart p).source ∧ ∀ᶠ y in 𝓝 x, CdAt M (flat 4) (grade k) (M.chart p) y

lemma Framed.linearize (fr : Framed k p x) (cd : CdAt M line 1 f x) :
    ∃ L, Smooth k L x ∧ (∀ v, D L x v = D f x v) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x,
        |f y - f x - (L y - L x)| ≤ ε * dist (M.chart p y) (M.chart p x) := by
  let e := M.chart p
  let f' := f ∘ e.symm
  have c : CdAt (flat 4) line 1 f' (e x) :=
    (cdAt_iff_contDiffAt (flat 4) line).mpr (cd.linear_target _ fr.1)
  have j := c.hasJacAt le_rfl
  let L : V 4 →L[ℝ] ℝ := linCL (flat 4) line (jac (flat 4) line f' (e x))
  have fd : HasFDerivAt f' L (e x) := (hasJacAt_iff_hasFDerivAt (flat 4) line).mp j
  have src := e.open_source.eventually_mem fr.1
  refine ⟨L ∘ e, ?_, ?_, ?_⟩
  · have lc : Cd (flat 4) line (grade k) L := (cd_iff_contDiff (flat 4) line).mpr L.contDiff
    exact fr.2.mono fun y h => (lc _).comp y h
  · intro v
    have lj : HasJacAt (flat 4) line L (jac (flat 4) line f' (e x)) (e x) :=
      (hasJacAt_iff_hasFDerivAt (flat 4) line).mpr L.hasFDerivAt
    have eq : f =ᶠ[𝓝 x] f' ∘ e :=
      src.mono fun _ hy => congrArg f (e.left_inv hy).symm
    have je := fr.2.self_of_nhds.hasJacAt one_le_grade
    rw [D, D, (lj.comp x je).jac, ((j.comp x je).congr_of_eventuallyEq eq).jac]
  · intro ε h
    filter_upwards [src, (e.continuousAt fr.1).eventually (fd.isLittleO.bound h)] with y hy b
    simpa only [f', Function.comp_apply, e.left_inv fr.1, e.left_inv hy, map_sub L,
      Real.norm_eq_abs, dist_eq_norm] using b

structure Patch (g : Lor M) (k : ℕ∞ω) (p : M) (C : Set M) (T : M → ℝ) : Prop where
  compact : IsCompact C
  good : g.GoodOn C
  frame : ∀ x ∈ C, Framed k p x
  hot : ∀ x ∈ C, Hot g k T x

variable [PathTheory]

namespace Patch

lemma slope (d : Patch g k p C T) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y, Early g k C x y →
      dist (M.chart p y) (M.chart p x) * c ≤ T y - T x := by
  let F (i : Fin 4) (x : M) := M.chart p x i
  have sm (i x) (hx : x ∈ C) : Smooth k (F i) x :=
    (d.frame _ hx).2.mono fun _ h => cdAt_pi.mp h i
  have tp : g.TemporalOn T C := fun _ hx => (d.hot _ hx).temporal
  have ev : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i x, x ∈ C →
      Nice g k (fun y => T y + ε * F i y) x := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [tp.perturb d.good d.compact (fun x hx => (sm i x hx).cd)] with ε t
    intro x hx
    exact ⟨(d.hot x hx).sm.add ((Smooth.const ε).mul (sm i x hx)), (t x hx).wTimeAt.nonneg _⟩
  have neg : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0:ℝ)
  have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨c, hc, a, b⟩ :=
    (pos.and ((ev.and (neg.eventually ev)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨c, hc, fun x y e => ?_⟩
  have le := e T (fun _ hx => (d.hot _ hx).nice)
  rw [← le_div_iff₀ hc, dist_pi_le_iff (div_nonneg (sub_nonneg.mpr le) hc.le)]
  intro i
  change dist (F i y) (F i x) ≤ _
  rw [Real.dist_eq, le_div_iff₀ hc, ← abs_of_pos hc, ← abs_mul, abs_le]
  constructor
  · rarith [e _ (a i)]
  · rarith [e _ (b i)]

lemma chamber (d : Patch g k p C T) : Chamber g k C T := by
  obtain ⟨c, hc, h⟩ := d.slope
  refine ⟨d.compact, d.hot, fun x hx y hy e n => sub_pos.mp ?_⟩
  have ne : M.chart p y ≠ M.chart p x := fun eq =>
    n ((M.chart p).injOn (d.frame _ hx).1 (d.frame _ hy).1 eq.symm)
  exact lt_of_lt_of_le (mul_pos (dist_pos.mpr ne) hc) (h x y e)

/-- Even for a merely C¹ clock, any small temporal perturbation
respects the order along nearby pairs based at a point. -/
lemma test (d : Patch g k p C T) (hx : x ∈ C) (w : g.WTimeAt f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x,
      (Early g k C x y → f x + 2 * ε * T x ≤ f y + 2 * ε * T y) ∧
      (Early g k C y x → f y + 2 * ε * T y ≤ f x + 2 * ε * T x) := by
  obtain ⟨c, hc, bound⟩ := d.slope
  obtain ⟨L, s, j, r⟩ := (d.frame _ hx).linearize w.cdAt
  have t := d.hot x hx
  have hot : Hot g k (fun y => L y + ε * T y) x := by
    refine ⟨s.add ((Smooth.const ε).mul t.sm), fun hv hn => ?_⟩
    rw [s.d_add ((Smooth.const ε).mul t.sm), j, (Smooth.const ε).d_mul t.sm, d_const,
      mul_zero, add_zero]
    exact add_pos_of_nonneg_of_pos (w.nonneg _ hv) (mul_pos hε (t.pos hv hn))
  obtain ⟨F, pF, e⟩ := d.chamber.extend hx ((hot.eventually d.good hx).mono fun _ h => h.nice)
  filter_upwards [r _ (mul_pos hε hc), e] with y rem ey
  constructor
  · intro h
    have q := h _ pF
    rw [ey, e.self_of_nhds] at q
    rarith [q, (abs_le.mp rem).1, hε * (bound _ _ h)]
  · intro h
    have q := h _ pF
    rw [ey, e.self_of_nhds] at q
    rw [dist_comm] at rem
    rarith [q, (abs_le.mp rem).2, hε * (bound _ _ h)]

lemma causalOn (d : Patch g k p C T) {I : Set ℝ} {q : ℝ → M}
    (mem : ∀ t, q t ∈ C)
    (mono : ∀ s t, s ≤ t → Early g k C (q s) (q t)) (eq : ∀ t ∈ I, T (q t) = t) :
    g.CausalOn q I := by
  let e := M.chart p
  have src (t) : q t ∈ e.source := (d.frame _ (mem t)).1
  have ct : ContinuousOn q I := by
    obtain ⟨c, hc, h⟩ := d.slope
    have lip : LipschitzOnWith ⟨c⁻¹, (inv_pos.mpr hc).le⟩ (e ∘ q) I := by
      refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
      change dist _ _ ≤ c⁻¹ * dist _ _
      rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hc]
      rcases le_total t s with le|le
      · refine (h _ _ (mono _ _ le)).trans ?_
        rw [eq s hs, eq t ht, Real.dist_eq]
        exact le_abs_self _
      · rw [dist_comm, dist_comm s]
        refine (h _ _ (mono _ _ le)).trans ?_
        rw [eq s hs, eq t ht, Real.dist_eq]
        exact le_abs_self _
    exact (e.continuousOn_symm.comp lip.continuousOn
      (fun {_} _ => e.map_source (src _))).congr (fun _ _ => (e.left_inv (src _)).symm)
  refine ⟨ct, fun f {a b} le sub w => ?_⟩
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  let v t ε := f (q t) + 2 * ε * T (q t)
  have lim (t) : Tendsto (v t) (𝓝[>] 0) (𝓝 (f (q t))) := by
    have c : Continuous (v t) := continuous_const.add
      ((continuous_const.mul continuous_id').mul continuous_const)
    simpa only [v, mul_zero, zero_mul, add_zero] using (c.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine le_of_tendsto_of_tendsto (lim a) (lim b) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine chain_Icc (fun s t => v s ε ≤ v t ε) lt (fun h h' => le_trans h h')
    fun t ht => ?_
  filter_upwards [(ct.mono sub _ ht).eventually (d.test (mem t) (w t ht) hε)] with s h
  exact ⟨fun l => h.2 (mono _ _ l.le), fun l => h.1 (mono _ _ l.le)⟩

end Patch

/-! ## The contradiction -/

variable [LimitAPI]

omit [PathTheory] in
lemma maximal (good : g.GoodOn K) (nr : ∀ q, ¬ g.Ray K q) (c : IsCompact K)
    (ne : K.Nonempty) : ∃ x ∈ K, ∀ y, g.Causal K x y → x = y := by
  have sc : g.StronglyCausal K := fun _ hx =>
    good.strongAt_of_no_ray c.isClosed.isLocallyClosed hx (fun _ h => (nr _ h).elim)
  let R (x y : K) := g.Causal K x y
  have refl : Std.Refl R := ⟨fun x => .refl x.2⟩
  refine (exists_maximal_of_chains_bounded (r := R) ?_ (fun p => Causal.trans p)).elim
    fun x m => ⟨x, x.2, fun y h => sc.antisymm h (m ⟨y, h.right_mem⟩ h)⟩
  intro S chain
  rcases S.eq_empty_or_nonempty with rfl|ns
  · exact ⟨⟨_, ne.some_mem⟩, by simp⟩
  let F (i : S) := {y | g.Causal K i.val y}
  have : Nonempty S := ns.to_subtype
  have cl (i) : IsClosed (F i) := (sc.isClosed_causal good c).preimage
    (continuous_const.prodMk continuous_id)
  refine (IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F ?_
    (fun i => ⟨_, Causal.refl i.val.property⟩)
    (fun i => c.of_isClosed_subset (cl i) (fun _ h => h.right_mem)) cl).elim
    fun y hy => ⟨⟨y, (mem_iInter.mp hy (Classical.ofNonempty)).right_mem⟩,
      fun _ ha => mem_iInter.mp hy ⟨_, ha⟩⟩
  intro i j
  rcases chain.total i.2 j.2 with h|h
  · exact ⟨j, fun _ => Causal.trans h, Subset.rfl⟩
  · exact ⟨i, Subset.rfl, fun _ => Causal.trans h⟩

lemma temporal (goodC : g.GoodOn C) (cc : IsCompact C) (no : ∀ q, ¬ g.Ray C q)
    (lo : 1 ≤ k) (hi : k ≤ ∞) (reg : ADS.CdNear M M k id C) :
    ∃ t, g.TemporalOn t C ∧ ADS.CdNear M line k t C := by
  suffices Warm g k C by
    obtain ⟨t, h⟩ := this
    exact ⟨t, fun _ hx => (h _ hx).temporal, (smooth_near lo hi).mp fun _ hx => (h _ hx).sm⟩
  by_contra bad
  obtain ⟨K, sub, o⟩ := obstruction goodC cc bad
  have good := goodC.mono sub
  have nr (q) (hq : g.Ray K q) : False := no q
    (hq.of_closed sub (fun _ h => o.compact.isClosed.closure_subset h.1))
  obtain ⟨x, hx, max⟩ := maximal good nr o.compact o.nonempty

  -- Build a framed patch about x.
  have frame : ∀ᶠ y in 𝓝 x, Framed k x y := by
    obtain ⟨V, op, s, h⟩ := reg
    have op' := (M.chart x).open_source
    filter_upwards [op.eventually_mem (s (sub hx)), op'.eventually_mem (M.mem x)] with _ a b
    refine ⟨b, ?_⟩
    filter_upwards [op.eventually_mem a, op'.eventually_mem b] with _ a b
    rw [grade_eq lo hi]
    exact cdAt_chart (h.cdAt (op.mem_nhds a)) b
  obtain ⟨τ, t⟩ := exists_temporalAt (good.good x hx)
  obtain ⟨T, s, j, _⟩ := frame.self_of_nhds.linearize t.cdAt
  have h : Hot g k T x := ⟨s, fun v n => (j _).symm ▸ t.pos _ v n⟩
  obtain ⟨_, nh, ok⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((frame.filter_mono nhdsWithin_le_nhds).and (h.eventually good hx))
  obtain ⟨F, nf, cf, sf⟩ := exists_mem_nhds_isClosed_subset nh
  have d : Patch g k x (K ∩ F) T :=
    ⟨o.compact.inter_right cf, good.mono inter_subset_left,
      fun _ a => (ok ⟨sf a.2, a.1⟩).1, fun _ a => (ok ⟨sf a.2, a.1⟩).2⟩

  obtain ⟨b, l, q, mem, mono, eq, start⟩ := d.chamber.path o inter_subset_left
    ⟨hx, mem_of_mem_nhds nf⟩ (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds nf))
  have rel : g.Causal K (q (T x)) (q b) :=
    (d.causalOn mem mono eq).causal l.le (fun _ _ => (mem _).1)
  rw [start] at rel
  exact l.ne ((congrArg T (max _ rel)).trans (eq b ⟨l.le, le_rfl⟩))

/-! ## Adapting the clock at the bottom -/

lemma start {E : Set M} {t : M → ℝ}
    (good : g.GoodOn (K ∪ E)) (kc : IsCompact K) (ec : IsCompact E)
    (nr : ∀ p, ¬ g.Ray K p) (lo : 1 ≤ k) (hi : k ≤ ∞) (reg : ADS.CdNear M M k id K)
    (tp : g.TemporalOn t E) (cd : ADS.CdNear M line k t E) (zero : ∀ x ∈ E, t x = 0)
    (loc : ∀ x ∈ E, ∀ᶠ y in 𝓝 x, y ∈ K \ E → 0 < t y) :
    ∃ f, g.TemporalOn f (K ∪ E) ∧ ADS.CdNear M line k f (K ∪ E) ∧
      (∀ x ∈ E, f =ᶠ[𝓝 x] t) ∧ ∀ x ∈ K \ E, 0 < f x := by
  classical
  -- Choose an arbitrary temporal clock above the collar.
  obtain ⟨f, hf, c⟩ := temporal (good.mono subset_union_left) kc nr lo hi reg
  obtain ⟨b, hb⟩ := kc.bddBelow_image (f := f) fun _ hx =>
    (hf _ hx).cdAt.continuousAt.continuousWithinAt
  let r := fun x => f x + (1 - b)
  have rh x (hx : x ∈ K) : Hot g k r x :=
    (show Hot g k f x from ⟨(smooth_near lo hi).mpr c _ hx, (hf _ hx).pos _⟩).shift _
  have rb x (hx : x ∈ K) : 1 ≤ r x := by
    have h : b ≤ f x := hb (mem_image_of_mem _ hx)
    unfold r
    rarith [h]

  -- A closed collar with t currently small and positive, frontier at positive t.
  have th x (hx : x ∈ E) : Hot g k t x :=
    ⟨(smooth_near lo hi).mpr cd _ hx, (tp _ hx).pos _⟩
  have nh : {x | x ∈ K \ E → Hot g k t x ∧ 0 < t x ∧ t x ≤ 1} ∈ 𝓝ˢ E := by
    refine mem_nhdsSet_iff_forall.mpr fun x hx => ?_
    have lt : t x < 1 := (zero _ hx).trans_lt zero_lt_one
    filter_upwards [eventually_nhdsWithin_iff.mp ((th x hx).eventually good (.inr hx)),
      loc _ hx, (th x hx).sm.ct.eventually (gt_mem_nhds lt)] with y h p l
    exact fun hy => ⟨h (.inl hy.1), p hy, l.le⟩
  obtain ⟨F, nf, cf, ok⟩ := exists_mem_nhdsSet_isClosed_subset nh ec.isClosed
  have fr x (hx : x ∈ K ∩ frontier F) : Hot g k t x ∧ 0 < t x := by
    have h := ok (cf.closure_subset hx.2.1) ⟨hx.1, fun xe => hx.2.2
      (mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp nf x xe))⟩
    exact ⟨h.1, h.2.1⟩
  obtain ⟨a, ha, small⟩ := (kc.inter_right isClosed_frontier).exists_forall_le'
    (fun x hx => (fr x hx).1.sm.ct.continuousWithinAt) (fun x hx => (fr x hx).2)

  -- Transition using t before reaching the frontier.
  obtain ⟨φ, ramp⟩ := ramp ha
  let u x := if x ∈ F then φ (t x) else (1 : ℝ)
  have germ x (hx : x ∈ E) : blend u t r =ᶠ[𝓝 x] t := by
    apply blend_zero
    filter_upwards [mem_nhdsSet_iff_forall.mp nf x hx,
      (th x hx).sm.ct.eventually (ramp.low _ (zero _ hx).le)] with y yf e
    exact (ite_eq_left yf).trans e
  have result x (hx : x ∈ K \ E) : Hot g k (blend u t r) x ∧ 0 < blend u t r x := by
    by_cases i : x ∈ interior F
    · have e : u =ᶠ[𝓝 x] φ ∘ t := by
        filter_upwards [mem_interior_iff_mem_nhds.mp i] with y yf using ite_eq_left yf
      have bnd : u x ∈ Icc 0 1 := by
        rw [e.eq_of_nhds]
        exact ramp.bound _
      obtain ⟨hot, pos, le⟩ := ok (interior_subset i) hx
      have l := le.trans (rb x hx.1)
      exact ⟨hot.blend (rh _ hx.1) ((hot.nice.comp ramp.cd ramp.mono).congr e) bnd l,
        add_pos_of_pos_of_nonneg pos (mul_nonneg bnd.1 (sub_nonneg.mpr l))⟩
    have e : blend u t r =ᶠ[𝓝 x] r := by
      apply blend_one
      by_cases xf : x ∈ F
      · have h : x ∈ K ∩ frontier F := ⟨hx.1, subset_closure xf, i⟩
        filter_upwards [(fr x h).1.sm.ct.eventually (ramp.high _ (small _ h))] with y eq
        exact ite_eq_right_iff.mpr (fun _ => eq)
      · filter_upwards [cf.isOpen_compl.eventually_mem xf] with y yf using ite_eq_right yf
    exact ⟨(rh _ hx.1).congr e, zero_lt_one.trans_le ((rb _ hx.1).trans e.eq_of_nhds.ge)⟩
  have hot x (hx : x ∈ K ∪ E) : Hot g k (blend u t r) x := by
    by_cases h : x ∈ E
    · exact (th _ h).congr (germ _ h)
    · exact (result x ⟨hx.resolve_right h, h⟩).1
  exact ⟨_, fun x hx => (hot x hx).temporal, (smooth_near lo hi).mp (fun x hx => (hot x hx).sm),
    germ, fun x hx => (result x hx).2⟩

lemma existence (good : g.GoodOn K) (c : IsCompact K) (nr : ∀ p, ¬ g.Ray K p) :
    ∃ t, g.TemporalOn t K := by
  obtain ⟨t, h, _⟩ := temporal good c nr le_rfl (by simp)
    ⟨univ, isOpen_univ, subset_univ _, fun x _ => (M.reg_one x).cdWithinAt⟩
  exact ⟨t, h⟩

/-! ## The one-sided seam operation -/

lemma seam {A B : Set M}
    (good : g.GoodOn (A ∪ B)) (ac : IsCompact A) (bc : IsCompact B)
    (atime : ∃ t, g.TemporalOn t A) (btime : ∃ t, g.TemporalOn t B)
    (cut : ∀ x ∈ A ∩ B, ∃ t, g.TemporalAt t x ∧ ∀ᶠ y in 𝓝 x, y ∈ A → t y ≤ t x) :
    ∃ t, g.TemporalOn t (A ∪ B) := by
  refine existence good (ac.union bc) ?_
  intro q ray
  have hit : ∃ a, 0 ≤ a ∧ q a ∈ B := by
    by_contra! bad
    obtain ⟨_, t⟩ := atime
    exact (t.stronglyCausal (good.mono subset_union_left)).not_ray ac
      (ray.mono subset_union_left (fun _ s => (ray.mapsTo s).resolve_right (bad _ s)))
  obtain ⟨a, ha, h⟩ := hit
  obtain ⟨_, t⟩ := btime
  refine (t.stronglyCausal (good.mono subset_union_right)).not_ray bc
    ((ray.shift ha).mono subset_union_right ?_)
  -- Once in B, the path must stay in B.
  intro b hb
  change b + a ∈ q ⁻¹' B
  have cl : IsClosed (q ⁻¹' B ∩ Icc a (b + a)) := by
    rw [inter_comm]
    exact ContinuousOn.preimage_isClosed_of_isClosed
      (ray.causalOn.continuousOn.mono (fun _ s => ha.trans s.1)) isClosed_Icc bc.isClosed
  refine cl.Icc_subset_of_forall_mem_nhdsWithin h ?_ ⟨le_add_of_nonneg_left hb, le_rfl⟩
  rintro x ⟨xb, xa, _⟩
  have xp := ha.trans xa
  obtain ⟨f, fx, ok⟩ : ∃ f, g.TemporalAt f (q x) ∧
      ∀ᶠ y in 𝓝 (q x), y ∈ A → f y ≤ f (q x) := by
    by_cases inA : q x ∈ A
    · exact cut _ ⟨inA, xb⟩
    obtain ⟨f, fx⟩ := exists_temporalAt (good.good _ (.inr xb))
    exact ⟨f, fx, (ac.isClosed.isOpen_compl.eventually_mem inA).mono fun _ n i => (n i).elim⟩
  have lim : Tendsto q (𝓝[≥] x) (𝓝[A ∪ B] (q x)) :=
    ((ray.causalOn.continuousOn _ xp).tendsto_nhdsWithin ray.mapsTo).mono_left
      (nhdsWithin_mono _ (Ici_subset_Ici.mpr xp))
  have ev := lim.eventually ((fx.eventually good (.inr xb)).and
    (ok.filter_mono nhdsWithin_le_nhds))
  obtain ⟨z, xz, room⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp ev
  refine mem_of_superset (Icc_mem_nhdsGT xz) ?_
  intro y hy
  rcases ray.mapsTo (xp.trans hy.1) with a | b
  · let D := {m ∈ A ∪ B | g.TemporalAt f m}
    have rel : g.Causal D (q x) (q y) := (ray.causalOn.mono
      (fun _ s => xp.trans s.1)).causal hy.1 (fun _ s =>
        ⟨ray.mapsTo (xp.trans s.1), (room ⟨s.1, s.2.trans hy.2⟩).1⟩)
    have eq : q x = q y := by
      by_contra ne
      exact (rel.temporal_lt (good.mono inter_subset_left) (fun _ h => h.2) ne).not_ge
        ((room hy).2 a)
    exact show q y ∈ B from eq ▸ (show q x ∈ B from xb)
  · exact b

public theorem make : TemporalAPI where
  temporal_start := start
  temporal_near := temporal
  exists_temporal := existence
  temporal_union := seam

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Lor.TemporalChoice.make

end Lor.TemporalChoice
end

/-!
## Building compact wall developments: the basics

* obtaining and normalizing collar clocks
* transporting the local past condition `Down`
* grade changes and re-parametrization
-/

section
namespace ADS.Builder

open Set Filter
open scoped Topology Matrix ContDiff
attribute [local irreducible] CdWithinAt HasJacWithinAt

/-! ### Smooth cutoffs -/

section

variable {n : ℕ} {M : Mfd n} {k : ℕ∞ω}

structure Cut (M : Mfd n) (k : ℕ∞ω) (V : Set M) (f : M → ℝ) : Prop where
  cd : Cd M line k f
  range : ∀ x, f x ∈ Icc 0 1
  off : ∀ x ∉ V, ∀ᶠ y in 𝓝 x, f y = 0

def one (f : M → ℝ) : Set M := interior {x | f x = 1}

lemma local_cut {V : Set M} {x} (hi : k ≤ ∞) (hv : V ∈ 𝓝 x)
    (reg : ∀ᶠ y in 𝓝 x, CdAt M M k id y) :
    ∃ f, Cut M k V f ∧ x ∈ one f := by
  let e := M.chart x
  have hx : x ∈ e.source := M.mem x
  obtain ⟨C, hc, cl, sub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (inter_mem hv (e.open_source.mem_nhds hx)) reg)
  obtain ⟨r, hr, rb⟩ := Metric.mem_nhds_iff.mp (e.tendsto_symm hx hc)
  let b : ContDiffBump (e x) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have cb : Cd (flat n) line k b :=
    (cd_iff_contDiff (flat n) line).mpr (b.contDiff.of_le hi)
  classical
  let f := e.source.indicator (b ∘ e)
  have off (y) (hy : y ∉ C) : ∀ᶠ z in 𝓝 y, f z = 0 := by
    filter_upwards [cl.isOpen_compl.mem_nhds hy] with z hz
    by_cases hm : z ∈ e.source
    · rw [show f z = b (e z) from indicator_of_mem hm _]
      by_contra ne
      have hs : e z ∈ Function.support b := ne
      rw [b.support_eq] at hs
      have hz' : e.symm (e z) ∈ C := rb hs
      exact hz ((e.left_inv hm) ▸ hz')
    · exact indicator_of_notMem hm _
  refine ⟨f, ⟨?_, ?_, fun y hy => off y (fun m => hy (sub m).1.1)⟩, mem_interior_iff_mem_nhds.mpr ?_⟩
  · intro y
    by_cases hy : y ∈ C
    · obtain ⟨⟨-, hm⟩, h⟩ := sub hy
      apply ((cb (e y)).comp y (cdAt_chart h hm)).congr_of_eventuallyEq
      filter_upwards [e.open_source.mem_nhds hm] with _ hz
      exact indicator_of_mem hz _
    exact cdAt_const.congr_of_eventuallyEq (off y hy)
  · intro y
    by_cases h : y ∈ e.source
    · simp only [f, indicator_of_mem h]
      exact ⟨b.nonneg, b.le_one⟩
    · simp [f, h]
  · filter_upwards [e.open_source.mem_nhds hx, (e.continuousAt hx).eventually b.eventuallyEq_one]
      with y hy hi
    exact (indicator_of_mem hy _).trans hi

public lemma cutoff {K V : Set M} (hi : k ≤ ∞) (cmp : IsCompact K) (hv : K ⊆ interior V)
    (reg : CdNear M M k id K) :
    ∃ f : M → ℝ, Cd M line k f ∧ (∀ x, f x ∈ Icc 0 1) ∧
      (∀ x ∉ V, ∀ᶠ y in 𝓝 x, f y = 0) ∧ (∀ x ∈ K, ∀ᶠ y in 𝓝 x, f y = 1) := by
  suffices ∃ f, Cut M k V f ∧ K ⊆ one f by
    obtain ⟨f, h, sub⟩ := this
    exact ⟨f, h.cd, h.range, h.off, fun _ m => mem_interior_iff_mem_nhds.mp (sub m)⟩
  apply cmp.induction_on (p := fun L => ∃ f, Cut M k V f ∧ L ⊆ one f)
  · exact ⟨fun _ => 0, ⟨cd_const, fun _ => ⟨le_rfl, zero_le_one⟩,
      fun _ _ => .of_forall (fun _ => rfl)⟩, empty_subset _⟩
  · rintro _ _ sub ⟨f, c, e⟩
    exact ⟨f, c, sub.trans e⟩
  · rintro _ _ ⟨f, cf, ef⟩ ⟨g, cg, eg⟩
    refine ⟨fun y => 1 - (1 - f y) * (1 - g y), ⟨?_, ?_, ?_⟩, ?_⟩
    · exact cd_const.sub ((cd_const.sub cf.cd).mul (cd_const.sub cg.cd))

    · intro x
      obtain ⟨h, h'⟩ := cf.range x
      obtain ⟨i, i'⟩ := cg.range x
      exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left
        (sub_nonneg.mpr i') (sub_le_self _ h)).trans (sub_le_self _ i)), sub_le_self _ (mul_nonneg
          (sub_nonneg.mpr h') (sub_nonneg.mpr i'))⟩
    · intro x hx
      filter_upwards [cf.off x hx, cg.off x hx] with y a b using by simp [a, b]
    · rintro x (h|h)
      · exact interior_mono (s := {x | f x = 1}) (by intro y e; simp [show f y = 1 from e]) (ef h)
      · exact interior_mono (s := {x | g x = 1}) (by intro y e; simp [show g y = 1 from e]) (eg h)
  · intro x hx
    obtain ⟨f, cf, ef⟩ :=
      local_cut hi (mem_interior_iff_mem_nhds.mp (hv hx)) (reg.eventually hx)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds ef), f, cf, Subset.rfl⟩

end

/-! ### Collar clocks -/

variable {M N : Mfd 4} {W : Wall M} {X : Wall N}
  {A K U : Set M} {B : Set (V 3)} {k : ℕ∞ω} {σ : V 3 → M}

section

variable {g : Lor M} {z : V 3} {f h : M → ℝ}

open Lor.TemporalChoice

def Valid (g : Lor M) (k : ℕ∞ω) (σ : V 3 → M) (f : M → ℝ) (z : V 3) : Prop :=
  Hot g k f (σ z) ∧ ∀ᶠ y in 𝓝 z, f (σ y) = 0

lemma Valid.congr (a : Valid g k σ f z) (ct : ContinuousAt σ z) (e : h =ᶠ[𝓝 (σ z)] f) :
    Valid g k σ h z := by
  refine ⟨a.1.congr e, ?_⟩
  filter_upwards [ct.eventually e, a.2] with y ey using ey.trans

variable [Lor.PathTheory]

lemma Valid.eventually (a : Valid g k σ f z) (ct : ContinuousAt σ z)
    (hg : g.Regular k U) (hz : σ z ∈ U) :
    ∀ᶠ y in 𝓝 z, Valid g k σ f y := by
  have ht := a.1.eventually hg.toGoodOn hz
  rw [hg.isOpen.nhdsWithin_eq hz] at ht
  exact (ct.eventually ht).and (eventually_eventually_nhds.mpr a.2)

lemma combine (hg : g.Regular k U) (lo : 1 ≤ k) (hi : k ≤ ∞)
    (cmp : IsCompact B) (cd : CdNear (flat 3) M k σ B) (hm : MapsTo σ B U) (inj : InjOn σ B)
    (split : ∀ z ∈ B, Valid g k σ f z ∨ Valid g k σ h z) :
    ∃ t, ∀ z ∈ B, Valid g k σ t z := by
  let bad (t : M → ℝ) := σ '' (B \ interior {z | Valid g k σ t z})
  have cb (t) : IsCompact (bad t) :=
    (cmp.diff isOpen_interior).image_of_continuousOn (cd.continuousOn.mono sdiff_subset)
  have xb (t z) (m : z ∈ B) (v : ¬ Valid g k σ t z) : σ z ∈ bad t :=
    ⟨z, ⟨m, fun p => v (interior_subset (s := {z | Valid g k σ t z}) p)⟩, rfl⟩
  have sub : bad f ⊆ interior (bad h)ᶜ := by
    rw [(cb h).isClosed.isOpen_compl.interior_eq]
    rintro _ ⟨z, ⟨m, a⟩, rfl⟩ ⟨y, ⟨m', b⟩, e⟩
    cases inj m' m e
    cases split _ m with
    | inl v => exact a (mem_interior_iff_mem_nhds.mpr (v.eventually (cd.cdAt m).continuousAt hg (hm m)))
    | inr v => exact b (mem_interior_iff_mem_nhds.mpr (v.eventually (cd.cdAt m).continuousAt hg (hm m)))
  have reg : CdNear M M k id (bad f) :=
    ⟨U, hg.isOpen, (hm.mono_left sdiff_subset).image_subset, hg.reg.of_le le_self_add⟩
  obtain ⟨u, cu, ru, zero, one⟩ := cutoff hi (cb f) sub reg
  have su (x) : Smooth k u x := by
    rw [Smooth, grade_eq lo hi]
    exact .of_forall cu
  refine ⟨blend u f h, fun z m => ?_⟩
  by_cases a : Valid g k σ f z
  · by_cases b : Valid g k σ h z
    · refine ⟨a.1.blend' b.1 (su _) (ru _) (fun _ _ => ?_), ?_⟩
      · simp [a.2.self_of_nhds, b.2.self_of_nhds]
      filter_upwards [a.2, b.2] with _ ha hb using by simp [blend, ha, hb]
    exact a.congr (cd.cdAt m).continuousAt (blend_zero (zero _ (not_not.mpr (xb _ _ m b))))
  exact ((split _ m).resolve_left a).congr (cd.cdAt m).continuousAt (blend_one (one _ (xb _ _ m a)))

lemma collar (hg : g.Regular k U) (low : 2 ≤ k) (hi : k ≤ ∞)
    (cmp : IsCompact B) (cd : CdNear (flat 3) M k σ B) (hm : MapsTo σ B U)
    (inj : InjOn σ B) (pos : ∀ z ∈ B, (g.first (flat 3) σ z).PosDef) :
    ∃ t, g.TemporalOn t (σ '' B) ∧ CdNear M line k t (σ '' B) ∧
      ∀ z ∈ B, ∀ᶠ y in 𝓝 z, t (σ y) = 0 := by
  have lo : 1 ≤ k := le_trans (by decide) low
  let p (L : Set (V 3)) := ∃ f, ∀ z ∈ B ∩ closure L, Valid g k σ f z
  obtain ⟨t, ht⟩ : p B := by
    apply cmp.induction_on (p := p)
    · exact ⟨0, by simp⟩
    · rintro _ _ sub ⟨f, a⟩
      exact ⟨f, fun z m => a z ⟨m.1, closure_mono sub m.2⟩⟩
    · rintro _ _ ⟨f, a⟩ ⟨h, b⟩
      apply combine (f := f) (h := h) hg lo hi (cmp.inter_right isClosed_closure)
        (cd.mono inter_subset_left) (hm.mono_left inter_subset_left)
        (inj.mono inter_subset_left)
      rw [closure_union, inter_union_distrib_left]
      exact fun z m => Or.imp (a z) (b z) m
    · intro z m
      obtain ⟨t, ct, hot, zero⟩ :=
        exists_local_clock lo hg (hm m) (cd.eventually m) (pos _ m)
      have v : Valid g k σ t z :=
        ⟨⟨(smooth_near lo hi).mpr ct _ rfl, hot.pos _⟩, zero⟩
      obtain ⟨L, hl, cl, sub⟩ := exists_mem_nhds_isClosed_subset
        (v.eventually (cd.cdAt m).continuousAt hg (hm m))
      refine ⟨L, mem_nhdsWithin_of_mem_nhds hl, t, ?_⟩
      rw [cl.closure_eq]
      exact fun _ m => sub m.2
  rw [inter_eq_left.mpr subset_closure] at ht
  refine ⟨t, ?_, (smooth_near lo hi).mp ?_, fun _ m => (ht _ m).2⟩
  · rintro _ ⟨z, m, rfl⟩; exact (ht z m).1.temporal
  rintro _ ⟨z, m, rfl⟩; exact (ht z m).1.sm

lemma collar_wall (s : W.Section k B σ) :
    ∃ t, (∀ z ∈ B, W.Clock σ z t) ∧ CdNear M line k t (σ '' B) := by
  obtain ⟨_, u, sub⟩ := s.around
  obtain ⟨_, inc, hg⟩ := u.regularNear
  obtain ⟨t, temp, ct, zero⟩ := collar hg u.low u.high s.compact s.cd
    (mapsTo_iff_image_subset.mpr (sub.trans inc)) s.injOn s.spacelike
  exact ⟨t, fun z m => ⟨temp _ (mem_image_of_mem _ m), zero z m⟩, ct⟩

public theorem clocks [Lor.LimitAPI] [Lor.TemporalAPI] : Wall.ClockAPI where
  collar_clock := collar
  exists_clock := collar_wall
  start_clock {P k B σ} f ok := by
    obtain ⟨t, tf, ct⟩ := collar_wall f.toSection
    have tp : P.W.h.TemporalOn t P.E := by
      rw [← f.entry]
      rintro _ ⟨z, m, rfl⟩
      exact (tf _ m).1
    rw [f.entry] at ct
    have zero : ∀ x ∈ P.E, t x = 0 := by
      rw [← f.entry]
      rintro _ ⟨z, m, rfl⟩
      exact (tf _ m).2.self_of_nhds
    have sign : ∀ x ∈ P.E, ∀ᶠ y in 𝓝 x, y ∈ P.K \ P.E → 0 < t y := by
      intro x m
      rw [← f.entry] at m
      obtain ⟨z, m, rfl⟩ := m
      obtain ⟨u, cu, a⟩ := f.above z m
      filter_upwards [f.clock_compare m cu (tf z m), a] with _ s h
      exact fun hy => s.pos.mp ((h hy.1).1.lt_of_ne (fun e => hy.2 ((h hy.1).2 e.symm)))
    have eq := union_eq_self_of_subset_right ok.entry
    have good := ok.around.goodOn
    obtain ⟨_, h⟩ := ok.temporal
    obtain ⟨u, hot, cd, germ, pos⟩ := (show P.W.h.GoodOn (P.K ∪ P.E) by rwa [eq]).temporal_start
      ok.compact ok.compact_entry (fun _ => (h.stronglyCausal good).not_ray ok.compact)
      ((by decide : (1 : ℕ∞ω) ≤ 30).trans ok.low) ok.around.high
      (ok.around.reg.of_le le_self_add) tp ct zero sign
    rw [eq] at hot cd
    refine ⟨u, hot, cd, fun z m => ?_, pos⟩
    have hm : σ z ∈ P.E := f.entry ▸ mem_image_of_mem _ m
    exact ⟨hot _ (ok.entry hm),
      ((germ _ hm).comp_tendsto (f.cd.cdAt m).continuousAt).trans (tf z m).2⟩

end

/-! ### Down -/

open Wall
section

variable [Lor.PathCalc] {x : M} {f : M → N}

lemma pre {L : Set N} (d : X.Down L (f x)) (c : W.Copy X k A f) (m : x ∈ A) :
    W.Down (f ⁻¹' L) x := by
  obtain ⟨V, hv, h⟩ := d
  obtain ⟨U, T, w, t, sub, i⟩ := c
  have nh : U ∩ f ⁻¹' V ∈ 𝓝[{y | 0 ≤ W.Ω y}] x := by
    rw [← w.isOpen.nhds_eq (sub m)]
    apply inter_mem self_mem_nhdsWithin
    change V ∈ map f (𝓝[U] x)
    rw [i.map_nhds w.toBasic t.toBasic (sub m)]
    exact nhdsWithin_mono _ t.isOpen.subset hv
  exact ⟨_, nh, fun _ p => h _ (i.map_causal' w.toBasic t.toBasic
    inter_subset_left (fun _ s => s.2) p)⟩

omit [Lor.PathCalc] in
public theorem down [Lor.PathTheory] : Wall.DownAPI where
  preimage := pre
  copy {M N W X k A f K x} d c m := by
    have : Nonempty M := ⟨x⟩
    obtain ⟨e, rfl, sub, -, -, c'⟩ := c.exists_oph
    have d' : W.Down K (e.symm (e x)) := by rwa [e.left_inv (sub m)]
    apply (pre d' c' (mem_image_of_mem _ m)).mono_near
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (e.open_target.mem_nhds (e.map_source (sub m)))] with _ h
    exact fun y => ⟨_, y, e.right_inv h⟩
  temporalAt_copy c m t := c.pull_temporalAt m t
  temporal_image {M N W X k A f} c _ t := by
    obtain ⟨t, h⟩ := t
    rcases isEmpty_or_nonempty (α := M) with _ | _
    · exact ⟨0, by rintro _ ⟨x, _, _⟩; exact isEmptyElim x⟩
    obtain ⟨e, rfl, sub, -, -, c'⟩ := c.exists_oph
    refine ⟨t ∘ e.symm, fun _ m => c'.pull_temporalAt m (h _ ?_)⟩
    obtain ⟨x, m, rfl⟩ := m
    rwa [e.left_inv (sub m)]
  temporal {M W k U x t} w m hot := by
    have g := w.around.goodOn
    refine ⟨{y ∈ U | W.h.TemporalAt t y}, ?_, fun y h => ?_⟩
    · rw [← w.isOpen.nhds_eq m]
      exact inter_mem self_mem_nhdsWithin (hot.eventually g m)
    exact or_iff_not_imp_left.mpr
      (h.temporal_lt (g.mono inter_subset_left) (fun _ m => m.2))

end

/-! ### Grade and parametrization -/

variable {P : Piece} {l : ℕ∞ω} {D : Port} {f : V 4 → P.M}

lemma small (h : 30 ≤ k) : 2 ≤ k := le_trans (by decide) h

lemma port (d : D.Ok k) (h : l ≤ k) (lo : 2 ≤ l) : D.Ok l :=
  { d with around := d.around.of_le lo h }

lemma ok (p : P.Ok k) (h : l ≤ k) (lo : 30 ≤ l) : P.Ok l :=
  { p with low := lo, around := p.around.of_le (small lo) h }

lemma top (t : P.Top k D f) (h : l ≤ k) (lo : 2 ≤ l) : P.Top l D f :=
  { t with ok := port t.ok h lo, copy := t.copy.of_le lo h }

lemma bottom (b : P.Bottom k D f) (h : l ≤ k) (lo : 2 ≤ l) : P.Bottom l D f :=
  { b with ok := port b.ok h lo, copy := b.copy.of_le lo h }

lemma foot {σ : V 3 → P.M} {A} {φ : V 3 → V 3}
    (p : P.Foot k B σ) (cmp : IsCompact A) (bij : BijOn φ A B)
    (cd : CdNear (flat 3) (flat 3) k φ A)
    (det : ∀ x ∈ A, (jac (flat 3) (flat 3) φ x).det ≠ 0) :
    P.Foot k A (σ ∘ φ) where
  toSection := p.precomp cmp bij.mapsTo bij.injOn cd det
  entry := by rw [image_comp, bij.image_eq, p.entry]
  above x m := by
    obtain ⟨t, h, a⟩ := p.above _ (bij.mapsTo m)
    exact ⟨t, ⟨h.1, (cd.cdAt m).continuousAt.eventually h.2⟩, a⟩

lemma det {φ : V 3 ≃ₜ V 3} (lo : 2 ≤ k) (cd : ContDiff ℝ k φ)
    (cd' : ContDiff ℝ k φ.symm) (x : V 3) :
    (jac (flat 3) (flat 3) φ x).det ≠ 0 := by
  have h : 1 ≤ k := le_trans (by decide) lo
  have j := jac_comp (M := flat 3) (N := flat 3) (f := φ) x
    (cd_flat_iff.mpr (cd'.of_le h) (φ x))
    (cd_flat_iff.mpr (cd.of_le h) x)
  rw [show φ.symm ∘ φ = id by simp, jac_id] at j
  exact Matrix.det_ne_zero_of_left_inverse j.symm

public theorem basic [SurfaceAPI] : Piece.BasicAPI where
  port_of_le := port
  ok_of_le := ok
  top_of_le := top
  bottom_of_le := bottom
  foot_of_le p h lo := { p with toSection := p.toSection.of_le lo h }
  paste_of_le p h lo :=
    { p with
      ok_left := ok p.ok_left h lo
      ok_right := ok p.ok_right h lo
      top := top p.top h (small lo)
      bottom := bottom p.bottom h (small lo)
      ok := ok p.ok h lo
      left := p.left.of_le (small lo) h
      right := p.right.of_le (small lo) h }
  section_reparamOn s := s.precomp
  section_reparam {M W k B σ φ} s c d :=
    s.precomp (φ.isCompact_preimage.mpr s.compact) (fun _ m => m) φ.injective.injOn
      (cdNear_of_cd (cd_flat_iff.mpr c)) (fun _ _ => det s.around.low c d _)
  foot_reparamOn := foot
  foot_reparam {P k B σ φ} p c d :=
    foot p (φ.isCompact_preimage.mpr p.compact) φ.bijective.bijOn_preimage
      (cdNear_of_cd (cd_flat_iff.mpr c)) (fun _ _ => det p.around.low c d _)
  first_reparam {M W k B σ φ x} s m c :=
    @first_precomp M (flat 3) (flat 3) σ φ x W.g (s.cdAt_one m) (cdAt_flat_iff.mpr c)
  dataK_reparam {M W k B σ φ x} s m pos c d := by
    obtain ⟨_, w, sub⟩ := s.around
    exact @SurfaceAPI.dataK_precomp _ (flat 3) (flat 3) M W.g φ σ x _
      (w.phys.of_le w.one_le) ((s.cd.cdAt m).of_le w.low)
      (cdAt_flat_iff.mpr c) (w.interior_iff.mpr ⟨sub (mem_image_of_mem _ m), pos⟩)
      (s.phys m) d

end ADS.Builder
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Builder.clocks SmoothBranching.ADS.Builder.down SmoothBranching.ADS.Builder.basic

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
