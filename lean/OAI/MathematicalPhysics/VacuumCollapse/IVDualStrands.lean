module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection.DualShuttle
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IBP
import OAI.MathematicalPhysics.VacuumCollapse.IVDualReverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Yarn and probe calculus

* `Yarn` operations: twist, support and regularity under jet,
  multiplication by coefficients, reversal.
* `Probe`: periodic fields usable as test functions on one pane.
  The hypotheses are global for convenience; in particular we ask
  them to vanish near the endpoints of *all* panes.
* Separation by these probes and integration by parts for a machine.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Stabilization.Reflection
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open _root_.Set _root_.Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ Stabilization.Branching.WJ SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Cyl Stabilization.IBP
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {s : Side} {P p : ℝ} {j k : ℕ}
variable {E F Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {S : Z ≃ₗ[ℝ] Z}

/-! ## Yarn -/

lemma on_ground {A : Type} {f g : Ground A}
    (h : ∀ x, f.uncurry x = g.uncurry x) : f = g :=
  funext fun t => funext fun x => by simpa only [Ground.uncurry_tx] using h (tx t x)

lemma unc_add {A : Type} [Add A] (f g : Ground A) :
    (f+g).uncurry = f.uncurry + g.uncurry := rfl

lemma unc_smul {A : Type} [SMul ℝ A] (r : ℝ) (f : Ground A) :
    (r • f).uncurry = r • f.uncurry := rfl

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Profile.diff_one {f : Ground E} (h : Profile 1 f) :
    Differentiable ℝ f.uncurry :=
  h.cd.differentiable one_ne_zero

lemma jet_add {f g : Ground E} (hf : Profile 1 f) (hg : Profile 1 g) :
    (f + g).j1 = f.j1 + g.j1 := by
  refine on_ground fun x => ?_
  simp only [Ground.uncurry_j1, unc_add, j1_add (hf.diff_one x) (hg.diff_one x)]
  rfl

lemma jet_smul (f : Ground E) (r : ℝ) : (r • f).j1 = r • f.j1 := by
  refine on_ground fun x => ?_
  simp only [Ground.uncurry_j1, unc_smul, j1_smul]
  rfl

lemma jet_shift {f g : Ground E} (h : ∀ t, f (t+P) = g t) (t) :
    f.j1 (t+P) = g.j1 t := by
  rw [j1_shift, funext h]

omit [NormedSpace ℝ E] in
lemma Bound.plus {f g : Ground E} (hf : Bound s f) (hg : Bound s g) : Bound s (f+g) :=
  fun t x hx => (congrArg₂ (· + ·) (hf t x hx) (hg t x hx)).trans (add_zero _)

lemma jet_off {f : Ground E} {x} (h : f.uncurry =ᶠ[𝓝 x] 0) :
    f.j1.uncurry =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp fun he =>
    notMem_tsupport_iff_eventuallyEq.mpr h (tsupport_j1 he)

lemma Bound.jet {f : Ground E} (h : Bound s f) : Bound s f.j1 := by
  cases s
  · exact bound_w _
  have ho : IsOpen Bay.small.rim := by
    rw [Bay.rim_eq, show outer Bay.small.r = {x | Bay.small.r < torRad x} from
      Set.ext fun _ => mem_outer]
    exact isOpen_lt continuous_const continuous_torRad
  intro t x hx
  have hx' : sp (tx t x) ∈ Bay.small.rim := sp_tx t x ▸ hx
  have he : f.uncurry =ᶠ[𝓝 (tx t x)] 0 :=
    ((ho.preimage continuous_sp).eventually_mem hx').mono fun _ hy => h _ _ hy
  simpa using (jet_off he).eq_of_nhds

namespace Yarn

variable {u v : Z → Ground E}

lemma plus (h : Yarn s P k S u) (g : Yarn s P k S v) : Yarn s P k S (fun z => u z + v z) :=
  ⟨h.toSpiral.plus g.toSpiral, fun z =>
    ⟨(h.fine z).profile.add (g.fine z).profile, (h.fine z).bound.plus (g.fine z).bound⟩⟩

lemma rev (h : Yarn s P k S u) : Yarn s P k S.symm (fun z => (u z).rev) where
  add _ _ := by rw [h.add]; rfl
  smul _ _ := by rw [h.smul]; rfl
  shift z t := by
    simpa only [Ground.rev_apply, neg_add, add_assoc, neg_add_cancel, add_zero,
      LinearEquiv.apply_symm_apply] using (h.shift (S.symm z) (-(t+P))).symm
  fine z := ⟨(h.fine z).profile.rev, by
    intro t x hx
    exact (h.fine z).bound (-t) x hx⟩

lemma jet (h : Yarn s P (k+1) S u) : Yarn s P k S (fun z => (u z).j1) where
  add x y := by
    have d z : Profile 1 (u z) :=
      (h.fine z).profile.of_le (by exact_mod_cast Nat.succ_pos k)
    rw [h.add, jet_add (d x) (d y)]
  smul _ _ := by rw [h.smul, jet_smul]
  shift z := jet_shift (h.shift z)
  fine z := ⟨Profile.j1 (by simpa using (h.fine z).profile), (h.fine z).bound.jet⟩

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

lemma through {d : Ground D} (h : Yarn s P k S u) (hd : Profile k d) (f : D → E → F)
    (hc : ∀ x y, ContDiffAt ℝ k (Function.uncurry f) (d.uncurry x, y))
    (ha : ∀ x y z, f x (y + z) = f x y + f x z)
    (hs : ∀ x (r : ℝ) y, f x (r • y) = r • f x y)
    {T : Z ≃ₗ[ℝ] Z}
    (ht : ∀ z t x, f (d (t+P) x) (u (S z) t x) = f (d t x) (u (T z) t x)) :
    Yarn s P k T (fun z t x => f (d t x) (u z t x)) where
  add _ _ := by rw [h.add]; exact funext fun _ => funext fun _ => ha ..
  smul _ _ := by rw [h.smul]; exact funext fun _ => funext fun _ => hs ..
  shift z t := funext fun x => by rw [h.shift]; exact ht ..
  fine z := {
    profile := {
      cd := contDiff_iff_contDiffAt.mpr fun x =>
        (hc x ((u z).uncurry x)).comp x (g := Function.uncurry f)
          (hd.prodMk (h.fine z).profile).cd.contDiffAt
      per t x i := congrArg₂ f (hd.per t x i) ((h.fine z).profile.per t x i) }
    bound := by
      intro t x hx
      change f _ _ = 0
      rw [(h.fine z).bound t x hx]
      simpa using hs (d t x) 0 0
  }

lemma post (h : Yarn s P k S u) (f : E → F) (hc : ContDiff ℝ k f)
    (ha : ∀ y z, f (y+z) = f y + f z)
    (hs : ∀ (r : ℝ) y, f (r • y) = r • f y) :
    Yarn s P k S (fun z t x => f (u z t x)) :=
  h.through (h.fine 0).profile (fun _ => f) (fun _ _ => (hc.comp contDiff_snd).contDiffAt)
    (fun _ => ha) (fun _ => hs) (fun _ _ _ => rfl)

end Yarn

/-! ## Probe -/

/-- Points where a probe needs to be off in some neighborhood. -/
def unlit (p : ℝ) : Set (V 4) :=
  {x | (sp x ∈ cube ∧ x ∉ lens) ∨ ∃ n : ℤ, x 0 = tick p n}

/-- Slab test field. -/
structure Probe (p : ℝ) (k : ℕ) (f : Ground E) : Prop where
  profile : Profile k f
  off {x} : x ∈ unlit p → f.uncurry =ᶠ[𝓝 x] 0

namespace Probe

variable {f g : Ground E}

lemma lower (h : Probe p k f) (le : j ≤ k) : Probe p j f :=
  ⟨h.profile.of_le (by exact_mod_cast le), h.off⟩

lemma quiet (h : Probe p k f) : Quiet p f :=
  fun n x => h.off (.inr ⟨n, tx_zero _ x⟩)

lemma plus (h : Probe p k f) (l : Probe p k g) : Probe p k (f+g) :=
  ⟨h.profile.add l.profile, fun hx => by simpa [unc_add] using (h.off hx).add (l.off hx)⟩

omit [NormedSpace ℝ E] in
private lemma quiet_iff : Quiet p f ↔ ∀ n x, f.uncurry =ᶠ[𝓝 (tx (tick p n) x)] 0 := Iff.rfl

lemma zero (h : Probe p k f) {x} (hc : sp x ∈ cube) (hx : x ∉ lens) :
    f.uncurry x = 0 :=
  (h.off (.inl ⟨hc, hx⟩)).eq_of_nhds

lemma bound (h : Probe p k f) (s) : Bound s f := by
  intro t x hx
  obtain ⟨i, hi⟩ := exists_grid_cube x
  rw [← h.profile.per t x i, ← Ground.uncurry_tx f]
  exact h.zero (sp_tx _ _ ▸ hi) fun hl => Bay.small.not_active hx (by
    have a := lens_active hl
    rwa [sp_tx, mem_ball, torRad_per, ← mem_ball] at a)

lemma jet (h : Probe p (k+1) f) : Probe p k f.j1 :=
  ⟨Profile.j1 (by simpa using h.profile), fun hx => jet_off (h.off hx)⟩

lemma pair_zero (h : Probe p k f) (n) : f.pair (tick p n) = 0 := by
  refine Prod.ext (funext (h.quiet.eq n)) (funext fun x => ?_)
  have e : (fun t => f t x) =ᶠ[𝓝 (tick p n)] 0 := by
    filter_upwards [(continuous_id.tx (continuous_const (y := x))).continuousAt.eventually
      (quiet_iff.mp h.quiet n x)] with t ht
    simpa using ht
  exact e.deriv_eq.trans (by simp)

lemma of_support (c : Profile k f) (q : Quiet p f) (b : footprint f ⊆ lens) : Probe p k f := by
  refine ⟨c, ?_⟩
  rintro x (⟨hc, hx⟩ | ⟨n, e⟩)
  · exact eventually_zero_of_notMem_footprint hc (fun he => hx (b he))
  · rw [← tx_sp x, e]; exact quiet_iff.mp q n _

lemma pushed (hp : 0 < p) {v : ℕ → Ground E} (h : ∀ i, Probe p k (v i))
    (N : ℕ) (r : Slots ℝ) : Probe p k (push p N v r) where
  profile := {
    cd := contDiff_iff_contDiffAt.mpr fun _ =>
      (push_class (fun _ => hp) (fun i _ => (h i).profile.class)
        (fun i _ => (h i).quiet) r).at (mem_univ _)
    per t x j := by simp [push, fun i => (h i).profile.per t x j] }
  off hx := by
    filter_upwards [(Finset.eventually_all _).mpr (fun i (_ : i ∈ Finset.range N) => (h i).off hx)]
      with y hy
    change (∑ i ∈ Finset.range N, _ • (v i).uncurry y) = 0
    exact Finset.sum_eq_zero fun i hi => by rw [hy i hi, Pi.zero_apply, smul_zero]

end Probe

/-! ## Panel integrals -/

variable {I J : Type} [Fintype I] [Fintype J]

/-- Brick form on a single pane. -/
abbrev clasp (p : ℝ) (n : ℤ) :=
  brickForm (I := I) (tick p n) (tick p (n+1))

open MeasureTheory

variable {n : ℤ} {u v : Ground (I → ℝ)} {w z : Ground (J → ℝ)}

lemma clasp_comm (p n) (u v : Ground (I → ℝ)) :
    clasp p n u v = clasp p n v u := brickForm_comm ..

lemma clasp_congr
    (h : ∀ x, sp x ∈ cube →
      u.uncurry x ⬝ᵥ v.uncurry x = w.uncurry x ⬝ᵥ z.uncurry x) :
    clasp p n u v = clasp p n w z := by
  unfold clasp
  rw [brickForm_apply, brickForm_apply]
  exact integralL_congr _ ((ae_restrict_mem (brick_compact ..).measurableSet).mono
    fun x hx => h x hx.2)

lemma clasp_div (hp : 0 < p) {m : Fin 4 → Ground ℝ}
    (hm : ∀ i, Profile 1 (m i)) (he : ∀ n, m 0 (tick p n) = 0)
    (h : ∀ x, u.uncurry x ⬝ᵥ v.uncurry x - w.uncurry x ⬝ᵥ z.uncurry x =
      ∑ i, pd i (m i).uncurry x) :
    clasp p n u v = clasp p n w z := by
  let d i := Ground.curry (pd i (m i).uncurry)
  have hd := divergence (tick_lt hp n).le (J := m) (dJ := d)
    (fun i => ⟨(hm i).class, fun t _ => (hm i).per t, fun _ _ _ => rfl⟩)
  rw [he, he, sub_self] at hd
  unfold clasp
  rw [brickForm_apply, brickForm_apply, ← sub_eq_zero, ← map_sub]
  refine Eq.trans ?_ hd
  congr 1
  ext x
  simpa only [Pi.sub_apply, d, Ground.uncurry_curry] using h x

lemma in_pane (hp : 0 < p) (t) : t ∈ pane p (slabNo p t) := by
  unfold pane
  rw [tick_next]
  exact Ico_subset_Icc_self ((slabNo_eq_iff hp).mp rfl)

section

variable [DecidableEq I] {m : Machine I}

lemma literal (l : m.Shiny P 2) (hp : 0 < m.delay.span) (hv : Profile 2 v) :
    (m.dual.raw v.rev).rev = m.formal v := by
  let := reciprocityAPI
  funext t
  exact ReciprocityAPI.dual l (tick_lt hp _) (fun _ => ⟨_, rfl⟩)
    (fun _ => ⟨_, rfl⟩) hv.class (in_pane hp t)

lemma clasp_swap (l : m.Shiny P 2) (hp : 0 < p) (hs : m.delay.span = p)
    (hu : Probe p 2 u) (hv : Profile 2 v) :
    clasp p n v (m.raw u) = clasp p n (m.formal v) u := by
  let := reciprocityAPI
  have al i : m.Aligned (tick p i) := fun _ => ⟨i, by rw [hs]; rfl⟩
  rw [clasp_comm, clasp_comm _ _ (m.formal v)]
  unfold clasp
  rw [brickForm_eq (cont_raw l hu.profile.class) hv.class,
    brickForm_eq hu.profile.class (cont_formal l hv.class),
    ReciprocityAPI.pairing l (tick_lt hp _) (al _) (al _) hu.profile.class
      (fun t _ => hu.profile.per t) hv.class (fun t _ => hv.per t),
    hu.pair_zero, hu.pair_zero]
  simp

end

/-! ## Separation by probes -/

private lemma localize {x : V 4} {R : Set (V 4)} (hx : x ∈ lens) (hp : 0 < p)
    (ht : x 0 ∈ Ioo (tick p n) (tick p (n+1))) (hr : R ∈ 𝓝 x) (d : E) :
    ∃ (f : Ground E), Probe p k f ∧ f.uncurry x = d ∧
      ∀ y, sp y ∈ cube → f.uncurry y ≠ 0 →
        y ∈ R ∧ ∃ a : ℝ, 0 ≤ a ∧ f.uncurry y = a • d := by
  obtain ⟨χ, hs, hc, hχ, hb, he⟩ := exists_contDiff_tsupport_subset (n := k)
    (inter_mem (lens_open.mem_nhds hx)
      (inter_mem ((isOpen_Ioo.preimage (continuous_apply 0)).mem_nhds ht) hr))
  let g := PDE.periodize4 χ
  have eq {y} (hy : y ∈ lens) : g y = χ y := PDE.periodize4_eq _ <|
    (norm_le_rad _).trans_lt ((show rad (sp y) < radius from hy).trans Bay.small.half)
  have supp : tsupport g ⊆ PDE.copies4 (tsupport χ) := by
    refine closure_minimal ?_ (PDE.isClosed_copies4 hc)
    intro y hy
    obtain ⟨i, hi⟩ := PDE.exists_reduce4 y
    exact ⟨i, hi ▸ subset_tsupport χ hy⟩
  have ok {y} (hy : y ∈ tsupport g) :
      (sp y ∈ cube → y ∈ lens) ∧ y 0 ∈ Ioo (tick p n) (tick p (n+1)) := by
    obtain ⟨i, hi⟩ := supp hy
    obtain ⟨hl, ht', _⟩ := hs hi
    constructor
    · intro h
      have := mem_ball.mp (lens_active hl)
      rw [PDE.sp_add_latt4, show PDE.latt i = Micro.grid i from rfl,
        torRad_per, torRad_eq h] at this
      exact this
    · simpa [PDE.latt4] using ht'
  refine ⟨Ground.curry (fun y => g y • d), ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [Ground.uncurry_curry]
    apply ContDiff.smul _ contDiff_const
    refine PDE.contDiff_periodize4 hχ Bay.small.half (a := 0) ?_
    intro y hy
    by_contra h
    exact (hy.trans_le (norm_le_rad _)).asymm (hs (subset_tsupport χ h)).1
  · intro t z i
    exact congrArg (· • d) (PDE.perOn_periodize4 χ t (mem_univ t) z i)
  · intro y hy
    have h : y ∉ tsupport g := by
      intro hh
      obtain ⟨h₁, h₂⟩ := ok hh
      rcases hy with ⟨hc', hl⟩ | ⟨j, e⟩
      · exact hl (h₁ hc')
      rw [e, mem_Ioo, (tick_strict hp).lt_iff_lt, (tick_strict hp).lt_iff_lt] at h₂
      omega
    rw [Ground.uncurry_curry]
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
    simp [hz]
  · rw [Ground.uncurry_curry, eq hx, he, one_smul]
  · rw [Ground.uncurry_curry]
    intro y hc' hn
    have h : g y ≠ 0 := fun e => hn (by simp [e])
    have hl := (ok (subset_tsupport g h)).1 hc'
    rw [eq hl] at h ⊢
    exact ⟨(hs (subset_tsupport χ h)).2.2, χ y, (hb (mem_range_self y)).1, rfl⟩

lemma separated (hp : 0 < p) (hv : Continuous v.uncurry)
    (h : ∀ u : Ground (I → ℝ), Probe p k u → ∀ n, clasp p n v u = 0) :
    Clear v := by
  have inner n (x) (hx : x ∈ lens) (ht : x 0 ∈ Ioo (tick p n) (tick p (n+1))) :
      v.uncurry x = 0 := by
    by_contra hn
    have pos : 0 < v.uncurry x ⬝ᵥ v.uncurry x :=
      lt_of_le_of_ne' (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
        (dotProduct_self_eq_zero.not.mpr hn)
    obtain ⟨u, q, e, s⟩ := localize (k := k) hx hp ht
      ((isOpen_lt continuous_const (hv.dotProduct continuous_const)).mem_nhds pos)
      (v.uncurry x)
    refine (h u q n).not_gt ?_
    have c := hv.dotProduct q.profile.cd.continuous
    have hi := c.continuousOn.integrableOn_compact (μ := volume)
      (brick_compact (tick p n) (tick p (n+1)))
    unfold clasp
    rw [brickForm_apply, integralL_eq _ hi]
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ hi).mpr
    · apply volume.measure_pos_of_mem_nhds (x := x)
      apply inter_mem (c.continuousAt.eventually_ne (by rw [e];exact pos.ne'))
      filter_upwards [lens_open.mem_nhds hx,
        (isOpen_Ioo.preimage (continuous_apply 0)).mem_nhds ht] with y hy yt
      exact ⟨Ioo_subset_Icc_self yt, lens_cube hy⟩
    · filter_upwards [ae_restrict_mem (brick_compact ..).measurableSet] with y hy
      by_cases hz : u.uncurry y = 0
      · exact le_of_eq (by simp [hz])
      obtain ⟨h' : 0 < v.uncurry y ⬝ᵥ v.uncurry x, a, ha, e'⟩ := s y hy.2 hz
      rw [e', dotProduct_smul]
      exact mul_nonneg ha h'.le
  intro x hx
  let n := slabNo p (x 0)
  have e : EqOn (fun t => v.uncurry (tx t (sp x))) 0 (Ioo (tick p n) (tick p (n+1))) :=
    fun t ht => inner n _ ((lens_tx ..).mpr hx) (by simpa)
  have e' := e.closure (hv.comp (continuous_id.tx continuous_const)) continuous_const
  rw [closure_Ioo (tick_lt hp n).ne] at e'
  simpa using e' (in_pane hp (x 0))

end Stabilization.Reflection

end
end

end OAI.MathematicalPhysics.VacuumCollapse
