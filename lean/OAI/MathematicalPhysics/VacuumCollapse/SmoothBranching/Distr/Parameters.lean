module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Average
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Params
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord

/-!
# Smooth parameter dependence of line integrals

Provider theorem `parameters_thm`. The two variables for the joint jet argument
are the parameter y on the distributions being tested and the parameter x on
the rays. We arrange to only have to control differences in y.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff FastInstances FastInstances.Normed

section
open Ultra.Extensions

open Ultra
open scoped FastComplex FastFD

namespace Secants

variable {Y X F G H : Type}
  [NormedAddCommGroup Y] [NormedAddCommGroup X]

/-- Normalized difference steps. -/
structure Step (Y : Type) [NormedAddCommGroup Y] where
  h : Hy ℝ
  v : Hy Y
  pos : Ev (0 < h)
  tiny : h ≺ 1
  bound : ‖v‖ ≲ h

/-- Difference quotient. -/
def Step.dif (s : Step Y) [AddCommGroup F] [Module ℝ F]
    (f : Hy (Y → F)) : Hy (Y → F) :=
  fun y => s.h⁻¹ • (f (y + s.v) - f y)

namespace Step

variable {y : Y} {z : Hy Y}

theorem near_zero (s : Step Y) : Near (𝓝 0) s.v := by
  simpa only [near_nhds_iff, dist_zero_right] using s.bound.trans_strict s.tiny

theorem near (s : Step Y) (hz : Near (𝓝 y) z) : Near (𝓝 y) (z + s.v) := by
  simpa only [add_zero] using hz.add s.near_zero

def fst (s : Step (Y × X)) : Step Y :=
  ⟨s.h, s.v.1, s.pos, s.tiny, .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_fst_le _))) s.bound⟩

def snd (s : Step (Y × X)) : Step X :=
  ⟨s.h, s.v.2, s.pos, s.tiny, .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_snd_le _))) s.bound⟩

def inl (s : Step Y) (X : Type) [NormedAddCommGroup X] : Step (Y × X) :=
  ⟨s.h, (s.v, 0), s.pos, s.tiny, by simpa using s.bound⟩

end Step

variable [NormedSpace ℝ Y] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {b : Budget} {y : Y} {x : X}

/-- Jets on a halo. -/
def Jets (b : Budget) (y : Y) (f : Hy (Y → F)) : Prop :=
  ∀ z : Hy Y, Near (𝓝 y) z → AllJetAt b 1 f z

theorem step_jet [CompleteSpace F] {A : Hy ℝ} {f : Hy (Y → F)}
    (h : ∀ z : Hy Y, Near (𝓝 y) z → AllJetAt b A f z)
    (s : Step Y) {z : Hy Y} (hz : Near (𝓝 y) z) :
    AllJetAt b A (s.dif f) z := by
  have hi : AllJetAt b 1 (fun y => y) z := .id (b.of_bound (bound_near hz.norm))
  have hj : AllJetAt b 1 (fun y => y + s.v) z :=
    hi.add (.const (b.of_bound (bound_near s.near_zero.norm)))
  have hk : AllJetAt b s.h (fun y => y + s.v - y) z := by
    simpa only [add_sub_cancel_left] using
      AllJetAt.const (x := z) (b.of_bound s.bound)
  have g := hk.comp_sub hj hi (fun _ hw => h _ ((s.near hz).of_segment hz hw))
  exact (g.const_smul (.refl s.h⁻¹)).mono (.of_ev_eq (s.pos.mono fun hp => by
    rw [mul_comm A s.h, inv_mul_cancel_left₀ hp.ne']))

theorem Jets.dif [CompleteSpace F] {f : Hy (Y → F)}
    (h : Jets b y f) (s : Step Y) : Jets b y (s.dif f) :=
  fun _ => step_jet h s

section Criterion

omit [NormedSpace ℝ Y] in
private theorem coeff_edge {c : Box} {u : Cu Y} {i : ℕ} (ha : c.Aff 1 u)
    (hi : i ∈ c.axes) (f : Y → F) :
    ∃ v : Y, ‖v‖ ≤ c.len i ∧
      c.coeff c.axes (f u) = (c.erase i).coeff (c.erase i).axes
        ((c.len i)⁻¹ • (f (u + v) - f u)) := by
  obtain ⟨v, hv, hg⟩ := ha.edge hi
  refine ⟨v, (by simpa only [one_mul] using hv), ?_⟩
  have he : cdif c.axes (f u) = cdif (c.erase i).axes (f (u + v) - f u) := by
    rw [← Finset.insert_erase hi, cdif_insert' (Finset.notMem_erase _ _)]
    exact cdif_congr (fun [_] h => congrArg (fun t => f t - f u) (hg h))
  rw [Box.coeff, Box.coeff, Box.step_erase_axes hi, mul_inv_rev, mul_smul,
    he, cdif_const_smul]

omit [NormedSpace ℝ Y] in
private theorem coeff_criterion (P : Hy (Y → F) → Prop)
    (val : ∀ f : Hy (Y → F), P f → ∀ z : Hy Y, Near (𝓝 y) z → ‖f z‖ ≲[b] 1)
    (dif : ∀ f : Hy (Y → F), P f → ∀ s : Step Y, P (s.dif f))
    {f : Hy (Y → F)} (h : P f)
    {n : ℕ} {c : Hy Box} {u : HC Y} (hd : Ev (c.dim = n))
    (hm : c.mesh ≺ 1) (ha : Ev (c.Aff 1 u)) (hy : Near (𝓝 y) (vertex ∅ u)) :
    ‖c.coeff c.axes (f u)‖ ≲[b] 1 := by
  induction n generalizing f c with
  | zero =>
    refine .trans (.of_ev_eq ?_) (val f h _ hy)
    filter_upwards [hd] with _ hd
    rw [Finset.card_eq_zero.mp hd, Box.coeff_empty]
    rfl
  | succ n ih =>
    obtain ⟨i, hi⟩ : ∃ i : Hy ℕ, Ev (i ∈ c.axes) :=
      ev_exists.mp (hd.mono fun hd => Finset.card_pos.mp ((Nat.succ_pos _).trans_eq hd.symm))
    obtain ⟨v, hv⟩ := ev_exists.mp ((ha.and hi).mono fun p => coeff_edge p.1 p.2 f)
    let s : Step Y := {
      v := v
      h := c.len i
      pos := .of_forall (c.pos i)
      tiny := Bound.trans_strict (.of_le (.of_forall (c.pos i).le)
        (hi.mono (c.len_le_mesh ·))) hm
      bound := .of_le (.of_forall (norm_nonneg _)) hv.left
    }
    refine .trans (.of_ev_eq (hv.right.mono (congrArg norm))) (ih (dif _ h s) ?_ ?_ ?_)
    · exact (hd.and hi).mono fun p =>
        Nat.succ.inj ((Box.dim_erase_add_one p.2).trans p.1)
    · exact Bound.trans_strict (.of_le (.of_forall (Box.mesh_nonneg _))
        (.of_forall (Box.mesh_erase_le ..))) hm
    · exact ha.mono fun h' => h'.erase _

/-- Criteria by difference-invariance. -/
theorem Jets.criterion [CompleteSpace F] (P : Hy (Y → F) → Prop)
    (val : ∀ f : Hy (Y → F), P f → ∀ z : Hy Y, Near (𝓝 y) z → ‖f z‖ ≲[b] 1)
    (dif : ∀ f : Hy (Y → F), P f → ∀ s : Step Y, P (s.dif f))
    {f : Hy (Y → F)} (h : P f) : Jets b y f := by
  intro z hz j
  refine jet_of_affine_halo (.of_forall (one_ne_zero (α := ℝ))) ?_
    (.of_forall (Nat.lt_succ_self j))
  intro c u hd hm ha hy
  obtain ⟨n, hn⟩ := std_zero_iff.mp ((Std.const (j+1)).of_le hd)
  refine coeff_criterion P val dif h hn (fun g => hm (b.of_bound g)) ha (hz.trans_dist ?_)
  rw [near_zero_iff]
  simp only [dist_eq_norm_sub']
  exact fun g => hy ∅ (.of_forall (fun [_] => Finset.empty_subset _)) (b.of_bound g)

end Criterion

section
omit [NormedSpace ℝ Y]

/-- Bounds on jets in x and on y-differences thereof. -/
inductive Sep (b : Budget) (y : Y) (x : X) : ℕ → Hy (Y → X → F) → Prop where
  | mk {k} {f : Hy (Y → X → F)}
      (fiber : ∀ z : Hy Y, Near (𝓝 y) z → Jets b x (f z))
      (step : ∀ j, j < k → ∀ s : Step Y, Sep b y x j (s.dif f)) : Sep b y x k @f

namespace Sep

variable {k j : ℕ} {f f' : Hy (Y → X → F)} {g : Hy (Y → X → G)}

theorem jets (h : Sep b y x k @f) {z : Hy Y} (hz : Near (𝓝 y) z) :
    Jets b x (f z) := by cases h with | mk fib _ => exact fib _ hz

theorem dif (h : Sep b y x k @f) (hj : j < k) (s : Step Y) :
    Sep b y x j (s.dif f) := by cases h with | mk _ st => exact st _ hj s

theorem down (h : Sep b y x k @f) (hj : j ≤ k) : Sep b y x j f :=
  .mk (fun _ => h.jets) (fun _ i => h.dif (i.trans_le hj))

theorem congr (h : Sep b y x k f)
    (he : ∀ z : Hy Y, Near (𝓝 y) z → ∀ w : Hy X, Near (𝓝 x) w → Ev (f z w = f' z w)) :
    Sep b y x k f' := by
  induction k using Nat.strong_induction_on generalizing f f' with
  | h k ih =>
    refine .mk ?_ fun j hj s => ih j hj (h.dif hj s) fun z hz w hw => ?_
    · intro z hz w hw
      refine (h.jets hz w hw).congr ?_
      exact (ev_nhds_of_near _ (he z hz) hw).mono fun g => g.mono fun _ => Eq.symm
    · filter_upwards [he z hz w hw, he _ (s.near hz) w hw] with _ h₁ h₂
      simp only [Step.dif, Pi.smul_apply, Pi.sub_apply, h₁, h₂]

theorem add (h : Sep b y x k f) (h' : Sep b y x k f') : Sep b y x k (f + f') := by
  induction k using Nat.strong_induction_on generalizing f f' with
  | h k ih =>
    refine .mk (fun _ hz w hw => (h.jets hz w hw).add (h'.jets hz w hw)) fun j hj s =>
      (ih j hj (h.dif hj s) (h'.dif hj s)).congr fun _ _ _ _ => .of_forall ?_
    intro
    simp only [Step.dif, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ← smul_add, add_sub_add_comm]

theorem map (L : F →L[ℝ] G) (h : Sep b y x k f) : Sep b y x k (fun z w => L (f z w)) := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    refine .mk (fun _ hz w hw => (h.jets hz w hw).map L) fun j hj s =>
      (ih j hj (h.dif hj s)).congr fun _ _ _ _ => .of_forall ?_
    intro
    simp only [Step.dif, Pi.smul_apply, Pi.sub_apply, map_smul, map_sub]

theorem neg (h : Sep b y x k f) : Sep b y x k (-f) :=
  h.map (-ContinuousLinearMap.id ℝ F)

theorem sub (h : Sep b y x k f) (h' : Sep b y x k f') : Sep b y x k (f - f') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem shift (h : Sep b y x k f) (s : Step Y) : Sep b y x k (fun z => f (z + s.v)) := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    refine .mk (fun _ hz => h.jets (s.near hz)) fun j hj t =>
      (ih j hj (h.dif hj t)).congr fun z _ _ _ => .of_forall ?_
    intro
    unfold Step.dif
    rw [add_right_comm z]

theorem bilinear (L : F →L[ℝ] G →L[ℝ] H) (h : Sep b y x k f) (hg : Sep b y x k g) :
    Sep b y x k (fun z w => L (f z w) (g z w)) := by
  induction k using Nat.strong_induction_on generalizing f g with
  | h k ih =>
    refine .mk ?_ fun j hj s => ?_
    · intro z hz w hw
      simpa only [one_mul] using (h.jets hz w hw).bilinear L (hg.jets hz w hw)
    · have h₁ := ih j hj (h.dif hj s) ((hg.down hj.le).shift s)
      have h₂ := ih j hj (h.down hj.le) (hg.dif hj s)
      refine (h₁.add h₂).congr fun _ _ _ _ => .of_forall ?_
      intro
      simp only [Pi.add_apply, Step.dif, Pi.smul_apply, Pi.sub_apply, map_smul, map_sub,
        smul_apply, sub_apply,
        ← smul_add, sub_add_sub_cancel]

theorem dif_x [CompleteSpace F] (h : Sep b y x k f) (s : Step X) :
    Sep b y x k (fun z w => s.h⁻¹ • (f z (w+s.v) - f z w)) := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    refine .mk (fun _ hz => (h.jets hz).dif s) fun j hj t =>
      (ih j hj (h.dif hj t)).congr fun _ _ _ _ => .of_forall ?_
    intro
    simp only [Step.dif, Pi.smul_apply, Pi.sub_apply, ← smul_sub]
    rw [smul_comm, sub_sub_sub_comm]

protected theorem fderiv (h : Sep b y x k f) :
    Sep b y x k (fun z => fderiv ℝ (f z)) := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    refine .mk (fun _ hz w hw => (h.jets hz w hw).fderiv) fun j hj t =>
      (ih j hj (h.dif hj t)).congr fun z hz w hw => ?_
    have hd (z : Hy Y) (hz : Near (𝓝 y) z) : Ev (DifferentiableAt ℝ (f z) w) :=
      (h.jets hz w hw 1).cd.mono fun cd => cd.differentiableAt (by simp)
    filter_upwards [hd z hz, hd _ (t.near hz)] with _ d e
    exact ((e.hasFDerivAt.sub d.hasFDerivAt).const_smul t.h⁻¹).fderiv

end Sep
end

variable [CompleteSpace F]

theorem of_joint {f : Hy (Y → X → F)} (h : Jets b (y,x) (Function.uncurry f)) (k : ℕ) :
    Sep b y x k f := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    refine .mk ?_ fun j hj t => ?_
    · intro z hz w hw
      have m : AllJetAt b 1 (fun w => (z,w)) w :=
        .prodMk (.const (b.of_bound (bound_near hz.norm))) (.id (b.of_bound (bound_near hw.norm)))
      exact m.comp_left (h (z,w) (hz.prodMk hw))
    · refine ih j hj fun p hp => (h.dif (t.inl X) p hp).congr (.of_forall ?_)
      intro
      refine .of_forall fun _ => ?_
      simp only [Step.dif, Step.inl, Function.uncurry, Prod.fst_add, Prod.snd_add, add_zero]
      rfl

theorem joint {f : Hy (Y → X → F)} (h : ∀ k, Sep b y x k f) :
    Jets b (y,x) (Function.uncurry f) := by
  refine .criterion (fun g => ∀ k, Sep b y x k (Function.curry g))
    (fun _ hg _ hp => ((hg 0).jets hp.fst _ hp.snd).val) ?_ h
  intro g hg t k
  refine ((((hg k).shift t.fst).dif_x t.snd).add
    ((hg _).dif (Nat.lt_succ_self k) t.fst)).congr fun z _ w _ => .of_forall ?_
  intro
  simp only [Pi.add_apply, Function.curry, Step.dif, Step.snd, Step.fst, Pi.smul_apply,
    Pi.sub_apply, ← smul_add, sub_add_sub_cancel]
  rfl

end Secants

open Secants

variable {Y X E F G : Type}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {y : Y} {x : X} {e : E}

section
open scoped Ultra.Grow

/-! ## Parameter uniform boundedness -/

section

variable {K : Set E}

theorem ContinuousTest.weighted_sub {L M : (E → F) → G} (h : ContinuousTest L K)
    (g : ContinuousTest M K) (c : ℝ) :
    ContinuousTest (fun a => c • (L a - M a)) K := by
  refine ⟨fun a b ha hb => ?_, fun a ha d => ?_, fun e he => ?_⟩
  · rw [h.add ha hb, g.add ha hb, add_sub_add_comm, smul_add]
  · rw [h.smul ha, g.smul ha, ← smul_sub, smul_comm]
  · obtain ⟨s, hs, k, C, h⟩ := h.bound e he
    obtain ⟨t, ht, j, D, g⟩ := g.bound e he
    refine ⟨s ∩ t, inter_mem hs ht, max k j, ‖c‖ * (C + D), fun a ha r hr => ?_⟩
    rw [norm_smul, mul_assoc, add_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add
      (h.le (le_max_left ..) le_rfl (ha.mono inter_subset_left) hr)
      (g.le (le_max_right ..) le_rfl (ha.mono inter_subset_right) hr))) (norm_nonneg _)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem filter_testBound {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {L : ι → (E → F) → G} (hc : IsCompact K)
    (h : ∀ᶠ i in l, ContinuousTest (L i) K)
    (pt : ∀ a, Test a K → ∀ i : Hy ι, Near l i → ‖L i a‖ ≲ 1) :
    ∃ k C, ∀ᶠ i in l, TestBound (L i) K k C := by
  by_contra! bad
  obtain ⟨s, hs⟩ := l.exists_antitone_basis
  choose i hi hi' hi'' using fun n : ℕ =>
    ((bad n n).and_eventually (h.and (eventually_mem_set.mpr (hs.mem n)))).exists
  have ht := hs.tendsto hi''
  obtain ⟨k, C, hg⟩ := uniform_testBound hc (L := fun n => L (i n)) (fun n => (hi' n).add)
    (fun n => (hi' n).smul) (fun n => (hi' n).bound_compact hc) fun a ha => by
      have g : atTop.IsBoundedUnder (· ≤ ·) (fun n => ‖L (i n) a‖) := by
        have o : (fun i => ‖L i a‖) =O[l] (fun _ => (1 : ℝ)) := isBigO_iff_bound.mpr (pt a ha)
        have oo := o.comp_tendsto ht
        have g := (Asymptotics.isBigO_one_iff ℝ).mp oo
        simpa only [Function.comp_def, norm_norm] using g
      obtain ⟨M, hM⟩ := g.bddAbove_range
      exact ⟨M, fun n => hM ⟨n, rfl⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  exact hi (max k n) ((hg _).le (le_max_left ..) (hn.le.trans (Nat.cast_le.mpr (le_max_right ..))))

private def Witness (K : Set E) (a : Hy (E → F)) (y : Y) (f : Hy (Y → G)) : Prop :=
  ∃ (ι : Type) (l : Filter ι) (_ : l.IsCountablyGenerated)
    (L : ι → Y → (E → F) → G),
    (∀ i : Hy ι, Near l i → ∀ z : Hy Y, Near (𝓝 y) z → Ev (ContinuousTest (L i z) K)) ∧
    (∀ i : Hy ι, Near l i → ∀ u, Test u K → Jets .base y (fun z => L i z u)) ∧
    ∃ i : Hy ι, Near l i ∧ @f = (fun [UIdx] z => L i z a)

private theorem Witness.val (hc : IsCompact K) {a : Hy (E → F)} (ha : BTest a K)
    {f : Hy (Y → G)} (h : Witness K a y @f) {z : Hy Y} (hz : Near (𝓝 y) z) :
    ‖f z‖ ≲[Budget.base] 1 := by
  obtain ⟨ι,l,hl,L,hc',hb,i,hi,e⟩ := h
  obtain ⟨k,C,h⟩ := filter_testBound (l := l ×ˢ 𝓝 y) (L := Function.uncurry L) hc
    (eventually_iff_near.mpr fun p hp => hc' _ (hp.map tendsto_fst) _ (hp.map tendsto_snd))
    fun u hu p hp => Budget.bound_base.mp
      (hb _ (hp.map tendsto_fst) u hu _ (hp.map tendsto_snd)).val
  rw [e]
  exact Budget.bound_base.mpr ((ha.bound_of_testBound ((hi.prod_filter hz).ev h)).trans (.const C))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem Witness.dif [CompleteSpace G] {a : Hy (E → F)} {f : Hy (Y → G)}
    (h : Witness K a y @f) (s : Step Y) : Witness K a y (s.dif f) := by
  obtain ⟨ι,l,hl,L,hc,hb,i,hi,rfl⟩ := h
  obtain ⟨C,hC,hv⟩ := s.bound
  let S : Set (ℝ × Y) := {p | 0 < p.1 ∧ |‖p.2‖| ≤ C * |p.1|}
  let F := 𝓝[S] (0,0)
  have ht : Near F (s.h,s.v) :=
    ((near_zero_iff.mpr s.tiny).prodMk s.near_zero).within (s.pos.and hv)
  refine ⟨_, l ×ˢ F, inferInstance, fun p z u =>
    p.2.1⁻¹ • (L p.1 (z + p.2.2) u - L p.1 z u), ?_, ?_, (i,s.h,s.v), hi.prod_filter ht, rfl⟩
  · intro p hp z hz
    have q := hp.map tendsto_snd
    have r : Near (𝓝 y) (z + p.2.2) := by
      simpa only [add_zero] using hz.add q.of_within.snd
    have g := hc _ (hp.map tendsto_fst)
    exact ((g _ r).and (g _ hz)).mono fun t => t.1.weighted_sub t.2 _
  · intro p hp u hu
    have q := hp.map tendsto_snd
    exact (hb _ (hp.map tendsto_fst) u hu).dif
      ⟨p.2.1, p.2.2, q.mem_of_within.mono And.left, near_zero_iff.mp q.of_within.fst,
        C, hC, q.mem_of_within.mono And.right⟩

/-- Germwise weak smoothness implies parameter jets on bounded test families. -/
theorem param_jets [CompleteSpace G] {s : Set E} {L : Y → (E → F) → G}
    (h : ∀ᶠ z in 𝓝 y, ContinuousTest (L z) s)
    (pt : ∀ a, Test a s → ContDiffAt ℝ ∞ (fun z => L z a) y)
    {a : Hy (E → F)} (ha : BTest a s) :
    Jets .base y (fun z => L z a) := by
  obtain ⟨K,hc,hs,hk⟩ := ha.compact
  refine .criterion (Witness K a y) (fun _ g _ => g.val hc hk) (fun _ g => g.dif)
    ⟨Unit, pure (), inferInstance, fun _ => L, fun _ _ _ hz =>
      (hz.ev h).mono fun q => q.mono hs, fun _ _ u hu _ hz =>
      .of_near (pt _ (hu.mono hs)) hz, (), ?_, rfl⟩
  exact tendsto_const_pure

end

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem Param.of_sm {s : Set E} {u : Y → Sq (E → F)} (hs : s ∈ 𝓝 e)
    (hw : ∀ᶠ z in 𝓝 y, ∀ x ∈ s, Weak (u z) x)
    (h : ∀ᶠ z in 𝓝 y, ∀ a : E → F →L[ℝ] ℝ, Test a s → ContDiffAt ℝ ∞ (fun y => pair (u y) a) z) :
    Param u y e := by
  filter_upwards [continuousAt_fst.eventually hw.eventually_nhds, continuousAt_fst.eventually h,
    continuousAt_snd.eventually (eventually_mem_nhds_iff.mpr hs)] with p hw h hs z hz
  refine ⟨.of_ev fun w hw' => ?_, fun a ha => ?_⟩
  · exact ((hz.ev hw).and (hw'.mem hs)).mono fun p => p.1 _ p.2
  · exact param_jets (L := fun y => pair (u y)) (hw.mono fun _ => continuousTest_pair) h
      (ha.btest hs) z hz

/-! ## Parameter-localized distributions -/

variable {u : Hy (Y → Sq (E → F))} {z : Hy Y} {ξ : E →L[ℝ] ℝ}

omit [FiniteDimensional ℝ F] in
theorem Param.db (h : Param u y e) (hz : Near (𝓝 y) z) :
    DB .base (u z) e 1 :=
  .of_halo .base (h.hweak hz) fun _ ha => (h.jet hz ha).val

section
omit [FiniteDimensional ℝ F]

theorem Weak.smulR {v : Sq (E → F)} (h : Weak v e) (c : ℝ) :
    Weak (c • v) e :=
  h.clm (c • ContinuousLinearMap.id ℝ F)

theorem smulR_pair [FiniteDimensional ℝ G] {v : Sq (E → F)} {s : Set E}
    (h : ∀ x ∈ s, Weak v x) {a : E → F →L[ℝ] G} (ha : Test a s) (c : ℝ) :
    pair (c • v) a = c • pair v a := by
  rw [← pair_smul h ha]
  refine (clm_apply_pair v (fun _ => c • ContinuousLinearMap.id ℝ F) a).trans
    (congrArg (pair v) ?_)
  ext x f
  exact map_smul (a x) c f

theorem Param.dif_pair [FiniteDimensional ℝ G] (h : Param u y e)
    (hz : Near (𝓝 y) z) (s : Step Y) {a : Hy (E → F →L[ℝ] G)}
    (ha : ∀ U ∈ 𝓝 e, Ev (Test a U)) :
    Ev (pair (s.dif (F := Sq (E → F)) u z) a = s.dif (fun y => pair (u y) a) z) := by
  obtain ⟨S,hS,h₁⟩ := h.hweak (s.near hz)
  obtain ⟨T,hT,h₂⟩ := h.hweak hz
  filter_upwards [ha _ (inter_mem hS hT), h₁, h₂] with _ ha h₁ h₂
  exact (smulR_pair (fun _ hx => (h₁ _ hx.1).sub (h₂ _ hx.2)) ha _).trans
    (congrArg (s.h⁻¹ • ·) (sub_pair (fun _ hx => h₁ _ hx.1) (fun _ hx => h₂ _ hx.2) ha))

theorem Param.dif (h : Param u y e) (s : Step Y) : Param (s.dif u) y e := by
  filter_upwards [h.eventually] with p h z hz
  refine ⟨.of_ev fun w hw =>
    (((h.hweak (s.near hz)).ev hw).and ((h.hweak hz).ev hw)).mono fun q =>
      (q.1.sub q.2).smulR _, fun a ha => ?_⟩
  refine (step_jet (fun _ hz => h.jet hz ha) s hz).congr ?_
  exact ev_nhds_of_near _ (fun _ hw => h.dif_pair hw s ha.support) hz

end

omit [FiniteDimensional ℝ F] in
theorem Param.pair_cb [FiniteDimensional ℝ G] {b : Budget}
    {a : Hy (E → F →L[ℝ] G)} (h : Param u y e) (ha : CB b a e 1)
    (hs : ∀ U ∈ 𝓝 e, Ev (Test a U)) :
    Jets b y (fun z => pair (u z) a) := by
  refine .criterion (fun f => ∃ v : Hy (Y → Sq (E → F)), Param v y e ∧
    ∀ z : Hy Y, Near (𝓝 y) z → Ev (f z = pair (v z) a)) ?_ ?_
    ⟨u, h, fun _ _ => .of_forall rfl⟩
  · rintro f ⟨v,h,g⟩ z hz
    obtain ⟨K, ⟨hn,hc⟩, hk⟩ := (compact_basis_nhds e).mem_iff.mp
      ((h.db hz).eventually.and ha.eventually)
    refine .trans (.of_ev_eq ((g z hz).mono (congrArg norm))) ?_
    simpa only [one_mul] using DB.pair_cb hc (fun _ hx => (hk hx).1.mono_budget b.base_le)
      ((hs K hn).mono fun h => (subset_tsupport _).trans h.support) (fun _ hx => (hk hx).2)
  · rintro f ⟨v,h,g⟩ s
    refine ⟨_, h.dif s, fun z hz => ?_⟩
    filter_upwards [h.dif_pair hz s hs, g _ (s.near hz), g z hz] with _ d a b
    rw [d, Step.dif, a, b]
    rfl

open Stab.Laser

theorem rapid_jet {σ : Scale} {f : Hy (Y → G)}
    (h : Jets σ.poly y f)
    (g : ∀ z : Hy Y, Near (𝓝 y) z → Rapid σ (f z)) (hz : Near (𝓝 y) z) (n : ℕ) :
    AllJetAt .base ((σ.K ^ n)⁻¹) f z := by
  have mem : Ev (z ∈ Metric.ball z σ.K⁻¹) :=
    σ.K_pos.mono fun hp => Metric.mem_ball_self (inv_pos.mpr hp)
  have near (w : Hy Y) (hw : Ev (w ∈ Metric.ball z σ.K⁻¹)) : Near (𝓝 y) w := by
    refine hz.trans_dist (near_zero_iff.mpr (Bound.trans_strict
      (.of_le (.of_forall dist_nonneg) (hw.mono fun p => (Metric.mem_ball'.mp p).le))
      (near_zero_iff.mp ((scale_top σ).map tendsto_inv_atTop_zero))))
  have c := (InterpCone.of_ball mem).scale
    (show 1 ≲[σ.poly] σ.K⁻¹ from by ugrow [σ.K_poly])
  intro k
  have d := c.jnorm_little (.const (k+1))
    (fun w hw => .inr (g _ (near w hw))) (fun w hw => h _ (near w hw) _) (.of_forall k.lt_succ_self)
  refine ⟨(h _ hz k).cd, ?_⟩
  ugrow [d, σ.Kpow_poly n]

omit [FiniteDimensional ℝ F] in
theorem Param.pclean_dif (h : Param u y e)
    (g : ∀ z : Hy Y, Near (𝓝 y) z → PClean (u z) e ξ)
    (hz : Near (𝓝 y) z) (s : Step Y) :
    PClean (s.dif (F := Sq (E → F)) u z) e ξ := by
  refine .of_modulated ((h.dif s).db hz) (g _ hz).ne fun σ η hη a ha => ?_
  let A : Hy (E → F →L[ℝ] ℂ) := modu σ.K η a
  have hb : CB σ.poly A e 1 := by
    have p : ‖σ.K • η‖ ≲[σ.poly] 1 := by
      simp only [norm_smul, Real.norm_eq_abs]
      ugrow [σ.K_poly, bound_near hη.norm]
    refine (((ha.cb e).mono_budget σ.poly.base_le).modulate (cb_clm e p)).congr
      fun _ _ => .of_forall ?_
    intro; simp only [A, modu, smul_apply, smul_eq_mul, wave_mul, one_mul]
  have hs : ∀ U ∈ 𝓝 e, Ev (Test A U) := fun U hU =>
    (ha.support U hU).mono fun ht => ht.modulate _ fun _ _ =>
      .of_forall fun _ => η.contDiff.contDiffAt
  refine Rapid.of_eq (h.dif_pair hz s hs) (Rapid.of_inv fun n => ?_)
  exact (step_jet (fun _ hw => rapid_jet (h.pair_cb hb hs)
    (fun _ hw => (g _ hw).modulated σ hη ha) hw n) s hz).val

omit [FiniteDimensional ℝ F] in
theorem ParamClean.dif (h : ParamClean u y e ξ) (g : Param u y e)
    (s : Step Y) : ParamClean (s.dif u) y e ξ := by
  filter_upwards [h, (continuousAt_fst.prodMk_nhds continuousAt_snd.fst).eventually g.eventually]
    with p h g z hz
  exact g.pclean_dif h hz s

end

/-! ## Shooting -/

open Function (uncurry)

variable {s : Set ℝ} {t : ℝ}

def RaySm (s : Set ℝ) (r : X → ℝ → E) (x : X) :=
  ∀ t ∈ s, Sm (uncurry r) (x,t)

namespace RaySm
variable {r : X → ℝ → E} (h : RaySm s r x)

theorem const {r : ℝ → E} (h : ∀ t ∈ s, Sm r t) :
    RaySm s (fun _ => r) x :=
  fun _ ht => (h _ ht).comp (f := Prod.snd)
    (.of_forall fun _ => contDiff_snd.contDiffAt)

include h

theorem eventually (hs : IsCompact s) : ∀ᶠ x in 𝓝 x, RaySm s r x :=
  hs.eventually_forall_of_forall_eventually fun _ ht => (h _ ht).eventually

theorem sm (ht : t ∈ s) : Sm (r x) t :=
  (h _ ht).comp (f := fun t => (x,t)) (.of_forall fun _ =>
    (contDiff_const.prodMk contDiff_id).contDiffAt)

theorem deriv (ht : t ∈ s) :
    deriv (r x) t = fderiv ℝ (uncurry r) (x,t) (0,1) :=
  (((h _ ht).cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _
    ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)).hasDerivAt).deriv

theorem conormal (ht : t ∈ s) {ξ : E →L[ℝ] ℝ}
    (g : (ξ.comp (fderiv ℝ (uncurry r) (x,t))).comp (.inr ..) = 0) :
    ξ (_root_.deriv (r x) t) = 0 := by
  rw [h.deriv ht]
  exact DFunLike.congr_fun g 1

end RaySm

/-- Integrand with a family of rays. -/
def along (v : E → F) (r : X → ℝ → E) (w : X → ℝ → F →L[ℝ] G)
    (p : X × ℝ) :=
  uncurry w p (v (uncurry r p))

variable [MeasureSpace E]
  {r : X → ℝ → E} {w : X → ℝ → F →L[ℝ] G}
  {u v : Sq (E → F)}

theorem Shoots.transverse_family (h : Shoots s u (r x)) (hr : RaySm s r x)
    (ht : t ∈ s) :
    Transverse u (uncurry r) (x,t) :=
  ⟨hr _ ht, h.weak _ ht, fun ξ hn g =>
    h.rf _ ht ξ hn (.inl (hr.conormal ht (by rw [g]; rfl)))⟩

variable [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ F]

namespace Shoots

section

variable [Calculus]
  [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]
  (h : Shoots s u (r x)) (hr : RaySm s r x) (hw : RaySm s w x)

include h hr hw

theorem along_ok (t) (ht : t ∈ s) :
    Weak (along u r w) (x,t) ∧ ∀ η : X × ℝ →L[ℝ] ℝ, η ≠ 0 →
      (η.comp (.inr ..) = 0 ∨ t ∈ frontier s) → RF (along u r w) (x,t) η := by
  have q := h.transverse_family hr ht
  refine ⟨q.pull_weak.clm_apply (hw _ ht), ?_⟩
  intro η hn g
  refine (q.pull_rf hn ?_).clm_apply (hw _ ht)
  rintro ξ rfl
  exact h.rf _ ht _ (by rintro rfl; exact hn rfl) (g.imp_left (hr.conormal ht))

theorem averageable : Averageable (along u r w) s x :=
  ⟨h.compact, fun _ ht => (h.along_ok hr hw _ ht).1, fun _ ht =>
    slice_iff.mp fun _ hn _ => (h.along_ok hr hw _
      (h.compact.isClosed.frontier_subset ht)).2 _ hn (.inr ht)⟩

end

variable [Calculus] [FiniteDimensional ℝ G]

theorem line_tends_aux [FiniteDimensional ℝ X]
    (h : Shoots s u (r x)) (hr : RaySm s r x) (hw : RaySm s w x) :
    TendsCAt ∞ tail (fun i p => ∫ t in s, w p t (@u i (r p t)))
      (fun p => line s u (r p) (w p)) x := by
  borelize X
  let : MeasureSpace X := ⟨Measure.addHaar⟩
  let : Measure.IsAddHaarMeasure (volume : Measure X) :=
    inferInstanceAs (Measure.IsAddHaarMeasure (Measure.addHaar : Measure X))
  exact tends_avg h.compact (h.along_ok hr hw)

theorem line_conv_aux {r : ℝ → E} {w : ℝ → F →L[ℝ] G}
    (h : Shoots s u r) (hw : ∀ t ∈ s, Sm w t) :
    Conv (∫ t in s, w t (u (r t))) (line s u r w) :=
  (h.line_tends_aux (x := (0:ℝ)) (.const h.sm) (.const hw)).tendsto_apply tendsto_const_nhds

private def single (u : E → F) (r : ℝ → E) (w : ℝ → F →L[ℝ] G) : ℝ × ℝ → G :=
  along u (fun _ => r) (fun _ => w)

private theorem single_avg {r : ℝ → E} {w : ℝ → F →L[ℝ] G}
    (h : Shoots s u r) (hw : ∀ t ∈ s, Sm w t) :
    Averageable (single u r w) s 0 ∧
    avg s (single u r w) =ᵈ[0] (fun _ => line s u r w) := by
  have g : Averageable (single u r w) s 0 := h.averageable (.const h.sm) (.const hw)
  exact ⟨g, Same.of_tends g.avg_weak.reps
    (.of_forall fun _ => h.line_tends_aux (.const h.sm) (.const hw))⟩

theorem line_same_aux {r : ℝ → E} {w : ℝ → F →L[ℝ] G}
    (h : Shoots s u r) (g : Shoots s v r) (hw : ∀ t ∈ s, Sm w t)
    (e : ∀ t ∈ s, u =ᵈ[r t] v) :
    line s u r w = line s v r w := by
  have a := h.single_avg hw
  have b := g.single_avg hw
  refine (a.2.symm.trans ((a.1.avg_same b.1 ?_).trans b.2)).eq
  exact fun _ ht =>
    ((h.transverse_family (.const h.sm) ht).pull_same
      (g.transverse_family (.const g.sm) ht) (e _ ht)).clm_apply (RaySm.const hw _ ht)

end Shoots

namespace Shoots
variable {r : ℝ → E} {w : ℝ → F →L[ℝ] G}

theorem sub (h : Shoots s u r) (g : Shoots s v r) : Shoots s (u - v) r :=
  ⟨h.compact, h.sm, fun t ht => (h.weak t ht).sub (g.weak t ht),
    fun t ht ξ hn q => (h.rf t ht ξ hn q).sub (g.rf t ht ξ hn q)⟩

theorem smulR (h : Shoots s u r) (c : ℝ) : Shoots s (c • u) r :=
  ⟨h.compact, h.sm, fun t ht => (h.weak t ht).smulR c,
    fun t ht ξ hn q => (h.rf t ht ξ hn q).clm (c • ContinuousLinearMap.id ℝ F)⟩

theorem shootsMoll (h : Shoots s u r) : Shoots s (moll u) r :=
  ⟨h.compact, h.sm, fun t ht => (h.weak t ht).moll_same.weak (h.weak t ht),
    fun t ht ξ hn q => (h.rf t ht ξ hn q).clean.moll_rf⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem integrableOn (h : Shoots s u r) (hw : ∀ t ∈ s, Sm w t) [RIdx] :
    IntegrableOn (fun t => w t (u (r t))) s :=
  ContinuousOn.integrableOn_compact h.compact fun t ht =>
    ((hw _ ht).cd.clm_apply ((h.weak t ht).reps.cd.comp t
      (h.sm t ht).cd)).continuousAt.continuousWithinAt

variable [Calculus] [FiniteDimensional ℝ G]

theorem line_sub (h : Shoots s u r) (g : Shoots s v r) (hw : ∀ t ∈ s, Sm w t) :
    line s (u - v) r w = line s u r w - line s v r w := by
  refine Conv.sqlim_eq (((h.line_conv_aux hw).sub (g.line_conv_aux hw)).congr ?_)
  intro
  simp only [Pi.sub_apply, map_sub, integral_sub (h.integrableOn hw) (g.integrableOn hw)]

theorem line_smul (h : Shoots s u r) (hw : ∀ t ∈ s, Sm w t) (c : ℝ) :
    line s (c • u) r w = c • line s u r w := by
  unfold line
  simp only [Pi.smul_apply, map_smul, integral_smul]
  exact Conv.sqlim_eq ((h.line_conv_aux hw).tendsto.const_smul _)

theorem line_moll (h : Shoots s u r) (hw : ∀ t ∈ s, Sm w t) :
    line s (moll u) r w = line s u r w :=
  h.shootsMoll.line_same_aux h hw fun _ ht => (h.weak _ ht).moll_same

end Shoots

/-! ## Line estimates in smooth families -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
private theorem db_hsm {v : Hy (E → F)} (h : DB .base v e 1) : HSm v e :=
  .of_ev fun _ hz => (h.hweak.ev hz).mono fun q => @Reps.sm _ _ _ _ _ _ _ _ (q.reps) default

theorem raw_cb_avg [Calculus] {v : Hy (E × ℝ → F)} (hs : IsCompact s)
    (h : ∀ t ∈ s, DB .base v (e,t) 1 ∧ ∀ η : E × ℝ →L[ℝ] ℝ, η ≠ 0 →
      (η.comp (.inr ..) = 0 ∨ t ∈ frontier s) → HClean v (e,t) η) :
    CB .base (avg s v) e 1 := by
  have ha : HAverageable v s e := by
    refine ⟨exists_set_of_near _ ?_, fun t ht => (h t ht).1, fun t ht =>
      slice_iff.mp fun η hn _ => (h t (hs.isClosed.frontier_subset ht)).2 η hn (.inr ht)⟩
    intro z hz
    have g : Ev (∀ t ∈ s, Sm v (z,t)) := by
      refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
      obtain ⟨t,ht,hg⟩ := hs.exists_near ht
      exact (db_hsm (h t ht).1).ev (hz.prodMk hg)
    exact g.mono fun q =>
      ⟨hs, fun t ht => (q t ht).weak, fun t ht =>
        slice_iff.mp fun _ hn _ => (q t (hs.isClosed.frontier_subset ht)).rf hn⟩
  refine raw_cb (db_hsm ha.avg_db) ha.avg_db fun ξ hn => ?_
  have ne (η : ℝ →L[ℝ] ℝ) : ξ.coprod η ≠ 0 := by
    intro g
    apply hn
    rw [← ContinuousLinearMap.coprod_comp_inl ξ η, g]
    rfl
  exact ha.avg_hclean hn
    (fun _ ht => (h _ ht).2 _ (ne _) (.inl (ContinuousLinearMap.coprod_comp_inr ..)))
    (fun _ ht _ => (h _ (hs.isClosed.frontier_subset ht)).2 _ (ne _) (.inr ht))

theorem raw_line_cb [Calculus] [FiniteDimensional ℝ X] [FiniteDimensional ℝ G]
    {v : Hy (E → F)} (hs : IsCompact s) (hr : RaySm s r x) (hw : RaySm s w x)
    (h : ∀ t ∈ s, DB .base v (r x t) 1 ∧ ∀ ξ : E →L[ℝ] ℝ, ξ ≠ 0 →
      (ξ (deriv (r x) t) = 0 ∨ t ∈ frontier s) → HClean v (r x t) ξ) :
    CB .base (avg s (along v r w)) x 1 := by
  borelize X
  let : MeasureSpace X := ⟨Measure.addHaar⟩
  let : Measure.IsAddHaarMeasure (volume : Measure X) :=
    inferInstanceAs (Measure.IsAddHaarMeasure (Measure.addHaar : Measure X))
  apply raw_cb_avg hs
  intro t ht
  obtain ⟨h, g⟩ := h t ht
  have p : HTransverse v (uncurry r) (uncurry r) (x,t) := by
    refine ⟨(hr _ ht).cnear, exists_set_of_near _ ?_, h,
      fun ξ hn h => g ξ hn (.inl (hr.conormal ht (by rw [h]; rfl)))⟩
    intro z hz
    filter_upwards [hz.ev (hr _ ht).eventually,
      (db_hsm h).ev (hz.map_nhds (hr _ ht).cd.continuousAt)] with _ a b
    exact ⟨a, b.weak, fun _ hn _ => b.rf hn⟩
  exact ⟨(p.pull_db.clm_apply (hw _ ht).cb).mul_one, fun _ hn hg =>
    (p.pull_hclean hn (by
      rintro ξ rfl
      exact g _ (by rintro rfl; exact hn rfl) (hg.imp_left (hr.conormal ht)))).clm_apply
        (hw _ ht).cb⟩

theorem allJet_sample {f : Hy (Sq (X → G))} {g : Hy (X → G)} {p : Hy X}
    (h : Ev (TendsCAt ∞ tail (fun i => sample f i) g p))
    (hb : ∀ i : Hy RIdx, Near tail i → AllJetAt .base 1 (sample f i) p) :
    AllJetAt .base 1 g p := by
  intro k
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hc : Ev (Conv (jnorm k f p) (jnorm k g p)) :=
    h.mono fun h => by
      have ht : Tendsto (fun i => (i,p)) tail (tail ×ˢ 𝓝 p) := tendsto_id.prodMk tendsto_const_nhds
      have hh := (h.tendsto_jnorm hk).comp ht
      exact hh
  obtain ⟨i,hi,e⟩ := exists_sample_conv hc
  change ‖jnorm k g p‖ ≲ ‖jnorm k (sample f i) p‖ at e
  simp only [Real.norm_eq_abs, abs_of_nonneg (jnorm_nonneg ..)] at e
  exact ⟨h.mono (fun g => g.contDiffAt.of_le hk),
    (Budget.bound_base.mpr e).trans (hb i hi k).bound⟩

/-! ## Joint estimates -/

omit [FiniteDimensional ℝ F] [NormedSpace ℝ Y] in
theorem ParamClean.hclean {u : Hy (Y → Sq (E → F))} {ξ : E →L[ℝ] ℝ} {z : Hy Y}
    (h : ParamClean u y e ξ) (hz : Near (𝓝 y) z) :
    HClean (u z) e ξ :=
  .of_pclean (((continuousAt_const.prodMk_nhds continuousAt_id).eventually h).mono
    fun _ g => g _ hz)

namespace Beam

variable {u : Hy (Y → Sq (E → F))} {z : Hy Y} {p : Hy X} (h : Beam s u r y x)
include h

section
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem ev (hz : Near (𝓝 y) z) (hp : Near (𝓝 x) p) :
    Ev (Shoots s (u z) (r p)) :=
  local_ev (p := fun q => Shoots s (u q.1) (r q.2)) h.loc (hz.prodMk hp)

theorem compact : IsCompact s :=
  ev_const.mp ((h.ev (.const y) (.const x)).mono Shoots.compact)

theorem raySm : RaySm s r x := h.sm

end

theorem dif (d : Step Y) : Beam s (d.dif u) r y x where
  sm := h.sm
  loc := exists_set_of_near _ fun _ hq =>
    ((h.ev (d.near hq.fst) hq.snd).and (h.ev hq.fst hq.snd)).mono fun p =>
      (p.1.sub p.2).smulR _
  param := fun t ht => (h.param t ht).dif d
  clean := fun t ht ξ hn g => (h.clean t ht ξ hn g).dif (h.param t ht) d

section
variable [Calculus] [FiniteDimensional ℝ G]
  (hw : RaySm s w x)
include hw

theorem line_dif (hz : Near (𝓝 y) z) (hp : Near (𝓝 x) p) (d : Step Y) :
    Ev (line s (d.dif (F := Sq (E → F)) u z) (r p) (w p) =
      d.dif (fun z p => line s (u z) (r p) (w p)) z p) := by
  filter_upwards [h.ev (d.near hz) hp, h.ev hz hp, hp.ev (hw.eventually h.compact)]
    with _ a b c
  exact ((a.sub b).line_smul (fun _ => c.sm) _).trans
    (congrArg (d.h⁻¹ • ·) (a.line_sub b fun _ => c.sm))

variable [FiniteDimensional ℝ X]

/-- Varying only the ray parameter, for a fixed tester within the family.
We first use internal Shoots, only along `s`, to obtain smooth convergence
of line integrals of the mollified representatives. For any late mollification
we also have uniform bounds at the distribution/tester level using the external
wave front hypotheses. Thus the `raw_line_cb` argument applies to these
mollifications (no internal Shoots needed at this step), and we conclude
bounds by smooth convergence. -/
theorem line_fiber (hz : Near (𝓝 y) z) :
    Jets .base x (fun p => line s (u z) (r p) (w p)) := by
  intro p hp
  suffices AllJetAt .base 1 (fun p => line s (moll (u z)) (r p) (w p)) p by
    apply this.congr
    refine ev_nhds_of_near _ (fun q hq => ?_) hp
    filter_upwards [h.ev hz hq, hq.ev (hw.eventually h.compact)] with _ h hw
    exact (h.line_moll fun _ => hw.sm).symm
  refine allJet_sample (f := avg s (along (moll (u z)) r w)) ?_ ?_
  · filter_upwards [h.ev hz hp, hp.ev (h.raySm.eventually h.compact),
      hp.ev (hw.eventually h.compact)] with _ h hr hw
    exact h.shootsMoll.line_tends_aux hr hw
  · intro i hi
    exact (raw_line_cb h.compact h.raySm hw (fun t ht =>
      ⟨((h.param t ht).db hz).moll_sample hi, fun ξ hn g =>
        ((h.clean t ht ξ hn g).hclean hz).moll_sample hi⟩)).jet hp

theorem line_sep (k : ℕ) :
    Sep .base y x k (fun z p => line s (u z) (r p) (w p)) := by
  induction k using Nat.strong_induction_on generalizing u with
  | h k ih =>
    exact .mk (fun _ => h.line_fiber hw) fun j hj d =>
      (ih j hj (h.dif d)).congr fun _ hz _ hp => h.line_dif hw hz hp d

theorem line_jet_aux :
    Jets .base (y,x) (fun p => line s (u p.1) (r p.2) (w p.2)) :=
  joint (h.line_sep hw)

end
end Beam

/-! ## Openness -/

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem Conic.arc {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {p : B → (E →L[ℝ] ℝ) → Prop} (hp : Conic p) (hs : IsCompact s)
    {f : A × ℝ → B} {d : A × ℝ → E} {a : A}
    (hf : ∀ t ∈ s, ContinuousAt f (a,t))
    (hd : ∀ t ∈ s, ContinuousAt d (a,t))
    (h : ∀ t ∈ s, ∀ ξ : E →L[ℝ] ℝ, ξ ≠ 0 →
      (ξ (d (a,t)) = 0 ∨ t ∈ frontier s) → p (f (a,t)) ξ) :
    ∀ᶠ a in 𝓝 a, ∀ t ∈ s, ∀ ξ : E →L[ℝ] ℝ, ξ ≠ 0 →
      (ξ (d (a,t)) = 0 ∨ t ∈ frontier s) → p (f (a,t)) ξ := by
  apply hs.eventually_forall_of_forall_eventually
  intro t ht
  by_cases hb : t ∈ frontier s
  · filter_upwards [(hf _ ht).eventually (hp.eventually_all fun ξ hn =>
      h t ht ξ hn (.inr hb))] with _ g ξ hn _ using g ξ hn
  have g : ∀ᶠ z in 𝓝 (a,t), ∀ ξ : E →L[ℝ] ℝ, ξ ≠ 0 → ξ (d z) = 0 → p (f z) ξ := by
    refine eventually_conic_kernel (p := fun z => p (f z)) (fun z ξ => ξ (d z))
      (fun _ => continuousAt_snd.clm_apply ((hd _ ht).comp (f := Prod.fst) continuousAt_fst))
      (fun _ _ _ => rfl) ?_ (fun _ _ g _ hn => hp.scale g hn)
    intro ξ hn hz
    exact (((hf _ ht).comp (f := Prod.fst)
      (continuousAt_fst (p := ((a,t),ξ)))).prodMk continuousAt_snd).eventually
      (hp.nhds (h _ ht ξ hn (.inl hz)))
  filter_upwards [g, continuousAt_snd.eventually (isClosed_frontier.isOpen_compl.mem_nhds hb)]
    with z g h ξ hn e using g ξ hn (e.resolve_right h)

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E] in
theorem RaySm.cont_deriv (h : RaySm s r x) (t : ℝ) (ht : t ∈ s) :
    ContinuousAt (fun p : X × ℝ => _root_.deriv (r p.1) p.2) (x,t) := by
  refine ((h t ht).fderiv.cd.continuousAt.clm_apply (continuousAt_const (y := (0,1)))).congr ?_
  filter_upwards [(h t ht).eventually] with p hp
  have hr : RaySm {p.2} r p.1 := fun _ e => (mem_singleton_iff.mp e).symm ▸ hp
  exact (hr.deriv rfl).symm

theorem Shoots.eventually (h : Shoots s u (r x)) (hr : RaySm s r x) :
    ∀ᶠ x in 𝓝 x, Shoots s u (r x) := by
  have hw : ∀ᶠ x in 𝓝 x, ∀ t ∈ s, Weak u (r x t) :=
    h.compact.eventually_forall_of_forall_eventually fun _ ht =>
      (hr _ ht).cd.continuousAt.eventually (h.weak _ ht).eventually
  filter_upwards [hr.eventually h.compact, hw, rf_conic.arc h.compact
    (fun _ ht => (hr _ ht).cd.continuousAt) hr.cont_deriv h.rf] with _ hr w c using
    ⟨h.compact, fun _ => hr.sm, w, c⟩

section
variable {u : Hy (Y → Sq (E → F))}
omit [FiniteDimensional ℝ F]

omit [NormedSpace ℝ Y] in
theorem ParamClean.scale {ξ} (h : ParamClean u y e ξ) {c : ℝ} (hc : c ≠ 0) :
    ParamClean u y e (c • ξ) := by
  have ht : Tendsto (fun p => (p.1, p.2.1, c⁻¹ • p.2.2)) (𝓝 (y,e,c • ξ)) (𝓝 (y,e,ξ)) := by
    simpa only [Pi.smul_apply, inv_smul_smul₀ hc] using
      ((continuousAt_fst (p := (y,e,c • ξ))).prodMk
        (continuousAt_snd.fst.prodMk (continuousAt_snd.snd.const_smul c⁻¹))).tendsto
  filter_upwards [ht.eventually h] with p g z hz
  simpa only [smul_inv_smul₀ hc] using (g z hz).scale hc

omit [NormedSpace ℝ Y] in
theorem paramClean_conic : Conic (fun p : Y × E => ParamClean u p.1 p.2) :=
  ⟨fun p ξ h => ((continuousAt_fst (p := (p,ξ))).fst.prodMk_nhds
    (continuousAt_fst.snd.prodMk_nhds continuousAt_snd)).eventually h.eventually,
    fun _ _ h _ => h.scale⟩

theorem Beam.eventually (h : Beam s u r y x) :
    ∀ᶠ p in 𝓝 (y,x), Beam s u r p.1 p.2 := by
  let proj (q : (Y × X) × ℝ) := (q.1.2,q.2)
  have hc : Continuous proj := continuous_fst.snd.prodMk continuous_snd
  have hf (t) (ht : t ∈ s) : ContinuousAt
      (fun q => (q.1.1, r q.1.2 q.2)) ((y,x),t) :=
    continuousAt_fst.fst.prodMk
      ((h.sm t ht).cd.continuousAt.comp (f := proj) (x := ((y,x),t)) hc.continuousAt)
  have hp : ∀ᶠ p in 𝓝 (y,x), ∀ t ∈ s, Param u p.1 (r p.2 t) :=
    h.compact.eventually_forall_of_forall_eventually fun t ht =>
      (hf t ht).eventually (h.param t ht).eventually
  obtain ⟨U,hU,hl⟩ := h.loc
  have g := paramClean_conic.arc h.compact hf
    (d := fun q : (Y × X) × ℝ => deriv (r q.1.2) q.2)
    (fun t ht => (h.raySm.cont_deriv t ht).comp (f := proj) (x := ((y,x),t)) hc.continuousAt)
    h.clean
  filter_upwards [continuousAt_snd.eventually (h.raySm.eventually h.compact),
    eventually_mem_nhds_iff.mpr hU, hp, g] with _ a b c d
  exact ⟨a, ⟨U,b,hl⟩, c, d⟩

end

theorem Beam.line_sm_aux [Calculus] [FiniteDimensional ℝ G] [FiniteDimensional ℝ X]
    {u : Y → Sq (E → F)} (h : Beam s u r y x) (hw : RaySm s w x) :
    Sm (fun p : Y × X => line s (u p.1) (r p.2) (w p.2)) (y,x) := by
  filter_upwards [h.eventually, continuousAt_snd.eventually (hw.eventually h.compact)]
    with p h hw
  exact contDiffAt_infty.mpr fun k =>
    ev_const.mp (h.line_jet_aux hw p (.const p) k).cd

/-- Smooth dependence of line integrals. -/
theorem parameters_thm [Calculus] : Parameters where
  line_conv := Shoots.line_conv_aux
  line_same := Shoots.line_same_aux
  line_tends := Shoots.line_tends_aux
  line_jet := fun h w => h.line_jet_aux w
  line_sm := Beam.line_sm_aux

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Distr.parameters_thm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr
