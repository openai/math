module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Pointwise tame estimates

An elementary Leibniz-rule calculus used in the far strip estimates.

Bounds are uniform in a family; we can think of varying the point and/or
the function. We use big-O for convenience (at the trivial filter, i.e.
a single constant in the inequality for the entire family). Allowing worse
bounds at high orders than at low orders gives pointwise Moser-type estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Est

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Filter _root_.Set Asymptotics
open scoped Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed

attribute [local irreducible] jnorm

variable {α E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma app_bound {f : α → E →L[ℝ] F} {g : α → E} {r s : α → ℝ}
    (hf : f =O[⊤] r) (hg : g =O[⊤] s) : (fun a => f a (g a)) =O[⊤] (r * s) := by
  refine IsBigO.trans ?_ (hf.norm_left.mul hg.norm_left)
  refine IsBigO.of_bound 1 (Eventually.of_forall fun a => ?_)
  simpa using (f a).le_opNorm (g a)

variable {ι : Type} [DecidableEq ι] [Fintype ι]

local notation "X" => ι → ℝ

lemma app_leibniz {x : α → X} (w : List ι)
    {f : α → X → E →L[ℝ] F} {g : α → X → E} {s : α → ℝ}
    (hf : ∀ a, ContDiffAt ℝ w.length (f a) (x a))
    (hg : ∀ a, ContDiffAt ℝ w.length (g a) (x a))
    (h : ∀ l m : List ι, l.length + m.length = w.length →
      (fun a => pds l (f a) (x a) (pds m (g a) (x a))) =O[⊤] s) :
    (fun a => pds w (fun y => f a y (g a y)) (x a)) =O[⊤] s := by
  induction w using List.reverseRecOn generalizing f g with
  | nil => exact h [] [] rfl
  | append_singleton w i ih =>
    rw [List.length_append, List.length_singleton] at hf hg h
    have df a := (hf a).pd (m := w.length) i (by rw [Nat.cast_add_one])
    have dg a := (hg a).pd (m := w.length) i (by rw [Nat.cast_add_one])
    have ff a := (hf a).of_le (Nat.cast_le.mpr w.length.le_succ)
    have gg a := (hg a).of_le (Nat.cast_le.mpr w.length.le_succ)
    have c := ih df gg (by
      intro l m hl
      simpa only [pds_append, pds_cons, pds_nil] using
        h (l ++ [i]) m (by simp only [List.length_append, List.length_singleton]; omega))
    have d := ih ff dg (by
      intro l m hl
      simpa only [pds_append, pds_cons, pds_nil] using
        h l (m ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega))
    refine (c.add d).congr_left fun a => ?_
    rw [pds_append, pds_cons, pds_nil,
        ← pds_fun_add ((df a).clm_apply (gg a)) ((ff a).clm_apply (dg a))]
    refine Filter.EventuallyEq.pds_eq ?_
    filter_upwards [(hf a).eventually (by simp), (hg a).eventually (by simp)] with y f' g'
    exact (pd_clm_apply (f'.differentiableAt (by simp)) (g'.differentiableAt (by simp))).symm

lemma comm_leibniz {x : α → X} (w : List ι)
    {f : α → X → E →L[ℝ] F} {g : α → X → E} {s : α → ℝ}
    (hf : ∀ a, ContDiffAt ℝ w.length (f a) (x a))
    (hg : ∀ a, ContDiffAt ℝ w.length (g a) (x a))
    (h : ∀ l m : List ι, l.length + m.length = w.length → 0 < l.length →
      (fun a => pds l (f a) (x a) (pds m (g a) (x a))) =O[⊤] s) :
    (fun a => pds w (fun y => f a y (g a y)) (x a) -
      f a (x a) (pds w (g a) (x a))) =O[⊤] s := by
  have ff a := (hf a).sub (contDiffAt_const (c := f a (x a)))
  refine (app_leibniz w ff hg ?_).congr_left fun a => ?_
  · intro l m hl
    rcases eq_or_ne l [] with rfl | ne
    · simp [isBigO_zero]
    refine (h l m hl (List.length_pos_iff.mpr ne)).congr_left fun a => ?_
    rw [pds_fun_sub ((hf a).of_le (Nat.cast_le.mpr (by omega))) contDiffAt_const,
        pds_const ne, sub_zero]
  · change pds w (fun y => f a y (g a y) - f a (x a) (g a y)) _ = _
    rw [pds_fun_sub ((hf a).clm_apply (hg a)) (contDiffAt_const.clm_apply (hg a)),
        pds_clm_comp _ (hg a)]

/-- Point and tame-loss parameters. Derivatives through order k have no loss;
at higher orders we allow the factor L. -/
structure Frame (α ι : Type) where
  x : α → (ι → ℝ)
  k : ℕ
  L : α → ℝ
  one_le : ∀ a, 1 ≤ L a

def Frame.cost (Q : Frame α ι) (r : α → ℝ) (n : ℕ) : α → ℝ :=
  if n ≤ Q.k then r else r * Q.L

section
omit [DecidableEq ι] [Fintype ι]

namespace Frame

variable (Q : Frame α ι) (r : α → ℝ)

lemma low {n} (h : n ≤ Q.k) : Q.cost r n = r := ite_eq_left h

lemma upgrade : r =O[⊤] (r * Q.L) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun a => ?_)
  rw [one_mul, Pi.mul_apply, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) ((Q.one_le a).trans (Real.le_norm_self _))

lemma mem (n) : r =O[⊤] (Q.cost r n) := by
  unfold cost
  split
  · exact isBigO_refl ..
  · exact Q.upgrade r

lemma high (n) : Q.cost r n =O[⊤] (r * Q.L) := by
  unfold cost
  split
  · exact Q.upgrade r
  · exact isBigO_refl ..

lemma mono {r s : α → ℝ} (h : r =O[⊤] s) (n) : Q.cost r n =O[⊤] (Q.cost s n) := by
  unfold cost
  split
  · exact h
  · exact h.mul (isBigO_refl ..)

lemma cross (s : α → ℝ) {n l m}
    (hn : n ≤ 2 * Q.k) (hl : l ≤ n) (hm : m ≤ n) (h : l + m ≤ n+1) :
    (Q.cost r l * Q.cost s m) =O[⊤] (Q.cost (r * s) n) := by
  by_cases low : n ≤ Q.k
  · rw [Q.low _ low, Q.low _ (hl.trans low), Q.low _ (hm.trans low)]
  rw [show Q.cost (r * s) n = _ from ite_eq_right low]
  rcases show l ≤ Q.k ∨ m ≤ Q.k from by omega with hx | hx
  · rw [Q.low _ hx, mul_assoc]
    exact (isBigO_refl ..).mul (Q.high s m)
  · rw [Q.low _ hx, mul_right_comm r]
    exact (Q.high r l).mul (isBigO_refl ..)

end Frame
end

structure Jet (Q : Frame α ι) (n : ℕ) (f : α → X → E) (r : α → ℝ) : Prop where
  order : n ≤ 2 * Q.k
  cd : ∀ a, ContDiffAt ℝ n (f a) (Q.x a)
  bound (w : List ι) (hw : w.length ≤ n) :
    (fun a => pds w (f a) (Q.x a)) =O[⊤] (Q.cost r w.length)

variable {Q : Frame α ι} {n : ℕ} {r s : α → ℝ}

namespace Jet

variable {f : α → (ι → ℝ) → E}

lemma mono (h : Jet Q n f r) (e : r =O[⊤] s) : Jet Q n f s :=
  ⟨h.order, h.cd, fun w hw => (h.bound w hw).trans (Q.mono e _)⟩

lemma lower (h : Jet Q n f r) {m} (hm : m ≤ n) : Jet Q m f r :=
  ⟨hm.trans h.order, fun a => (h.cd a).of_le (Nat.cast_le.mpr hm),
    fun w hw => h.bound w (hw.trans hm)⟩

lemma val (h : Jet Q n f r) : (fun a => f a (Q.x a)) =O[⊤] r := by
  have b := h.bound [] (Nat.zero_le _)
  rw [List.length_nil, Q.low _ (Nat.zero_le _)] at b
  exact b

lemma congr (h : Jet Q n f r) {g : α → X → E}
    (e : ∀ a, g a =ᶠ[𝓝 (Q.x a)] f a) : Jet Q n g r :=
  ⟨h.order, fun a => (h.cd a).congr_of_eventuallyEq (e a),
    fun w hw => (h.bound w hw).congr_left fun a => (e a).symm.pds_eq⟩

lemma add (h : Jet Q n f r) {g : α → X → E} (h' : Jet Q n g r) :
    Jet Q n (fun a y => f a y + g a y) r :=
  ⟨h.order, fun a => (h.cd a).add (h'.cd a), fun w hw =>
    ((h.bound w hw).add (h'.bound w hw)).congr_left fun a =>
      (pds_fun_add ((h.lower hw).cd a) ((h'.lower hw).cd a)).symm⟩

lemma clm (h : Jet Q n f r) (B : E →L[ℝ] F) : Jet Q n (fun a y => B (f a y)) r :=
  ⟨h.order, fun a => B.contDiff.contDiffAt.comp _ (h.cd a), fun w hw =>
    ((B.isBigO_comp ..).trans (h.bound w hw)).congr_left fun a =>
      (pds_clm_comp _ ((h.lower hw).cd a)).symm⟩

lemma sub (h : Jet Q n f r) {g : α → X → E} (h' : Jet Q n g r) :
    Jet Q n (fun a y => f a y - g a y) r := by
  simp only [sub_eq_add_neg]
  exact h.add (h'.clm (-ContinuousLinearMap.id ℝ E))

lemma prod (h : Jet Q n f r) {g : α → X → F} (h' : Jet Q n g r) :
    Jet Q n (fun a y => (f a y, g a y)) r := by
  simpa using (h.clm (ContinuousLinearMap.inl ℝ E F)).add
    (h'.clm (ContinuousLinearMap.inr ℝ E F))

lemma const (hn : n ≤ 2 * Q.k) {b : α → E} (hb : b =O[⊤] r) :
    Jet Q n (fun a _ => b a) r := by
  refine ⟨hn, fun _ => contDiffAt_const, fun w _ => ?_⟩
  by_cases hw : w = []
  · subst w
    exact hb.trans (Q.mem r _)
  · simp only [pds_const hw, isBigO_zero]

lemma app {A : α → X → E →L[ℝ] F} (ha : Jet Q n A r) (hf : Jet Q n f s) :
    Jet Q n (fun a y => A a y (f a y)) (r*s) := by
  refine ⟨ha.order, fun a => (ha.cd a).clm_apply (hf.cd a), fun w hw => ?_⟩
  refine app_leibniz _ (ha.lower hw).cd (hf.lower hw).cd fun l m hm => ?_
  exact (app_bound (ha.bound l (by omega)) (hf.bound m (by omega))).trans
    (Q.cross _ _ (hw.trans ha.order) (by omega) (by omega) (by omega))

end Jet

omit [NormedSpace ℝ F] in
lemma one_cont [FiniteDimensional ℝ E] {f : α → E} (hf : f =O[⊤] (1 : α → ℝ))
    {g : E → F} (hg : Continuous g) : (fun a => g (f a)) =O[⊤] (1 : α → ℝ) := by
  obtain ⟨C, -, hC⟩ := hf.exists_pos
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) C).exists_bound_of_continuousOn hg.continuousOn
  refine IsBigO.of_bound M ?_
  simpa using hC.bound.mono fun a ha => hM (f a) (by simpa using ha)

lemma Jet.comp [FiniteDimensional ℝ E] {f : α → X → E} (hf : Jet Q n f 1)
    {g : E → F} (hg : ContDiff ℝ ∞ g) : Jet Q n (fun a y => g (f a y)) 1 := by
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    have le : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    refine ⟨hf.order, fun a => (hg.of_le le).contDiffAt.comp _ (hf.cd a), fun w hw => ?_⟩
    cases w using List.reverseRecOn with
    | nil => exact (one_cont hf.val hg.continuous).trans (Q.mem 1 _)
    | append_singleton w i =>
      rw [List.length_append, List.length_singleton] at hw
      have hw' : w.length ≤ n := by omega
      have hh := ih w.length (by omega) (hf.lower hw') (hg.fderiv_right (by simp))
      have df a := (hf.cd a).pd (m := w.length) i (by exact_mod_cast hw)
      rw [List.length_append, List.length_singleton]
      refine (app_leibniz w hh.cd df ?_).congr_left fun a => ?_
      · intro l m hm
        have b : (m ++ [i]).length = m.length + 1 := by simp
        have J := (app_bound (hh.bound l (by omega)) (hf.bound (m ++ [i]) (by omega))).trans
          (Q.cross _ _ (hw.trans hf.order) (by omega) (by omega) (by omega))
        simpa only [pds_append, pds_cons, pds_nil, mul_one] using J
      · rw [pds_append, pds_cons, pds_nil]
        refine Filter.EventuallyEq.pds_eq ?_
        filter_upwards [((hf.lower hw).cd a).eventually (by simp)] with y hy
        exact (pd_comp (hg.differentiable (by simp) _) (hy.differentiableAt (by simp))).symm

lemma smooth_secant {g : E → F} [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hg : ContDiff ℝ ∞ g) :
    ∃ S : E × E → E →L[ℝ] F, ContDiff ℝ ∞ S ∧
      (∀ x y, g x - g y = S (x,y) (x-y)) ∧ (∀ x, S (x,x) = fderiv ℝ g x) := by
  simpa using PDE.exists_secant_on (n := ⊤) isClosed_univ isOpen_univ Subset.rfl
    (show ContDiffOn ℝ (∞ + 1) g univ by simpa [contDiffOn_univ] using hg)

lemma Jet.diff [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f g : α → X → E} (h : Jet Q n (fun a y => f a y - g a y) r)
    (hf : Jet Q n f 1) (hg : Jet Q n g 1)
    {H : E → F} (c : ContDiff ℝ ∞ H) :
    Jet Q n (fun a y => H (f a y) - H (g a y)) r := by
  obtain ⟨S,hS,e,-⟩ := smooth_secant c
  have j := ((hf.prod hg).comp hS).app h
  rw [one_mul] at j
  exact j.congr fun _ => Eventually.of_forall fun _ => e _ _

/-- Words of length at most n. -/
def words (ι : Type) [DecidableEq ι] [Fintype ι] : ℕ → Finset (List ι)
| 0 => {[]}
| n+1 => insert [] (Finset.univ.biUnion fun i => (words ι n).image (List.cons i))

@[simp] lemma mem_words {w : List ι} : w ∈ words ι n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih => cases w <;> simp [words, ih]

lemma norm_pds_le_jnorm {f : X → E} {x : X} (hf : ContDiffAt ℝ n f x)
    {w : List ι} (hw : w.length ≤ n) : ‖pds w f x‖ ≤ jnorm n f x :=
  (norm_pds_le (hf.of_le (Nat.cast_le.mpr hw))).trans (iteratedFDeriv_le_jnorm hw)

lemma jnorm_le_of_pds {f : X → E} {x : X} (hf : ContDiffAt ℝ n f x)
    {M} (h : ∀ w : List ι, w.length ≤ n → ‖pds w f x‖ ≤ M) :
    jnorm n f x ≤ (max 1 (Fintype.card ι : ℝ)) ^ n * M := by
  have hM := (norm_nonneg _).trans (h [] (Nat.zero_le _))
  refine jnorm_le_iff.mpr fun i hi => ?_
  refine (norm_iteratedFDeriv_le_of_pds (hf.of_le (Nat.cast_le.mpr hi))
    (fun w hw => h w (hw.trans_le hi))).trans ?_
  refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right 1 _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) hi)) hM

omit [NormedSpace ℝ E] in
lemma extract {f : α → E} (hf : f =O[⊤] r) (hr : ∀ a, 0 ≤ r a) :
    ∃ C > 0, ∀ a, ‖f a‖ ≤ C * r a := by
  obtain ⟨C,c,h⟩ := hf.exists_pos
  exact ⟨C,c,fun a => by simpa [Real.norm_of_nonneg (hr a)] using eventually_top.mp h.bound a⟩

lemma jnorm_bound_of_pds {f : α → X → E} {x : α → X}
    (hf : ∀ a, ContDiffAt ℝ n (f a) (x a))
    (h : ∀ w : List ι, w.length ≤ n → (fun a => pds w (f a) (x a)) =O[⊤] r) :
    (fun a => jnorm n (f a) (x a)) =O[⊤] r := by
  let S a := ∑ w ∈ words ι n, ‖pds w (f a) (x a)‖
  have hs : S =O[⊤] r := IsBigO.fun_sum fun w hw => (h w (mem_words.mp hw)).norm_left
  refine (IsBigO.of_norm_le ?_).trans (hs.const_mul_left ((max 1 (Fintype.card ι : ℝ)) ^ n))
  intro a
  rw [Real.norm_of_nonneg (jnorm_nonneg ..)]
  exact jnorm_le_of_pds (hf a) fun _ hw =>
    Finset.single_le_sum (f := fun w => ‖pds w (f a) (x a)‖) (fun _ _ => norm_nonneg _)
      (mem_words.mpr hw)

lemma jet_of_jnorm {f : α → X → E} (hn : n ≤ 2 * Q.k)
    (hf : ∀ a, ContDiffAt ℝ n (f a) (Q.x a))
    (h : (fun a => jnorm n (f a) (Q.x a)) =O[⊤] r) :
    Jet Q n f r :=
  ⟨hn, hf, fun _ hw =>
    (IsBigO.of_norm_le fun a => norm_pds_le_jnorm (hf a) hw).trans (h.trans (Q.mem r _))⟩

omit [DecidableEq ι] [Fintype ι] in
def plain (x : α → X) (n : ℕ) : Frame α ι := ⟨x,n,1,fun _ => le_rfl⟩

abbrev Simple (x : α → X) (n : ℕ) (f : α → X → E) (r : α → ℝ) :=
  Jet (plain x n) n f r

lemma simple_iff {x : α → X} {f : α → X → E} :
    Simple x n f r ↔ (∀ a, ContDiffAt ℝ n (f a) (x a)) ∧
      (fun a => jnorm n (f a) (x a)) =O[⊤] r := by
  constructor
  · intro h
    refine ⟨h.cd, jnorm_bound_of_pds h.cd fun w hw => ?_⟩
    rw [← (plain x n).low r hw]
    exact h.bound w hw
  · exact fun h => jet_of_jnorm (show n ≤ 2*n by omega) h.1 h.2

lemma pd_pds (i : ι) (w : List ι) {u : X → E} {x : X}
    (c : ContDiffAt ℝ (↑(w.length+1 : ℕ)) u x) :
    pd i (pds w u) x = pds w (pd i u) x := by
  simpa only [pds_append, pds_cons, pds_nil] using
    (pds_perm (l := [i] ++ w) (r := w ++ [i]) List.perm_append_comm
      (f := u) (x := x) (by simpa [Nat.add_comm] using c))

/-- Commuting a first-order operator through jets. Only nonconstant
coefficient parts are counted in the bound. -/
lemma Jet.comm {J : Type} [Fintype J]
    {u : α → X → E} {A : J → α → X → E →L[ℝ] F}
    (hu : Jet Q n u s)
    (cu : ∀ a, ContDiffAt ℝ (↑(n+1 : ℕ)) (u a) (Q.x a))
    (a₀ : J → α → E →L[ℝ] F) (ha : ∀ j, Jet Q n (fun a y => A j a y - a₀ j a) r)
    (d : J → ι) (w : List ι) (hw : w.length ≤ n) :
    (fun a => pds w (fun y => ∑ j, A j a y (pd (d j) (u a) y)) (Q.x a) -
      ∑ j, A j a (Q.x a) (pd (d j) (pds w (u a)) (Q.x a))) =O[⊤] (Q.cost (r*s) w.length) := by
  have cd j a := (cu a).pd (m := w.length) (d j) (by exact_mod_cast Nat.succ_le_succ hw)
  have ca j a : ContDiffAt ℝ w.length (A j a) (Q.x a) := by
    simpa using (((ha j).lower hw).cd a).add (contDiffAt_const (c := a₀ j a))
  have h j : (fun a => pds w (fun y => A j a y (pd (d j) (u a) y)) (Q.x a) -
      A j a (Q.x a) (pds w (pd (d j) (u a)) (Q.x a))) =O[⊤] (Q.cost (r*s) w.length) := by
    refine comm_leibniz _ (ca j) (cd j) fun l m hm hl => ?_
    have b : (m ++ [d j]).length ≤ w.length := by simp; omega
    have c : l.length + (m ++ [d j]).length ≤ w.length + 1 := by simp; omega
    refine ((app_bound ((ha j).bound l (by omega)) (hu.bound _ (b.trans hw))).trans
      (Q.cross _ _ (hw.trans hu.order) (by omega) b c)).congr_left fun a => ?_
    rw [pds_append, pds_cons, pds_nil,
      pds_fun_sub ((ca j a).of_le (Nat.cast_le.mpr (by omega))) contDiffAt_const,
      pds_const (List.length_pos_iff.mp hl), sub_zero]
  refine (IsBigO.fun_sum (s := Finset.univ) (fun j _ => h j)).congr_left fun a => ?_
  rw [Finset.sum_sub_distrib, pds_fun_sum (fun j _ => (ca j a).clm_apply (cd j a))]
  simp_rw [pd_pds _ w ((cu a).of_le (Nat.cast_le.mpr (Nat.succ_le_succ hw)))]

/-! ## Transport maximum principle on jets -/

namespace Transport
open scoped RealArith

private structure Test (ι : Type) [Fintype ι] (n : ℕ) where
  x : ι → ℝ
  u : (ι → ℝ) → ℝ
  V : (ι → ℝ) → ι → ℝ
  v : ι → ℝ
  b : ℝ
  A : ℝ
  M : ℝ
  cu : ContDiffAt ℝ (↑(n+1 : ℕ)) u x
  cv : ContDiffAt ℝ n V x
  hu : jnorm n u x ≤ M
  hv : jnorm n (fun y => V y - v) x ≤ A
  hR : jnorm n (fun y => fderiv ℝ u y (V y) + b * u y) x ≤ A * M

private lemma test_bound (n) :
    ∃ C > 0, ∀ (t : Test ι n) (w : List ι), w.length ≤ n →
      |fderiv ℝ (pds w t.u) t.x (t.V t.x) + t.b * pds w t.u t.x| ≤ C * (t.A * t.M) := by
  let Q := plain (Test.x (ι := ι) (n := n)) n
  have u : Jet Q n Test.u Test.M :=
    jet_of_jnorm (show n ≤ 2*n by omega) (fun t => t.cu.of_le (Nat.cast_le.mpr n.le_succ))
      (.of_norm_le fun t => by rw [Real.norm_of_nonneg (jnorm_nonneg ..)]; exact t.hu)
  have v : Jet Q n (fun t y => t.V y - t.v) Test.A :=
    jet_of_jnorm u.order (fun t => t.cv.sub contDiffAt_const)
      (.of_norm_le fun t => by rw [Real.norm_of_nonneg (jnorm_nonneg ..)]; exact t.hv)
  let F (t : Test ι n) y := fderiv ℝ t.u y (t.V y)
  let R (t : Test ι n) y := F t y + t.b • t.u y
  let val (w) (t : Test ι n) :=
    fderiv ℝ (pds w t.u) t.x (t.V t.x) + t.b * pds w t.u t.x
  have h w (hw : w ∈ words ι n) : val w =O[⊤] (Test.A * Test.M) := by
    replace hw := mem_words.mp hw
    have cf (t : Test ι n) : ContDiffAt ℝ n (F t) t.x :=
      (t.cu.fderiv_right (by rw [Nat.cast_add_one])).clm_apply t.cv
    have cb (t : Test ι n) : ContDiffAt ℝ n (fun y => t.b • t.u y) t.x :=
      (contDiffAt_const (c := t.b)).smul (u.cd t)
    have hR : (fun t => pds w (R t) t.x) =O[⊤] (Test.A * Test.M) :=
      .of_norm_le fun t => (norm_pds_le_jnorm
        ((cf t).add (cb t)) hw).trans t.hR
    have comm : (fun t => pds w (F t) t.x - fderiv ℝ (pds w t.u) t.x (t.V t.x)) =O[⊤]
        (Test.A * Test.M) := by
      simp only [F, fderiv_apply_eq_sum_pd]
      let B i : X →L[ℝ] ℝ →L[ℝ] ℝ :=
        (ContinuousLinearMap.lsmul ℝ ℝ).comp (ContinuousLinearMap.proj i)
      rw [← Q.low (Test.A*Test.M) hw]
      exact u.comm (A := fun i t y => B i (t.V y)) Test.cu
        (fun i t => B i t.v) (fun i => by simpa only [map_sub] using v.clm (B i)) id _ hw
    refine (hR.sub comm).congr_left fun t => ?_
    unfold R val
    rw [pds_fun_add ((cf t).of_le (Nat.cast_le.mpr hw)) ((cb t).of_le (Nat.cast_le.mpr hw)),
      pds_fun_const_smul, smul_eq_mul]
    abel
  obtain ⟨C,hC,b⟩ := extract (IsBigO.fun_sum fun w hw => (h w hw).norm_left)
    (fun t => mul_nonneg ((jnorm_nonneg ..).trans t.hv) ((jnorm_nonneg ..).trans t.hu))
  refine ⟨C,hC,fun t w hw => ?_⟩
  exact (Finset.single_le_sum (f := fun w => ‖val w t‖)
    (fun _ _ => norm_nonneg _) (mem_words.mpr hw)).trans ((Real.le_norm_self _).trans (b t))

private lemma barrier_contact {K : Set E} {ρ f : E → ℝ} {m : ℝ} {x v : E} (b : ℝ)
    (enter : ∃ᶠ t : ℝ in 𝓝[>] 0, x - t • v ∈ K)
    (cr : DifferentiableAt ℝ ρ x) (cf : DifferentiableAt ℝ f x)
    (hi : ∀ y ∈ K, |f y| ≤ m * ρ y)
    (he : |f x| = m * ρ x) :
    m * (fderiv ℝ ρ x v + b * ρ x) ≤ |fderiv ℝ f x v + b * f x| := by
  obtain ⟨s,hs,eq⟩ : ∃ s : ℝ, |s| = 1 ∧ s * f x = m * ρ x := by
    rcases abs_cases (f x) with h | h
    · exact ⟨1, abs_one, by rw [one_mul, ← he, h.1]⟩
    · exact ⟨-1, by simp, by rw [neg_one_mul, ← he, h.1]⟩
  have sg (t : ℝ) : s*t ≤ |t| := by
    simpa only [abs_mul, hs, one_mul] using le_abs_self (s*t)
  have h : IsLocalMaxOn (fun y => s * f y - m * ρ y) K x :=
    (show IsMaxOn _ K x from fun y hy => by
      dsimp
      rw [eq, sub_self]
      exact sub_nonpos.mpr ((sg _).trans (hi y hy))).isLocalMaxOn
  have d := h.hasFDerivWithinAt_nonpos
    ((cf.hasFDerivAt.const_mul s).sub (cr.hasFDerivAt.const_mul m)).hasFDerivWithinAt
    (y := -v) (mem_posTangentConeAt_of_frequently_mem (by simpa [sub_eq_add_neg] using enter))
  simp only [map_neg, sub_apply, smul_apply, smul_eq_mul] at d
  rarith [d, sg (fderiv ℝ f x v + b * f x), eq * b]

omit [NormedSpace ℝ E] in
private lemma exists_contact {J : Type} [Finite J] [Nonempty J] {K : Set E}
    (k : IsCompact K) (ne : K.Nonempty) {ρ : E → ℝ} {f : J → E → ℝ}
    (cr : ContinuousOn ρ K) (pos : ∀ y ∈ K, 0 < ρ y) (cf : ∀ j, ContinuousOn (f j) K) :
    ∃ m x, x ∈ K ∧ (∀ y ∈ K, ∀ j, |f j y| ≤ m * ρ y) ∧
      ∃ j, |f j x| = m * ρ x := by
  choose x hx h using fun j => k.exists_isMaxOn ne
    ((cf j).abs.div cr fun y hy => (pos y hy).ne')
  let := Fintype.ofFinite J
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image
    (fun i => |f i (x i)| / ρ (x i)) Finset.univ_nonempty
  exact ⟨_, x j, hx j,
    fun y hy i => (div_le_iff₀ (pos y hy)).mp ((h i hy).trans (hj i (Finset.mem_univ _))),
    j, (div_mul_cancel₀ _ (pos _ (hx j)).ne').symm⟩

/-- Maximum principle for a transported family of jets. Checks are pointwise.
At each point, either we have the bound already (data case), or we have
a transport-reaction operator such that ρ provides a strict barrier.
The constant in the strictness margin accounts for commuting with derivatives.
A *constant* vector field needn't itself be bounded. -/
theorem max_principle (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    ∃ c ≥ 1, ∀ {J : Type} [Finite J] {K : Set (ι → ℝ)}
      {ρ : (ι → ℝ) → ℝ} {u : J → (ι → ℝ) → ℝ},
      IsCompact K → (∀ x ∈ K, 0 < ρ x) → (∀ x ∈ K, DifferentiableAt ℝ ρ x) →
      (∀ j x, x ∈ K → ContDiffAt ℝ (↑(n+1 : ℕ)) (u j) x) →
      (∀ j x, x ∈ K →
        jnorm n (u j) x ≤ ρ x ∨
        ∃ (V : (ι → ℝ) → ι → ℝ) (v : ι → ℝ) (b a : ℝ),
          ContDiffAt ℝ n V x ∧ 0 < a ∧
          (∃ᶠ t : ℝ in 𝓝[>] 0, x - t • V x ∈ K) ∧
          c * a * ρ x ≤ fderiv ℝ ρ x (V x) + b * ρ x ∧
          jnorm n (fun y => V y - v) x ≤ a ∧
          (∀ M, ρ x ≤ M → (∀ i, jnorm n (u i) x ≤ M) →
            jnorm n (fun y => fderiv ℝ (u j) y (V y) + b * u j y) x ≤ a * M)) →
      ∀ j x, x ∈ K → jnorm n (u j) x ≤ c * ρ x := by
  obtain ⟨C,hC,test⟩ := test_bound (ι := ι) n
  let D := (max 1 (Fintype.card ι : ℝ)) ^ n
  have hD : 1 ≤ D := one_le_pow₀ (le_max_left _ _)
  have d0 : 0 < D := zero_lt_one.trans_le hD
  refine ⟨(1+C)*D, one_le_mul_of_one_le_of_one_le (by rarith [hC]) hD, ?_⟩
  intro J _ K ρ u k pos cr cu h j₀ x₀ hx₀
  let R := J × (words ι n)
  let : Nonempty R := ⟨j₀, [], by simp⟩
  have cd (r : R) (x) (hx : x ∈ K) : DifferentiableAt ℝ (pds r.2.val (u r.1)) x :=
    ((cu r.1 x hx).pds (m := 1) _ (by
      rw [add_comm]
      exact_mod_cast Nat.succ_le_succ (mem_words.mp r.2.property))).differentiableAt one_ne_zero
  obtain ⟨m,x,hx,b,⟨j,w⟩,e⟩ := exists_contact k ⟨_,hx₀⟩
    (fun y hy => (cr y hy).continuousAt.continuousWithinAt) pos
    (fun r y hy => (cd r y hy).continuousAt.continuousWithinAt)
  have low i y hy := (cu i y hy).of_le (Nat.cast_le.mpr n.le_succ)
  have bu y (hy : y ∈ K) i : jnorm n (u i) y ≤ D * (m * ρ y) :=
    jnorm_le_of_pds (low i y hy) fun l hl => b y hy (i, ⟨l,mem_words.mpr hl⟩)
  by_cases hm : m ≤ 1
  · rarith [bu x₀ hx₀ j₀, hm * d0 * pos x₀ hx₀, hC * d0 * pos x₀ hx₀]
  have hp := pos x hx
  replace hm := lt_of_not_ge hm
  have m0 := zero_lt_one.trans hm
  exfalso
  have hw := mem_words.mp w.property
  rcases h j x hx with bot | ⟨V,v,r,a,cv,a0,enter,rho,vb,op⟩
  · have q := (norm_pds_le_jnorm (low j x hx) hw).trans bot
    rw [Real.norm_eq_abs, e] at q
    rarith [q, hm * hp]
  have t : ρ x ≤ D * (m * ρ x) := by rarith [hD * hp, hm * d0 * hp]
  have inf := barrier_contact r enter (cr x hx) (cd (j,w) x hx)
    (fun y hy => b y hy (j,w)) e
  have c : m * (fderiv ℝ ρ x (V x) + r * ρ x) ≤ C * (a * (D * (m * ρ x))) :=
    inf.trans (test ⟨x,u j,V,v,r,a,_,cu j x hx,cv,bu x hx j,vb,op _ t (bu x hx)⟩ _ hw)
  rarith [c, m0 * rho, m0 * d0 * a0 * hp]

end Transport

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Est
