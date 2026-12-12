import OAI.Geometry.Skein.SignedDisk.Generators.FrameTransition

/-!
Crossing words give braids realizing every permutation of an ordered boundary.
-/

/-! Reparametrize a rod along x. -/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

/-- Every x transverse. -/
def IsBraid (X : MovieMap.BasedTangle p q) := ∀ x, TransverseSlice X.field x

/-- Reparametrize along x. -/
def reparametrize (s : ConormalField Space) (f : ℝ → ℝ) : ConormalField Space := fun z =>
  s (f z.1, z.2) ∘L
    ((deriv f z.1 • ContinuousLinearMap.fst ℝ ℝ TransversePlane).prod
      (ContinuousLinearMap.snd ℝ ℝ TransversePlane))

lemma reparametrize_apply (s : ConormalField Space) (f : ℝ → ℝ) (x v w) :
    reparametrize s f (x, v) w = s (f x, v) (deriv f x * w.1, w.2) := rfl

section

variable {s : ConormalField Space} {f : ℝ → ℝ} {x : ℝ}

lemma reparametrize_restrict : restrict (reparametrize s f) x = restrict s (f x) := by
  funext v; apply ContinuousLinearMap.ext; intro w
  change s (f x, v) (deriv f x * 0, w) = _
  rw [mul_zero]; rfl

lemma reparametrize_cross (h : TransverseSlice s (f x)) :
    TransverseSlice (reparametrize s f) x := by
  intro v m; rw [reparametrize_restrict]
  exact h v (follow_support rfl m)

lemma reparametrize_holds {t} (h : IsProductAt s (f x) t) :
    IsProductAt (reparametrize s f) x t := by
  intro v; apply ContinuousLinearMap.ext; intro w
  rw [reparametrize_apply, h]; rfl

lemma reparametrize_rank (h : RegularField s) (l : deriv f x = 0 → TransverseSlice s (f x))
    {v} (m : (f x, v) ∈ MovieMap.support s) :
    Surjective (reparametrize s f (x, v)) := by
  by_cases e : deriv f x = 0
  · have t : Surjective (restrict (reparametrize s f) x v) := by
      rw [reparametrize_restrict]; exact l e _ m
    intro z; obtain ⟨w, rfl⟩ := t z
    exact ⟨(0, w), rfl⟩
  intro z; obtain ⟨⟨a, b⟩, rfl⟩ := h.rank m z
  exact ⟨(a / deriv f x, b), by rw [reparametrize_apply]; dsimp only; rw [mul_div_cancel₀ _ e]⟩

lemma mark_reparametrize (h : RegularField s) (l : deriv f x = 0 → TransverseSlice s (f x))
    {v} : (x, v) ∈ MovieMap.support (reparametrize s f) ↔ (f x, v) ∈ MovieMap.support s :=
  ⟨follow_support rfl, fun m => surj_ne (reparametrize_rank h l m)⟩

lemma reparametrize_scale (s : ConormalField Space) (a : Scale) :
    reparametrize s a.read = a.send s := by
  funext z; rcases z with ⟨x, v⟩; apply ContinuousLinearMap.ext; intro w
  rw [reparametrize_apply, a.send_apply, (a.inv.has x).hasDerivAt.deriv,
    Scale.D_apply, mul_one]; rfl

lemma reparametrize_congr {g} (e : f =ᶠ[𝓝 x] g) (v) :
    reparametrize s f (x, v) = reparametrize s g (x, v) := by
  apply ContinuousLinearMap.ext; intro w
  rw [reparametrize_apply, reparametrize_apply, e.deriv_eq, e.self_of_nhds]

lemma reparametrize_comp (s : ConormalField Space) {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    reparametrize s (f ∘ g) = reparametrize (reparametrize s f) g := by
  funext z; rcases z with ⟨x, v⟩; apply ContinuousLinearMap.ext; intro w
  rw [reparametrize_apply, reparametrize_apply, reparametrize_apply, deriv_comp x (hf _) (hg _), mul_assoc]; rfl

lemma reparametrize_id (s : ConormalField Space) : reparametrize s id = s := by
  funext z; rcases z with ⟨x, v⟩; apply ContinuousLinearMap.ext; intro w
  simp [reparametrize_apply]

lemma reparametrize_F {f : ℝ → ℝ} (d : Differentiable ℝ f) (z : Space) :
    HasFDerivAt (fun z : Space => (f z.1, z.2))
      ((deriv f z.1 • ContinuousLinearMap.fst ℝ ℝ TransversePlane).prod
        (ContinuousLinearMap.snd ℝ ℝ TransversePlane)) z := by
  have t := ((d z.1).hasDerivAt.hasFDerivAt.comp z
    (hasFDerivAt_id (𝕜 := ℝ) z).fst).prodMk (hasFDerivAt_id z).snd
  convert t using 1 <;> try rfl
  apply ContinuousLinearMap.ext; intro w
  exact Prod.ext (mul_comm _ _) rfl

end

lemma reparametrize_reg {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {s : J → ConormalField Space} (r : RegularFamily s)
    {f : J → ℝ → ℝ} (d : ContDiff ℝ ∞ (uncurry f))
    (l : ∀ j x, deriv (f j) x = 0 → TransverseSlice (s j) (f j x)) :
    RegularFamily (fun j => reparametrize (s j) (f j)) := by
  have dj (j) : Differentiable ℝ (f j) :=
    (d.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  exact r.etch (fun j z => (f j z.1, z.2)) _
    ((d.comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk contDiff_snd.snd)
    (fun j => reparametrize_F (dj j))
    (fun _ _ => rfl)
    (fun j z => reparametrize_rank (r.point j) (l j z.1))

lemma reparametrize_curve (X : MovieMap.BasedTangle p q)
    {f : ℝ → ℝ → ℝ} (d : ContDiff ℝ ∞ (uncurry f))
    (l : ∀ j x, deriv (f j) x = 0 → TransverseSlice X.field (f j x))
    {p' q'} (e : ∀ b, ∀ᶠ x in endFilter b, ∀ j,
      IsProductAt (reparametrize X.field (f j)) x (taper p' q' b)) :
    ∃ Y : ℝ → MovieMap.BasedTangle p' q', BasedTangle.curve Y ∧
      ∀ j, (Y j).field = reparametrize X.field (f j) :=

  fold_rod (reparametrize_reg X.toTangle.regularFamily d l)
    (fun j z m => show (f j z.1, z.2).2 ∈ openDisk from X.inDisk (show (f j z.1, z.2) ∈ _ from follow_support rfl m)) e

lemma reparametrize_rod (X : MovieMap.BasedTangle p q)
    {f : ℝ → ℝ} (d : ContDiff ℝ ∞ f)
    (l : ∀ x, deriv f x = 0 → TransverseSlice X.field (f x))
    {p' q'} (e : ∀ b, ∀ᶠ x in endFilter b,
      IsProductAt (reparametrize X.field f) x (taper p' q' b)) :
    ∃ Y : MovieMap.BasedTangle p' q', Y.field = reparametrize X.field f :=
  let ⟨Y, _, h⟩ := reparametrize_curve X (f := fun _ => f)
    (d.comp contDiff_snd) (fun _ => l)
    (p' := p') (q' := q') (fun b => (e b).mono fun _ r _ => r)
  ⟨Y 0, h 0⟩

private lemma exists_reverseTangle (X : MovieMap.BasedTangle p q) :
    ∃ Y : MovieMap.BasedTangle q p, Y.field = reparametrize X.field (fun x => -x) := by
  refine reparametrize_rod X contDiff_id.neg ?_ ?_
  · intro x h; simp at h
  intro b
  obtain ⟨d, l, r⟩ := eventually_orderedSlices.mp (taper_rod X (!b))
  refine eventually_orderedSlices.mpr ⟨d, l, fun x m => reparametrize_holds ?_⟩
  rw [show taper q p b = taper p q (!b) by cases b <;> rfl]
  exact r (-x) (by cases b <;> simpa [endpt] using m)

def reverseTangle (X : MovieMap.BasedTangle p q) : MovieMap.BasedTangle q p :=
  (exists_reverseTangle X).choose

lemma reverseTangle_s (X : MovieMap.BasedTangle p q) :
    (reverseTangle X).field = reparametrize X.field (fun x => -x) :=
  (exists_reverseTangle X).choose_spec

lemma reverseTangle_reverseTangle (X : MovieMap.BasedTangle p q) :
    reverseTangle (reverseTangle X) = X := by
  apply BasedTangle.ext
  rw [reverseTangle_s, reverseTangle_s,
    ← reparametrize_comp _ (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def] using reparametrize_id X.field

lemma IsBraid.returning {X : MovieMap.BasedTangle p q} (h : Generators.IsBraid X) :
    Generators.IsBraid (reverseTangle X) := by
  intro x; rw [reverseTangle_s]
  exact reparametrize_cross (h _)

lemma on_ray {s : ℝ → Prop} {b} (e : ∀ᶠ x in endFilter b, s x)
    (x : ℝ) (h : 1 ≤ endpt b * x) : s x :=
  let ⟨_, l, r⟩ := eventually_orderedSlices.mp e
  r x (l.trans_le h)

namespace Backtrack

def braidIntervals : AdjacentIntervals :=
  ⟨Subinterval.span (-3/4) (-1/2) (by norm_num) (by norm_num) (by norm_num),
    Subinterval.span (1/2) (3/4) (by norm_num) (by norm_num) (by norm_num),
    by unfold Subinterval.span; dsimp only; rw [Scale.lo_span,Scale.hi_span]; norm_num⟩

def left := braidIntervals.left.read

def right (x : ℝ) := -braidIntervals.right.read x

lemma left_eq : Backtrack.left = fun x => 8*x + 5 := by
  funext x; unfold Backtrack.left braidIntervals Subinterval.span Scale.read Scale.inv Scale.span Scale.atX
  dsimp only; ring

lemma right_eq : Backtrack.right = fun x => -8*x + 5 := by
  funext x; unfold Backtrack.right braidIntervals Subinterval.span Scale.read Scale.inv Scale.span Scale.atX
  dsimp only; ring

def retraceParam (x : ℝ) := mix (Backtrack.left x) (Backtrack.right x) x

lemma retraceParam_cd : ContDiff ℝ ∞ retraceParam := by
  unfold retraceParam; rw [left_eq, right_eq]; exact smooth_mix (by fun_prop) (by fun_prop) contDiff_id

lemma retraceParam_left {x} (l : x < -1/2) : retraceParam x = Backtrack.left x := by
  have w : weight x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [retraceParam, mix, w]

lemma retraceParam_right {x} (l : 1/2 < x) : retraceParam x = Backtrack.right x := by
  have w : weight x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp [retraceParam, mix, w]

lemma retraceParam_low (b) : ∀ᶠ x in endFilter b, retraceParam x ≤ -1 := by
  refine eventually_orderedSlices.mpr ⟨3/4, by norm_num, fun x h => ?_⟩
  cases b
  · change 3/4 < -1*x at h
    rw [retraceParam_left (by linarith), left_eq]; linarith
  · change 3/4 < 1*x at h
    rw [retraceParam_right (by linarith), right_eq]; linarith

lemma stack (X : MovieMap.BasedTangle p q) :
    (X.stack (reverseTangle X) braidIntervals).field = reparametrize X.field retraceParam := by
  have mate := tangle_mate X.toTangle (reverseTangle X).toTangle
    (X.rhs.trans (reverseTangle X).lhs.symm)
  change braidIntervals.join X.field _ = _
  funext z; rcases z with ⟨x, v⟩
  have eq : braidIntervals.right.lo = 1/2 := by unfold braidIntervals Subinterval.span; dsimp only; rw [Scale.lo_span]
  rcases le_or_gt x (1/2) with l|l
  · rw [mate.left (show x ≤ braidIntervals.right.lo from l.trans_eq eq.symm),
      ← reparametrize_scale]
    change reparametrize X.field Backtrack.left (x, v) = _
    by_cases k : x < -1/2
    · exact (reparametrize_congr ((gt_mem_nhds k).mono fun _ => retraceParam_left) v).symm

    have a : 1 ≤ Backtrack.left x := by rw [left_eq]; linarith
    have b : 1 ≤ retraceParam x :=
      (le_min a (show 1 ≤ Backtrack.right x by rw [right_eq]; linarith)).trans (mix_min ..)
    have g (f : ℝ → ℝ) (m : 1 ≤ f x) :
        IsProductAt (reparametrize X.field f) x q.ends.field :=
      reparametrize_holds (on_ray (taper_rod X true) _ (by simpa [endpt] using m))
    exact (g _ a v).trans (g _ b v).symm
  · rw [mate.right (show braidIntervals.left.hi ≤ x from braidIntervals.gap.trans
        ((show braidIntervals.right.lo = _ from eq).le.trans l.le)),
      ← reparametrize_scale, reverseTangle_s, ← reparametrize_comp _ (by fun_prop) (by
        unfold Scale.read Scale.atX; fun_prop)]
    exact (reparametrize_congr ((lt_mem_nhds l).mono fun _ => retraceParam_right) v).symm

end Backtrack

open Backtrack in
lemma IsBraid.right {X : MovieMap.BasedTangle p q} (h : Generators.IsBraid X) :
    Isotopic (X.stack (reverseTangle X) .mid) p.strand := by
  let f (j x : ℝ) := mix (retraceParam x) (-1) j
  have d : ContDiff ℝ ∞ (uncurry f) :=
    smooth_mix (retraceParam_cd.comp contDiff_snd) contDiff_const contDiff_fst
  have e (b) :
      ∀ᶠ x in endFilter b, ∀ j, IsProductAt (reparametrize X.field (f j)) x (taper p p b) := by
    filter_upwards [retraceParam_low b] with x l j
    have w : f j x ≤ -1 :=
      (mix_mono l le_rfl j).trans_eq (mix_self _ _)
    rw [show taper p p b = p.ends.field by cases b <;> rfl]
    exact reparametrize_holds (on_ray (taper_rod X false) _ (by change 1 ≤ -1 * _; linarith))
  obtain ⟨Y, c, m⟩ := reparametrize_curve X d (fun _ _ _ => h _) e
  refine (Isotopic.adjacentIntervals X (reverseTangle X) .mid braidIntervals).trans ?_
  have a : Y (-1) = X.stack (reverseTangle X) braidIntervals := by
    apply BasedTangle.ext
    rw [m, show f (-1) = retraceParam from funext fun _ => mix_left .., Backtrack.stack]
  have b : Y 1 = p.strand := by
    apply BasedTangle.ext
    rw [m, show f 1 = fun _ => -1 from funext fun _ => mix_right ..]
    funext z
    exact reparametrize_holds (f := fun _ => -1) (x := z.1)
      (orderedSlices_here (taper_rod X false)) z.2
  rw [← a, ← b]
  exact Isotopic.curve c _ _

lemma IsBraid.left {X : MovieMap.BasedTangle p q} (h : Generators.IsBraid X) :
    Isotopic ((reverseTangle X).stack X .mid) q.strand := by
  simpa only [reverseTangle_reverseTangle] using h.returning.right

end

end OAI.Geometry.Skein.SignedDisk.Generators

/-! Sharp pure crossing words give braids. Braids for all row permutations. -/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

def BraidWord : {A B : OrientedBoundary} → Word A B → Prop
  | _, _, .nil _ => True
  | _, _, .cons s x => ¬NoncrossingStep s ∧ BraidWord x

lemma braidWord_cat (x : Word A B) (y : Word B C) :
    BraidWord (x.cat y) ↔ BraidWord x ∧ BraidWord y := by
  induction x with
  | nil => simp [Word.cat,BraidWord]
  | cons _ _ ih => rw [Word.cat,BraidWord,BraidWord,ih y,and_assoc]

lemma crosses_of_reg {X : Tangle A B} {t} (r : X.leaf.transverse t) :
    TransverseSlice X.field t := by
  intro v m
  refine frameEnd_surj.mp ?_
  rw [ContinuousLinearMap.det, det_plane]
  exact r v m

lemma crosses_clear {X : Tangle A B} {t} (h : RegularFiber X.leaf.curve t) :
    TransverseSlice X.field t :=
  crosses_of_reg (regularFiber_params h).1

lemma isBraid_atom {A' B' : OrientedBoundary} {X : Tangle A B}
    {l c r} {f : SingularFiber X.leaf.curve l c r A' B'}
    {s} (o : RealizesStep s f) (h : ¬NoncrossingStep s) (k : X.Sharp) :
    ∀ t ∈ Icc l r, TransverseSlice X.field t := by
  intro t m
  by_cases d : RegularFiber X.leaf.curve t
  · exact crosses_clear d
  obtain rfl := f.unique_singular m d
  apply crosses_of_reg

  intro v mv e
  have clean := ((k _).fold v mv e).2.2.2
  cases s with
  | cup => exact h trivial
  | cap => exact h trivial
  | cross i =>
    change CrossingLimits i _ _ _ at o
    have a := clean (f.left.limit_mem _) (f.left.limit_mem _) o.eq_y
    have n := congrArg Fin.val (o.inj a)
    change i.val = i.val + 1 at n; omega

lemma crosses_braidWord {X : Tangle A B} (k : X.Sharp)
    {l r g m} {A' B'} {x : Word A' B'}
    (read : ReadsStates X.leaf.curve g l r x m)
    (h : BraidWord x) :
    ∀ t ∈ Icc l r, TransverseSlice X.field t := by
  induction read with
  | box a =>
    cases a with
    | regularStrip f => exact fun t u => crosses_clear ⟨_, _, f.sorted_on_Icc u⟩
    | box _ o => exact isBraid_atom o h.1 k
  | chain a b u v =>
    obtain ⟨p, q⟩ := (braidWord_cat ..).mp h
    rintro t ⟨l, r⟩
    apply Or.elim (le_total t _)
    · exact fun m => u p t ⟨l, m⟩
    · exact fun m => v q t ⟨m, r⟩

lemma isBraid_braidWord {X : MovieMap.BasedTangle p q} {x}
    (n : ReadsWord X.toTangle x) (h : BraidWord x) :
    Generators.IsBraid X := by
  intro t
  rcases le_total t (-1) with l|l

  · exact (on_ray (taper_rod X false) t (by change 1 ≤ -1*t; linarith)).transverseSlice X.toTangle.regularFamily
  rcases le_total 1 t with r|r
  · exact (on_ray (taper_rod X true) t (by change 1 ≤ 1*t; linarith)).transverseSlice X.toTangle.regularFamily
  exact crosses_braidWord n.sharp n.reads h t ⟨l, r⟩

lemma realize_isBraid (s : OrderedEnds A) (t : OrderedEnds B)
    (x : Word A B) (h : BraidWord x) :
    ∃ X : Generators.BasedTangle s t, ReadsWord X.toTangle x ∧ Generators.IsBraid X :=
  (realize s t x).imp fun _ n => ⟨n, isBraid_braidWord n h⟩

/-- Fiber cardinality from gauge height. -/
lemma fiber_size (n) (f : Fin n → Bool) (b) :
    (if b = true then (1 : ℤ) else -1) * (ResolutionCube.rowModel.degree ⟨n, f⟩).charge =
      2 * Fintype.card {i // f i = b} - (n : ℤ) := by
  change _ * charge (SignedDisk.boundaryList ⟨n, f⟩) = _
  rw [charge, SignedDisk.boundaryList, List.map_ofFn, List.sum_ofFn, Finset.mul_sum,
      Fintype.card_subtype]
  have eq (i) : (if b = true then (1 : ℤ) else -1) * (SignedPoint.single (f i)).charge =
      (if f i = b then (2 : ℤ) else 0) - 1 := by
    cases b <;> cases f i <;> norm_num [SignedPoint.charge]
  change ∑ i, _ * (SignedPoint.single (f i)).charge = _
  simp_rw [eq]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  simp; ring

lemma swap_word (n) (P : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    ∃ w : Word ⟨n, x⟩ ⟨n, x ∘ P⟩, BraidWord w := by
  match n with
  | 0 =>
    rw [show x ∘ P = x from Subsingleton.elim ..]; exact ⟨.nil _, trivial⟩
  | 1 =>
    rw [show x ∘ P = x from funext fun _ => congrArg x (Subsingleton.elim ..)]
    exact ⟨.nil _, trivial⟩

  | n + 2 =>
    have m : P ∈ Submonoid.closure
        (range fun i : Fin (n+1) => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction m using Submonoid.closure_induction generalizing x with
    | one => exact ⟨.nil _,trivial⟩
    | mem P m =>
      obtain ⟨i, rfl⟩ := m
      exact ⟨singletonWord (.cross i true x _ rfl),
        show ¬ False ∧ True from ⟨id, trivial⟩⟩
    | mul P Q _ _ u v =>
      obtain ⟨w, k⟩ := u x
      obtain ⟨z, l⟩ := v (x ∘ P)
      exact ⟨w.cat z, (braidWord_cat ..).mpr ⟨k, l⟩⟩

lemma exists_braidWord_of_degree_eq (e : ResolutionCube.rowModel.degree A = ResolutionCube.rowModel.degree B) :
    ∃ w : Word A B, BraidWord w := by
  have eq : A.n = B.n := by rw [← boundary_size,← boundary_size B,e]
  rcases A with ⟨n, x⟩
  rcases B with ⟨m, y⟩
  change n = m at eq; subst m
  have f (b) : Fintype.card {i // y i = b} = Fintype.card {i // x i = b} := by
    have h := fiber_size _ x b
    rw [e, fiber_size] at h; omega
  let P := Equiv.ofFiberEquiv fun b => Fintype.equivOfCardEq (f b)
  have : x ∘ P = y := funext (Equiv.ofFiberEquiv_map _)
  rw [← this]
  exact swap_word n P x

lemma exists_braid_of_degree_eq (e : ResolutionCube.rowModel.degree p.boundary =
      ResolutionCube.rowModel.degree q.boundary) :
    ∃ X : MovieMap.BasedTangle p q, Generators.IsBraid X := by
  obtain ⟨x, h⟩ := exists_braidWord_of_degree_eq e
  obtain ⟨X, _, b⟩ := realize_isBraid (p.orderedEnds rfl) (q.orderedEnds rfl) x h
  exact ⟨X, b⟩

end

end OAI.Geometry.Skein.SignedDisk.Generators
