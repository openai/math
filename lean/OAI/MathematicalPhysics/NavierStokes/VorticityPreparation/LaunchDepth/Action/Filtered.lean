module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Laws
public import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Joint

/-!
# Filtered calculus

There are two versions of equality below degree `n`:

* equality of two schedules, through degree `n-1`, on all inputs
  and coordinates;
* goodness of a schedule through degree `n-1`: equality with identity
  on planar inputs in the bad coordinates.

In both settings we prove additivity of degree-`n` discrepancies
under composition (assuming patching, in the goodness setting):
`Cut.diff_append`. In particular through-degree equality is also
preserved. The `Lens` abstraction lets us treat them together.

Finally we show through-degree equality in the first sense is compatible
with concatenations along internal lists of polynomial length. Discrepancies
sum. We don't induct on schedule length; we telescope using NI.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth.Action

open Analysis.AsymptoticField

variable [Scale] {α X I : Type}
variable {a : Excursion.Action α X I} {w w' v v' : Excursion.Schedule α} {n m : ℕ}
variable {x y z : X} {i : I}

/-- Specifies the tests: which inputs? which coordinates? -/
structure Lens (a : Excursion.Action α X I) where
  law : a.Laws
  planar : X → Prop
  bad : I → Prop
  patch : a.Patches planar bad

structure Lens.Test (L : Lens a) where
  x : X
  i : I
  dom : a.dom x
  planar : L.planar x
  bad : L.bad i

def Lens.Restricted (L : Lens a) : Prop :=
  ¬ ((∀ x, L.planar x) ∧ ∀ i, L.bad i)

/-- The allowed comparisons: between any two schedules, unless we're
using restricted tests, in which case second schedule must be nil. -/
structure Lens.Pair (L : Lens a) (w w' : Excursion.Schedule α) : Prop where
  left : a.Fits w
  right : a.Fits w'
  nil : L.Restricted → w' = Hyper.nil

namespace Lens

variable {L : Lens a}

def Test.val (t : L.Test) (n : ℕ) (w : Excursion.Schedule α) := a.coeff w t.x t.i n

def Test.diff (t : L.Test) (n : ℕ) (w w' : Excursion.Schedule α) :=
  t.val n w - t.val n w'

/-- Agreement below degree `n`. -/
structure Cut (L : Lens a) (n : ℕ) (w w' : Excursion.Schedule α) : Prop extends L.Pair w w' where
  eq (t : L.Test) (k : ℕ) : k < n → t.diff k w w' = 0

end Lens

/-! ## Discrepancy additivity -/

namespace Laws

variable {u : 𝓡} {r : ℝ}

theorem ni_coeff (l : a.Laws) (hx : a.dom x) (i n) :
    NearlyInternalOn (fun w => a.coeff w x i n) {w | a.Fits w} :=
  BDisc.ni_dcoeff (fun _ hw => Laws.disc l hw hx i) (fun _ hu => l.ni hu hx i) n

theorem zero_coeff (l : a.Laws) (hw : a.Fits w) (hx : a.dom x) (i) :
    a.coeff w x i 0 = a.obs i x := l.zero hw hx i

theorem same_coeff (s : a.Same w v) (hx : a.dom x) (i n) :
    a.coeff w x i n = a.coeff v x i n :=
  dcoeff_congr (fun _ hu => s hu hx i) n

theorem nil_coeff (l : a.Laws) (hx : a.dom x) (i) (hn : 0 < n) :
    a.coeff Hyper.nil x i n = 0 := by
  rw [Excursion.Action.coeff, dcoeff_congr
    (fun _ hu => l.nil hu hx i), dcoeff_const, ite_eq_right hn.ne']

theorem dil_coeff (l : a.Laws) (hw : a.Fits w) (hx : a.dom x)
    {d : Hyper ℝ} (hp : 0 < d) (hd : d.Slow) (i n) :
    a.coeff (w.dil d) x i n = d.col ^ n * a.coeff w x i n :=
  (dcoeff_congr (fun _ hu => l.dil hw hu hx hp hd i) n).trans
    (dcoeff_scale_any (fun u => a.obs i (a.sig w u x)) d.col n)

private theorem step (l : a.Laws) (hw : a.Fits w) (hx : a.dom x) (hu : ‖u‖ < 1) :
    a.Near (a.sig w u x) x ‖u‖ := by
  intro i
  simpa [l.zero hw hx i] using (Laws.disc l hw hx i).norm_sub_le hu (y := 0) (by simp)

private theorem small (l : a.Laws) (hw : a.Fits w)
    (hx : a.dom x) (hy : a.dom y) (h : a.Near x y r) (i) :
    BDisc (fun u => a.obs i (a.sig w u x) - a.obs i (a.sig w u y)) r :=
  ⟨((Laws.disc l hw hx i).sub (Laws.disc l hw hy i)).tate, fun hu => l.lip hw hu hx hy h i⟩

end Laws

namespace Lens

variable {L : Lens a} {u : 𝓡}

private theorem Cut.vary (cv : L.Cut n v v') (t : L.Test)
    (hz : a.dom z) (pz : L.planar z)
    (near : a.Near z t.x ‖u‖) (hu : ‖u‖ < 1) :
    ‖(a.obs t.i (a.sig v u z) - a.obs t.i (a.sig v u t.x)) -
      (a.obs t.i (a.sig v' u z) - a.obs t.i (a.sig v' u t.x))‖ ≤ ‖u‖ ^ (n + 1) := by
  rw [pow_succ]
  apply (Laws.small L.law cv.left hz t.dom near t.i).norm_sub_le_of_dcoeff_eq
    (Laws.small L.law cv.right hz t.dom near t.i) _ hu
  intro k hk
  rw [(Laws.disc L.law cv.left hz t.i).dcoeff_sub (Laws.disc L.law cv.left t.dom _),
      (Laws.disc L.law cv.right hz t.i).dcoeff_sub (Laws.disc L.law cv.right t.dom _)]
  exact congrArg₂ (· - ·)
    (sub_eq_zero.mp (cv.eq ⟨_, _, hz, pz, t.bad⟩ k hk))
    (sub_eq_zero.mp (cv.eq t k hk))

private theorem Pair.snap (hw : L.Pair w w') (t : L.Test) (hu : ‖u‖ < 1) :
    ∃ z, a.dom z ∧ L.planar z ∧
      (∀ i, L.bad i → a.obs i z = a.obs i (a.sig w' u t.x)) ∧
      (∀ i, ¬L.bad i → a.obs i z = a.obs i (a.sig w u t.x)) := by
  by_cases h : L.Restricted
  · rw [hw.nil h]
    obtain ⟨z, hz, pz, e, f⟩ := L.patch t.dom t.planar (Laws.maps L.law hw.left hu t.dom)
    exact ⟨z, hz, pz, fun i hi => (e i hi).trans (L.law.nil hu t.dom i).symm, f⟩
  exact L.patch (Laws.maps L.law hw.right hu t.dom)
    ((not_not.mp h).1 _) (Laws.maps L.law hw.left hu t.dom)

private def Test.trace (t : L.Test) (w w' : Excursion.Schedule α) (u : 𝓡) :=
  a.obs t.i (a.sig w u t.x) - a.obs t.i (a.sig w' u t.x)

private theorem step_bound (cw : L.Cut n w w') (cv : L.Cut n v v')
    (t : L.Test) (hu : ‖u‖ < 1) :
    ‖t.trace (w ++ v) (w' ++ v') u - (t.trace w w' u + t.trace v v' u)‖ ≤
      ‖u‖ ^ (n + 1) := by
  let y := a.sig w u t.x
  let y' := a.sig w' u t.x
  have hy : a.dom y := Laws.maps L.law cw.left hu t.dom
  have hy' : a.dom y' := Laws.maps L.law cw.right hu t.dom
  obtain ⟨z, hz, pz, e, f⟩ := cw.snap t hu
  have nz : a.Near z t.x ‖u‖ := by
    intro i
    by_cases s : L.bad i
    · rw [e i s]
      exact Laws.step L.law cw.right t.dom hu i
    rw [f i s]
    exact Laws.step L.law cw.left t.dom hu i
  have ny : a.Near y z (‖u‖ ^ n) := by
    intro i
    by_cases s : L.bad i
    · rw [e i s]
      simpa only [mul_one] using
        (Laws.disc L.law cw.left t.dom i).norm_sub_le_of_dcoeff_eq
          (Laws.disc L.law cw.right t.dom i)
          (fun k hk => sub_eq_zero.mp (cw.eq ⟨_, _, t.dom, t.planar, s⟩ k hk)) hu
    rw [f i s, show a.sig w u t.x = y from rfl, sub_self, norm_zero]
    positivity
  -- Having replaced y by z at cost O(|u|^n), pay only O(|u|^(n+1))
  -- in the displacement by v.
  have gain := (Laws.small L.law cv.left hy hz ny t.i).norm_sub_le hu (y := 0) (by simp)
  rw [L.law.zero cv.left hy t.i, L.law.zero cv.left hz t.i, sub_zero, ← pow_succ'] at gain
  have rep : a.obs t.i (a.sig v' u (a.sig w' u t.x)) = a.obs t.i (a.sig v' u z) := by
    by_cases h : L.Restricted
    · rw [cv.nil h, L.law.nil hu hy' t.i, L.law.nil hu hz t.i, e _ t.bad]
    exact Laws.agrees L.law cv.right hu hy' hz
      (fun i => (e i ((not_not.mp h).2 i)).symm) t.i
  -- v' can use z in place of y' at zero cost for this test;
  -- varying the input from t.x to z doesn't affect the v vs v'
  -- discrepancy at leading order.
  have sum := (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le gain (cv.vary t hz pz nz hu))
  unfold Test.trace
  rw [L.law.append cw.left cv.left hu t.dom t.i, L.law.append cw.right cv.right hu t.dom t.i,
      rep, ← e _ t.bad]
  refine le_trans (le_of_eq (congrArg norm ?_)) sum
  unfold y
  abel

private theorem Pair.disc (hw : L.Pair w w') (t : L.Test) :
    BDisc (t.trace w w') 1 := by
  simpa only [max_self] using!
    (Laws.disc L.law hw.left t.dom t.i).sub (Laws.disc L.law hw.right t.dom t.i)

private theorem Pair.trace (hw : L.Pair w w') (t : L.Test) (n : ℕ) :
    dcoeff (t.trace w w') n = t.diff n w w' :=
  (Laws.disc L.law hw.left t.dom t.i).dcoeff_sub (Laws.disc L.law hw.right t.dom t.i) n

theorem Pair.append (hw : L.Pair w w') (hv : L.Pair v v') :
    L.Pair (w ++ v) (w' ++ v') :=
  ⟨ScheduleFits.append hw.left hv.left, ScheduleFits.append hw.right hv.right,
   fun h => by rw [hw.nil h, hv.nil h, Hyper.nil_append]⟩

theorem Cut.diff_append (cw : L.Cut n w w') (cv : L.Cut n v v') (t : L.Test) :
    t.diff n (w ++ v) (w' ++ v') = t.diff n w w' + t.diff n v v' := by
  have p := cw.toPair.append cv.toPair
  rw [← p.trace, ← cw.trace, ← cv.trace,
      ← (cw.disc t).dcoeff_add (cv.disc t)]
  refine (p.disc t).dcoeff_eq_of_le (C := 1) ((cw.disc t).add (cv.disc t)) ?_ n
    (Nat.lt_succ_self _)
  intro u hu
  rw [mul_one]
  exact step_bound cw cv t hu

/-! ## Operations on cuts -/

theorem Cut.mono (cw : L.Cut n w w') (h : m ≤ n) : L.Cut m w w' :=
  ⟨cw.toPair, fun t k hk => cw.eq t k (hk.trans_le h)⟩

theorem Cut.succ (cw : L.Cut n w w') (h : ∀ t : L.Test, t.diff n w w' = 0) :
    L.Cut (n + 1) w w' := by
  refine ⟨cw.toPair, fun t k hk => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with h' | rfl
  · exact cw.eq t k h'
  exact h t

theorem Pair.diff_zero (hw : L.Pair w w') (t : L.Test) : t.diff 0 w w' = 0 := by
  simp [Test.diff, Test.val, Laws.zero_coeff L.law hw.left t.dom,
    Laws.zero_coeff L.law hw.right t.dom]

theorem Pair.cut_one (hw : L.Pair w w') : L.Cut 1 w w' :=
  ⟨hw, fun t k hk => by rw [show k = 0 from by omega]; exact hw.diff_zero _⟩

theorem Cut.append (cw : L.Cut n w w') (cv : L.Cut n v v') :
    L.Cut n (w ++ v) (w' ++ v') :=
  ⟨cw.toPair.append cv.toPair, fun t k hk => by
    rw [(cw.mono hk.le).diff_append (cv.mono hk.le), cw.eq t k hk, cv.eq t k hk, zero_add]⟩

theorem Pair.back (hw : L.Pair w w') : L.Pair w.back w'.back :=
  ⟨ScheduleFits.back hw.left, ScheduleFits.back hw.right, fun h => by rw [hw.nil h]; simp⟩

theorem Test.diff_same (t : L.Test) (s : a.Same w w') (n) : t.diff n w w' = 0 :=
  sub_eq_zero.mpr (Laws.same_coeff s t.dom t.i n)

private theorem back_step (cw : L.Cut n w w') (cb : L.Cut n w.back w'.back)
    (t : L.Test) : t.diff n w.back w'.back = -t.diff n w w' := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← cw.diff_append cb]
  exact t.diff_same (Same.trans (Laws.same_cancel L.law cw.left)
    (Same.symm (Laws.same_cancel L.law cw.right))) _

theorem Cut.back (cw : L.Cut n w w') : L.Cut n w.back w'.back := by
  induction n with
  | zero => exact cw.toPair.back.cut_one.mono (by omega)
  | succ n ih =>
    have p := cw.mono (Nat.le_succ _)
    exact (ih p).succ fun t => by rw [back_step p (ih p), cw.eq _ _ (by omega), neg_zero]

theorem Cut.diff_back (cw : L.Cut n w w') (t : L.Test) :
    t.diff n w.back w'.back = -t.diff n w w' :=
  back_step cw cw.back t

variable {d : Hyper ℝ}

theorem Pair.dil (hw : L.Pair w w') (hd : d.Slow) : L.Pair (w.dil d) (w'.dil d) :=
  ⟨ScheduleFits.dil hw.left hd, ScheduleFits.dil hw.right hd,
    fun h => by rw [hw.nil h, Asymptotic.Hyper.dil_nil]⟩

theorem Pair.diff_dil (hw : L.Pair w w') (hp : 0 < d) (hd : d.Slow) (t : L.Test) (n) :
    t.diff n (w.dil d) (w'.dil d) = d.col ^ n * t.diff n w w' := by
  unfold Test.diff Test.val
  rw [Laws.dil_coeff L.law hw.left t.dom hp hd, Laws.dil_coeff L.law hw.right t.dom hp hd, mul_sub]

theorem Cut.dil (cw : L.Cut n w w') (hp : 0 < d) (hd : d.Slow) :
    L.Cut n (w.dil d) (w'.dil d) :=
  ⟨cw.toPair.dil hd, fun t k hk => by rw [cw.diff_dil hp hd, cw.eq _ _ hk, mul_zero]⟩

theorem Test.ni (t : L.Test) (n) : NearlyInternalOn (t.val n) {w | a.Fits w} :=
  Laws.ni_coeff L.law t.dom t.i n

theorem Test.diff_nil (t : L.Test) (w : Excursion.Schedule α) (hn : 0 < n) :
    t.diff n w Hyper.nil = a.coeff w t.x t.i n := by
  rw [diff, val, val, Laws.nil_coeff L.law t.dom _ hn, sub_zero]

theorem one (L : Lens a) (hw : a.Fits w) : L.Pair w Hyper.nil :=
  ⟨hw, ScheduleFits.nil, fun _ => rfl⟩

theorem Cut.append0 (cw : L.Cut n w Hyper.nil) (cv : L.Cut n v Hyper.nil) :
    L.Cut n (w ++ v) Hyper.nil := by simpa using cw.append cv

theorem Cut.back0 (cw : L.Cut n w Hyper.nil) : L.Cut n w.back Hyper.nil := by
  simpa using cw.back

theorem Cut.diff_append0 (cw : L.Cut n w Hyper.nil) (cv : L.Cut n v Hyper.nil)
    (t : L.Test) :
    t.diff n (w ++ v) Hyper.nil = t.diff n w Hyper.nil + t.diff n v Hyper.nil := by
  simpa using cw.diff_append cv t

theorem Cut.diff_back0 (cw : L.Cut n w Hyper.nil) (t : L.Test) :
    t.diff n w.back Hyper.nil = - t.diff n w Hyper.nil := by
  simpa using cw.diff_back t

theorem Cut.same_left (cw : L.Cut n w w') (hv : a.Fits v) (s : a.Same v w) :
    L.Cut n v w' :=
  ⟨⟨hv, cw.right, cw.nil⟩, fun t k hk =>
    sub_eq_zero.mpr ((sub_eq_zero.mp (t.diff_same s k)).trans
      (sub_eq_zero.mp (cw.eq t k hk)))⟩

theorem good (h : ∀ n, L.Cut n w Hyper.nil) : a.Good L.planar L.bad w := by
  intro u hu x hx p i b
  have hw := (h 0).left
  refine Eq.trans ?_ (L.law.nil hu hx i)
  exact (Laws.disc L.law hw hx i).eq_of_dcoeff_eq (Laws.disc L.law ScheduleFits.nil hx i)
    (fun n => sub_eq_zero.mp ((h (n + 1)).eq ⟨_, _, hx, p, b⟩ n (by omega))) hu

end Lens

/-! ## Full lens -/

namespace Laws

def full (l : a.Laws) : Lens a :=
  ⟨l, fun _ => True, fun _ => True,
    fun x _ hx _ _ => ⟨x, hx, trivial, fun _ _ => rfl, fun _ h => absurd trivial h⟩⟩

variable (l : a.Laws)

def test (hx : a.dom x) (i : I) : (Laws.full l).Test := ⟨x, i, hx, trivial, trivial⟩

theorem pair (hw : a.Fits w) (hw' : a.Fits w') : (Laws.full l).Pair w w' :=
  ⟨hw, hw', fun h => (h ⟨fun _ => trivial, fun _ => trivial⟩).elim⟩

theorem refl (hw : a.Fits w) (n) : (Laws.full l).Cut n w w :=
  ⟨Laws.pair l hw hw, fun _ _ _ => sub_self _⟩

theorem same (h : ∀ n, (Laws.full l).Cut n w w') : a.Same w w' := by
  intro u hu x hx i
  exact (Laws.disc l (h 0).left hx i).eq_of_dcoeff_eq (Laws.disc l (h 0).right hx i)
    (fun n => sub_eq_zero.mp ((h (n + 1)).eq (Laws.test l hx i) n (by omega))) hu

end Laws

namespace Lens

variable {l : a.Laws}

theorem Cut.symm (cw : (Laws.full l).Cut n w w') : (Laws.full l).Cut n w' w :=
  ⟨Laws.pair l cw.right cw.left,
    fun t k hk => sub_eq_zero.mpr (sub_eq_zero.mp (cw.eq t k hk)).symm⟩

theorem Cut.trans (cw : (Laws.full l).Cut n w w') (cv : (Laws.full l).Cut n w' v) :
    (Laws.full l).Cut n w v :=
  ⟨Laws.pair l cw.left cv.right, fun t k hk =>
    sub_eq_zero.mpr ((sub_eq_zero.mp (cw.eq t k hk)).trans
      (sub_eq_zero.mp (cv.eq t k hk)))⟩

theorem Cut.weaken (cw : (Laws.full l).Cut n w Hyper.nil) (L : Lens a) :
    L.Cut n w Hyper.nil :=
  ⟨L.one cw.left, fun t => cw.eq (Laws.test l t.dom t.i)⟩

theorem Cut.context (cw : (Laws.full l).Cut n w w') (t : (Laws.full l).Test)
    (hp : a.Fits v) (hq : a.Fits v') :
    t.diff n (v ++ w ++ v') (v ++ w' ++ v') = t.diff n w w' := by
  rw [((Laws.refl l hp _).append cw).diff_append
    (Laws.refl l hq _), (Laws.refl l hp _).diff_append cw]
  simp [Test.diff]

theorem Cut.swap (cw : (Laws.full l).Cut n w w') :
    (Laws.full l).Cut (n + 1) (w ++ w') (w' ++ w) := by
  refine (cw.append cw.symm).succ fun t => ?_
  rw [cw.diff_append cw.symm]
  simp [Test.diff]

end Lens

/-! ## Telescoping -/

variable {U V : Hyper (List (Excursion.Word α))}

theorem Laws.same_chain (l : a.Laws) {n : Hyper ℕ} (hn : n.Poly)
    {f : Hyper ℕ → Excursion.Schedule α} (hf : NearlyInternalOn f {j | j ≤ n})
    (fit : ∀ j ≤ n, a.Fits (f j))
    (h : ∀ j < n, a.Same (f j) (f (j + 1))) :
    a.Same (f 0) (f n) := by
  intro u hu x hx i
  exact Hyper.chain_eq hn ((l.ni hu hx i).comp hf (fun j => fit j))
    (fun j hj => h j hj hu hx i)

namespace Lens

variable {l : a.Laws}

/-- Compare two lists of schedules, replacing entries one
at a time. Each replacement contributes the corresponding degree-`n`
discrepancy, because of agreement below that degree and additivity
(`Cut.context`). Telescope. -/
theorem diff_flatten
    (hu : a.Fits U.flatten) (hv : a.Fits V.flatten)
    (len : U.length = V.length) (poly : U.length.Poly)
    (h : ∀ j < U.length, (Laws.full l).Cut n (U.get j) (V.get j))
    (t : (Laws.full l).Test) :
    t.diff n U.flatten V.flatten =
      U.length.range.sum (fun j => t.diff n (U.get j) (V.get j)) := by
  have hp (j) : a.Fits (U.take j).flatten := by
    apply ScheduleFits.left (v := (U.drop j).flatten)
    rwa [← Hyper.flatten_append, Hyper.take_append_drop]
  have hq (j) : a.Fits (V.drop j).flatten := by
    apply ScheduleFits.right (w := (V.take j).flatten)
    rwa [← Hyper.flatten_append, Hyper.take_append_drop]
  have hni : NearlyInternalOn (fun j => t.val n ((U.take j).flatten ++ (V.drop j).flatten))
      {j | j ≤ U.length} :=
    (t.ni n).comp (by ni_hyper) fun _ _ => ScheduleFits.append (hp _) (hq _)
  have end_eq : V.drop U.length = Hyper.nil := by rw [len, Hyper.drop_length]
  have eq := (Hyper.sum_range_sub poly hni).symm
  simp only [Hyper.take_length, end_eq, Hyper.flatten_nil, Hyper.append_nil, Hyper.take_zero,
    Hyper.drop_zero, Hyper.nil_append] at eq
  refine eq.trans (Hyper.sum_congr poly.card_range ?_)
  intro j hj
  have hlt := Hyper.mem_range.mp hj
  rw [Hyper.take_succ hlt, Hyper.drop_eq (show j < V.length from len ▸ hlt),
      Hyper.flatten_append, Hyper.flatten_append, Hyper.flatten_pureList,
      Hyper.flatten_pureList, ← Hyper.append_assoc]
  exact (h j hlt).context t (hp _) (hq _)

theorem cut_flatten
    (hu : a.Fits U.flatten) (hv : a.Fits V.flatten)
    (len : U.length = V.length) (poly : U.length.Poly)
    (h : ∀ j < U.length, (Laws.full l).Cut n (U.get j) (V.get j)) :
    (Laws.full l).Cut n U.flatten V.flatten := by
  refine ⟨Laws.pair l hu hv, fun t k hk => ?_⟩
  rw [diff_flatten hu hv len poly (fun j hj => (h j hj).mono hk.le)]
  exact (Hyper.sum_congr poly.card_range
    (fun j hj => (h j (Hyper.mem_range.mp hj)).eq t k hk)).trans
      (Hyper.sum_zero poly.card_range)

theorem cut_bind {β : Type} {L : Hyper (List β)} {f g : Hyper (β → Excursion.Word α)}
    (hf : a.Fits (L.bind f)) (hg : a.Fits (L.bind g))
    (poly : L.length.Poly)
    (h : ∀ b ∈ L, (Laws.full l).Cut n (f b) (g b)) :
    (Laws.full l).Cut n (L.bind f) (L.bind g) := by
  simp only [Hyper.bind_eq] at hf hg ⊢
  refine cut_flatten hf hg (by simp) (by simpa) ?_
  intro j hj
  rw [Hyper.length_imap] at hj
  obtain ⟨b, hb, e, e'⟩ := Hyper.get_imap_pair f g hj
  rw [e, e']
  exact h b hb

variable {r : Hyper ℕ} {f g : Hyper (ℕ → Excursion.Word α)}

theorem cut_range
    (hf : a.Fits (r.irange.bind f)) (hg : a.Fits (r.irange.bind g))
    (poly : r.Poly)
    (h : ∀ j < r, (Laws.full l).Cut n (f j) (g j)) :
    (Laws.full l).Cut n (r.irange.bind f) (r.irange.bind g) :=
  cut_bind hf hg (by simpa) (fun j hj => h j (Hyper.mem_irange.mp hj))

theorem diff_range
    (hf : a.Fits (r.irange.bind f)) (hg : a.Fits (r.irange.bind g))
    (poly : r.Poly)
    (h : ∀ j < r, (Laws.full l).Cut n (f j) (g j))
    (t : (Laws.full l).Test) :
    t.diff n (r.irange.bind f) (r.irange.bind g) =
      r.range.sum (fun j => t.diff n (f j) (g j)) := by
  have get (v : Hyper (ℕ → Excursion.Word α)) (j) (hj : j < r) :
      (r.irange.imap v).get j = v j := by
    transfer i [hj]
    simp [List.getD, hj]
  simp only [Hyper.bind_eq] at hf hg ⊢
  rw [diff_flatten hf hg (by simp) (by simpa), Hyper.length_imap, Hyper.length_irange]
  · exact Hyper.sum_congr poly.card_range fun j hj => by
      rw [get f j (Hyper.mem_range.mp hj), get g j (Hyper.mem_range.mp hj)]
  · intro j hj
    rw [Hyper.length_imap, Hyper.length_irange] at hj
    rw [get f j hj, get g j hj]
    exact h j hj

theorem cut_diff_range0
    (hf : a.Fits (r.irange.bind f)) (poly : r.Poly)
    (h : ∀ j < r, (Laws.full l).Cut n (f j) Hyper.nil) :
    (Laws.full l).Cut n (r.irange.bind f) Hyper.nil ∧
    ∀ t : (Laws.full l).Test, t.diff n (r.irange.bind f) Hyper.nil =
      r.range.sum (fun j => t.diff n (f j) Hyper.nil) := by
  let z : Hyper (ℕ → Excursion.Word α) := Hyper.std (fun _ => [])
  have hz : ∀ j, z j = Hyper.nil := by unfold z; transfer i; simp
  have bz : r.irange.bind z = Hyper.nil := by unfold z; transfer i; simp
  have h' (j) (hj : j < r) : (Laws.full l).Cut n (f j) (z j) := by rw [hz]; exact h j hj
  have hg : a.Fits (r.irange.bind z) := by rw [bz]; exact ScheduleFits.nil
  exact ⟨by simpa only [bz] using cut_range hf hg poly h',
    fun t => by simpa only [bz, hz] using diff_range hf hg poly h' t⟩

end Lens

theorem Laws.same_bind (l : a.Laws) {β : Type} {L : Hyper (List β)}
    {f g : Hyper (β → Excursion.Word α)}
    (hf : a.Fits (L.bind f)) (hg : a.Fits (L.bind g))
    (poly : L.length.Poly)
    (h : ∀ b ∈ L, a.Same (f b) (g b)) :
    a.Same (L.bind f) (L.bind g) := by
  refine Laws.same l fun n => Lens.cut_bind hf hg poly fun b hb => ?_
  exact ⟨Laws.pair l (ScheduleFits.of_bind hf hb) (ScheduleFits.of_bind hg hb), fun t _ _ =>
    t.diff_same (h b hb) _⟩

end VorticityPreparation.LaunchDepth.Action

end

end OAI.MathematicalPhysics.NavierStokes
