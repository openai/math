module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSupNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Drawing implicit solutions in a ball
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

noncomputable section

open Ultra Filter Metric
open scoped Topology
open scoped FastInstances FastInstances.Normed

section Real
variable {R S : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Real solution by a contraction on a closed ball. -/
public def lockRaw (g : R × S → S) (s : ℝ) (x : R) : S :=
  Classical.epsilon (fun y => ‖y‖ ≤ s ∧ g (x, y) = y)

private def partialY (g : R × S → S) (x : R) (y : S) : S →L[ℝ] S :=
  fderiv ℝ g (x, y) ∘L .inr ..

private structure Guard (g : R × S → S) (s : ℝ) (x : R) : Prop where
  pos : 0 < s
  diff (y : S) : ‖y‖ ≤ s → DifferentiableAt ℝ g (x, y)
  into (y : S) : ‖y‖ ≤ s → ‖g (x, y)‖ ≤ s
  slope (y : S) : ‖y‖ ≤ s → ‖partialY g x y‖ ≤ 1/2

namespace Guard
variable {g : R × S → S} {s : ℝ} {x : R}

private def half : NNReal := ⟨1/2, by norm_num⟩

theorem lip (h : Guard g s x) :
    LipschitzOnWith half (fun y => g (x, y)) (closedBall 0 s) :=
  (convex_closedBall ..).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (f' := partialY g x)
    (fun y hy => ((h.diff y (mem_closedBall_zero_iff.mp hy)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right ..)).hasFDerivWithinAt)
    (fun y hy => h.slope y (mem_closedBall_zero_iff.mp hy))

variable [CompleteSpace S]

theorem lock (h : Guard g s x) :
    ‖lockRaw g s x‖ ≤ s ∧ g (x, lockRaw g s x) = lockRaw g s x := by
  apply Classical.epsilon_spec (p := fun y => ‖y‖ ≤ s ∧ g (x, y) = y)
  have hm : Set.MapsTo (fun y => g (x, y)) (closedBall 0 s) (closedBall 0 s) :=
    fun y hy => mem_closedBall_zero_iff.mpr (h.into _ (mem_closedBall_zero_iff.mp hy))
  have hc : ContractingWith half (hm.restrict _ _ _) :=
    ⟨by change (1/2 : ℝ) < 1; norm_num, fun a b => h.lip a.property b.property⟩
  obtain ⟨z, hz, he, _⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hm hc (mem_closedBall_self h.pos.le) (edist_ne_top _ _)
  exact ⟨z, mem_closedBall_zero_iff.mp hz, he⟩

private theorem absorb {a b c : ℝ} (h : a ≤ b + c) (h' : b ≤ 1/2 * a) : a ≤ 2 * c := by
  linarith

theorem dist_le (h : Guard g s x) {y : S} (hy : ‖y‖ ≤ s) :
    ‖lockRaw g s x - y‖ ≤ 2 * ‖g (x, y) - y‖ := by
  apply absorb (norm_sub_le_norm_sub_add_norm_sub ..)
  have t := h.lip.norm_sub_le (mem_closedBall_zero_iff.mpr h.lock.1)
    (mem_closedBall_zero_iff.mpr hy)
  simpa only [h.lock.2] using! t

theorem lock_cont (h : ∀ᶠ y in 𝓝 x, Guard g s y) :
    ContinuousAt (lockRaw g s) x := by
  have hx := h.self_of_nhds
  let q := lockRaw g s x
  have c : Tendsto (fun y => g (y, q)) (𝓝 x) (𝓝 q) :=
    by
      conv => rhs; rw [← show g (x, q) = q from hx.lock.2]
      exact (hx.diff q hx.lock.1).continuousAt.tendsto.comp
        (tendsto_id.prodMk_nhds tendsto_const_nhds)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall (fun _ => norm_nonneg _))
    (h.mono fun _ hy => hy.dist_le hx.lock.1) ?_)
  simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp c).const_mul 2

open ContinuousLinearMap in
private theorem inv_bound (L : S →L[ℝ] S) (h : ‖L‖ ≤ 1/2) :
    (1-L).IsInvertible ∧ ‖(1-L).inverse‖ ≤ 2 := by
  have hi : (1-L).IsInvertible :=
    ⟨.ofUnit (Units.oneSub L (h.trans_lt (by norm_num))), rfl⟩
  have bound (x : S) : ‖x‖ ≤ 2 * ‖(1-L) x‖ := by
    change ‖x‖ ≤ 2 * ‖x - L x‖
    rw [norm_sub_rev]
    exact absorb (norm_le_norm_add_norm_sub _ _)
      ((L.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
  refine ⟨hi, opNorm_le_bound _ (by norm_num) (fun x => (bound _).trans ?_)⟩
  rw [hi.self_apply_inverse]

theorem invertible (h : Guard g s x) :
    let L := partialY (fun z => z.2 - g z) x (lockRaw g s x)
    L.IsInvertible ∧ ‖L.inverse‖ ≤ 2 := by
  let y := lockRaw g s x
  have he : partialY (fun z => z.2 - g z) x y = 1 - partialY g x y := by
    unfold partialY
    rw [(hasFDerivAt_snd.fun_sub (h.diff y h.lock.1).hasFDerivAt).fderiv]
    rfl
  dsimp only
  rw [he]
  exact inv_bound _ (h.slope _ h.lock.1)

end Guard

private theorem jet_lock [CompleteSpace R] [CompleteSpace S]
    {g : Hy (R × S → S)} {s : Hy ℝ} {x : Hy R} {b : Budget}
    (h : Ev (∀ᶠ y in 𝓝 x, Guard g s y)) (hx : ‖x‖ ≲[b] 1) (hy : ‖lockRaw g s x‖ ≲[b] 1)
    (hj : AllJetAt b 1 g (x, lockRaw g s x)) :
    AllJetAt b 1 (lockRaw g s) x := by
  let q : Hy (R → S) := lockRaw g s
  let f : Hy (R × S → S) := fun z => z.2 - g z
  have hd : UnitOn b (partialY f x (q x)) :=
    ⟨h.mono (fun c => c.self_of_nhds.invertible.1),
     .trans (.of_le (.of_forall (norm_nonneg _))
       (h.mono (fun c => c.self_of_nhds.invertible.2))) (.const _)⟩
  have hz : Ev (∀ᶠ y in 𝓝 x, f (y, q y) = 0) :=
    h.mono fun c => c.mono fun _ yc => sub_eq_zero.mpr yc.lock.2.symm
  intro k
  have hj' : JetAt b (k+1) 1 f (x, q x) :=
    (JetAt.id (hx.max hy)).snd.sub (hj _)
  have hp := hj'.implicit (Nat.succ_pos k) hd (h.mono Guard.lock_cont) hz
  have hp' := hp.add (.const hy)
  simp only [q, sub_add_cancel] at hp'
  exact hp'.of_le (.of_forall (Nat.le_succ _))

end Real

variable [Zoom] {A B R S : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] [RepsCart B S]

/-- Selected solution in a ball. -/
public def lockZ (f : A × B → B) (r : K) (a : A) : B :=
  Classical.epsilon (fun b => Cart.size b ≤ r ∧ f (a, b) = b)

public structure Anchored (f : A × B → B) (g : Hy (R × S → S)) (r : K) (a : A) : Prop where
  pos : 0 < r
  draws (b : B) : Cart.size b ≤ r → DrawsAt f g (a, b)
  into (b : B) : Cart.size b ≤ r → Cart.size (f (a, b)) < r
  slope (b : B) : Cart.size b ≤ r → ∀ v, Cart.size v ≤ 1 → Cart.size (difZ f (a, b) (0, v)) < 1/2

variable [HasSupNorm B S] [TransferTheory]

namespace Anchored

variable {f : A × B → B} {g : Hy (R × S → S)} {r : K} {s : Hy ℝ} {a : A} {x : Hy R}

omit [TransferTheory] in
private theorem observe {y : Hy S} (hr : Reads r s) (hy : Ev (‖y‖ ≤ s)) :
    ∃ b : B, Cart.size b ≤ r ∧ Reads b y := by
  have m : Moderate ‖y‖ :=
    hr.moderate.of_bound (.of_le (.of_forall (norm_nonneg _)) hy)
  obtain ⟨b, hb⟩ := m.exists_norm_value (A := B)
  exact ⟨b, hb.size.le hr hy, hb⟩

theorem guard_ev (h : Anchored f g r a) (hr : Reads r s) (hx : Reads a x) :
    Ev (Guard g s x) := by
  have u : Ev (∀ y : S, ‖y‖ ≤ s → DifferentiableAt ℝ g (x, y) ∧ ‖g (x, y)‖ ≤ s ∧
      ‖partialY g x y‖ ≤ 1/2) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨b, hb, ry⟩ := observe (B := B) hr hy
    have dr := h.draws _ hb
    have rz := hx.pair ry
    refine .and ((dr.jet rz 1).cd.mono (fun t => t.differentiableAt (by simp))) (.and ?_ ?_)
    · exact ((dr.reads rz).size.ev_lt hr (h.into _ hb)).mono le_of_lt
    · suffices w : Ev (∀ v : S, ‖v‖ ≤ 1 → ‖partialY g x y v‖ ≤ 1/2) from
        w.mono fun t => ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) (fun v e => t v e.le)
      refine ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
      obtain ⟨v', hv', rv⟩ := observe (B := B) .one hv
      have rr : Reads (1/2 : K) (1/2) := Reads.one.div (.ofNat _) two_ne_zero
      exact ((dr.reads_difZ rz (Reads.zero.pair rv)).size.ev_lt rr
        (h.slope _ hb _ hv')).mono le_of_lt
  exact ((hr.ev_pos h.pos).and u).mono fun ⟨hp, t⟩ =>
    ⟨hp, fun y e => (t y e).1, fun y e => (t y e).2.1, fun y e => (t y e).2.2⟩

private theorem solution (h : Anchored f g r a) :
    Cart.size (lockZ f r a) ≤ r ∧ f (a, lockZ f r a) = lockZ f r a := by
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A := B)
  have := FiniteDimensional.complete ℝ S
  apply Classical.epsilon_spec (p := fun b => Cart.size b ≤ r ∧ f (a, b) = b)
  obtain ⟨s, rs⟩ := exists_reads r
  obtain ⟨x, rx⟩ := exists_reads a
  have t := (h.guard_ev rs rx).mono Guard.lock
  obtain ⟨b, hb, ry⟩ := observe (B := B) rs t.left
  exact ⟨b, hb, ((h.draws _ hb).reads (rx.pair ry)).eq ry t.right⟩

public theorem fixed (h : Anchored f g r a) :
    f (a, lockZ f r a) = lockZ f r a :=
  h.solution.2

public theorem strict (h : Anchored f g r a) :
    Cart.size (lockZ f r a) < r := by
  simpa only [h.fixed] using h.into _ h.solution.1

private theorem near (h : Anchored f g r a) {b : B}
    (hb : Cart.size b ≤ r) (hf : f (a, b) = b) (hr : Reads r s) (hx : Reads a x) :
    Reads b (lockRaw g s x) := by
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A := B)
  have := FiniteDimensional.complete ℝ S
  have t : Cart.size b < r := by simpa only [hf] using h.into _ hb
  obtain ⟨y, ry⟩ := exists_reads b
  apply ry.of_flat_norm
  have res : Flat ‖g (x, y) - y‖ :=
    (((h.draws _ hb).reads (hx.pair ry)).flat_norm_sub_iff ry).mpr hf
  have dist := ((h.guard_ev hr hx).and (ry.size.ev_lt hr t)).mono
    fun ⟨u, t⟩ => u.dist_le t.le
  exact res.of_bound (.trans (.of_le (.of_forall (norm_nonneg _)) dist)
    (.mul_left (.const _) .rfl))

public theorem reads (h : Anchored f g r a) (hr : Reads r s) (hx : Reads a x) :
    Reads (lockZ f r a) (lockRaw g s x) :=
  h.near h.strict.le h.fixed hr hx

public theorem eq_lock (h : Anchored f g r a) {b : B}
    (hb : Cart.size b ≤ r) (hf : f (a, b) = b) :
    b = lockZ f r a :=
  (h.near hb hf (.rep r) (.rep a)).uniq (h.reads (.rep _) (.rep _))

theorem jet (h : Anchored f g r a) (hr : Reads r s) (hx : Reads a x) :
    AllJetAt wide 1 (lockRaw g s) x := by
  have : FiniteDimensional ℝ R := RepsCart.finiteDimensional (A := A)
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A := B)
  have := FiniteDimensional.complete ℝ R
  have := FiniteDimensional.complete ℝ S
  have hy := h.reads hr hx
  exact jet_lock ((mem_nhdsZ.mp (eventually_nearZ_of_reads (Guard g s)
    (fun _ hx => h.guard_ev hr hx))).mem hx) hx.moderate_norm hy.moderate_norm
    ((h.draws _ h.strict.le).jet (hx.pair hy))

end Anchored

public theorem drawsLock {f : A × B → B} {g : Hy (R × S → S)}
    {r : K} {s : Hy ℝ} {a : A}
    (h : ∀ᶠ x in nhdsZ a, Anchored f g r x) (hr : Reads r s) :
    DrawsAt (lockZ f r) (lockRaw g s) a :=
  drawsAt_iff.mpr (h.mono fun _ hb _ hx => ⟨hb.reads hr hx, hb.jet hr hx⟩)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
