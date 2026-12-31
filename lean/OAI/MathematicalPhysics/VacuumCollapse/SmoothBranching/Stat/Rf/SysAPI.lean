module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Paint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Operators of the analytic system

Slot algebra for the systems of Rf2 (`OpSmooth`, `Principal`,
`ArraySmooth`): composition, constructions from quantization and
multiplication, and some consequences. Most estimates assume
`QTAPI`.

Here smoothness includes temporal dependence, globally on the
whole time line. For operators, temporal derivatives are just
required to differentiate each matrix entry; this suffices thanks
to uniform bounds on Sobolev spaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Micro Ultra
open scoped Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {m n : ℝ} {k : ℕ}
    {A A' : Hy (ℝ → FOp 3 I J)}
    {B : Hy (ℝ → FOp 3 J K)}

/-! ## Chain helpers -/

namespace DChain

variable {α : Type*} {P Q : α → Prop} {D : α → α → Prop} {x y : α}

theorem of_le (h : DChain P D k x) {j : ℕ} (hle : j ≤ k) :
    DChain P D j x := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih h.lower

theorem mono (h : DChain P D k x) (hp : ∀ x, P x → Q x) :
    DChain Q D k x :=
  h.map id hp (fun _ _ _ _ hd => hd)

/-- Change the head of a chain. -/
theorem change (h : DChain P D k x) (hy : P y) (hd : ∀ z, D x z → D y z) :
    DChain P D k y := by
  cases k with
  | zero => exact .base hy
  | succ _ =>
    obtain ⟨z, dx, hz⟩ := h.next
    exact .succ hy (hd _ dx) hz

/-- Chain starting in x and stepping into y, constant thereafter. -/
theorem steady (hx : P x) (d : D x y) (hy : P y) (d' : D y y) :
    DChain P D k x := by
  induction k generalizing x with
  | zero => exact .base hx
  | succ _ ih => exact .succ hx d (ih hy d')

end DChain

/-! ## Uniform estimates on full time line -/

namespace Timeline

open Set

variable {E F : Type} {b : Budget} {r : Hy ℝ}
  {w : Hy (Wt E)} {v : Hy (Wt F)}
  {y y' : Hy (Traj E)} {P P' : Hy (ℝ → Op E F)}

theorem ball (h : ∀ t : Hy ℝ, OBall b w (y t) r) :
    ∃ c : Hy ℝ, c ≲[b] r ∧ Ev (0 ≤ c) ∧ Ev (BallOn univ w y c) :=
  (wg_evValid w).uniform_const (fun t => t ∈ univ) y r fun t _ => h t

theorem bd (h : ∀ t : Hy ℝ, OBd b w v (P t) r) :
    ∃ c : Hy ℝ, c ≲[b] r ∧ Ev (0 ≤ c) ∧ Ev (BdOn univ w v P c) :=
  (opGauge_evValid w v).uniform_const (fun t => t ∈ univ) P r fun t _ => h t

theorem fits (h : ∀ t : Hy ℝ, OBall b w (y t) r) : Ev (FitsOn univ w y) :=
  let ⟨_, _, _, hy⟩ := ball h
  hy.mono fun hy => ⟨_, hy⟩

theorem maps (h : ∀ t : Hy ℝ, OBd b w v (P t) r) : Ev (MapsOn univ w v P) :=
  let ⟨_, _, _, hp⟩ := bd h
  hp.mono fun hp => ⟨_, hp⟩

theorem ball_mean (hd : Ev (PathDerivOn univ y y'))
    (h : ∀ t : Hy ℝ, OBall b w (y' t) r) (s t : Hy ℝ) :
    OBall b w (y s - y t) (r * (s - t)) := by
  obtain ⟨c, hc, -, hb⟩ := ball h
  refine ⟨c * |s - t|, (hd.and hb).mono fun ⟨d, b⟩ => ?_, hc.mul (.abs .rfl)⟩
  exact d.mean convex_univ b trivial trivial

theorem bd_mean (hd : Ev (EntryDerivOn univ P P')) (hp : Ev (MapsOn univ w v P))
    (h : ∀ t : Hy ℝ, OBd b w v (P' t) r) (s t : Hy ℝ) :
    OBd b w v (P s - P t) (r * (s - t)) := by
  obtain ⟨c, hc, -, hb⟩ := bd h
  refine ⟨c * |s - t|, (hd.and (hp.and hb)).mono fun ⟨d, p, b⟩ => ?_, hc.mul (.abs .rfl)⟩
  exact d.mean convex_univ p b trivial trivial

end Timeline

/-! ## Smooth operator paths -/

namespace OpSmooth

open Set

theorem std (h : OpSmooth m k A) (t : Hy ℝ) : StdOp sharp m (A t) :=
  h.head t

variable {paint : Paint}

theorem ink (h : OpSmooth m k A paint) (t : Hy ℝ) : InkOp paint sharp m (A t) :=
  h.head t

theorem next (h : OpSmooth m (k + 1) A paint) :
    ∃ A' : Hy (ℝ → FOp 3 I J), Ev (EntryDerivOn univ A A') ∧ OpSmooth m k A' paint :=
  DChain.next h

theorem lower (h : OpSmooth m (k + 1) A paint) : OpSmooth m k A paint := DChain.lower h

theorem of_le (h : OpSmooth m k A paint) {j : ℕ} (hj : j ≤ k) : OpSmooth m j A paint :=
  DChain.of_le h hj

variable [paint.Law]

theorem widen (h : OpSmooth m k A) : OpSmooth m k A paint :=
  h.mono (fun _ h t => .of_std (h t))

theorem mono_order (h : OpSmooth m k A paint) (le : m ≤ n) : OpSmooth n k A paint :=
  h.mono (fun _ h t => (h t).mono_order le)

omit [paint.Law] in
theorem cong_order (h : OpSmooth m k A paint) (e : m = n) : OpSmooth n k A paint :=
  e ▸ h

theorem congr (h : OpSmooth m k A paint) (e : Ev (A = A')) :
    OpSmooth m k A' paint :=
  h.change (fun t => (h.ink t).congr (e.mono fun e => congrFun e t))
    (fun C hd => (e.and hd).mono fun ⟨e, hd⟩ => show EntryDerivOn univ A' C from e ▸ hd)

theorem steady {A : Hy (FOp 3 I J)} (h : InkOp paint sharp m A) :
    OpSmooth m k (fun _ => A) paint :=
  DChain.steady (fun _ => h) (.of_forall (EntryDerivOn.const A))
    (fun _ => .zero) (.of_forall (EntryDerivOn.const 0))

theorem const {A : Hy (FOp 3 I J)} (h : StdOp sharp m A) :
    OpSmooth m k (fun _ => A) := .steady h

theorem zero : OpSmooth m k (0 : Hy (ℝ → FOp 3 I J)) paint := steady .zero

theorem add (h : OpSmooth m k A paint) (g : OpSmooth m k A' paint) : OpSmooth m k (A + A') paint :=
  h.map₂ g (fun x y [UIdx] => x + y) (fun _ _ h g t => (h t).add (g t))
    (fun _ _ _ _ d e => (d.and e).mono fun ⟨d, e⟩ => d.add e)

theorem sub (h : OpSmooth m k A paint) (g : OpSmooth m k A' paint) : OpSmooth m k (A - A') paint :=
  h.map₂ g (fun x y [UIdx] => x - y) (fun _ _ h g t => (h t).sub (g t))
    (fun _ _ _ _ d e => (d.and e).mono fun ⟨d, e⟩ => d.sub e)

theorem neg (h : OpSmooth m k A paint) : OpSmooth m k (-A) paint :=
  h.map (fun x [UIdx] => -x) (fun _ h t => (h t).neg)
    (fun _ _ _ _ d => d.mono fun d => d.neg)

theorem rsmul (h : OpSmooth m k A paint) {c : Hy ℝ} (hc : c ≲[sharp] 1) :
    OpSmooth m k (c • A) paint :=
  h.map (fun x [UIdx] => c • x) (fun _ h t => (h t).rsmul hc)
    (fun _ _ _ _ d => d.mono fun d j i t ht => (d j i t ht).const_smul c)

omit [paint.Law] in
theorem continuous (h : OpSmooth m (k + 1) A paint) :
    Ev (EntryContinuousOn univ A) :=
  let ⟨_, hd, _⟩ := h.next
  hd.mono fun d j i _ ht => (d j i _ ht).continuousWithinAt

variable [QTAPI]

theorem timeline_maps (h : ∀ t : Hy ℝ, InkOp paint sharp m (A t)) (r : ℝ) :
    Ev (MapsOn univ (vsob (r + m)) (vsob r) A) :=
  Timeline.maps (fun t => (h t).ord.bd r)

theorem maps (h : OpSmooth m k A paint) (r : ℝ) :
    Ev (MapsOn univ (vsob (r + m)) (vsob r) A) :=
  timeline_maps h.ink r

theorem lip (h : OpSmooth m (k + 1) A paint) (r : ℝ) (s t : Hy ℝ) :
    OBd sharp (vsob (r + m)) (vsob r) (A s - A t) (s - t) := by
  obtain ⟨_, hd, h'⟩ := h.next
  simpa only [one_mul] using Timeline.bd_mean hd (h.maps r) (fun t => (h'.ink t).ord.bd r) s t

theorem comp_deriv {B' : Hy (ℝ → FOp 3 J K)}
    (hb : ∀ t : Hy ℝ, InkOp paint sharp n (B t)) (ha : ∀ t : Hy ℝ, InkOp paint sharp m (A t))
    (hb' : ∀ t : Hy ℝ, InkOp paint sharp n (B' t)) (ha' : ∀ t : Hy ℝ, InkOp paint sharp m (A' t))
    (db : Ev (EntryDerivOn univ B B')) (da : Ev (EntryDerivOn univ A A')) :
    Ev (EntryDerivOn univ (fun t => B t ∘ₗ A t) (fun t => B' t ∘ₗ A t + B t ∘ₗ A' t)) := by
  filter_upwards [db, da, timeline_maps hb 0, timeline_maps hb' 0,
    timeline_maps ha (0 + n), timeline_maps ha' (0 + n)] with _ g h b b' a a'
  exact g.comp h convex_univ b b' a a'

theorem comp (g : OpSmooth n k B paint) (h : OpSmooth m k A paint) :
    OpSmooth (n + m) k (fun t => B t ∘ₗ A t) paint :=
  g.product h (fun x y [UIdx] t => x t ∘ₗ y t) (fun x y [UIdx] => x + y)
    (fun _ _ g h t => (g t).comp (h t)) (fun _ _ _ _ => comp_deriv)
    (fun _ _ _ => add)

end OpSmooth

/-! ## Quantization -/

theorem entryDerivOn_qt {a a' : ℝ → MSym 3 I J} (ha : Continuous (Function.uncurry a))
    (ha' : Continuous (Function.uncurry a'))
    (hd : ∀ t z, HasDerivAt (fun s => a s z) (a' t z) t) (θ : ℝ) :
    EntryDerivOn Set.univ (fun t => qt θ (a t)) (fun t => qt θ (a' t)) :=
  fun i j _ ht => qt_param_deriv isPreconnected_univ ha.continuousOn ha'.continuousOn
    (fun t _ z => (hd t z).hasDerivWithinAt) ht θ i j

variable {a : Hy (ℝ → MSym 3 I J)}

theorem HomGood.qt_deriv (h : HomGood m a) (θ : ℝ) :
    Ev (EntryDerivOn Set.univ
      (fun t => qt θ (homCut (a t)))
      (fun t => qt θ (homCut (Rf.dtime a t)))) := by
  filter_upwards [h.cut_smooth 0, h.dtime.cut_smooth 0, h.cut_deriv] with _ hc hc' hd
  apply entryDerivOn_qt
  · exact hc.continuous
  · exact hc'.continuous
  · exact hd

theorem HomGood.opSmooth [QTAPI] (h : HomGood m a) (θ : ℝ) (k : ℕ) :
    OpSmooth m k (fun t => qt θ (homCut (a t))) := by
  induction k generalizing a with
  | zero => exact DChain.base fun t => (h.cut_sym t).std θ
  | succ k ih =>
    exact DChain.succ (fun t => (h.cut_sym t).std θ) (h.qt_deriv θ) (ih h.dtime)

variable {f : Hy (ℝ → V 3 → Matrix J I ℂ)}

theorem Macro.vmul_deriv (h : Macro f) :
    Ev (EntryDerivOn Set.univ
      (fun t => vmulOp (f t)) (fun t => vmulOp (Rf.dtime f t))) := by
  filter_upwards [h.smooth 0, h.dtime.smooth 0, h.deriv] with _ hc hc' hd
  simp_rw [← qt_position 0]
  apply entryDerivOn_qt
  · exact hc.continuous.comp (continuous_fst.prodMk continuous_snd.fst)
  · exact hc'.continuous.comp (continuous_fst.prodMk continuous_snd.fst)
  · exact fun t z => hd t z.1

theorem Macro.vmul_leading (h : Macro f) (t : Hy ℝ) :
    Leading sharp 0 (vmulOp (f t)) (fun z => f t z.1) :=
  Leading.vmul (h.sym t)

theorem Macro.opSmooth (h : Macro f) (k : ℕ) :
    OpSmooth 0 k (fun t => vmulOp (f t)) := by
  induction k generalizing f with
  | zero => exact DChain.base fun t => (h.vmul_leading t).std
  | succ k ih => exact DChain.succ (fun t => (h.vmul_leading t).std) h.vmul_deriv (ih h.dtime)

omit [Fintype J] in
theorem RealOp.qt {a : MSym 3 I J}
    (h : ∀ x ξ, (a (x, -ξ)).map conj = a (x, ξ)) (θ : ℝ) :
    RealOp (qt θ a) := by
  have e : (fun z : PS 3 => (a (z.1, -z.2)).map conj) = a := funext fun z => h z.1 z.2
  intro u
  rw [vflipConj_qt, e]

theorem RealOp.qt_cut {a : MSym 3 I J}
    (h : ∀ x ξ, ξ ≠ 0 → (a (x, -ξ)).map conj = a (x, ξ)) (θ : ℝ) :
    RealOp (Micro.qt θ (homCut a)) := by
  apply RealOp.qt
  intro x ξ
  by_cases hz : ξ = 0
  · subst ξ
    rw [neg_zero, homCut_origin rfl]
    exact Matrix.ext fun _ _ => map_zero (starRingEnd ℂ)
  rw [homCut_apply, homCut_apply, ← h x ξ hz]
  ext j i : 1
  simp only [lpLowSym_neg, Matrix.map_apply, Matrix.smul_apply, Complex.real_smul,
    map_mul, Complex.conj_ofReal]

/-! ## Slot calculus -/

/-- For proving the leading property of a slot: identify symbols just at high frequency. -/
theorem HomGood.leading {T : Hy (FOp 3 I J)} {b : Hy (MSym 3 I J)}
    (ha : HomGood m a) (t : Hy ℝ) (h : Leading sharp m T b)
    (e : ∀ z : Hy (PS 3), 1 ≺[sharp] brk z.2 → Ev (b z = a t z)) :
    Leading sharp m T (homCut (a t)) :=
  h.congr_high (ha.cut_sym t) fun z hz =>
    ((e z hz).and (homCut_high (a t) hz)).mono fun ⟨e, eq⟩ => e.trans eq.symm

/-- Unbundled `SlotGood`: smooth operator of order m, preserving reality,
with smooth homogeneous principal symbol. -/
abbrev Principal (m : ℝ) (A : Hy (ℝ → FOp 3 I J)) (a : Hy (ℝ → MSym 3 I J)) : Prop :=
  SlotGood m ⟨A, a⟩

theorem SlotGood.principal {S : Hy (Slot I J)} (h : SlotGood m S) :
    Principal m S.op S.top := h

theorem SlotGood.std {S : Hy (Slot I J)} (h : SlotGood m S) (t : Hy ℝ) :
    StdOp sharp m (S.op t) :=
  (h.smooth 0).std t

namespace Principal

variable {a' : Hy (ℝ → MSym 3 I J)} {b : Hy (ℝ → MSym 3 J K)}

theorem cong_order (h : Principal m A a) (e : m = n) : Principal n A a := e ▸ h

theorem congr_op (h : Principal m A a) (e : Ev (A = A')) : Principal m A' a where
  smooth k := (h.smooth k).congr e
  real := (e.and h.real).mono fun ⟨e, h⟩ t => show RealOp (A' t) from e ▸ h t
  top := h.top
  leading t := (h.leading t).congr_op (e.mono fun e => congrFun e t)

theorem congr_sym (h : Principal m A a)
    (e : Ev (∀ t x ξ, ξ ≠ 0 → a t (x, ξ) = a' t (x, ξ))) :
    Principal m A a' where
  smooth := h.smooth
  real := h.real
  top := h.top.congr e
  leading t := by
    refine (h.top.congr e).leading t (h.leading t) fun z hz => ?_
    filter_upwards [homCut_high (a t) hz, e, ne_zero_of_high hz] with _ he he' hn
    exact he.trans (he' t z.1 z.2 hn)

theorem congr (h : Principal m A a) (e : Ev (A = A'))
    (e' : Ev (∀ t x ξ, ξ ≠ 0 → a t (x, ξ) = a' t (x, ξ))) :
    Principal m A' a' :=
  (h.congr_op e).congr_sym e'

theorem add (h : Principal m A a) (g : Principal m A' a') :
    Principal m (A + A') (a + a') where
  smooth k := (h.smooth k).add (g.smooth k)
  real := (h.real.and g.real).mono fun ⟨h, g⟩ t => (h t).add (g t)
  top := h.top.add g.top
  leading t :=
    (h.top.add g.top).leading t ((h.leading t).add (g.leading t)) fun _ hz =>
      ((homCut_high (a t) hz).and (homCut_high (a' t) hz)).mono fun ⟨e, e'⟩ =>
        congrArg₂ (· + ·) e e'

theorem comp [QTAPI] (g : Principal n B b) (h : Principal m A a) :
    Principal (n + m) (fun t => B t ∘ₗ A t) (fun t z => b t z * a t z) where
  smooth k := (g.smooth k).comp (h.smooth k)
  real := (g.real.and h.real).mono fun ⟨g, h⟩ t => (g t).comp (h t)
  top := g.top.mm h.top
  leading t :=
    (g.top.mm h.top).leading t ((g.leading t).comp (h.leading t)) fun _ hz =>
      ((homCut_high (b t) hz).and (homCut_high (a t) hz)).mono fun ⟨e, e'⟩ =>
        congrArg₂ (· * ·) e e'

theorem of_lower (h : ∀ k, OpSmooth (m - 1) k A) (hr : Ev (∀ t, RealOp (A t))) :
    Principal m A 0 where
  smooth k := (h k).mono_order (sub_le_self _ zero_le_one)
  real := hr
  top := .zero
  leading t :=
    HomGood.zero.leading t (.of_lower ((h 0).std t)) (fun _ _ => .of_forall rfl)

theorem lift (h : Principal m A a) (le : m ≤ n - 1) : Principal n A 0 :=
  .of_lower (fun k => (h.smooth k).mono_order le) h.real

theorem zero : Principal m (0 : Hy (ℝ → FOp 3 I J)) 0 :=
  .of_lower (fun _ => .zero) (.of_forall fun _ _ => map_zero vflipConj)

theorem qt [QTAPI] (h : HomGood m a)
    (hr : Ev (∀ t x ξ, ξ ≠ 0 → (a t (x, -ξ)).map conj = a t (x, ξ)))
    (θ : ℝ) :
    Principal m (fun t => qt θ (homCut (a t))) a where
  smooth k := h.opSmooth θ k
  real := hr.mono fun hr t => .qt_cut (hr t) θ
  top := h
  leading t := (h.cut_sym t).leading θ

theorem vmul (h : Macro f) (hr : Ev (∀ t x, RealMatrix (f t x))) :
    Principal 0 (fun t => vmulOp (f t)) (fun t z => f t z.1) where
  smooth k := h.opSmooth k
  real := hr.mono fun hr t => .vmul (hr t)
  top := h.hom
  leading t := h.hom.leading t (h.vmul_leading t) fun _ _ => .of_forall rfl

theorem const {T : Hy (FOp 3 I J)} {a : Hy (MSym 3 I J)}
    (ha : HomGood m (fun _ : ℝ => a)) (hr : Ev (RealOp T))
    (h : Leading sharp m T (homCut a)) :
    Principal m (fun _ => T) (fun _ => a) where
  smooth _ := .const h.std
  real := hr.mono fun h _ => h
  top := ha
  leading _ := h

theorem const_high {T : Hy (FOp 3 I J)} {a b : Hy (MSym 3 I J)}
    (ha : HomGood m (fun _ : ℝ => a)) (hr : Ev (RealOp T))
    (h : Leading sharp m T b)
    (e : ∀ z : Hy (PS 3), 1 ≺[sharp] brk z.2 → Ev (b z = a z)) :
    Principal m (fun _ => T) (fun _ => a) :=
  const ha hr (ha.leading 0 h e)

theorem matrix {M : Hy (Matrix J I ℂ)} (h : ‖M‖ ≲[sharp] 1) (hr : Ev (RealMatrix M)) :
    Principal 0 (fun _ => mmulOp (fun _ => M)) (fun _ _ => M) :=
  const_high (.const h) (hr.mono fun hr => .mmul (fun _ => Matrix.ext hr))
    (.matrix h) (fun _ _ => .of_forall rfl)

theorem id [DecidableEq I] :
    Principal 0 (fun _ => (LinearMap.id : FOp 3 I I)) 1 :=
  const_high (.const (.const _)) (.of_forall .id) .id (fun _ _ => .of_forall rfl)

theorem rsmul (h : Principal m A a) {c : Hy ℝ} (hc : c ≲[sharp] 1) :
    Principal m (c • A) (c • a) := by
  have top : HomGood m (c • a) :=
    (HomGood.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (.const hc.abs) h.top).cong_degree
      (zero_add _)
  refine ⟨fun k => (h.smooth k).rsmul hc, h.real.mono ?_, top, fun t => ?_⟩
  · intro _ hr t u
    exact (map_smul vflipConj c _).trans (congrArg (c • ·) (hr t u))
  · exact top.leading t ((h.leading t).rsmul hc) fun _ hz =>
      (homCut_high (a t) hz).mono fun e => congrArg (c • ·) e

theorem neg (h : Principal m A a) : Principal m (-A) (-a) := by
  simpa only [neg_one_smul] using
    (h.rsmul (.const (-1))).congr_op (.of_forall (neg_one_smul ℝ A))

theorem sub (h : Principal m A a) (g : Principal m A' a') :
    Principal m (A - A') (a - a') := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

theorem sum {ι : Type*} {s : Finset ι}
    {A : Hy (ι → ℝ → FOp 3 I J)} {a : Hy (ι → ℝ → MSym 3 I J)}
    (h : ∀ i ∈ s, Principal m (A i) (a i)) :
    Principal m (∑ i ∈ s, A i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (m := m) (I := I) (J := J))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Principal

/-! ## Smooth array paths -/

variable {u u' : Hy (ℝ → FSeq 3 I)}

namespace ArraySmooth

omit [Fintype I]

open Set

theorem ball (h : ArraySmooth k u) (t : Hy ℝ) (r : ℝ) : OBall sharp (vsob r) (u t) 1 :=
  h.head t r

theorem next (h : ArraySmooth (k + 1) u) :
    ∃ u' : Hy (ℝ → FSeq 3 I), Ev (PathDerivOn univ u u') ∧ ArraySmooth k u' :=
  DChain.next h

theorem lower (h : ArraySmooth (k + 1) u) : ArraySmooth k u := DChain.lower h

theorem of_le (h : ArraySmooth k u) {j : ℕ} (hj : j ≤ k) : ArraySmooth j u :=
  DChain.of_le h hj

theorem congr (h : ArraySmooth k u) (e : Ev (u = u')) :
    ArraySmooth k u' :=
  h.change (fun t r => (h.ball t r).congr (e.mono fun e => congrFun e t))
    (fun C hd => (e.and hd).mono fun ⟨e, hd⟩ => show PathDerivOn univ u' C from e ▸ hd)

theorem const {u : Hy (FSeq 3 I)} (h : ∀ r, OBall sharp (vsob r) u 1) :
    ArraySmooth k (fun _ => u) :=
  DChain.steady (fun _ => h) (.of_forall (PathDerivOn.const _ u))
    (fun _ _ => .zero) (.of_forall (PathDerivOn.const _ 0))

theorem zero : ArraySmooth k (0 : Hy (ℝ → FSeq 3 I)) := const (fun _ => .zero)

theorem add (h : ArraySmooth k u) (g : ArraySmooth k u') : ArraySmooth k (u + u') :=
  h.map₂ g (fun x y [UIdx] => x + y) (fun _ _ h g t r => (h t r).add (g t r))
    (fun _ _ _ _ d e => (d.and e).mono fun ⟨d, e⟩ => d.add e)

theorem sub (h : ArraySmooth k u) (g : ArraySmooth k u') : ArraySmooth k (u - u') :=
  h.map₂ g (fun x y [UIdx] => x - y) (fun _ _ h g t r => (h t r).sub (g t r))
    (fun _ _ _ _ d e => (d.and e).mono fun ⟨d, e⟩ => d.sub e)

theorem neg (h : ArraySmooth k u) : ArraySmooth k (-u) :=
  h.map (fun x [UIdx] => -x) (fun _ h t r => (h t r).neg)
    (fun _ _ _ _ d => d.mono fun d => d.neg)

theorem rsmul (h : ArraySmooth k u) {c : Hy ℝ} (hc : c ≲[sharp] 1) :
    ArraySmooth k (c • u) :=
  h.map (fun x [UIdx] => c • x) (fun _ h t r => by simpa only [one_mul] using! (h t r).rsmul hc)
    (fun _ _ _ _ d => d.mono fun d i t ht => (d i t ht).const_smul c)

theorem continuous (h : ArraySmooth (k + 1) u) : Ev (Continuous u) :=
  let ⟨_, hd, _⟩ := h.next
  hd.mono fun d => continuousOn_univ.mp d.continuousOn

theorem lip (h : ArraySmooth (k + 1) u) (r : ℝ) (s t : Hy ℝ) :
    OBall sharp (vsob r) (u s - u t) (s - t) := by
  obtain ⟨_, hd, h'⟩ := h.next
  simpa only [one_mul] using Timeline.ball_mean hd (fun t => h'.ball t r) s t

end ArraySmooth

section
variable {paint : Paint} [paint.Law]

open Set in
theorem OpSmooth.apply_deriv [QTAPI]
    (ha : ∀ t : Hy ℝ, InkOp paint sharp m (A t)) (ha' : ∀ t : Hy ℝ, InkOp paint sharp m (A' t))
    (hu : Ev (FitsOn univ (vsob m) u)) (hu' : Ev (FitsOn univ (vsob m) u'))
    (da : Ev (EntryDerivOn univ A A')) (du : Ev (PathDerivOn univ u u')) :
    Ev (PathDerivOn univ (fun t => A t (u t)) (fun t => A' t (u t) + A t (u' t))) := by
  filter_upwards [da, du, hu, hu', timeline_maps ha 0, timeline_maps ha' 0] with _ a d f f' g g'
  rw [zero_add] at g g'
  exact a.apply convex_univ g g' d f f'

theorem ArraySmooth.op [QTAPI] (hu : ArraySmooth k u) (ha : OpSmooth m k A paint) :
    ArraySmooth k (fun t => A t (u t)) :=
  ha.product hu (fun x y [UIdx] t => x t (y t)) (fun x y [UIdx] => x + y)
    (fun _ _ h g t r => ((h t).ord.bd r).ap_one (g t _))
    (fun _ _ _ _ h g h' g' => OpSmooth.apply_deriv h h'
      (Timeline.fits fun t => g t m) (Timeline.fits fun t => g' t m))
    (fun _ _ _ => add)

end

theorem Macro.rper {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (ℝ → V 3 → E)} (h : Macro f) (t : Hy ℝ) :
    RPer sharp.Bound (f t) 1 :=
  .of_jet (h.per.mono fun hp => hp t) (fun k x => h.slice t x k)

variable {v : Hy (ℝ → V 3 → Arr I)}

theorem Macro.vanalyze_deriv (h : Macro v) :
    Ev (PathDerivOn Set.univ (fun t => vanalyze (v t))
      (fun t => vanalyze (Rf.dtime v t))) := by
  filter_upwards [h.smooth 0, h.dtime.smooth 0, h.deriv] with _ hc hc' hd i t ht
  exact vanalyze_param_deriv (f := v) (g := Rf.dtime v) isPreconnected_univ
    hc.continuous.continuousOn hc'.continuous.continuousOn
    (fun t _ x => (hd t x).hasDerivWithinAt) ht i

theorem ArraySmooth.analyze (h : Macro v) (k : ℕ) :
    ArraySmooth k (fun t => vanalyze (v t)) := by
  induction k generalizing v with
  | zero => exact DChain.base fun t => (h.rper t).vanalyze
  | succ k ih =>
    exact DChain.succ (fun t => (h.rper t).vanalyze) h.vanalyze_deriv (ih h.dtime)

omit [Fintype I] in
theorem ArraySmooth.rseq (h : ArraySmooth k u) (t : Hy ℝ) :
    RSeq sharp.Bound (u t) 1 :=
  h.ball t

namespace SourceGood

theorem analyze (h : Macro v) (hr : Ev (∀ t, star (v t) = v t)) :
    SourceGood (fun t => vanalyze (v t)) where
  smooth := ArraySmooth.analyze h
  real := hr.mono fun h t => (vflipConj_vanalyze _).trans (congrArg _ (h t))

theorem op [QTAPI] (h : SourceGood u) (ha : Principal m A a) :
    SourceGood (fun t => A t (u t)) where
  smooth k := (h.smooth k).op (ha.smooth k)
  real := (ha.real.and h.real).mono fun ⟨hr, hu⟩ t => (hr t _).trans (congrArg _ (hu t))

omit [Fintype I]

theorem congr (h : SourceGood u) (e : Ev (u = u')) : SourceGood u' where
  smooth k := (h.smooth k).congr e
  real := (e.and h.real).mono fun ⟨e, hr⟩ t =>
    show vflipConj (u' t) = u' t from e ▸ hr t

theorem zero : SourceGood (0 : Hy (ℝ → FSeq 3 I)) where
  smooth _ := .zero
  real := .of_forall fun _ => map_zero vflipConj

theorem add (h : SourceGood u) (g : SourceGood u') : SourceGood (u + u') where
  smooth k := (h.smooth k).add (g.smooth k)
  real := (h.real.and g.real).mono fun ⟨h, g⟩ t =>
    (map_add vflipConj _ _).trans (congrArg₂ (· + ·) (h t) (g t))

theorem sub (h : SourceGood u) (g : SourceGood u') : SourceGood (u - u') where
  smooth k := (h.smooth k).sub (g.smooth k)
  real := (h.real.and g.real).mono fun ⟨h, g⟩ t =>
    (map_sub vflipConj _ _).trans (congrArg₂ (· - ·) (h t) (g t))

theorem neg (h : SourceGood u) : SourceGood (-u) where
  smooth k := (h.smooth k).neg
  real := h.real.mono fun h t => (map_neg vflipConj _).trans (congrArg _ (h t))

theorem rsmul (h : SourceGood u) {c : Hy ℝ} (hc : c ≲[sharp] 1) : SourceGood (c • u) where
  smooth k := (h.smooth k).rsmul hc
  real := h.real.mono fun h t =>
    (map_smul vflipConj c _).trans (congrArg (c • ·) (h t))

theorem ball (h : SourceGood u) (t : Hy ℝ) (r : ℝ) :
    OBall sharp (vsob r) (u t) 1 :=
  (h.smooth 0).ball t r

end SourceGood

/-! ## The linearized operator -/

variable {X : Indices} {s : Hy (Sys I X)}

theorem CoeffGood.vmul {c : Hy (Coeff X I J)} (h : CoeffGood c) (p : Hy X.Low) :
    Principal 0 (fun t => vmulOp (fun x => c t x p)) (fun t z => c t z.1 p) :=
  .vmul (h.freeze p) (h.real.mono fun hr t x => hr t x p)

theorem SmoothSlot.ink {a : Paint} {S : Hy (Slot I J)} (h : SmoothSlot a m S) (t : Hy ℝ) :
    InkOp a sharp m (S.op t) :=
  (h.smooth 0).ink t

theorem Coat.smooth_H {a : Paint} [a.Law] [QTAPI] (h : Coat a s) (k : ℕ) :
    OpSmooth 1 k s.H a := by
  have h₀ := ((h.V₁.smooth k).comp ((h.c₀.cold.opSmooth k).widen)).comp (h.U₀.smooth k)
  have h₁ := ((h.V₀.smooth k).comp ((h.c₁.cold.opSmooth k).widen)).comp (h.U₁.smooth k)
  unfold Sys.H
  exact (h₀.cong_order (by norm_num)).add (h₁.cong_order (by norm_num))

theorem Good.H [QTAPI] (h : Good s) : Principal 1 s.H (fun t => s.G t 0) := by
  have h₀ := h.V₁.principal.comp (h.c₀.vmul 0) |>.comp h.U₀.principal
  have h₁ := h.V₀.principal.comp (h.c₁.vmul 0) |>.comp h.U₁.principal
  unfold Sys.H Sys.G
  exact (h₀.cong_order (by norm_num)).add (h₁.cong_order (by norm_num))

section

variable [QTAPI] [Freq]
local notation "N" => Freq.N

omit [QTAPI] in
theorem sharp_cap_lb : 1 ≲[sharp] N ^ 2 :=
  .of_le (.of_forall zero_le_one) (Freq.huge.one_lt.mono fun h => one_le_pow₀ h.le)

theorem Good.lin_smooth (h : Good s) (k : ℕ) : OpSmooth 1 k (s.lin N) := by
  have j : OpSmooth 0 k (fun _ => lpLow (I := I) (N ^ 2)) :=
    .const (.lpLow sharp_cap_lb)
  unfold Sys.lin
  exact (j.comp ((h.H.smooth k).comp j)).cong_order (by norm_num)

theorem Good.lin_std (h : Good s) (t : Hy ℝ) : StdOp sharp 1 (s.lin N t) :=
  (h.lin_smooth 0).std t

theorem Good.lin_leading (h : Good s) (t : Hy ℝ) :
    Leading sharp 1 (s.lin N t)
      (fun z => lpLowSym (N ^ 2) z.2 ^ 2 • homCut (s.G t 0) z) := by
  classical
  have j := Leading.lpLow (n := 3) (I := I) sharp_cap_lb
  unfold Sys.lin
  refine ((j.comp ((h.H.leading t).comp j)).cong_order (by norm_num)).congr_sym ?_
  apply Ev.of_forall
  intro
  funext z
  simp only [Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one, smul_smul, pow_two]

theorem Good.src (h : Good s) : SourceGood (s.src N) := by
  unfold Sys.src
  exact {
    smooth := fun k => (h.d.smooth k).op (.const (.lpLow sharp_cap_lb))
    real := h.d.real.mono fun hr t =>
      (vflipConj_lpLow ..).trans (congrArg _ (hr t))
  }

end

/-! ## Regularity and Taylor on smooth states -/

omit [Fintype I] [Fintype J] in
theorem ord_nice {b : Budget} {d : ℕ} {A : Hy (FOp d I J)} (ha : OrdOp b m A)
    {x : Hy (FSeq d I)} (hx : NiceSeq x) : NiceSeq (A x) :=
  hx.map (fun s => ⟨_, (ha.bd s).maps⟩)

section

variable {x : Hy (FSeq 3 I)}

theorem Macro.nice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (ℝ → V 3 → E)} (h : Macro f) (t : Hy ℝ) :
    NicePer (f t) where
  per := h.per.mono fun h => h t
  smooth k := (h.smooth k).mono fun h => h.comp (contDiff_const.prodMk contDiff_id)

variable {paint : Paint} [paint.Law]

theorem SmoothSlot.nice [QTAPI] {S : Hy (Slot I J)} (h : SmoothSlot paint m S) (hx : NiceSeq x)
    (t : Hy ℝ) :
    NiceSeq (S.op t x) :=
  ord_nice (h.ink t).ord hx

theorem SlotGood.nice [QTAPI] {S : Hy (Slot I J)} (h : SlotGood m S) (hx : NiceSeq x)
    (t : Hy ℝ) :
    NiceSeq (S.op t x) :=
  h.weak.nice hx t

theorem SmoothSlot.nice_read [QTAPI] {S : Hy (Slot I J)} (h : SmoothSlot paint m S) (hx : NiceSeq x)
    (t : Hy ℝ) :
    NicePer (S.read t x) :=
  (h.nice hx t).vsynth

theorem SlotGood.nice_read [QTAPI] {S : Hy (Slot I J)} (h : SlotGood m S) (hx : NiceSeq x)
    (t : Hy ℝ) :
    NicePer (S.read t x) :=
  h.weak.nice_read hx t

theorem vmul_eq_fieldMul {M : Hy (V 3 → Matrix J I ℂ)} (hm : NicePer M) (hx : NiceSeq x) :
    Ev (vmulOp M x = vanalyze (fieldMul M (vsynth x))) := by
  filter_upwards [hx.synth_vmul hm, (hx.vmulOp_apply hm).vanalyze_vsynth] with _ h e
  exact e.symm.trans (congrArg _ (h.trans (funext (fieldMul_apply _ _)).symm))

theorem Coat.linear_eq [QTAPI] (h : Coat paint s) (hx : NiceSeq x) (t : Hy ℝ) :
    Ev (s.linear t x = s.H t x) := by
  filter_upwards [vmul_eq_fieldMul (h.c₀.cold.nice t) (h.U₀.nice hx t),
    vmul_eq_fieldMul (h.c₁.cold.nice t) (h.U₁.nice hx t)] with _ ha hb
  unfold Sys.linear Slot.deliver Sys.H
  exact congrArg₂ (· + ·) (congrArg (s.V₁.op t) ha.symm) (congrArg (s.V₀.op t) hb.symm)

theorem Good.linear_eq [QTAPI] (h : Good s) (hx : NiceSeq x) (t : Hy ℝ) :
    Ev (s.linear t x = s.H t x) :=
  h.coat.linear_eq hx t

/-- Full equation using the operator H on smooth real inputs. -/
theorem Coat.taylor_nice [QTAPI] (h : Coat paint s) (hx : NiceSeq x) (hr : Ev (vflipConj x = x))
    (t : Hy ℝ) :
    Ev (s.F t x = s.d t + s.H t x + s.Q t x x + s.T t x x x + s.rem t x) := by
  filter_upwards [h.taylor, h.linear_eq hx t, hr] with _ h e hr
  rw [h t x hr, e]

theorem Good.taylor_nice [QTAPI] (h : Good s) (hx : NiceSeq x) (hr : Ev (vflipConj x = x))
    (t : Hy ℝ) :
    Ev (s.F t x = s.d t + s.H t x + s.Q t x x + s.T t x x x + s.rem t x) :=
  h.coat.taylor_nice hx hr t

end

/-! ## More on frequency multipliers -/

section

variable {a : Hy (V 3 → Matrix J I ℂ)} {M : Hy (Λ 3 → Matrix J I ℂ)}

theorem two_le_freq_eucl {k : Λ 3} (hk : k ≠ 0) : 2 ≤ eucl (freq k) :=
  (le_mul_of_one_le_right (by norm_num) (by linarith only [Real.two_le_pi])).trans
    ((two_pi_le_norm_freq hk).trans (norm_le_eucl _))

/-- For a frequency multiplier we may ignore its value at zero even
for higher-order expansions, provided it is bounded. -/
theorem mmul_sub_qt_cut (hm : ‖M 0‖ ≲[sharp] 1)
    (he : Ev (∀ k, k ≠ 0 → M k = a (freq k))) (θ r : ℝ) :
    StdOp sharp r (mmulOp M - qt θ (homCut (fun z => a z.2))) := by
  let f : Hy (V 3 → Matrix J I ℂ) := fun ξ => homCut (fun z => a z.2) (0, ξ)
  change StdOp sharp r (mmulOp M - qt θ (fun z => f z.2))
  simp only [qt_freq, ← map_sub]
  refine .of_smoothing fun m => .mmul fun k => ?_
  simp only [Pi.sub_apply]
  by_cases h : Ev (k = 0)
  · refine Budget.Bound.trans (.of_ev_eq ?_) (hm.trans (.of_ev_eq ?_))
    · filter_upwards [h] with _ hk
      rw [hk, freq_zero, show f 0 = 0 from homCut_origin rfl, sub_zero]
    · filter_upwards [h] with _ hk
      rw [hk, sob_apply, freq_zero, brk_zero, Real.one_rpow]
  · refine Budget.Bound.trans (.of_ev_eq ?_) .zero
    filter_upwards [he, ev_not.mpr h] with _ e hk
    have hf : f (freq k) = a (freq k) := homCut_eq (two_le_freq_eucl hk)
    rw [hf, e k hk, sub_self, norm_zero]

theorem Principal.mmul (ha : HomGood m (fun (_ : ℝ) z => a z.2))
    (hr : Ev (RealOp (mmulOp M))) (hm : ‖M 0‖ ≲[sharp] 1)
    (he : Ev (∀ k, k ≠ 0 → M k = a (freq k))) :
    Principal m (fun _ => mmulOp M) (fun _ z => a z.2) :=
  .const ha hr ⟨ha.cut_sym 0, mmul_sub_qt_cut hm he 0 _⟩

end

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem homGood_eucl_rpow (m : ℝ) : HomGood m (fun (_ : P) z => eucl z.2 ^ m) where
  hom := .of_forall fun _ _ ξ _ r hr => by
    rw [eucl_smul, abs_of_pos hr, Real.mul_rpow hr.le (eucl_nonneg _), smul_eq_mul]
  per := .of_forall fun _ _ _ _ _ => rfl
  jet z hz :=
    (ShiftJet.of_jet (homGood_eucl.jet z hz)).post
      (AllJetAt.of_compact isCompact_singleton
        (fun _ h => Real.contDiffAt_rpow_const_of_ne ((Set.mem_singleton_iff.mp h) ▸ one_ne_zero))
        hz)

theorem homGood_inv_eucl : HomGood (-1) (fun (_ : P) z => (eucl z.2)⁻¹) := by
  simpa only [Real.rpow_neg_one] using homGood_eucl_rpow (P := P) (-1)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
