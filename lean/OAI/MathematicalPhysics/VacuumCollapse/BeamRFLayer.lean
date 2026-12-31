module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFBase
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Fixed
public import OAI.MathematicalPhysics.VacuumCollapse.BeamFIOAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAPI

/-!
# Smooth atlas operator families with local principal symbol
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf LightFocusing.Beam
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {Y : Mfd 3} [Pack Y] {m n : ℝ} {b : Budget}

section
variable {r s : Rad}

lemma SmoothBranching.Stat.Rf.OpSmooth.mono_rad {k : ℕ} {A : Hy (ℝ → FOp 3 I J)}
    (h : OpSmooth m k A (paint Y r)) (hrs : r ≤ s) :
    OpSmooth m k A (paint Y s) :=
  DChain.mono h (fun _ g t => FIO.mono_rad (g t) hrs)

lemma SmoothBranching.Stat.Rf.SmoothSlot.mono_rad {S : Hy (Slot I J)}
    (h : SmoothSlot (paint Y r) m S) (hrs : r ≤ s) :
    SmoothSlot (paint Y s) m S where
  smooth k := (h.smooth k).mono_rad hrs
  real := h.real
  top := h.top

variable {T : Hy (FOp 3 I J)} {c : Hy (MSym 3 I J)}

lemma SmoothBranching.Stat.Rf.HomGood.front {P : Paint} [P.Law] {a : Hy (ℝ → MSym 3 I J)}
    (ha : HomGood m a) (t : Hy ℝ) (h : Lead P sharp m T c)
    (e : ∀ z : Hy (PS 3), 1 ≺[sharp] brk z.2 → Ev (c z = a t z)) :
    Lead P sharp m T (homCut (a t)) :=
  h.congr_high (ha.cut_sym t) fun z hz =>
    ((e z hz).and (homCut_high (a t) hz)).mono fun ⟨e, eq⟩ => e.trans eq.symm

end

namespace LightFocusing.Beam.RF.Layer

variable {A A' : ℝ → FOp 3 I J} {a a' : ℝ → MSym 3 I J}
  {B : ℝ → FOp 3 J K} {c : ℝ → MSym 3 J K}

lemma slot (h : Layer Y m A a) : SmoothSlot (paint Y .core) m ⟨A, a⟩ :=
  ⟨h.smooth, .of_forall h.real, h.top⟩

lemma cong_order (h : Layer Y m A a) (e : m = n) : Layer Y n A a := e ▸ h

variable [FIO.API]

lemma congr_sym (h : Layer Y m A a) (e : ∀ t x ξ, ξ ≠ 0 → a t (x, ξ) = a' t (x, ξ)) :
    Layer Y m A a' where
  smooth := h.smooth
  real := h.real
  top := h.top.congr (.of_forall e)
  parity t x ξ hn := by
    rw [← e t x _ (neg_ne_zero.mpr hn), ← e t x _ hn, h.parity t x _ hn]
  front t :=
    (h.top.congr (.of_forall e)).front t (h.front t) fun z hz =>
      ((homCut_high (a t) hz).and (ne_zero_of_high hz)).mono fun ⟨g, hn⟩ =>
        g.trans (e t z.1 z.2 hn)

lemma of_principal (h : Principal m A a)
    (hr : ∀ t x ξ, ξ ≠ 0 → a t (x, -ξ) = (a t (x, ξ)).map conj) :
    Layer Y m A a where
  smooth k := (h.smooth k).widen
  real := ev_const.mp h.real
  top := h.top
  parity := hr
  front t := .of_leading (h.leading t)

lemma of_lower (h : ∀ k, OpSmooth (m - 1) k A (paint Y .core)) (hr : ∀ t, RealOp (A t)) :
    Layer Y m A 0 where
  smooth k := (h k).mono_order (sub_le_self _ zero_le_one)
  real := hr
  top := .zero
  parity _ _ _ _ := Matrix.ext fun _ _ => (map_zero conj).symm
  front t := HomGood.zero.front t (.of_lower ((h 0).ink t)) fun _ _ => .of_forall rfl

lemma lift (h : Layer Y m A a) (le : m ≤ n - 1) : Layer Y n A 0 :=
  .of_lower (fun k => (h.smooth k).mono_order le) h.real

lemma const {T : FOp 3 I J} {a : MSym 3 I J}
    (ha : HomGood m (fun _ : ℝ => a)) (hr : RealOp T)
    (hp : ∀ x ξ, ξ ≠ 0 → a (x, -ξ) = (a (x, ξ)).map conj)
    (h : FTop Y .core sharp m T (homCut a)) :
    Layer Y m (fun _ => T) (fun _ => a) where
  smooth _ := .steady h.fio
  real _ := hr
  top := ha
  parity _ := hp
  front _ := h

lemma vmul {f : ℝ → V 3 → Matrix J I ℂ} (h : Macro f) (hr : ∀ t x, RealMatrix (f t x)) :
    Layer Y 0 (fun t => vmulOp (f t)) (fun t z => f t z.1) :=
  .of_principal (.vmul h (.of_forall hr)) fun t x _ _ => (Matrix.ext (hr t x)).symm

lemma matrix {M : Matrix J I ℂ} (hr : RealMatrix M) :
    Layer Y 0 (fun _ => mmulOp (fun _ => M)) (fun _ _ => M) :=
  .of_principal (.matrix (.const _) (.of_forall hr)) fun _ _ _ _ => (Matrix.ext hr).symm

lemma id [DecidableEq I] : Layer Y 0 (fun _ => (LinearMap.id : FOp 3 I I)) 1 :=
  .of_principal .id fun _ _ _ _ => Matrix.ext fun i j => by simp [Matrix.one_apply]

lemma add (h : Layer Y m A a) (g : Layer Y m A' a') :
    Layer Y m (A + A') (a + a') where
  smooth k := (h.smooth k).add (g.smooth k)
  real t := (h.real t).add (g.real t)
  top := h.top.add g.top
  parity t x ξ hn := by
    simp only [Pi.add_apply, h.parity t x ξ hn, g.parity t x ξ hn]
    exact Matrix.ext fun _ _ => (map_add conj ..).symm
  front t :=
    (h.top.add g.top).front t ((h.front t).add (g.front t)) fun _ hz =>
      ((homCut_high (a t) hz).and (homCut_high (a' t) hz)).mono fun ⟨e, e'⟩ =>
        congrArg₂ (· + ·) e e'

lemma comp [QTAPI] (g : Layer Y n B c) (h : Layer Y m A a) :
    Layer Y (n + m) (fun t => B t ∘ₗ A t) (fun t z => c t z * a t z) where
  smooth k := (g.smooth k).comp (h.smooth k)
  real t := (g.real t).comp (h.real t)
  top := g.top.mm h.top
  parity t x ξ hn := by rw [g.parity t x ξ hn, h.parity t x ξ hn, Matrix.map_mul]
  front t :=
    (g.top.mm h.top).front t ((g.front t).comp (h.front t)) fun _ hz =>
      ((homCut_high (c t) hz).and (homCut_high (a t) hz)).mono fun ⟨e, e'⟩ =>
        congrArg₂ (· * ·) e e'

lemma rsmul (h : Layer Y m A a) (c : ℝ) : Layer Y m (c • A) (c • a) := by
  have top : HomGood m (c • a) :=
    (HomGood.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (.const (.const _)) h.top).cong_degree
      (zero_add _)
  refine ⟨fun k => (h.smooth k).rsmul (.const _), ?_, top, ?_, ?_⟩
  · intro t u
    exact (map_smul vflipConj c _).trans (congrArg (c • ·) (h.real t u))
  · intro t x ξ hn
    simp only [Pi.smul_apply, h.parity t x ξ hn]
    exact Matrix.ext fun _ _ => (map_smul Complex.conjCLE c _).symm
  · exact fun t => top.front t ((h.front t).rsmul (.const _)) fun _ hz =>
      (homCut_high (a t) hz).mono fun e => congrArg (c • ·) e

end LightFocusing.Beam.RF.Layer

/-! ## Descent estimates (fixed families) -/

omit [Fintype I] [Fintype J] in
lemma SmoothBranching.Micro.OrdOp.rapid_fixed {d : ℕ} {T : FOp d I J} (h : OrdOp b m T)
    {u} (hu : VRapid u) : VRapid (T u) := by
  intro s
  obtain ⟨_, _, h⟩ := h s
  exact ev_const.mp (h.mono fun h => h.maps.ap (hu _))

lemma LightFocusing.Beam.RF.Layer.rapid [FIO.API]
    {A : ℝ → FOp 3 I J} {a} (h : Layer Y m A a)
    (t : ℝ) {u} (hu : VRapid u) : VRapid (A t u) :=
  (h.front t).fio.ord.rapid_fixed hu

lemma SmoothBranching.Ultra.Budget.uniform_std (b : Budget) {α : Type*} [Nonempty α]
    (p : α → Prop) (f g : α → ℝ)
    (h : ∀ x : Hy α, Ev (p x) → f x ≲[b] g x) (x : Hy α) (hx : Ev (p x)) :
    f x ≲ g x := by
  have : ∃ C, 0 < C ∧ ∀ y, p y → |f y| ≤ C * |g y| := by
    obtain ⟨_, _, hp, hv⟩ := b.uniform p f g h
    exact ev_const.mp ((hp.and hv).mono fun hi => ⟨_, hi⟩)
  obtain ⟨C, hp, hv⟩ := this
  exact ⟨C, hp, hx.mono fun hi => hv _ hi⟩

lemma SmoothBranching.Stat.Rf.HomGood.val_std {P E : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : P → PS 3 → E} (h : HomGood m a)
    (p : Hy P) (x ξ : Hy (V 3)) (hn : Ev (ξ ≠ 0)) :
    ‖a p (x, ξ)‖ ≲ eucl ξ ^ m :=
  sharp.uniform_std (α := P × PS 3) (·.2.2 ≠ 0)
    (fun y => ‖a y.1 y.2‖) (fun y => eucl y.2.2 ^ m)
    (fun y => h.val y.1 y.2.1 y.2.2) (p, x, ξ) hn

end
end

end OAI.MathematicalPhysics.VacuumCollapse
