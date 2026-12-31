module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy.Rough.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power.RfEnergyWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.FreezeDef
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power.RfEnergyInsertion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power.RfEnergyPropagation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Sound

/-!
# Generator comparison and the EnergyAPI

Estimate the potential model error before applying the weights.
Use a small field calculus: the low input has cheap slot-fields in sup,
and one extra slot with the test input is estimated in L². In the
quadratic and cubic vertices only terms with the high input in the top
slot matter. They match coefficient division of the rough model,
with enough powers in the error since the propagator frequency cutoff
is N².

Finally assemble all (single-propagator) energy estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix FilterAll

section
namespace Rf.Energy.Compare

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Moser Rough

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Cheap in square norm; also in sup if p. -/
structure Cheap (p : Prop) (v : Hy (Fabric E)) (A : Hy ℝ) : Prop where
  nice : NicePer v
  sq : Sq v A
  sup : p → ∀ x : Hy (V 3), ‖v x‖ ≲[sharp] A

/-- Also cheap after charging q for one derivative. -/
structure Span (p : Prop) (q : Hy ℝ) (v : Hy (Fabric E)) (A : Hy ℝ) : Prop extends Cheap p v A where
  step (i) : Cheap p (pd i v) (q*A)

variable {v v' : Hy (Fabric E)} {w : Hy (Fabric F)} {p : Prop}
  {q A B : Hy ℝ}

lemma Cheap.congr (h : Cheap p v A) (e : Ev (v = v')) : Cheap p v' A where
  nice := h.nice.congr e
  sq := h.sq.congr e
  sup u x := (by_eq (e.mono fun g => by rw [← g])).trans (h.sup u x)

lemma Cheap.trans (h : Cheap p v A) (e : A ≲[sharp] B) : Cheap p v B :=
  ⟨h.nice, h.sq.trans e, fun u x => (h.sup u x).trans e⟩

lemma Cheap.everywhere (h : NicePer v) (g : ∀ x : Hy (V 3), ‖v x‖ ≲[sharp] A) :
    Cheap True v A where
  nice := h
  sq := by
    have a := Sq.one.smul A
    simp only [mul_one] at a
    exact a.dom h.per h.continuous (by simpa using g)
  sup _ := g

lemma Cheap.add (h : Cheap p v A) (g : Cheap p v' A) : Cheap p (v+v') A where
  nice := h.nice.add g.nice
  sq := h.sq.plus g.sq
  sup u x := (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))).trans
    ((h.sup u x).add (g.sup u x))

lemma Cheap.bi [FiniteDimensional ℝ F] (h : Cheap True v A) (g : Cheap p w B)
    (L : E →L[ℝ] F →L[ℝ] H) :
    Cheap p (fun x => L (v x) (w x)) (A*B) := by
  have n := h.nice.bilinear g.nice L
  have d (x : Hy (V 3)) : ‖L (v x) (w x)‖ ≲[sharp] A * ‖w x‖ :=
    (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm₂ ..))).trans
      (.mul (.mul_left (.const _) (h.sup trivial x)) .rfl)
  exact ⟨n, (g.sq.norm.smul A).dom n.per n.continuous d,
    fun u x => (d x).trans (.mul .rfl (g.sup u x))⟩

lemma Span.bi [FiniteDimensional ℝ F] (h : Span True q v A) (g : Span p q w B)
    (L : E →L[ℝ] F →L[ℝ] H) :
    Span p q (fun x => L (v x) (w x)) (A*B) where
  toCheap := h.toCheap.bi g.toCheap L
  step i := by
    have a := (h.step i).bi g.toCheap L
    have b := h.toCheap.bi (g.step i) L
    simp only [mul_assoc] at a
    exact (a.add (b.trans (by_eq (.of_forall (mul_left_comm ..))))).congr
      (filter_all _i => funext fun x =>
        (pd_bilinear L ((¡(nice_diff h.nice)) x) ((¡(nice_diff g.nice)) x)).symm)

lemma Span.scale {r : Hy ℝ} (h : Span p q v A) (e : q ≲[sharp] r) : Span p r v A :=
  ⟨h.toCheap, fun i => (h.step i).trans (e.mul .rfl)⟩

lemma Span.trans (h : Span p q v A) (e : A ≲[sharp] B) : Span p q v B :=
  ⟨h.toCheap.trans e, fun i => (h.step i).trans (.mul .rfl e)⟩

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

local infixr:70 " ⊠ " => fieldBox

variable {a : Hy (Fabric (Arr I))} {b : Hy (Fabric (Arr J))}

lemma Span.box (h : Span True q a A) (g : Span p q b B) :
    Span p q (a ⊠ b) (A*B) :=
  h.bi g productVec

lemma Span.box' (h : Span p q a A) (g : Span True q b B) :
    Span p q (a ⊠ b) (A*B) :=
  (g.bi h (productVec (I := I) (J := J)).flip).trans (by_eq (.of_forall (mul_comm ..)))

lemma Cheap.box (h : Cheap True a A) (g : Cheap p b B) :
    Cheap p (a ⊠ b) (A*B) :=
  h.bi g productVec

lemma Cheap.box' (h : Cheap p a A) (g : Cheap True b B) :
    Cheap p (a ⊠ b) (A*B) :=
  (g.bi h (productVec (I := I) (J := J)).flip).trans (by_eq (.of_forall (mul_comm ..)))

abbrev Token (u : Hy (FSeq 3 I)) := OBall sharp 1 u 1
abbrev Cloth (C : Hy (Fabric E)) := Span True 1 C 1

variable {Pa : Paint} [Pa.Law]
variable {t : Hy ℝ} {S : Hy (Slot J K)} {C : Hy (Fabric (Matrix J I ℂ))}

lemma cash₀ [QTAPI] (g : SmoothSlot Pa 0 S) (c : Cloth C)
    (h : Cheap p a A) (pay : A ≲[sharp] 1) :
    Token (S.deliver t C a) := by
  unfold Slot.deliver
  apply ink_charge (g.ink t)
  apply GBound.tor_vanalyze
  simp only [sob_zero]
  exact (c.toCheap.bi h applyMv).sq.trans (.mul_left .rfl pay)

lemma cash₁ [QTAPI] (g : SmoothSlot Pa 1 S) (c : Cloth C)
    (e : 1 ≲[sharp] q) (h : Span p q a A) (pay : q*A ≲[sharp] 1) :
    Token (S.deliver t C a) := by
  unfold Slot.deliver
  have w : Span p q (fieldMul C a) A :=
    ((c.scale e).bi h applyMv).trans (.mul_left .rfl .rfl)
  apply ink_charge (g.ink t)
  apply GBound.tor_vanalyze
  simp only [show sob (n := 3) 1 = sob (0+1) from by rw [zero_add]]
  refine GBound.tor_pd_up ?_ (by simpa using w.nice.smooth 1) ?_
  · simp only [sob_zero]
    exact w.sq.trans (by simpa only [one_mul] using (e.mul .rfl).trans pay)
  · intro i
    simp only [sob_zero]
    exact (w.step i).sq.trans pay

structure Guide (v : Hy (Fabric E)) : Prop where
  smooth (k : ℕ) : Ev (ContDiff ℝ k v)
  slope (i : Fin 3) (x : Hy (V 3)) : ‖pd i v x‖ ≲[sharp] 1

lemma Guide.diff (h : Guide v) : Ev (Differentiable ℝ v) :=
  (h.smooth 1).mono fun g => g.differentiable (by simp)

lemma Guide.free (t : Hy ℝ) : Guide (fun x => (t,x)) where
  smooth _ := .of_forall (contDiff_const.prodMk contDiff_id)
  slope i x := (by_eq (.of_forall (by
    intro
    rw [pd_prodMk (differentiableAt_const t) differentiableAt_id, pd_const]
    change ‖((0 : ℝ), pd i id x)‖ = _
    rw [pd_id]))).trans (.const _)

lemma Guide.pair (h : Guide v) (g : Guide w) : Guide (fun x => (v x, w x)) where
  smooth k := filter_all _i => (¡(h.smooth k)).prodMk ¡(g.smooth k)
  slope i x := (by_eq (filter_all _i => by
    rw [pd_prodMk ((¡h.diff) x) ((¡g.diff) x), Prod.norm_def])).trans
      ((h.slope i x).max (g.slope i x))

lemma Guide.map (h : Guide v) (L : E →L[ℝ] F) : Guide (L ∘ v) where
  smooth k := (h.smooth k).mono fun g => L.contDiff.comp g
  slope i x := (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (h.diff.mono fun d => by
    rw [Function.comp_def, pd_clm_comp L (d x)]
    exact L.le_opNorm _)).trans (.mul_left (.const _) (h.slope i x))

lemma Guide.cloth (h : Guide v) {f : Hy (E → F)}
    (jet : ∀ z : Hy E, AllJetAt sharp 1 f z) (per : Ev (TPer (f ∘ v))) :
    Cloth (f ∘ v) := by
  have n : NicePer (f ∘ v) := ⟨per, fun k => by
    simp only [contDiff_iff_contDiffAt]
    exact ev_forall.mpr fun x => filter_all _i =>
      (¡((jet (v x) k).cd)).comp x (¡(h.smooth k)).contDiffAt⟩
  refine ⟨.everywhere n (fun x => (jet (v x)).val), fun i => .everywhere (n.pd i) fun x =>
    (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans
      ((jet (v x)).fderiv.val.mul (h.slope i x))⟩
  exact filter_all _i => by
    rw [pd_comp ((¡((jet (v x) 1).cd)).differentiableAt (by simp)) ((¡h.diff) x)]
    exact ContinuousLinearMap.le_opNorm ..

lemma of_macro {f : Hy (ℝ → V 3 → E)} (h : Macro f) : Cloth (f t) :=
  (Guide.free t).cloth h.jet (h.per.mono fun g => g t)

lemma Guide.param (h : Guide v) (hp : Ev (TPer v))
    {f : Hy (ℝ → V 3 → E → F)} (g : MacroParam f) :
    Cloth (fun x => f t x (v x)) :=
  ((Guide.free t).pair h).cloth g.jet (filter_all _i => fun x k => by
    simp only [Function.comp_apply, (¡g.per) t x k, (¡hp) x k])

/-! ## Term comparison by fields at their allotted scales

In an input `u` already restricted by the low cutoff (and J), take
all slot-field costs in sup. The lower slot size ε must gain enough
to handle the cubic error in the coefficient, with frequency up to
scale q. It also suffices for directly dropping all positive orders
in ε when acting on frequencies only up to σ.

High input `y` has slot-field costs in square norm; when read
through the lower slot it receives a gain `d` paying for size σ
on the other slots of the low argument. -/

variable {X : Indices}

structure Soft (Pa : Paint) (s : Hy (Sys I X)) (t σ ε : Hy ℝ) (u : Hy (FSeq 3 I)) : Prop where
  good : Coat Pa s
  one : 1 ≲[sharp] σ
  fine : σ*ε ≲[sharp] 1
  real : Ev (vflipConj u = u)
  l : Span True σ (s.L.read t u) ε
  mid : Span True σ (s.U₀.read t u) 1
  hi : Cheap True (s.U₁.read t u) σ

structure Shot (s : Hy (Sys I X)) (t q : Hy ℝ) (y : Hy (FSeq 3 I)) : Prop where
  nice : NiceSeq y
  mid : Span False q (s.U₀.read t y) 1
  hi : Cheap False (s.U₁.read t y) q

structure High (s : Hy (Sys I X)) (t σ q d : Hy ℝ) (y : Hy (FSeq 3 I)) : Prop
    extends Shot s t q y where
  scale : σ ≲[sharp] q
  fine : σ*d ≲[sharp] 1
  l : Span False σ (s.L.read t y) d

variable {s : Hy (Sys I X)} {σ ε d : Hy ℝ} {u y : Hy (FSeq 3 I)}

def Close (u y : Hy (FSeq 3 I)) := Token (u-y)

omit [Fintype I] in
lemma Close.of (e : Ev (u = y)) : Close u y :=
  RBall.zero.congr (e.mono fun g => (sub_eq_zero.mpr g).symm)

section
omit [Fintype I]
variable {z w' : Hy (FSeq 3 I)}

lemma Close.trans (h : Close u y) (k : Close y z) : Close u z :=
  (RBall.add h k).congr (.of_forall (sub_add_sub_cancel ..))

lemma Close.add (h : Close u y) (k : Close z w') : Close (u+z) (y+w') :=
  (RBall.add h k).congr (.of_forall (sub_add_sub_comm ..))

lemma Close.pass (h : Close u y) (k : Token z) : Close u (y+z) :=
  (RBall.sub h k).congr (.of_forall (sub_sub ..))

lemma Close.trim (e : Ev (u = y + z)) (k : Token z) : Close u y :=
  k.congr (e.mono fun g => by change z = u-y; rw [g, add_sub_cancel_left])

lemma Close.cap (h : Close u y) (p : Hy ℝ) : Close (lpLow p u) (lpLow p y) :=
  ((RBd.of_ball (.of_forall (lpLow_bd p _))).ap₁ h).congr (.of_forall (map_sub ..))

end

omit [Pa.Law] in
lemma Soft.coeff (h : Soft Pa s t σ ε u)
    {c : Hy (Coeff X J K)} (g : CoeffGood c) : Cloth (s.coeff t u c) := by
  have w : Guide (s.L.read t u) :=
    ⟨h.l.nice.smooth, fun i x => ((h.l.step i).sup trivial x).trans h.fine⟩
  exact (w.map takeReal).param (.of_forall (per_b s t u)) g.toMacroParam

def cell (U : Slot I J) (V : Slot K I) (t : ℝ)
    (c : Fabric (Matrix K J ℂ)) (y : FSeq 3 I) :=
  V.op t (vmulOp c (U.op t y))

abbrev strip (c : Coeff X J K) := fun t x => divide (c t x)

variable {U : Hy (Slot I J)} {m : ℝ} {c : Hy (Coeff X J K)}
variable [QTAPI]

lemma cell_eq (g : SmoothSlot Pa m U) {C : Hy (Fabric (Matrix K J ℂ))} (hc : Cloth C)
    (n : NiceSeq y) (V : Hy (Slot K I)) :
    Ev (cell U V t C y = V.deliver t C (U.read t y)) := by
  have sm := ink_nice (g.ink t) n
  exact filter_all _i => by
    rw [cell, vmulOp_eq_vanalyze (matLp ¡hc.nice.continuous _) ¡sm.summable, Slot.deliver]
    rfl

omit [QTAPI] [Pa.Law] in
lemma Soft.step (h : Soft Pa s t σ ε u) (g : CoeffGood c)
    (V : Hy (Slot K I)) (w : Hy (Fabric (Arr J))) :
    Ev (V.deliver t (s.coeff t u c) w = V.deliver t (cold c t) w +
      V.deliver t (s.coeff t u (strip c)) (s.L.read t u ⊠ w)) :=
  filter_all _i => V.expand s t u ((¡h.good.L.real) t) ¡h.real ¡g.slice_one w

lemma Soft.edge (h : Soft Pa s t σ ε u) (n : NiceSeq y)
    (hu : SmoothSlot Pa m U) (g : CoeffGood c) (V : Hy (Slot K I)) :
    Ev (cell U V t (s.coeff t u c) y =
      cell U V t (cold c t) y +
      V.deliver t (s.coeff t u (strip c)) (s.L.read t u ⊠ U.read t y)) := by
  filter_upwards [cell_eq (t := t) hu (h.coeff g) n V,
    cell_eq (t := t) hu (of_macro (t := t) g.cold) n V, h.step g V (U.read t y)]
    with _ a b e
  rw [a,b,e]

lemma Soft.trace (h : Soft Pa s t σ ε u) (n : NiceSeq y)
    (hu : SmoothSlot Pa m U) (g : CoeffGood c) (V : Hy (Slot K I))
    (rest : Token (V.deliver t (s.coeff t u (strip (strip (strip c))))
      (s.L.read t u ⊠ s.L.read t u ⊠ s.L.read t u ⊠ U.read t y))) :
    Close (cell U V t (s.coeff t u c) y)
      (cell U V t (cold c t) y +
        V.deliver t (cold (strip c) t) (s.L.read t u ⊠ U.read t y) +
        V.deliver t (cold (strip (strip c)) t) (s.L.read t u ⊠ s.L.read t u ⊠ U.read t y)) := by
  refine .trim ?_ rest
  filter_upwards [h.edge n hu g V, h.step g.divide V (s.L.read t u ⊠ U.read t y),
    h.step g.divide.divide V (s.L.read t u ⊠ s.L.read t u ⊠ U.read t y)]
    with _ a b d
  rw [a,b,d]
  simp only [add_assoc]

lemma Soft.small (h : Soft Pa s t σ ε u) (r : Shot s t σ y) :
    Close (principalPart s t (s.b t u) y) (s.H t y) := by
  have g := h.good
  unfold principalPart Sys.H
  exact (Close.trim (h.edge r.nice g.U₀ g.c₀ s.V₁)
      (cash₁ g.V₁ (h.coeff g.c₀.divide) h.one (h.l.box r.mid)
        (by simpa using h.fine))).add
    (Close.trim (h.edge r.nice g.U₁ g.c₁ s.V₀)
      (cash₀ g.V₀ (h.coeff g.c₁.divide) (h.l.toCheap.box r.hi)
        ((by_eq (.of_forall (mul_comm ..))).trans h.fine)))

omit [QTAPI] in
private lemma glue {G : Type} [AddCommMonoid G] (a b c d e f g h : G) :
    a + c + f + (b + d + g) + e + h =
      a + b + (c + d + e) + (f + g + h) := by ac_rfl

omit [QTAPI] [Pa.Law] in
lemma Soft.flat (h : Soft Pa s t σ ε u) : Span True σ (s.L.read t u) 1 :=
  h.l.trans (by simpa using (h.one.mul .rfl).trans h.fine)

lemma Soft.match_raw (h : Soft Pa s t σ ε u) (r : High s t σ q d y)
    (cube : ε^3*q ≲[sharp] 1) :
    Close (principalPart s t (s.b t u) y)
      (s.H t y + s.rawQ t u y + s.rawT t u u y) := by
  have l := h.l.scale r.scale
  have g := h.good
  have a := h.trace r.nice g.U₀ g.c₀ s.V₁
    (cash₁ g.V₁ (h.coeff g.rem₀) (h.one.trans r.scale)
      (l.box (l.box (l.box r.mid)))
      ((by_eq (.of_forall (by intro; ring))).trans cube))
  have b := h.trace r.nice g.U₁ g.c₁ s.V₀
    (cash₀ g.V₀ (h.coeff g.rem₁)
      (l.toCheap.box (l.toCheap.box (l.toCheap.box r.hi)))
      ((by_eq (.of_forall (by intro; ring))).trans cube))
  have c := h.mid.toCheap.box r.mid.toCheap
  have e := cash₀ (t := t) g.V₀ (of_macro (t := t) g.q₂) c (.const _)
  have f := cash₀ (t := t) g.V₀ (of_macro (t := t) g.t₂) (h.flat.toCheap.box c) (.const _)
  unfold principalPart
  refine (((a.add b).pass e).pass f).trans (.of (.of_forall ?_))
  intro
  rw [s.rawQ_deliver, s.rawT_deliver, Sys.H]
  exact glue ..

lemma Soft.reversals (h : Soft Pa s t σ ε u) (r : High s t σ q d y) :
    Token (s.rawQ t y u) ∧ Token (s.rawT t y u u) ∧ Token (s.rawT t u y u) := by
  have g := h.good
  have yd := r.l.toCheap.trans (by simpa using (h.one.mul .rfl).trans r.fine)
  have f : d*σ ≲[sharp] 1 := (by_eq (.of_forall (mul_comm ..))).trans r.fine
  have a := r.l.box' h.mid
  have b := r.l.toCheap.box' h.hi
  have c := r.mid.toCheap.box' h.mid.toCheap
  simp only [Sys.rawQ_deliver, Sys.rawT_deliver]
  refine ⟨.add (.add ?_ ?_) ?_, .add (.add ?_ ?_) ?_, .add (.add ?_ ?_) ?_⟩
  · exact cash₁ g.V₁ (of_macro g.q₀) h.one a (by simpa using r.fine)
  · exact cash₀ g.V₀ (of_macro g.q₁) b f
  · exact cash₀ g.V₀ (of_macro g.q₂) c (.const _)
  · exact cash₁ g.V₁ (of_macro g.t₀) h.one (r.l.box' (h.flat.box h.mid))
      (by simpa using r.fine)
  · exact cash₀ g.V₀ (of_macro g.t₁) (r.l.toCheap.box' (h.flat.toCheap.box h.hi))
      (by simpa using f)
  · exact cash₀ g.V₀ (of_macro g.t₂) (yd.box' (h.mid.toCheap.box h.mid.toCheap)) (.const _)
  · exact cash₁ g.V₁ (of_macro g.t₀) h.one (h.flat.box a) (by simpa using r.fine)
  · exact cash₀ g.V₀ (of_macro g.t₁) (h.flat.toCheap.box b) (.mul_left .rfl f)
  · exact cash₀ g.V₀ (of_macro g.t₂) (h.flat.toCheap.box c) (.const _)

lemma Soft.high (h : Soft Pa s t σ ε u) (r : High s t σ q d y)
    (cube : ε^3*q ≲[sharp] 1) :
    Close (principalPart s t (s.b t u) y)
      (s.H t y + (2:ℂ) • s.Q t u y + (3:ℂ) • s.T t u u y) := by
  obtain ⟨a,b,c⟩ := h.reversals r
  refine ((((h.match_raw r cube).pass a).pass b).pass c).trans (.of (.of_forall ?_))
  intro
  rw [Sys.Q, Sys.T, sym₂_apply, sym₃_apply]
  module

/-! ## Field estimates -/

variable {T : Hy (FOp 3 I J)}

lemma cheap_test (n : NiceSeq y) (b : OBall sharp (vsob m) y A) (g : InkOp Pa sharp m T) :
    Cheap False (vsynth (T y)) A :=
  ⟨(ink_nice g n).vsynth, ink_sq g n b, False.elim⟩

lemma span_test (n : NiceSeq y) {l : ℝ} (b : OBall sharp (vsob m) y A)
    (c : OBall sharp (vsob l) y (q*A)) (g : SmoothSlot Pa m U) (e : 1 + m = l) :
    Span False q (U.read t y) A where
  toCheap := cheap_test n b (g.ink t)
  step i := (cheap_test n c (((InkOp.diff (a := Pa) i).comp (g.ink t)).cong_order e)).congr
    (((ink_nice (g.ink t) n).pd_vsynth i).mono fun e => e.symm)

lemma make_shot (g : Coat Pa s) (n : NiceSeq y)
    (b : OBall sharp (vsob 0) y 1) (c : OBall sharp (vsob 1) y q) : Shot s t q y where
  nice := n
  mid := span_test n b (by simpa using c) g.U₀ (add_zero _)
  hi := cheap_test n c (g.U₁.ink t)

variable [Freq] [Later] {f : Flavor}

local notation "N" => Freq.N

lemma span_soft (h : SoftInput f u) {l : ℝ} (b : OBall sharp (vsob l) u A)
    (g : SmoothSlot Pa m U) (e : 1.5025 + m ≤ l) :
    Span True (f.nu N) (U.read t u) A where
  toCheap := .everywhere (ink_nice (g.ink t) h.nice).vsynth
    (eye_ink (g.ink t) b e)
  step i := by
    have d := (InkOp.diff (a := Pa) i).comp (g.ink t)
    have k := Cheap.everywhere (ink_nice d h.nice).vsynth
      (eye_ink d (soft_pay h.supp b rfl) (by linarith))
    exact (k.congr (((ink_nice (g.ink t) h.nice).pd_vsynth i).mono fun e => e.symm)).trans
      ((crisp (mu_nu f)).bound.mul .rfl)

lemma make_soft (g : Coat Pa s) (h : SoftInput f u) (r : Ev (vflipConj u = u)) :
    Soft Pa s t (f.nu N) (radius N / N) u where
  good := g
  one := from_one (nu_one f)
  fine := (by_eq (.of_forall (mul_comm ..))).trans (sand_nu f).bound
  real := r
  l := span_soft h h.sob g.L (by norm_num)
  mid := span_soft h h.midSob g.U₀ (by norm_num)
  hi := .everywhere (ink_nice (g.U₁.ink t) h.nice).vsynth
    (fun x => (h.upper (g.U₁.ink t) x).trans (crisp (mu_nu f)).bound)

section
omit [Freq] [Later]

abbrev Test (y : Hy (FSeq 3 I)) := OBall sharp (vsob 0) y 1

omit [QTAPI] [Fintype I] in
lemma Test.cap (b : Test y) (q : Hy ℝ) : Test (lpLow q y) :=
  (RBd.of_ball (.of_forall (lpLow_bd q _))).ap₁ b

lemma make_low (g : Coat Pa s) (p : Ev (1 ≤ q))
    (w : Ev (Supported (fball (3*q)) y)) (b : Test y) : Shot s t q y := by
  have d := (RBd.of_ball (p.mono fun h => fball_raises
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (zero_le_one.trans h)) _)).ap b
  simp only [zero_add, mul_one] at d
  exact make_shot g (fun _ => w.mono fun r => (r.finSupp (finite_fball _)).fits _) b
    ((d.congr (w.mono fun r => r.proj)).trans (.mul_left (.const _) .rfl))

omit [QTAPI] [Fintype I] in
lemma gated (p : Ev (1 ≤ σ)) (w : Ev (Supported (fball σ)ᶜ y)) (b : Test y) :
    OBall sharp (vsob (-1)) y (σ⁻¹*1) := by
  refine b.dom_mul fun i => Budget.Bound.of_le
    (.of_forall (mul_nonneg ((vsob _).nonneg _) (norm_nonneg _))) ?_
  exact filter_all _i => by
    by_cases lo : i ∈ fball σ
    · simp [(¡w) _ (not_not.mpr lo)]
    simp only [vsob_zero, Wt.one_apply, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    change brk _ ^ (-1:ℝ) ≤ _
    rw [Real.rpow_neg_one]
    exact inv_anti₀ (zero_lt_one.trans_le ¡p) (le_of_not_ge lo)

end

local notation "J₂" => lpLow (N^2)

omit [QTAPI] [Later] in
lemma cap_big : Ev (1 ≤ N^2) := big.mono fun g => one_le_pow₀ g

lemma make_high (g : Coat Pa s) (f : Flavor) (b : Test y) :
    High s t (f.nu N) (N^2) ((f.nu N)⁻¹) (J₂ (gate f N y)) := by
  have src : Test (gate f N y) := (RBd.of_ball (.of_forall (gate_bd f N _))).ap₁ b
  have test := src.cap (N^2)
  have w : Shot s t (N^2) (J₂ (gate f N y)) :=
    make_low g cap_big (cap_big.mono fun g => supported_lpLow g _) test
  have e := (nu_one f).mono fun g => mul_inv_cancel₀ (zero_lt_one.trans_le g).ne'
  have d := gated (nu_one f) (big.mono fun g => (supported_gate f g _).lpLow (N^2)) test
  simp only [mul_one] at d
  exact ⟨w, (crisp (by fgrow [nu_freq f, big])).bound, by_eq e,
    span_test w.nice d (test.trans (by_eq (e.mono Eq.symm))) g.L (by norm_num)⟩

omit [Later] in
lemma make_low_cap (g : Coat Pa s) (f : Flavor) (b : Test y) :
    Shot s t (f.nu N) (J₂ (lpLow (f.nu N) y)) :=
  make_low g (nu_one f) ((nu_one f).mono fun g => (supported_lpLow g y).lpLow _)
    ((b.cap _).cap _)

variable {Z : Hy ℝ} {r : Hy (ℝ → FSeq 3 I)}

lemma compare_test (g : Coat Pa s) (f : Flavor)
    (h : Ev (Admissible N (radius N) Z r)) (ht : Ev (t ∈ Set.Icc 0 Z)) (b : Test y) :
    Close (model s (N^2) t (s.b t (J₂ (low f N (r t)))) y) (s.gen N f r t y) := by
  have w := make_soft (t := t) g ((insured_soft f (insInput_of h ht)).cap (N^2))
    (filter_all _i => by rw [vflipConj_lpLow, flip_low, (¡h).real t ¡ht])
  have a := w.small (make_low_cap g f b)
  have e := w.high (make_high g f b) sand_cube.bound
  have split : Ev (lpLow (f.nu N) y + gate f N y = y) :=
    .of_forall (add_sub_cancel ..)
  refine (Close.of ?_).trans (((a.add e).cap (N^2)).trans (.of ?_))
  · exact split.mono fun d => by
      rw [model, LinearMap.comp_apply, LinearMap.comp_apply, ← map_add, ← map_add, d]
  · exact split.mono fun d => by
      rw [← add_assoc, ← add_assoc, ← map_add, ← map_add, d,
          Sys.gen_apply, Sys.lin_apply, Sys.ins_apply, Sys.pot_apply, Sys.q_apply, Sys.c_apply]
      simp only [map_add, map_smul, add_assoc]

lemma compare (g : Core Pa s) (f : Flavor) (h : Ev (Admissible N (radius N) Z r))
    {S : Hy (Set (Λ 3 × I))} (hs : Ev S.Finite) :
    ∃ A E, Meter S Z 1 A E ∧ ∀ t : Hy ℝ, Ev (t ∈ Set.Icc 0 Z) →
      OBd sharp 1 1 (s.gen N f r t - A t) 1 := by
  have c := ((bottomLine f h).cap cap_big).read g (bottomRates f)
  obtain ⟨_,m⟩ := meter cap_big g c (c.test g (crisp (mu_large f))) hs
  refine ⟨_,_,m,?_⟩
  intro a ha
  refine RBd.of_unit_ball fun x b => ?_
  have w : Test x := .of_ball (by simpa using b)
  exact (RBall.neg (compare_test g.toCoat f h ha w)).congr (.of_forall (neg_sub ..))

end Rf.Energy.Compare
end

/-! ## Assembly -/

section
namespace Power
open scoped Ultra.Grow

open Micro Ultra Stat
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
open scoped OpShortcut
open Stat.Rf

open Stat.Rf.Energy Stat.Freq

def mark (l : PS 3 → ℝ) (z : PS 3) := 1 + homCut l z

theorem length_mark {l : Hy (PS 3 → ℝ)} (h : LengthGood l) : Length (mark l) := by
  have n : Ev (∀ z, 0 ≤ homCut l z) := h.nonneg.mono fun g z =>
    mul_nonneg (sub_nonneg.mpr (lpLowSym_le_one ..)) (g z)
  have s : Symb sharp 1 0 1 (mark l) :=
    ((Micro.SymOn.const (1 : ℝ)).mono_order zero_le_one).add (h.hom.cut_sym 0)
  refine ⟨n.mono (fun g z => add_pos_of_pos_of_nonneg zero_lt_one (g z)), ?_, s⟩
  intro z
  constructor
  · have b := s.val z
    simp only [Real.rpow_one] at b
    exact .trans (.of_abs_le (.of_forall (by intro; rw [Real.norm_eq_abs, abs_abs]))) b
  · have u := n.mono fun g => g z
    by_cases d : brk z.2 ≲[sharp] 1
    · unfold mark; ugrow [u, d]
    have k : brk z.2 ≲[sharp] 1 + eucl z.2 :=
      .of_le (.of_forall (brk_nonneg _)) (.of_forall (brk_le_one_add_eucl _))
    unfold mark
    ugrow [u, k, h.elliptic z, homCut_high l (show 1 ≺[sharp] brk z.2 from d)]

variable {I : Type} [Fintype I] {X : Indices} {P : Paint}

section

variable [Freq]

/-- Criterion on the system and the operator class. In addition to
core and soundness we require sharp order-zero operators to commute,
up to negative order, with the quantized tint of our marked length. -/
structure Funded (P : Paint) (s : Hy (Sys I X)) : Prop where
  core : Core P s
  sound : SoundSys P s
  drop {U : Hy (FOp 3 I I)} : InkOp P sharp 0 U → ∀ p W : Hy ℝ, Wide W →
    OrdOp subpow (-1) (kick (tint (mark s.length) p W) U)

variable [Later] [QTAPI] [P.Law] [Leak P] {s : Hy (Sys I X)}

private theorem insertion (h : Funded P s) (f : Flavor) (t : Hy ℝ)
    {v : Hy (FSeq 3 I)} (hv : InsInput v) :
    Prompt 1 1 (s.ins N f t v) where
  paid := insert_paid h.core f t hv
  comm hb hq := by
    simp only [inv_one, one_smul, add_sub_cancel_left]
    apply OrdOp.of_bd
    intro j
    exact (insert_comm h.core f t hv hb hq j).trans
      (((fee_small f).antitone sharp_le).bound.mono hb)

omit [Leak P] [P.Law] in
/-- Tilt factorization for an order-one operator with leading symbol.
Treat the remainder (order zero) by commutator drop (drop hypothesis). -/
private theorem tilt_lead (h : Funded P s)
    {U : Hy (FOp 3 I I)} {a : Hy (MSym 3 I I)}
    (g : Lead P sharp 1 U a) (x : Hy ℝ) :
    Tilt (mark s.length) x U := by
  have d : Tilt (mark s.length) x (U - qt 0 a) :=
    .lower (h.drop (g.sub_qt.cong_order (by norm_num)))
  simpa only [sub_add_cancel] using d.add (tilt_qt (length_mark h.sound.length) g.sym x)

/-- Apply the criterion to the generator (lin plus insertion).
The lin term has a leading symbol. In the Tilt estimate we can simply
pay for the insertion commutator: it gains a power. -/
private theorem track [Engine] [GalAPI] (good : Good s) (h : Funded P s) (f : Flavor)
    {T : Hy ℝ} {r : Hy (ℝ → FSeq 3 I)} (hr : Ev (Admissible N (radius N) T r)) :
    Track (mark s.length) (fee f) T (s.gen N f r) where
  length := length_mark h.sound.length
  fee := fee_small f
  rail := {
    short := hr.mono fun g => g.time.2
    model := fun _ => Compare.compare h.core f hr
    gen := by
      have gal := GalAPI.galData good
      exact filter_all _i => ((¡gal).genBase ¡big).admissible_fgen ¡big f ¡hr
  }
  prompt {t} ht := by
    have a := h.sound.lin_lead t
    unfold Sys.gen
    exact (Prompt.of_lead a (.const _)).add (insertion h f _ (insInput_of hr ht))
  tilt {t} ht := by
    have a := h.sound.lin_lead t
    unfold Sys.gen
    refine (tilt_lead h a _).add (.small (fun p _ w => ?_))
    simpa only [zero_add, vsob_zero] using insert_comm h.core f t (insInput_of hr ht) sharp_le
      (tint_sym (length_mark h.sound.length) p w) 0

end

theorem energy (P : Paint) [QTAPI] [P.Law] [Leak P] [Engine] [GalAPI]
    (f : ∀ {I : Type} [Fintype I] {X : Indices} [Freq] [Later] {s : Hy (Sys I X)},
      Good s → Funded P s) : EnergyAPI where
  top h _ _ _ a _ ht j := Rough.top_energy (f h).core a ht j
  ins_sob h g t _ hv j := insert_sob (f h).core g t hv j
  ins_leak h g t _ hv := insert_keeps (f h).core g t hv
  prop_gen h g _ _ hr _ _ ht hτ := (track h (f h) g hr).bounds ht hτ

theorem torusEnergy [QTAPI] [GalAPI] : EnergyAPI := by
  classical
  refine energy .std ?_
  intro I _ _ _ _ s g
  refine ⟨of_good g, g.sound, ?_⟩
  intro U h p W w
  change StdOp sharp 0 U at h
  have q := lead_test I (tint_sym (length_mark g.sound.length) p w)
  simpa only [zero_add, zero_sub, kick_eq] using
    ((h.mono_budget sharp_le).comm_scalar q q).ord.sub_symm

end Power
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Power.torusEnergy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
