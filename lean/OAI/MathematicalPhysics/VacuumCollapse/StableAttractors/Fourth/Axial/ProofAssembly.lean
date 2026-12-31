module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Model.ProofExtract
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Assembly of the axial plan

Internal. We prove `Model.assemble`: reduction to the Kit bridge
and reading hypotheses. See Stack.compatibility for the central assembly argument;
wire, Kit.red_valid and aux_valid for implementing the
argument as Plans.

First: axial gauge and frame transformations.

In any exact model we can solve uniquely for a vector whose Lie term
has prescribed D-row. Again this is a three-step triangular solve.
We give the circuit on regular tensor inputs and verify its order.

We also collect identities for conversions between regular components
and frame components.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section
open scoped Model.Tensor TensRing
section

@[expose] public section

lemma OrderCost.sum {ι κ : Type} [Fintype κ] {f : κ → Circuit ι} {n r}
    (h : ∀ i, OrderCost n r (f i)) : OrderCost n r (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => OrderCost.add) (OrderCost.zero n r) (fun i _ => h i)

lemma OrderCost.sub {ι : Type} {n r} {x y : Circuit ι}
    (hx : OrderCost n r x) (hy : OrderCost n r y) : OrderCost n r (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

namespace Model.Gauge

open Coef Null

def a (i j) :=
  rowK i * (spacetime.conn 0 i j + spacetime.conn i 0 j -
    (if i = j then spacetime.rate 0 else 0) -
    (if 0 = j then spacetime.rate i else 0))

lemma k_tag (i) : Tag 3 .d (rowK i) := by
  unfold rowK; split; exact .half; exact .one

lemma bill (i j) : Bill 3 .low (fee i - fee j) (a i j) := by
  have h : wt 0 = -1 := rfl
  unfold fee
  refine .scale (k_tag i) (.sub (.sub (.add ((Bill.conn ..).mono (by omega))
    ((Bill.conn ..).mono (by omega))) ?_) ?_)
  · split
    · subst j; exact (Bill.rate 0).low.mono (by omega)
    · exact .zero
  · split
    · subst j; exact (Bill.rate i).low.mono (by omega)
    · exact .zero

def mat : Mat I where
  a i j := if fee i = fee j then a i j else 0
  good i j := by
    split
    · exact (bill i j).d (by omega)
    · exact .zero

def b (i j) := a i j - mat.a i j

lemma basic (i j) : Basic (b i j) := by
  have h := (bill i j).second (by have := fee_le i; have := fee_nonneg j; omega)
  exact .tagged (h.sub (mat.good i j).relax).ok

def off {M : Type} [AddCommGroup M] (O : Ops M) (s v : I → M) (i) :=
  O.mul (rowK i) (s i) + (∑ j, O.mul (b i j) (v j)) -
    if i = 0 then 0 else O.der i (v 0)

variable {M : Type} [AddCommGroup M] [Module Coef M] [Model M]
variable (s v : I → M)

/-- RHS of lie D-row equation (with source s), solved for Dv.
We split a = b + mat into off-diagonal and diagonal terms up front. -/
def rhs := off (ops M) s v + mat.mv v

lemma residual (i) :
    rowK i • (Null.lie v 0 i - s i) = D (v i) - rhs s v i := by
  simp only [Null.lie, Null.grad, rhs, off, ops_mul, ops_der, b, Pi.add_apply,
    Mat.mv, a, mul_smul, sub_smul, add_smul,
    ite_smul, zero_smul, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, D]
  unfold rowK
  split
  · subst i; mtens
  · mtens

lemma root : Null.lie v 0 = s ↔ Root (rhs s) v := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [← (Null.rowK_inj i).eq_iff, ← sub_eq_zero, ← smul_sub, residual, sub_eq_zero]

lemma b_zero {i j} (g : fee i ≤ fee j) : b i j = 0 := by
  simp only [b, mat]
  split
  · exact sub_self _
  · rw [(bill i j).gone (by omega), sub_zero]

lemma split : Split fee (rhs s) mat where
  diag _ _ h := ite_eq_right h
  gain x y i h := by
    simp only [rhs, Pi.add_apply, add_sub_cancel_right, off, ops_mul, ops_der]
    refine congrArg₂ (· - ·) (congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)) ?_
    · rcases lt_or_ge (fee j) (fee i) with g|g
      · rw [h j g]
      · rw [b_zero g, zero_smul, zero_smul]
    · split
      · rfl
      · rename_i n
        rw [h 0 ((by decide : ∀ i, i ≠ 0 → fee 0 < fee i) i n)]

variable {ι : Type}
local notation "op" => Circuit.ops ι

def iterate (r x : I → Circuit ι) (i) :=
  let e := Fintype.equivFin I
  (op).sol mat.fin (fun j => off op r x (e.symm j)) (e i)

lemma ev_iterate (u : ι → M) (r x : I → Circuit ι) (i) :
    ev u (iterate r x i) = step mat (rhs (fun j => ev u (r j))) (fun j => ev u (x j)) i := by
  simp only [step, rhs, add_sub_cancel_right, off, ev, iterate, Ops.eval_sol,
    Ops.eval_sub, Ops.eval_add, Ops.eval_sum, Ops.eval_mul,
    ops_mul, ops_sol, apply_ite ((ops M).eval u), Ops.eval_zero, Ops.eval_der, ops_der]
  rfl

lemma ord_iterate {r x : I → Circuit ι}
    (hr : ∀ i, Ordered 0 (r i)) (hx : ∀ i, Ordered (-1) (x i)) (i) :
    Ordered (-1) (iterate r x i) := by
  have h (j : I) : Ordered 0 (if j = 0 then 0 else (op).der j (x 0)) := by
    split; exact .zero _ _; exact (hx 0).der j
  exact OrderCost.sol (n := 0) _ _ fun _ => .sub
    (.add (.mul (.tagged (k_tag _).ok) (hr _))
      ((OrderCost.sum fun l => .mul (basic ..) (hx l)).mono (by decide) le_rfl))
    (h _)

/-- Three Picard steps on circuits. -/
def program (r : I → Circuit ι) := iterate r (iterate r (iterate r 0))

lemma order {r : I → Circuit ι} (hr : ∀ i, Ordered 0 (r i)) (i) :
    Ordered (-1) (program r i) :=
  ord_iterate hr (ord_iterate hr (ord_iterate hr (fun _ => .zero _ _))) i

lemma correct (u : ι → M) (r : I → Circuit ι) :
    Null.lie v 0 = (fun j => ev u (r j)) ↔ v = fun i => ev u (program r i) := by
  rw [root, (split _).iff (fun i => ⟨fee_nonneg i, fee_le i⟩)]
  have : ev u 0 = 0 := Ops.eval_zero ..
  simp only [program, ev_iterate, Pi.zero_apply, this]
  rfl

end Model.Gauge

/-! ## Regular to frame -/

namespace Model

open ER Coef
variable {M : Type} [AddCommGroup M] [Module Coef M] [Model M]

def fr (h : Pairing M) (a b) :=
  ∑ i, ∑ j, (frame a i * frame b j) • h i j

def back (p : Pairing M) (i j) :=
  ∑ a, ∑ b, (dual i a * dual j b) • p a b

/-- Inverse frame components, then lower with η. -/
def down (v : I → M) (a) := ∑ b, ∑ i, (η a b * dual i b) • v i

def up (v : I → M) (i) := ∑ b, ∑ a, (frame b i * η b a) • v a

def toFrame (h : Ten M) (a b) := invDepth • fr (unpack h) a b

def compress (p : Pairing M) : Ten M :=
  Sym2.lift ⟨fun i j => Coef.half • (p i j + p j i), fun _ _ => congrArg _ (add_comm ..)⟩

def ofFrame (p : Pairing M) : Ten M := compress (depth • back p)

section
omit [Model M]

lemma up_down (v : I → M) : up (down v) = v := by
  funext i; unfold up down; mtens [eta_identity, dual_frame]

lemma down_up (v : I → M) : down (up v) = v := by
  funext a; unfold down up; mtens [frame_dual, eta_identity]

lemma fr_symm {p : Pairing M} (h : ∀ i j, p i j = p j i) (a b) :
    fr p a b = fr p b a := by
  unfold fr; mtens [h]

lemma back_symm {p : Pairing M} (h : ∀ i j, p i j = p j i) (a b) :
    back p a b = back p b a := by
  unfold back; mtens [h]

lemma toFrame_symm (h : Ten M) (a b) : toFrame h a b = toFrame h b a :=
  congrArg (invDepth • ·) (fr_symm (unpack_swap h) a b)

lemma fr_back (p : Pairing M) : fr (back p) = p := by
  funext a b; unfold fr back; mtens [frame_dual]

lemma back_fr (p : Pairing M) : back (fr p) = p := by
  funext i j; unfold back fr; mtens [dual_frame]

lemma fr_smul (c : Coef) (p : Pairing M) : fr (c • p) = c • fr p := by
  funext i j; simp only [fr, Pi.smul_apply]; mtens

lemma unframe {p : Pairing M} (h : ∀ i j, p i j = p j i) :
    unpack (ofFrame p) = depth • back p := by
  funext i j
  change Coef.half • (depth • back p i j + depth • back p j i) = depth • back p i j
  rw [back_symm h j i, smul_add, ← add_smul, Coef.half_add, one_smul]

lemma toFrame_ofFrame {p : Pairing M} (h : ∀ i j, p i j = p j i) :
    toFrame (ofFrame p) = p := by
  change invDepth • fr (unpack (ofFrame p)) = p
  rw [unframe h, fr_smul, fr_back, ← mul_smul, mul_comm, depth_unit, one_smul]

lemma fr_inj : Function.Injective (fr (M := M)) :=
  Function.LeftInverse.injective back_fr

lemma toFrame_inj : Function.Injective (toFrame (M := M)) := by
  intro x y h
  change invDepth • fr (unpack x) = invDepth • fr (unpack y) at h
  have g := congrArg (depth • ·) h
  simp only [← mul_smul, depth_unit, one_smul] at g
  exact ext_ten (by rw [fr_inj g]; intros; rfl)

lemma ofFrame_toFrame (h : Ten M) : ofFrame (toFrame h) = h :=
  toFrame_inj (toFrame_ofFrame (toFrame_symm h))

lemma toFrame_add (x y : Ten M) : toFrame (x+y) = toFrame x + toFrame y := by
  funext i j
  simp [toFrame, fr, unpack, smul_add, Finset.sum_add_distrib]

lemma toFrame_sub (x y : Ten M) : toFrame (x-y) = toFrame x - toFrame y :=
  map_sub (AddMonoidHom.mk' (toFrame (M := M)) toFrame_add) ..

lemma toFrame_zero : toFrame (0 : Ten M) = 0 :=
  map_zero (AddMonoidHom.mk' (toFrame (M := M)) toFrame_add)

end

/-! ## The gauge reading circuit -/

variable {ι : Type}
local notation "op" => Circuit.ops ι

/-- Regular symmetric tensor to frame, without scaling. -/
def bilCir (h : Ten (Circuit ι)) (a b) :=
  ∑ i, ∑ j, (op).mul (frame a i * frame b j) (unpack h i j)

/-- Extract restoring vector in regular components. -/
def zCir : I → Circuit IdS := fun i =>
  let O := Circuit.ops IdS
  let v := Gauge.program (fun a => O.mul invDepth (bilCir Circuit.var 0 a))
  ∑ b, ∑ a, O.mul (frame b i * η b a) (v a)

lemma z_order (i) : Ordered (-1) (zCir i) := by
  have f (a i) : Basic (frame a i) := .tagged (Tag.frame ..)
  have e (a b) : Basic (η a b) := .tagged (Tag.eta (k := .d) a b)
  have h (a b) : Ordered 0 (bilCir Circuit.var a b) :=
    .sum fun _ => .sum fun _ => .mul (.mul (f ..) (f ..)) (.var _)
  exact .sum fun _ => .sum fun _ => .mul (.mul (f ..) (e ..))
    (Gauge.order (fun _ => .mul .inv (h ..)) _)

lemma ev_bilCir (u : ι → M) (h : Ten (Circuit ι)) (a b) :
    ev u (bilCir h a b) = fr (unpack (fun i => ev u (h i))) a b := by
  simp [ev, bilCir, fr, unpack]

def zRead (h : Ten M) (i) := ev h (zCir i)

lemma z_iff (h : Ten M) (z) :
    Null.lie (down z) 0 = toFrame h 0 ↔ z = zRead h := by
  let r a := (Circuit.ops _).mul invDepth (bilCir Circuit.var 0 a)
  have bil : (fun a => ev h (r a)) = toFrame h 0 := by
    funext a
    simp [r, ev, bilCir, toFrame, fr, unpack]
  have zu : zRead h = up (fun i => ev h (Gauge.program r i)) := by
    funext i
    simp [zRead, zCir, r, up, ev]
  rw [← bil, Gauge.correct, zu]
  constructor
  · intro e; rw [← e, up_down]
  · intro e; rw [e, down_up]

/-- Shear circuit on an axial-gauge tensor input. -/
def shearCir (h : Ten (Circuit ι)) (k : Scr) :=
  let t a b := bilCir h (screen a) (screen b)
  (op).mul invDepth (if k = 0 then (op).mul Coef.half (t 0 0 - t 1 1) else t 0 1)

lemma ev_shearCir (u : ι → M) (h : Ten (Circuit ι)) (k) :
    ev u (shearCir h k) = Null.tt (toFrame (fun i => ev u (h i))) k := by
  have e := ev_bilCir u h
  unfold ev at *
  simp only [shearCir, Null.tt, toFrame]
  split
  · rw [Ops.eval_mul, Ops.eval_mul, Ops.eval_sub, e, e, ops_mul, ops_mul,
      smul_comm, smul_sub]
  · rw [Ops.eval_mul, e, ops_mul]

section Reading

variable {B : Box} {U} {O : Ops (X 4 → ℂ)} (hO : O.On B U) {x} (hx : x ∈ U)
variable (u : ι → X 4 → ℂ)

include hO hx

lemma at_mul (c v) :
    O.eval u ((op).mul c v) x =
      (Coef.eval hO.valid (hO.sub hx) c : ℂ) * O.eval u v x := by
  rw [Ops.eval_mul, hO.mul _ _ hx]
  exact Complex.real_smul ..

lemma at_bilCir (h : Ten (Circuit ι)) (a b) :
    O.eval u (bilCir h a b) x =
      Raw.bil (fun i => O.eval u (h i) x) (basis B x a) (basis B x b) := by
  simp only [bilCir, Ops.eval_sum, Finset.sum_apply, at_mul hO hx,
    map_mul, eval_frame, Complex.ofReal_mul, Raw.bil, unpack, basis]
  tens_ring

lemma at_shearCir (h : Ten (Circuit ι)) (k) :
    O.eval u (shearCir h k) x =
      Raw.readTT (fun a => basis B x (screen a)) (fun i => O.eval u (h i) x) k / B.depth x := by
  have hh : (Coef.eval hO.valid (hO.sub hx) Coef.half : ℂ) = ER.half := by
    simp [Coef.half, ER.half, AlgHom.commutes]
  simp only [shearCir]
  rw [at_mul hO hx, eval_invDepth, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  congr 1
  fin_cases k
  · change O.eval _ ((op).mul _ _) x = _
    rw [at_mul hO hx, hh, Ops.eval_sub, Pi.sub_apply, at_bilCir hO hx, at_bilCir hO hx]
    rfl
  · exact at_bilCir hO hx u h _ _

end Reading

end Model
end
end

/-!
# Triangular reduction

In an exact model of the circuits, assume a *bridge* between the
physical wave systems and the intrinsic frame operators. These
assumptions isolate the remaining changes of components, differential
geometry identities, and polynomial/coefficient checks.

We assemble the block reduction in such a model. We then choose
a sufficiently sensitive model to obtain finite certificates.
-/

section
namespace Model

@[expose] public section
open ER Coef

/-- Regular-system circuits. -/
structure Kit where
  operator (k : Shape) : k.Idx → Circuit k.Idx
  lie : IdS → Circuit I
  constraint : I → Circuit IdS
  correction : IdS → Circuit I

variable {M : Type} [AddCommGroup M] [Module Coef M] [Model M]

/-- Auxiliary operator normalization factor. -/
def mulAux := -(depth * contra 0 0)

/-- Transform the metric wave output to frame equations. -/
def source (f : Ten M) := (-contra 0 0) • fr (unpack f)

/-- Divergence after trace reversal, extracting the C-wave equation. -/
def test (R : Pairing M) (i) :=
  ∑ a, (spacetime.factor * dual i a) • Null.gauge (spacetime.over • R) a

/-- From constraint to X-wave output. -/
def toX (c : I → M) (i) := ∑ j, (-(depth * contra i j)) • c j

namespace Kit

variable (K : Kit)

def wave (k) (h : Physical k M) (i) := ev h (K.operator k i)

def wc (c : I → M) : I → M := mulAux • K.wave .c c
def wx (z : I → M) : I → M := mulAux • K.wave .x z

def J (z : I → M) : Ten M := fun i => ev z (K.lie i)
def C (h : Ten M) (i) := ev h (K.constraint i)
def couple (c : I → M) := fr (unpack (fun i => ev c (K.correction i)))

variable (M)

/-- Lie derivative correctly represented.
We need this even without vacuum assumptions. -/
def LieOK : Prop :=
  ∀ z : I → M, toFrame (K.J z) = Null.lie (down z)

/-- Geometric bridge hypotheses (under vacuum assumptions). -/
structure Bridge : Prop where
  red (h : Ten M) :
    source (K.wave .red h) = Null.ric (toFrame h) + K.couple (K.C h)
  bianchi (h : Ten M) : test (Null.ric (toFrame h)) = 0
  pure (z : I → M) : Null.ric (toFrame (K.J z)) = 0
  c (y : I → M) : test (K.couple y) = K.wc y
  x (z : I → M) : toX (K.C (K.J z)) = K.wx z
  aux_c : ∃ P : Model.Aux I, P.run = K.wc (M := M)
  aux_x : ∃ P : Model.Aux I, P.run = K.wx (M := M)

/-- Physical realizations (on actual fields, without model axioms). -/
structure Realization : Prop where
  phys {k} {P : Plan k} : P.operator = K.operator k → Represents P
  c {O : Ops (X 4 → ℂ)} {B U} : O.On B U → ∀ {x}, x ∈ U →
    ∀ {u : X 4 → Ten ℂ} {h}, Rel B x u h →
    ∀ i, O.eval h (K.constraint i) x = B.frozen.linCℂ B.g u (B.y x) i
  lie {O : Ops (X 4 → ℂ)} {B U} : O.On B U → ∀ {x}, x ∈ U →
    ∀ {v : X 4 → Four ℂ} {z}, Rel B x v z →
    ∀ i, O.eval z (K.lie i) x = B.frozen.Jℂ B.g v (B.y x) i

end Kit

section
omit [Model M]

lemma cancel_smul {a b : Coef} (h : a * b = 1) :
    Function.Injective (fun x : M => a • x) := by
  intro x y e
  have g := congrArg (b • ·) e
  simpa only [← mul_smul, (mul_comm b a).trans h, one_smul] using g

lemma mulAux_inj : Function.Injective (fun x : M => mulAux • x) :=
  cancel_smul (b := -(invDepth * invTime)) <| by
    unfold mulAux
    tens_ring [depth_unit, time_unit]

lemma source_inj : Function.Injective (source (M := M)) := by
  have h : -contra 0 0 * -invTime = 1 := by rw [neg_mul_neg, time_unit]
  intro x y e
  have u := fr_inj (cancel_smul h e)
  exact ext_ten (by rw [u]; intros; rfl)

lemma source_symm (x : Ten M) (a b) : source x a b = source x b a :=
  congrArg ((-contra 0 0) • ·) (fr_symm (unpack_swap x) a b)

lemma toX_inj : Function.Injective (toX (M := M)) := by
  apply Function.LeftInverse.injective
    (g := fun c i => ∑ j, (-(invDepth * cov i j)) • c j)
  intro c
  funext i
  unfold toX
  mtens [g_pair.mul, depth_unit]

end

lemma test_sub (x y : Pairing M) : test (x-y) = test x - test y := by
  funext i
  simp [test, smul_sub, Null.gauge_sub, Finset.sum_sub_distrib]

lemma test_zero {x : Pairing M} (h : test x = 0) :
    Null.gauge (spacetime.over • x) = 0 := by
  funext a
  have e : (∑ i, (spacetime.over * frame a i) • test x i) =
      Null.gauge (spacetime.over • x) a := by
    unfold test; mtens [frame_dual, spacetime.unit]
  simp [← e, h]

/-- Recover all omitted rows by matching divergence data. -/
lemma recover {x y : Pairing M}
    (sx : ∀ i j, x i j = x j i) (sy : ∀ i j, y i j = y j i)
    (hp : Null.pick x = Null.pick y) (ht : test x = test y) : x = y := by
  have hd : x 0 = y 0 :=
    funext fun i => Null.rowK_inj i (congrFun hp (.inl i))
  have hq : Null.tt x = Null.tt y :=
    funext fun i => congrFun hp (.inr i)
  apply cancel_smul ((mul_comm _ _).trans spacetime.unit)
  rw [← sub_eq_zero, ← smul_sub]
  apply Null.omitted_zero
  · intro i j; simp only [Pi.smul_apply, Pi.sub_apply, sx i j, sy i j]
  · intro i; simp [hd]
  · rw [Null.tt_smul, Null.tt_sub, hq, sub_self, smul_zero]
  · exact test_zero (by rw [test_sub, ht, sub_self])

/-! ## Assembly on the model -/

lemma Kit.C_sub (K : Kit) (x y : Ten M) : K.C (x-y) = K.C x - K.C y := by
  funext i
  exact map_sub (AddMonoidHom.mk' (fun h => ev h (K.constraint i)) (ev_add (K.constraint i))) x y

/-- Blocks, feeds and readouts for three subproblems:
constraint wave, shear subsystem, vector wave. -/
structure Stack where
  c : Pack 4 Empty
  shear : Pack 2 I
  x : Pack 4 Empty

namespace Stack

variable (M) (S : Stack) (K : Kit)

structure Good : Prop where
  c (y f : I → M) : K.wc y = f ↔ S.c.Eqn y (Sum.elim Empty.elim f)
  x (y f : I → M) : K.wx y = f ↔ S.x.Eqn y (Sum.elim Empty.elim f)
  shear (q t f) :
    Null.pick (Null.ric (Null.field q t : Pairing M)) = f ↔
      S.shear.Eqn q f ∧ t = S.shear.recover q f

lemma good_exists (B : K.Bridge M) : ∃ S : Stack, S.Good M K := by
  obtain ⟨P, hp⟩ := B.aux_c
  obtain ⟨Q, hq⟩ := B.aux_x
  obtain ⟨c, hc⟩ := Aux.pack M P
  obtain ⟨x, hx⟩ := Aux.pack M Q
  obtain ⟨s, hs⟩ := Null.pack M
  rw [hp] at hc
  rw [hq] at hx
  exact ⟨⟨c, s, x⟩, hc, hx, hs⟩

variable {M} (f : Ten M) (y : I → M) (q : Scr → M) (z : I → M)

def srcC := Sum.elim Empty.elim (test (source f))

/-- Ricci target in frame components; the c block ensures
this passes the divergence test. -/
def target := source f - K.couple y

def srcS := Null.pick (target K f y)

/-- Decoded tensor in axial gauge. -/
def ax := ofFrame (Null.field q (S.shear.recover q (srcS K f y)))

/-- RHS in vector wave units; ensures the decoded tensor really
has constraint y by Bridge.x. -/
def srcX := Sum.elim Empty.elim (toX (y - K.C (S.ax K f y q)))

def decode := S.ax K f y q + K.J z

/-- The assembled block system for the red shape, solved in this order. -/
def System : Prop :=
  S.c.Eqn y (srcC f) ∧ S.shear.Eqn q (srcS K f y) ∧ S.x.Eqn z (S.srcX K f y q)

lemma ax_frame : toFrame (S.ax K f y q) =
    Null.field q (S.shear.recover q (srcS K f y)) :=
  toFrame_ofFrame (Null.field_symm _ _)

lemma target_symm (a b) : target K f y a b = target K f y b a :=
  congrArg₂ (· - ·) (source_symm f a b) (fr_symm (unpack_swap _) a b)

variable (g : S.Good M K) (B : K.Bridge M) (j : K.LieOK M)

include j in
lemma ax_iff (h : Ten M) :
    (∀ i, toFrame (h - K.J z) 0 i = 0) ↔ zRead h = z := by
  rw [eq_comm, ← z_iff, ← j z, eq_comm, funext_iff, toFrame_sub]
  simp only [Pi.sub_apply, sub_eq_zero]

include B in
lemma red_iff (h : Ten M) (hy : K.C h = y) :
    K.wave .red h = f ↔ Null.ric (toFrame (h - K.J z)) = target K f y := by
  rw [← source_inj.eq_iff, B.red, hy, target, toFrame_sub, Null.ric_sub, B.pure,
    sub_zero, eq_sub_iff_add_eq]

include g B in
lemma c_iff : S.c.Eqn y (srcC f) ↔ test (target K f y) = 0 := by
  rw [target, test_sub, B.c, sub_eq_zero, srcC, ← g.c, eq_comm]

variable {S K f y q z}

include g B in
lemma x_iff {h : Ten M} (ha : h - K.J z = S.ax K f y q) :
    S.x.Eqn z (S.srcX K f y q) ↔ K.C h = y := by
  rw [srcX, ← g.x, ← B.x, toX_inj.eq_iff, ← ha, K.C_sub,
    eq_sub_iff_add_eq, add_sub_cancel]

include g B j

/-- The exact two-way reduction for the red shape. External source f,
field h, encoded variables y, q, z (constraint, shear, restoring vector). -/
lemma compatibility {h : Ten M} :
    K.wave .red h = f ∧ K.C h = y ∧ Null.tt (toFrame (h - K.J (zRead h))) = q ∧ zRead h = z ↔
      S.System K f y q z ∧ S.decode K f y q z = h := by
  constructor
  · rintro ⟨hf, hy, hq, hz⟩
    rw [hz] at hq
    have r := (red_iff K f y z B h hy).mp hf
    let p := toFrame (h - K.J z)
    have field := Null.field_read p (toFrame_symm _) ((ax_iff K z j h).mpr hz)
    change Null.tt p = q at hq
    rw [hq] at field
    have s : Null.pick (Null.ric (Null.field q (Null.rest p))) = srcS K f y := by
      rw [field]
      exact congrArg Null.pick r
    obtain ⟨s', t⟩ := (g.shear ..).mp s
    have a : h - K.J z = S.ax K f y q := toFrame_inj (by rw [ax_frame, ← t, field])
    refine ⟨⟨(S.c_iff K f y g B).mpr ?_, s', (x_iff g B a).mpr hy⟩,
      (sub_eq_iff_eq_add.mp a).symm⟩
    rw [← r]
    exact B.bianchi _
  · rintro ⟨⟨hc, hs, hx⟩, hd⟩
    have a : h - K.J z = S.ax K f y q := sub_eq_iff_eq_add.mpr hd.symm
    have hy := (x_iff g B a).mp hx
    have hz : zRead h = z :=
      (ax_iff K z j h).mp (by rw [a, ax_frame]; exact Null.field_zero _ _)
    rw [hz]
    refine ⟨(red_iff K f y z B h hy).mpr ?_, hy, ?_, rfl⟩
    · refine recover (Null.ric_symm (toFrame_symm _)) (target_symm K f y) ?_
        ((B.bianchi _).trans ((S.c_iff K f y g B).mp hc).symm)
      rw [a, ax_frame]
      exact (g.shear ..).mpr ⟨hs, rfl⟩
    · rw [a, ax_frame, Null.tt_field]

end Stack
end
end Model
end

section
namespace Model

open ER

variable {M : Type} [AddCommGroup M] [Module Coef M] [Model M]

/-! ## Feed and decoder formulas are circuits -/

section

variable {ι κ : Type}

/-- A formula on inputs can be realized as a circuit. -/
def Made (f : (ι → M) → M) := ∃ c, f = fun u => ev u c

namespace Made

variable {f g : (ι → M) → M}

lemma var (i) : Made (fun u : ι → M => u i) :=
  ⟨.var i, by simp [ev]⟩

lemma zero : Made (fun _ : ι → M => 0) := ⟨0, by simp [ev]⟩

lemma add (hf : Made f) (hg : Made g) : Made (fun u => f u + g u) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨a+b, by simp [ev]⟩

lemma sub (hf : Made f) (hg : Made g) : Made (fun u => f u - g u) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨a-b, by simp [ev]⟩

lemma sum [Fintype κ] {z : (ι → M) → κ → M} (h : ∀ i, Made (fun u => z u i)) :
    Made (fun u => ∑ i, z u i) := by
  choose c hc using h
  exact ⟨∑ i, c i, funext fun u => (Finset.sum_congr rfl fun i _ => congrFun (hc i) u).trans
    (Ops.eval_sum ..).symm⟩

lemma mul {c : Coef} (hf : Made f) : Made (fun u => c • f u) := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨(Circuit.ops ι).mul c a, by simp [ev]⟩

lemma derive {i} (hf : Made f) : Made (fun u => der i (f u)) := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨(Circuit.ops ι).der i a, by simp [ev]⟩

lemma eval {x : (ι → M) → κ → M} {c} (h : ∀ i, Made (fun u => x u i)) :
    Made (fun u => ev (x u) c) := by
  choose z hz using h
  have : x = fun u i => ev u (z i) := funext fun u => funext fun i => congrFun (hz i) u
  subst x
  exact ⟨(Circuit.ops ι).eval z c, by simp [ev]⟩

lemma test {p : (ι → M) → Pairing M} (hp : ∀ a b, Made (fun u => p u a b)) (i) :
    Made (fun u => Model.test (p u) i) := by
  let z u := Coef.spacetime.over • p u
  have hz a b : Made (fun u => z u a b) := .mul (hp a b)
  have ht a b c : Made (fun u => Null.first (z u) a b c) :=
    .add (.derive (hz ..)) (.sub (.mul (hz ..))
      (.sum fun _ => .add (.mul (hz ..)) (.mul (hz ..))))
  exact .sum fun _ => .mul (.sum fun _ => .sum fun _ => .mul (.sub (ht ..) (.mul (ht ..))))

lemma pick {p : (ι → M) → Pairing M} (hp : ∀ a b, Made (fun u => p u a b)) (i) :
    Made (fun u => Null.pick (p u) i) := by
  rcases i with i|i
  · exact .mul (hp ..)
  · fin_cases i
    · exact .mul (.sub (hp ..) (hp ..))
    · exact hp ..

lemma to_ten {p : (ι → M) → Pairing M} (hp : ∀ a b, Made (fun u => p u a b)) (i) :
    Made (fun u => ofFrame (p u) i) := by
  have b a d : Made (fun u => back (p u) a d) :=
    .sum fun _ => .sum fun _ => .mul (hp ..)
  exact Sym2.inductionOn i (fun _ _ => .mul (.add (.mul (b ..)) (.mul (b ..))))

lemma field {q : (ι → M) → Scr → M} {t : (ι → M) → I → M}
    (hq : ∀ i, Made (fun u => q u i)) (ht : ∀ i, Made (fun u => t u i)) (a b) :
    Made (fun u => Null.field (q u) (t u) a b) := by
  have e : Null.field (fun i u => q u i) (fun i u => t u i) a b =
      fun u => Null.field (q u) (t u) a b := funext fun _ => Null.field_apply ..
  rw [← e]
  exact Null.field_count (fun _ => Made) zero add sub hq ht a b

end Made
end

/-! ## Wiring -/

/-- A physical operator and encoder can be completed to a valid Plan. -/
def Programs (M : Type) [AddCommGroup M] [Module Coef M] [Model M]
    {k : Shape} (op : Physical k (Circuit k.Idx)) (enc : Ax k (Circuit k.Idx)) : Prop :=
  ∃ diag feed dec, Valid M (Plan.mk diag feed dec enc op)

/-- Wiring lemma. With physical operator and encoder fixed, to obtain
a valid plan it suffices to give blocks and formulas for feed and
decoding (on inputs). We need to know: the formulas are circuits;
and the compatibility iff holds on the model. -/
lemma wire {k : Shape} {op : Physical k (Circuit k.Idx)} {enc : Ax k (Circuit k.Idx)}
    (diag : ∀ b, Block (k.dim b))
    (feed : Ax k ((Inputs k → M) → M))
    (dec : Physical k ((Inputs k → M) → M))
    (made : (∀ b i, Made (feed b i)) ∧ (∀ i, Made (dec i)))
    (iff : ∀ f h q,
      (fun i => ev h (op i)) = f ∧ (∀ b, (fun i => ev h (enc b i)) = q b) ↔
      (∀ b, (diag b).op (ops M) (q b) = fun i => feed b i (inputs f (before b q))) ∧
        (fun i => dec i (inputs f q)) = h) :
    Programs M op enc := by
  choose x hx using made.1
  choose y hy using made.2
  refine ⟨diag, x, y, ?_⟩
  have : feed = fun b i u => ev u (x b i) := funext fun b => funext (hx b)
  subst feed
  have : dec = fun i u => ev u (y i) := funext hy
  subst dec
  intro f h q
  rw [funext_iff (g := q), funext_iff (g := (0 : Ax k M))]
  simp only [Plan.resid, Pi.zero_apply, sub_eq_zero]
  exact iff f h q

def triple {T : Shape.red.Block → Sort*} (a : T 0) (b : T 1) (c : T 2) :
    (i : Shape.red.Block) → T i
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨n+3, h⟩ => by change n+3 < 3 at h; omega

lemma triple_all {P : Shape.red.Block → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h => triple h.1 h.2.1 h.2.2⟩

def single {T : Shape.c.Block → Sort*} (a : T 0) : (i : Shape.c.Block) → T i
  | ⟨0, _⟩ => a
  | ⟨n+1, h⟩ => by change n+1 < 1 at h; omega

lemma single_all {P : Shape.c.Block → Prop} : (∀ i, P i) ↔ P 0 :=
  ⟨fun h => h 0, fun h => single h⟩

namespace Stack
local notation "Idx" => Inputs Shape.red

def f (u : Idx → M) : Ten M := fun i => u (.inl i)
def cIn (u : Idx → M) : I → M := fun i => u (.inr ⟨0, i⟩)
def qIn (u : Idx → M) : Scr → M := fun i => u (.inr ⟨1, i⟩)
def zIn (u : Idx → M) : I → M := fun i => u (.inr ⟨2, i⟩)

variable (M) (S : Stack) (K : Kit)

def feed : Ax .red ((Idx → M) → M) := triple
  (fun i u => ev (srcC (f u)) (S.c.feed i))
  (fun i u => ev (srcS K (f u) (cIn u)) (S.shear.feed i))
  (fun i u => ev (S.srcX K (f u) (cIn u) (qIn u)) (S.x.feed i))

def dec (i) (u : Idx → M) := S.decode K (f u) (cIn u) (qIn u) (zIn u) i

lemma make : (∀ b i, Made (S.feed M K b i)) ∧ (∀ i, Made (S.dec M K i)) := by
  have source_ok a b : Made (M := M) (fun u => source (f u) a b) :=
    .mul (.sum fun _ => .sum fun _ => .mul (.var _))
  have target_ok a b : Made (M := M) (fun u => target K (f u) (cIn u) a b) := by
    refine .sub (source_ok ..) ?_
    unfold Kit.couple fr unpack
    exact .sum fun _ => .sum fun _ => .mul (.eval fun _ => .var _)
  have sk := Made.pick target_ok
  have ax_ok (i) : Made (M := M) (fun u => S.ax K (f u) (cIn u) (qIn u) i) := by
    apply Made.to_ten _ i
    refine Made.field (fun _ => .var _) (fun _ => .eval ?_)
    rintro (j|j)
    · exact .var _
    · exact sk _
  rw [triple_all]
  refine ⟨⟨fun _ => .eval ?_, fun _ => .eval sk, fun _ => .eval ?_⟩,
    fun i => .add (ax_ok i) (.eval fun _ => .var _)⟩
  · rintro (j|j)
    · exact j.elim
    · exact Made.test source_ok j
  · rintro (j|j)
    · exact j.elim
    · simp only [srcX, Sum.elim_inr, toX, Pi.sub_apply, Kit.C]
      exact .sum fun _ => .mul (.sub (.var _) (.eval ax_ok))

end Stack

namespace Kit

variable (K : Kit)

def remCir (i) := Circuit.var i - (Circuit.ops IdS).eval zCir (K.lie i)

def encoderRed : Ax .red (Circuit IdS) := triple K.constraint (shearCir K.remCir) zCir

lemma ev_rem (h : Ten M) :
    (fun i => ev h (K.remCir i)) = h - K.J (zRead h) := by
  funext i
  rw [remCir, ev, Ops.eval_sub, Ops.eval_var, Ops.eval_subst]
  rfl

lemma ev_q (h : Ten M) :
    (fun i => ev h (K.encoderRed 1 i)) = Null.tt (toFrame (h - K.J (zRead h))) := by
  rw [← K.ev_rem]
  exact funext (ev_shearCir h K.remCir)

lemma red_valid {S : Stack} (g : S.Good M K) (B : K.Bridge M) (j : K.LieOK M) :
    Programs M (K.operator .red) K.encoderRed := by
  refine wire (triple S.c.block S.shear.block S.x.block) _ _ (S.make M K) ?_
  intro f h q
  rw [triple_all, triple_all, ev_q]
  -- The three feeds access only earlier blocks; definitional.
  exact Stack.compatibility g B j

end Kit

/-- A one-block auxiliary plan. -/
lemma aux_valid (S : Pack 4 Empty) (op : I → Circuit I)
    (h : ∀ q (f : I → M), mulAux • (fun i => ev q (op i)) = f ↔
      S.Eqn q (Sum.elim Empty.elim f)) :
    Programs (k := .c) M op (single Circuit.var) := by
  let src (u : Inputs .c → M) : Empty ⊕ I → M :=
    Sum.elim Empty.elim (fun i => mulAux • u (.inl i))
  refine wire (single S.block)
    (single (fun i u => ev (src u) (S.feed i)))
    (fun i u => u (.inr ⟨0, i⟩))
    ⟨single (fun _ => .eval ?_), fun _ => .var _⟩ ?_
  · rintro (i|i)
    · exact i.elim
    · exact .mul (.var _)
  intro f x q
  rw [single_all, single_all]
  change _ ∧ (fun i => ev x (.var i)) = q 0 ↔
    S.Eqn (q 0) (Sum.elim Empty.elim (mulAux • f)) ∧ q 0 = x
  rw [show (fun i => ev x (.var i)) = x from funext fun _ => Ops.eval_var ..,
    ← h, mulAux_inj.eq_iff, eq_comm (a := x)]
  exact and_congr_left fun e => by rw [e]

namespace Kit

def encode (K : Kit) : ∀ k, Ax k (Circuit k.Idx)
  | .c => single Circuit.var
  | .x => single Circuit.var
  | .red => K.encoderRed

lemma programs {K : Kit} (B : K.Bridge M) (j : K.LieOK M) (k) :
    Programs M (K.operator k) (K.encode k) := by
  obtain ⟨S, g⟩ := Stack.good_exists M K B
  cases k
  · exact aux_valid S.c _ g.c
  · exact aux_valid S.x _ g.x
  · exact K.red_valid g B j

/-! ## Reading identities -/

variable (K : Kit)

def row := bilCir K.remCir 0

lemma ev_row (j : K.LieOK M) (h : Ten M) (a) : ev h (K.row a) = 0 := by
  rw [row, ev_bilCir, K.ev_rem]
  apply cancel_smul ((mul_comm ..).trans Coef.depth_unit)
  simp only [smul_zero]
  exact (Stack.ax_iff K _ j h).mpr rfl a

lemma pure_z (j : K.LieOK M) (v : I → M) :
    (fun i => ev (K.J v) (K.encoderRed 2 i)) = v := by
  exact (Stack.ax_iff K v j _).mp (by rw [sub_self, toFrame_zero]; intro; rfl)

lemma pure_q (j : K.LieOK M) (v : I → M) :
    (fun i => ev (K.J v) (K.encoderRed 1 i)) = 0 := by
  have z : zRead (K.J v) = v := K.pure_z j v
  rw [K.ev_q, z, sub_self, toFrame_zero, Null.tt_zero]

end Kit
end Model
end

namespace Model

/-- Reduction follows from the bridge and realization. -/
public theorem assemble (K : Kit) (r : K.Realization)
    (j : ∀ M [AddCommGroup M] [Module Coef M] [Model M], K.LieOK M)
    (b : ∀ M [AddCommGroup M] [Module Coef M] [Model M], Ghost M defects → K.Bridge M) :
    ∃ P, Nonempty (Reduction P) := by
  let ι : Shape ⊕ Shape → Type := Sum.elim Shape.Idx Inputs
  obtain ⟨M, add, mod, model, hg, det⟩ := exists_detect ι defects
  choose d f g valid using K.programs (b M hg) (j M)
  let P k : Plan k := ⟨d k, f k, g k, K.encode k, K.operator k⟩
  have h (k) : Valid M (P k) := valid k
  refine ⟨P, ⟨{
    phys := r.phys rfl
    forward k := (h k).toForward (det (.inl k))
    backward k := (h k).toBackward (det (.inr k))
    aux_c := ?_
    aux_x := ?_
    lieOp := K.lie
    row := K.row
    z_order := z_order
    c_eq := r.c
    lie_eq := r.lie
    axial := ?_
    row_zero a := fault (fun _ h => K.ev_row (j _) h a)
    pure_z := ?_
    pure_q := ?_
  }⟩⟩
  · intro _ _ O y; funext i; exact O.eval_var y i
  · intro _ _ O y; funext i; exact O.eval_var y i
  · intro O B U hO x hx u h' hu v hv t
    have e : (fun i => O.eval h' (K.remCir i) x) = t := by
      funext i
      rw [Kit.remCir, Ops.eval_sub, Ops.eval_var, Ops.eval_subst, Pi.sub_apply]
      exact congrArg₂ _ (hu.eq i).eq_of_nhds (r.lie hO hx hv i)
    rw [← e]
    exact ⟨at_bilCir hO hx h' _ _, at_shearCir hO hx h' _⟩
  · intro i
    apply fault
    intro _ _ _ _ _ v
    rw [ev, Ops.eval_sub, Ops.eval_var, Plan.enc, Ops.eval_subst, sub_eq_zero]
    exact congrFun (K.pure_z (j _) v) i
  · intro i
    apply fault
    intro _ _ _ _ _ v
    rw [ev, Plan.enc, Ops.eval_subst]
    exact congrFun (K.pure_q (j _) v) i

end Model

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial
