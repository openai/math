module

import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.AcBasic

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Pivot
public import OAI.NumberTheory.Langlands.WireRange
import OAI.NumberTheory.Langlands.EN.EmitterPull
import OAI.NumberTheory.Langlands.EN.Em.Pair
import OAI.NumberTheory.Langlands.EN.Em.EmitterBasic
import OAI.NumberTheory.Langlands.AF.AFProdSb

/-! # Turning emitters by the padded gate

On padding with the zero state, the gate threads emitters from one
tape to the other. On any interval including zero this operation
is simply push along the arrow. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Pivot

open EN ALab Arrows
open scoped Ac

variable {K : LabelKit} {P : Plan K} {A B : ALab K}
   {w : P.Wire A} {v : P.Wire B} (e : Pivot w v)
   {G : Geo K} [EmSceneTheorem] [Control G] [Split G]
   {hr : RatesOK G P.N}

lemma push_diag {D : Ac.{0}} [Abel D] [Measured D]
    {F : AF P.rows D} {a b : ℝ} (l : (emScene G P hr).Lens F a b)
    (x : Sb (F w.row)) (z : Sb (F v.row)) :
    ((l.readWire w x).pair (l.readWire v z)).act hr e.σ.symm =
      (l.readWire v ((F.map e.k).push x)).pair (l.readWire w ((F.map e.l).push z)) := by
  rw [← l.readWire_prodSb,
    ← l.readWire_push_gate (v.prod w) _ e.σ,e.dual,← l.readWire_prodSb]
  congr 1
  simp only [bip.inl_map,bip.inr_map,AF.prodSb_eq_sup,Mor.push_sup,← Mor.seq_push,← AF.map_seq]

omit [EmSceneTheorem] [Control G] [Split G] in
lemma unpair {x x' : Em G A} {y y' : Em G B} (h : x.pair y = x'.pair y') :
    x = x' ∧ y = y' := by
  have k := x.dist_pair_sq y x' y'
  rw [h,dist_self] at k
  constructor <;> apply dist_eq_zero.mp <;> nlinarith [sq_nonneg (dist x x'), sq_nonneg (dist y y')]

variable (W : (emScene G P hr).Windows) {a b : ℝ}

lemma read_zero (w : P.Wire A) (ha : a ≤ 0) (hb : 0 ≤ b) :
    0 ∈ Set.range ((W.lens a b).readWire w) := by
  rw [W.range_readWire,max_eq_right (ha.trans hb),← Em.c_zero]
  exact ⟨Em.c_le_c _ _ ha,Em.c_le_c _ _ hb⟩

def On (hr : RatesOK G P.N) (x : Em G A) (y : Em G B) : Prop :=
  (x.pair 0).act hr e.σ.symm = y.pair 0

lemma on_read (ha : a ≤ 0) (hb : 0 ≤ b) (x) :
    e.On hr ((W.lens a b).readWire w x)
     ((W.lens a b).readWire v (((W.win.seq (Win.eval _ a b)).map e.k).push x)) := by
  obtain ⟨z,hz⟩ := read_zero W v ha hb
  obtain ⟨s,hs⟩ := read_zero W w ha hb
  have k := e.push_diag (W.lens a b) s z
  rw [hz,hs,Em.pair_zero,Em.act_zero, ← Em.pair_zero] at k
  rw [On, ← hz,e.push_diag, (unpair k.symm).2]

lemma in_read (w : P.Wire A) (x y : Em G A) :
    ∃ a b, a ≤ 0 ∧ 0 ≤ b ∧ x ∈ Set.range ((W.lens a b).readWire w) ∧
      y ∈ Set.range ((W.lens a b).readWire w) := by
  obtain ⟨c,_,_,hc,_⟩ := (x ⊓ y).bounded
  obtain ⟨_,d,_,_,hd⟩ := (x ⊔ y).bounded
  have h := (Em.c_le_c _ _ (min_le_left c 0)).trans hc
  have k := hd.trans (Em.c_le_c _ _ (le_max_left d 0))
  refine ⟨_,_,min_le_right c 0,le_max_right d 0,?_⟩
  rw [W.range_readWire,max_eq_right ((min_le_right ..).trans (le_max_right ..))]
  exact ⟨⟨h.trans inf_le_left,le_sup_left.trans k⟩,⟨h.trans inf_le_right,le_sup_right.trans k⟩⟩

def spin (_ : (emScene G P hr).Windows) (x : Em G A) : Em G B :=
  Classical.epsilon (e.On hr x)

lemma on (x : Em G A) : e.On hr x (e.spin W x) := by
  obtain ⟨_,_,ha,hb,⟨_,rfl⟩,_⟩ := in_read W w x x
  exact Classical.epsilon_spec ⟨_,e.on_read W ha hb _⟩

lemma state (x : Em G A) :
    push e.σ.symm.gate (x.state ⊗ₑ 0) = (e.spin W x).state ⊗ₑ 0 :=
  congrArg Em.state (e.on W x)

lemma eq {x y} (h : e.On hr x y) : e.spin W x = y :=
  (unpair ((e.on W x).symm.trans h)).1

lemma spin_zero : e.spin W 0 = 0 := e.eq W (by simp [On])

lemma spin_read (ha : a ≤ 0) (hb : 0 ≤ b) (x) :
    e.spin W ((W.lens a b).readWire w x) =
     (W.lens a b).readWire v (((W.win.seq (Win.eval _ a b)).map e.k).push x) :=
  e.eq W (e.on_read W ha hb x)

lemma spin_sup (x y : Em G A) :
    e.spin W (x ⊔ y) = e.spin W x ⊔ e.spin W y := by
  obtain ⟨_,_,ha,hb,⟨_,rfl⟩,_,rfl⟩ := in_read W w x y
  rw [← Scene.Lens.readWire_sup,e.spin_read W ha hb,e.spin_read W ha hb,
    e.spin_read W ha hb,Mor.push_sup,Scene.Lens.readWire_sup]

lemma spin_dist_sq (x y : Em G A) :
    dist (e.spin W x) (e.spin W y)^2 = dist x y^2 := by
  have h := congrArg (·^2) (Em.dist_act hr e.σ.symm (x.pair 0) (y.pair 0))
  rw [show _ = _ from e.on W x, show _ = _ from e.on W y,
    Em.dist_pair_sq,Em.dist_pair_sq] at h
  simpa using h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Pivot
