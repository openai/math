module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Margin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Matched
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Cancel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components

/-!
Small deformations: bounding rank errors by δ times a controlled quantity.
-/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

abbrev Grain := Set.Ioc (0:ℝ) 1

abbrev flick (x : ℝ) (a : Letter) := if a.neg then -x else x

abbrev tilt (x : Wrd ↥s) (c : ℝ) := x.offset (flick c)

lemma tilt_zero (x : Wrd ↥s) : tilt x 0 = x := by
  rw [tilt, show flick 0 = 0 by ext; simp [flick], WW.offset_zero]

lemma tilt_match (x : Wrd ↥s) (m : P3.Slope) {c d a b : ℝ}
    (p : c + Real.log m.hi < d + (b-a))
    (q : d - (b-a) < c + Real.log m.lo) :
    WW.Matched m (tilt (x.shift c) a) (tilt (x.shift d) b) := by
  induction x with
  | base => exact .base _
  | mul _ _ i j => exact i.mul j
  | ins z r y =>
    refine WW.Matched.ins (a := z) (i := r) (c := y+c + flick a z) (c' := y+d + flick b z) ?_
    unfold Letter.Matched flick
    split <;> linarith

variable {x : I → Wrd ↥s} {M : ℝ} {D : NT u s}

structure Safe (h : C.Covers G s) (x : I → Wrd ↥s) (D : NT u s) : Prop where
  word : WrdCtrl u x
  wide : D.WideWith (word.tab C.model.cost)

lemma Safe.pull (w : Safe h x D) (r : J → I) (l : Lin v (u ∘ r)) :
    Safe h (x ∘ r) (D.reindex r l) :=
  ⟨(w.word.comp r).mono l,w.wide.reindex r l⟩

structure Pad (u : I → ℝ) (s : Finset ℝ) where
  q : NT u s
  pos : 0 ≤ q
  null : q.Null

abbrev warp (ε : Grain) (Q : ScaleD s) := ε.val • Q

lemma warp_mono (ε : Grain) {P Q : ScaleD s} (l : P ≤ Q) :
    warp ε P ≤ warp ε Q :=
  smul_le_smul_of_nonneg_left l ε.2.1.le

namespace Pad

variable (P : Pad u s) (ε : Grain) (i : I)

abbrev move := warp ε (P.q.eval i)

lemma pos_move : 0 ≤ P.move ε i :=
  smul_nonneg ε.2.1.le ((Twist.evalHom u i).monotone' P.pos)

lemma null_move : (P.move ε i).Null :=
  (P.null.eval i).smul _

abbrev pull (r : J → I) (l : Lin v (u ∘ r)) : Pad v s :=
  ⟨P.q.reindex r l,map_nonneg (Twist.reindexHom r l) P.pos,P.null.reindex _ _⟩

end Pad

open Filter

namespace Pad
variable (P Q : Pad u s)

instance : Preorder (Pad u s) := Preorder.lift q

instance : Zero (Pad u s) :=
  ⟨⟨0,le_rfl,by simp [Twist.Null]⟩⟩

lemma zero_le : 0 ≤ P := P.pos

lemma zero_move (i : I) (e : Grain) :
    (0 : Pad u s).move e i = 0 := smul_zero _

lemma mono_move (l : P ≤ Q) (i : I) (e : Grain) :
    P.move e i ≤ Q.move e i :=
  warp_mono _ ((Twist.evalHom u i).monotone' l)

lemma dom (D : NT u s) : ∃ p : Pad u s, D ≤ p.q := by
  obtain ⟨N,l,m⟩ := exists_ge_ge 0 D
  obtain ⟨Q,r,n⟩ := N.exists_null_ge
  exact ⟨⟨Q,l.trans r,n⟩,m.trans r⟩

lemma dom_eventually (D : NT u s) :
    ∀ᶠ p : Pad u s in atTop, D ≤ p.q := by
  obtain ⟨p,r⟩ := dom D
  exact (eventually_ge_atTop p).mono (fun _ h => r.trans h)

instance : Nonempty (Pad u s) := ⟨0⟩

instance : IsDirectedOrder (Pad u s) :=
  ⟨fun p q => by
    obtain ⟨N,l,m⟩ := exists_ge_ge p.q q.q
    obtain ⟨r,h⟩ := dom N
    exact ⟨r,l.trans h,m.trans h⟩⟩

end Pad

variable (u) (ε : I → Grain)

private structure Echoes (a b : I → ℝ) : Prop where
  left : ExpLin u a
  diff : ExpLin u (fun i => (b i - a i) / (ε i))

namespace Echoes

variable {u ε} {a b c d : I → ℝ}

private lemma slow : ExpLin u (fun i => (ε i).val) :=
  (ExpLin.const _ 1).of_le' (fun i => (abs_of_pos (ε i).2.1).le.trans (ε i).2.2)

private lemma right (h : Echoes u ε a b) : ExpLin u b :=
  ((h.diff.mul slow).add h.left).congr (fun i => by
    rw [div_mul_cancel₀ _ (ε i).2.1.ne',sub_add_cancel])

private lemma refl (h : ExpLin u a) : Echoes u ε a a :=
  ⟨h, (ExpLin.const _ 0).congr fun _ => by simp⟩

private lemma add (h : Echoes u ε a b) (k : Echoes u ε c d) :
    Echoes u ε (fun i => a i + c i) (fun i => b i + d i) :=
  ⟨h.left.add k.left,(h.diff.add k.diff).congr fun _ => by ring⟩

private lemma mul (h : Echoes u ε a b) (k : Echoes u ε c d) :
    Echoes u ε (fun i => a i * c i) (fun i => b i * d i) :=
  ⟨h.left.mul k.left,((h.diff.mul k.left).add (h.right.mul k.diff)).congr fun _ => by ring⟩

private lemma prod {a b : I → J → ℝ} (S : Finset J)
    (h : ∀ j, Echoes u ε (fun i => a i j) (fun i => b i j)) :
    Echoes u ε (fun i => ∏ j ∈ S, a i j) (fun i => ∏ j ∈ S, b i j) := by
  classical
  induction S using Finset.induction with
  | empty => simp; exact refl (.const _ _)
  | @insert j _ h' ih => simpa [h'] using (h j).mul ih

private lemma width (P : Pad u s) (j : ↥s) :
    Echoes u ε (fun i => (D.eval i).width j)
      (fun i => (D.eval i + P.move (ε i) i).width j) :=
  ⟨by simp; exact Ctrl.expLin _,
    (Ctrl.expLin (P.q.width j)).congr fun i => by
      simp [Pad.move, warp,Twist.width_smul,mul_div_cancel_left₀ _ (ε i).2.1.ne']⟩

end Echoes

variable {u}

/-- Error scale ε times at most exponential. One-sided bound. -/
def Tiny (u : I → ℝ) (ε : I → Grain) (a : I → ℝ) :=
  ∃ c, ExpLin u c ∧ ∀ i, a i ≤ c i * (ε i)

variable {ε} {a b : ℝ}

lemma Tiny.join {a b d : I → ℝ} (p : Tiny u ε a) (q : Tiny u ε b)
    (l : ∀ i, d i ≤ a i + b i) : Tiny u ε d := by
  obtain ⟨m,p,e⟩ := p
  obtain ⟨n,q,f⟩ := q
  exact ⟨_,p.add q, fun i => (l i).trans (by rw [add_mul]; exact add_le_add (e _) (f _))⟩

private lemma tiny_of_echo {a b : I → ℝ} (w : Echoes u ε a b) :
    Tiny u ε (fun i => b i - a i) :=
  ⟨_,w.diff,fun i => (div_mul_cancel₀ _ (ε i).2.1.ne').ge⟩

/-- A small *increase*: free cutoff changes with physical increment
bounded by m times starting physical cutoff, at each occurrence. -/
inductive Quiver (m : ℝ) : Wrd ↥s → Wrd ↥s → Prop
| base (d) : Quiver m (.base d) (.base d)
| ins {a i c d} (l : Letter.Before a c d)
    (b : |Real.exp d - Real.exp c| ≤ Real.exp c * m) :
    Quiver m (.ins a i c) (.ins a i d)
| mul {x y z w} : Quiver m x y → Quiver m z w → Quiver m (x*z) (y*w)

namespace Quiver
variable {m : ℝ} {x y : Wrd ↥s}

lemma climb (g : Quiver m x y) : h.Climb x y := by
  induction g with
  | base => exact .refl
  | ins l _ => exact .ins h _ _ _ _ l
  | mul _ _ i j => exact i.mul j

private lemma size (g : Quiver m x y) : y.ι = x.ι := by
  induction g with
  | mul _ _ i j => exact congrArg₂ Shape.prod i j
  | _ => rfl

private lemma effect (g : Quiver m x y) (f : Letter → ℝ) (j : ↥s) :
    |y.margin f j - x.margin f j| ≤ x.margin (fun a => |f a|) j * m := by
  induction g with
  | base => simp
  | ins _ b =>
    simp only [WW.margin_ins]
    split
    · rw [← mul_sub,abs_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left b (abs_nonneg _)
    · simp
  | mul _ _ i k =>
    simp only [WW.margin_mul]
    rw [add_mul,add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add i k)

private lemma exp_bound {c : ℝ} (p : 0 ≤ c) (e : Grain) (a : Letter) :
    |Real.exp (flick (c * e) a) - 1| ≤ c * Real.exp c * e := by
  rw [mul_right_comm]
  have z : 0 ≤ c * e := mul_nonneg p e.2.1.le
  unfold flick
  split
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr z)))]
    refine le_trans ?_ (le_mul_of_one_le_right z (Real.one_le_exp p))
    linarith [Real.add_one_le_exp (-(c * e))]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp z))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right p e.2.2)) z)
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(c * e))) (Real.exp_pos (c * e)).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at this
    linarith

lemma tilted (x : Wrd ↥s) {c : ℝ} (p : 0 ≤ c) (e : Grain) :
    Quiver (c * Real.exp c * e) x (tilt x (c * e)) := by
  induction x with
  | base => exact .base _
  | mul _ _ i j => exact i.mul j
  | ins a i b =>
    refine Quiver.ins (d := b + flick (c * e) a) ?_ ?_
    · unfold Letter.Before flick
      split <;> linarith [mul_nonneg p e.2.1.le]
    rw [Real.exp_add, ← mul_sub_one,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (exp_bound p ..) (Real.exp_pos _).le

end Quiver

variable {y : I → Wrd ↥s} {m : I → ℝ}

private lemma shiftEcho
    (wx : WrdCtrl u x) (c : ExpLin u m)
    (q : ∀ i, Quiver (m i * ε i) (x i) (y i)) (f : Letter → ℝ) (j : ↥s) :
    Echoes u ε (fun i => (x i).margin f j) (fun i => (y i).margin f j) :=
  ⟨wx.margin _ _, ((wx.margin (fun a => |f a|) (fun _ => j)).mul c).of_le' fun i => by
    rw [abs_div,abs_of_pos (ε i).2.1,div_le_iff₀ (ε i).2.1,mul_assoc]
    exact (q i).effect ..⟩

/-- The width increase pays the extra margin uniformly. -/
private def Funded (h : C.Covers G s) (ε : I → Grain) (x y : I → Wrd ↥s) (P : Pad u s) :=
  ∀ (j : ↥s) i, (h.rent (y i) j - h.rent (x i) j) / ε i ≤ (P.q.eval i).width j

private lemma envelope (r : I → J) {a : I → ℝ} (c : ExpLin (v ∘ r) a) :
    ∃ g : Ctrl v ℝ, ∀ i, a i ≤ g (r i) := by
  obtain ⟨d,_,c⟩ := c.bound
  refine ⟨⟨_, (((Lin.const v 1).add (Lin.refl v).abs).const_mul d).exp⟩,
    fun i => (le_abs_self _).trans (c i)⟩

private lemma funded (r : I → J) (wx : WrdCtrl (v ∘ r) x) (c : ExpLin (v ∘ r) m)
    (q : ∀ i, Quiver (m i * ε i) (x i) (y i)) :
    ∀ᶠ P : Pad v s in atTop, Funded h ε x y (P.pull r (.refl (v ∘ r))) := by
  choose g t using fun j => envelope r (shiftEcho wx c q C.model.cost j).diff
  obtain ⟨N,_,w⟩ := (0 : NT v s).exists_ge_wideWith g
  filter_upwards [Pad.dom_eventually N] with P p j i
  refine (t j i).trans ?_
  change _ ≤ (P.q.eval (r i)).width j
  rw [Twist.width_eval]
  exact (w.le_width.trans (Twist.width_mono p)) j (r i)

private lemma Funded.wide {P : Pad u s} (f : Funded h ε x y P) (w : h.Safe x D) (i) :
    h.Well (y i) (D.eval i + P.move (ε i) i) := by
  have v : h.Well (x i) (D.eval i) := w.wide.eval i
  refine v.big.change (fun j _ k _ => ?_) (fun j _ => ?_)
  · simpa using P.null_move (ε i) i j k
  rw [Twist.width_add,Pi.add_apply,Pad.move,warp,Twist.width_smul,smul_eq_mul]
  linarith [(div_le_iff₀ (ε i).2.1).mp (f j i)]

private lemma null_case {P : Pad u s} (f : Funded h ε x y P) (w : h.Safe x D)
    (c : ExpLin u m) (q : ∀ i, Quiver (m i * ε i) (x i) (y i)) (z : D.Null) :
    Tiny u ε (fun i =>
      h.load (y i) (D.eval i + P.move (ε i) i) - h.load (x i) (D.eval i)) := by
  apply tiny_of_echo
  conv =>
    lhs; intro i
    rw [load_null (w.wide.eval i) (z.eval i) default]
  conv =>
    rhs; intro i
    rw [load_null (f.wide w i) ((z.eval i).add (P.null_move (ε i) i)) default,
      (q i).size]
  simp only [div_eq_mul_inv]
  refine Echoes.mul (.mul (.refl ?_) (Echoes.prod _ fun j =>
    (.add (Echoes.width P j) (shiftEcho w.word c q _ _)))) (.refl (.const _ _))
  obtain ⟨n,t⟩ := w.word.card_le
  exact (ExpLin.const _ n).of_le' fun i => by simpa using t i

private lemma tiny_case {P : Pad u s} (f : Funded h ε x y P) (w : h.Safe x D)
    (c : ExpLin u m) (q : ∀ i, Quiver (m i * ε i) (x i) (y i)) :
    Tiny u ε (fun i =>
      h.load (y i) (D.eval i + P.move (ε i) i) - h.load (x i) (D.eval i)) := by
  obtain ⟨wx,w⟩ := w
  induction D,w using Twist.WideWith.cancel_induction with
  | null D w z => exact null_case f ⟨wx,w⟩ c q z
  | step D w i j ne _ p r sep _ _ a b _ hp hr =>
    refine hp.join hr (fun k => ?_)
    let pk : Cut Seam := ⟨p.1 k,p.2 k⟩
    let rk : Cut Seam := ⟨r.1 k,r.2 k⟩
    have sp : Separated pk.val rk.val := by
      obtain ⟨z,n,m,o,u,v,e⟩ := sep
      exact ⟨_,n k,_,o k,u k,v k,e k⟩
    refine load_square (q k).climb (P.pos_move _ k)
      (.separated (s:=pk) (t:=rk) ne sp) ?_ ?_
      ⟨w.eval k, f.wide ⟨wx,w⟩ k⟩
      ⟨a.eval k, f.wide ⟨wx,a⟩ k⟩
      ⟨b.eval k, f.wide ⟨wx,b⟩ k⟩
    all_goals rw [Twist.eval_add,Twist.eval_pair]; rfl

/-- One-sided envelope. The original wire at (x,D) need only be wide
at the normal margins. At each index free cutoff changes with physical
relative increments ≤ ε times moderate give some y (no lower bound on
the new dual cutoffs). Then for all sufficiently large pads:

* the new wire at y, surface increased by ε times the pad, exists;
* load gap to there is at most ε times moderate.

Thus *any* wires fitting with the original under that same envelope
contribute at most that rank beyond the original.

We even allow the wire, change, ε to depend on extra data while the
pad doesn't: r tells how the key index factors through the nominal
index, on which both pad and control parameter depend. -/
lemma envelope_tiny (r : I → J) {D : NT (v ∘ r) s}
    (w : h.Safe x D) (c : ExpLin (v ∘ r) m)
    (q : ∀ i, Quiver (m i * ε i) (x i) (y i)) :
    ∀ᶠ P : Pad v s in atTop,
      (∀ i, h.Well (y i) (D.eval i + P.move (ε i) (r i))) ∧
      Tiny (v ∘ r) ε (fun i =>
        h.load (y i) (D.eval i + P.move (ε i) (r i)) - h.load (x i) (D.eval i)) := by
  refine (funded (h := h) r w.word c q).mono fun P f => ?_
  have e (i : I) : P.move (ε i) (r i) = (P.pull r (.refl _)).move (ε i) i := rfl
  simp only [e]
  exact ⟨f.wide w, tiny_case f w c q⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
