module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Ctx
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LatTerm


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
open MvPolynomial Pole

variable {I K : Type}


namespace Presentation
variable {d : Type} (P : Presentation d)

/-- Equation up to an auxiliary unit of shift zero. -/
def ModUnit (D : Finset d) (f g : P.Poly) : Prop :=
  ∃ u v : P.Letter, P.shift u = 0 ∧ P.shift v = 0 ∧
    P.Relates D (X u * X v) 1 ∧ P.Relates D f (g * X u)

variable {P} {D T : Finset d} {f g : P.Poly}
variable {A L : Type*} [Ring A] [Lattice L] [OrderBot L]

lemma ModUnit.unitCert (h : P.ModUnit D f g) (hg : P.UnitCert D g) : P.UnitCert D f := by
  obtain ⟨u,v,_,_,e,e'⟩ := h
  exact .via e' (.mul hg (.factor (.via e .one)))

lemma ModUnit.eval (m : Model P D A L) (i : T ⊆ D) (h : P.ModUnit T f g) :
    ∃ u v, P.shift u = 0 ∧ P.shift v = 0 ∧
      m.eval (X u) * m.eval (X v) = 1 ∧ m.eval f = m.eval g * m.eval (X u) := by
  obtain ⟨u,v,hu,hv,e,e'⟩ := h
  exact ⟨_,_,hu,hv,by rw [← map_mul,m.eval_eq (e.mono i),map_one],
    by rw [m.eval_eq (e'.mono i),map_mul]⟩

lemma ModUnit.push (m : Model P D A L) (i : T ⊆ D) (h : P.ModUnit T f g) (B) :
    m.push (m.eval f) (m.W B) = m.push (m.eval g) (m.W B) := by
  obtain ⟨u,v,hu,_,e,e'⟩ := h.eval m i
  have hb := m.bounds_X (show P.Live D u from fun _ _ => congrFun hu _)
  rw [hu] at hb
  have un := isUnit_iff_exists.mpr ⟨_,e,(m.commute ..).eq.trans e⟩
  rw [e', m.push_mul, hb.push_eq un]

end Presentation

structure Signal (z : Ribbon) (P : Presentation (Coord I K)) where
  soft : Set P.Letter
  signal : (j : Coord I K) → Extent z (slotKind j) → P.Letter
  soft_signal (j p) : signal j p ∈ soft
  signal_center (j p) : signal j p.center = signal j p
  shift_signal (j p) : P.shift (signal j p) = Box.only j p.price
  relates_home (i) : P.Relates {(i,none)} (X (signal (i,none) 0)) 1
  relates_addition (i p q) : ∃ u ∈ soft, ∃ v ∈ soft,
    P.shift u = 0 ∧ P.shift v = 0 ∧
    P.Relates {(i,none)} (X u * X v) 1 ∧
    P.Relates {(i,none)}
      (X (signal (i,none) p) * X (signal (i,none) q))
      (X (signal (i,none) (p+q)) * X u)
  relates_inverse (i k t) : ∃ u ∈ soft,
    P.shift u = Box.only (i,some k) (NonemptyInterval.pure (-t)) ∧
      P.Relates {(i,some k)} (X (signal (i,some k) (.bar t t)) * X u) 1

structure Cantus where
  z : Ribbon

structure Arithmetic (P : Presentation (Coord I K)) extends Cantus, Signal toCantus.z P

def Signal.arithmetic {z : Ribbon} {P : Presentation (Coord I K)}
    (r : Signal z P) : Arithmetic P := ⟨⟨z⟩,r⟩

/-- A leaf requests one cylinder in an arithmetic square
of side `x`. Bool selects the axis (false left, true right);
the other arithmetic pole is `x • H`. -/
abbrev PairLeaf (x : ℝ) := Bool × {p : Pole // p ≤ x • H}

abbrev PairTerm (x : ℝ) := LatTerm (PairLeaf x)

/-- Length table for lattice terms in such leaves, normalized to
unit density and unit volume in the other coordinates. We will only
use `x` positive. -/
abbrev PairTable := (x : ℝ) → PairTerm x → ℝ

universe u v

namespace Arithmetic

variable {P : Presentation (Coord I K)} (r : Arithmetic P)
variable {D : Finset (Coord I K)} {A : Type u} {L : Type v} [Ring A] [Lattice L] [OrderBot L]
variable (m : Model P D A L)
variable {i : I} {p q : Pole} {x : ℝ} {B C : Box (Coord I K)}

def point (j t) := r.signal j (.bar t t)

@[simp] lemma shift_point (j t) : P.shift (r.point j t) =
    Box.only j (NonemptyInterval.pure t) := by simp [point,r.shift_signal]

lemma signal_pencil (i k p) : r.signal (i,some k) p = r.point (i,some k) p.lo := by
  rw [← r.signal_center,Extent.center_pencil]
  rfl

lemma signal_modUnit (i p q) : P.ModUnit {(i,none)}
    (X (r.signal (i,none) p) * X (r.signal (i,none) q))
    (X (r.signal (i,none) (p+q))) :=
  let ⟨_,_,_,_,e⟩ := Signal.relates_addition r.toSignal i p q
  ⟨_,_,e⟩

lemma unit_signal (j p) : P.UnitCert {j} (X (r.signal j p)) := by
  rcases j with ⟨i,_|k⟩
  · have e := r.signal_modUnit i p (-p)
    rw [add_neg_cancel] at e
    exact .factor (e.unitCert (.via (r.relates_home i) .one))
  · obtain ⟨_,_,_,e⟩ := r.relates_inverse i k p.lo
    rw [r.signal_pencil]
    exact .factor (.via e .one)

def toPoints : Points P where
  point := r.point
  shift_point := r.shift_point
  unit_point j _ := r.unit_signal j _

lemma live_signal {j} (hj : j ∈ D) (p) : P.Live D (r.signal j p) := by
  intro _ h; rw [r.shift_signal,Box.only_other (ne_of_mem_of_not_mem hj h).symm]

lemma live_point {j} (hj : j ∈ D) (a) : P.Live D (r.point j a) :=
  r.live_signal hj _

lemma isUnit_point {j} (hj : j ∈ D) (a) : IsUnit (m.eval (X (r.point j a))) :=
  r.toPoints.isUnit_point m hj a

lemma push_point {j} (hj : j ∈ D) (a B) :
    m.push (m.eval (X (r.point j a))) (m.W B) =
      m.W (B + Box.only j (NonemptyInterval.pure a)) :=
  r.toPoints.push_point m hj a B

def dial : Dial r.z D A L where
  toBoard := m.toBoard
  tick j p := m.eval (X (r.signal j p))
  tick_center _ _ := by rw [r.signal_center]
  commute_tick _ _ _ _ := m.commute ..
  unit_tick hj _ := (r.unit_signal ..).eval m (Finset.singleton_subset_iff.mpr hj)
  bound_tick hj _ := by rw [← r.shift_signal]; exact m.bounds_X (r.live_signal hj _)
  push_tick_add {j} hj p q B := by
    rcases j with ⟨i,_|k⟩
    · rw [← m.push_mul,← map_mul]
      exact ((r.signal_modUnit ..).push m (Finset.singleton_subset_iff.mpr hj) B).symm
    · simp only [r.signal_pencil, r.push_point m hj,
        add_assoc, Box.only_add_only]
      rw [Extent.lo_add_pencil p q,add_comm (NonemptyInterval.pure q.lo)]
      rfl

def pole (i : I) (p : Pole) := r.signal (i,none) (.ordinary p)

def τ (i : I) (p : Pole) : A := m.eval (X (r.pole i p))

/-- Wire with a pole `p` in one arithmetic coordinate; ignores the interval
there in `B`. -/
def wire (i : I) (p : Pole) (B : Box (Coord I K)) : L :=
  m.push (r.τ m i p) (m.W (B.put (i,none) (seg 0 p.width)))

/-- Pair readout (assuming the arithmetic slots of `i`, `j` in `B` give `[0,x]`). -/
def pair (i j : I) (B : Box (Coord I K)) (t : PairTerm x) : L :=
  t.eval (fun l => r.wire m (cond l.1 j i) l.2 B)

/-- Arithmetic rigidity — specification at one model. -/
structure Rigidity (table : PairTable) : Prop where
  meets : (r.dial m).Meets
  size_pair [DecidableEq (Coord I K)] {i j : I} (hi : (i,none) ∈ D) (hj : (j,none) ∈ D)
      (hne : i ≠ j) {x : ℝ} (hx : 0 < x) {B : Box (Coord I K)}
      (hBi : B (i,none) = seg 0 x) (hBj : B (j,none) = seg 0 x) (t : PairTerm x) :
    m.size (r.pair m i j B t) =
      m.density * B.volOn (D \ {(i,none),(j,none)}) * table x t

/-- For the actual tuned presentations, this will hold at *any* universes. -/
def Rigid (table : PairTable) : Prop :=
  ∀ ⦃D⦄ {A : Type u} {L : Type v} [Ring A] [Lattice L] [OrderBot L]
    (m : Model P D A L), r.Rigidity m table

lemma live_pole (hi : (i,none) ∈ D) (p) : P.Live D (r.pole i p) :=
  r.live_signal hi _

lemma τ_H (hi : (i,none) ∈ D) (x : ℝ) : r.τ m i (x • H) = 1 := by
  rw [τ,pole,← r.signal_center,Extent.ordinary_H,Extent.center_bar,Extent.bar_zero]
  simpa using m.eval_eq ((r.relates_home i).mono (Finset.singleton_subset_iff.mpr hi))

lemma τ_zero (hi : (i,none) ∈ D) : r.τ m i 0 = 1 := by
  simpa using r.τ_H m hi 0

lemma τ_add_H (_hi : (i,none) ∈ D) (p) (x : ℝ) : r.τ m i (p + x • H) = r.τ m i p := by
  unfold τ pole
  rw [← r.signal_center,Extent.ordinary_add,Extent.center_add,
    Extent.ordinary_H,Extent.center_bar,Extent.bar_zero,add_zero,r.signal_center]

lemma isUnit_τ (hi : (i,none) ∈ D) (p) : IsUnit (r.τ m i p) :=
  (r.dial m).unit_tick hi _

lemma commute_τ (e : P.Poly) (i p) : Commute (m.eval e) (r.τ m i p) :=
  m.commute _ _

@[simp]
lemma fin_wire (i p B) : m.fin (r.wire m i p B) :=
  m.fin_push _ (m.fin_W _)

lemma size_wire [DecidableEq (Coord I K)] (hi : (i,none) ∈ D) (p B) :
    m.size (r.wire m i p B) = m.density * B.volOn (D.erase (i,none)) * max p.width 0 := by
  rw [wire, m.size_push (r.isUnit_τ m hi _) (m.fin_W _),
    m.size_W, Box.volOn_put hi, seg_length, sub_zero, ← mul_assoc, mul_right_comm]

lemma wire_bot (hi : (i,none) ∈ D) (hp : p.width ≤ 0) (B) : r.wire m i p B = ⊥ := by
  classical
  exact m.eq_bot (r.fin_wire ..) (by simp [r.size_wire m hi, max_eq_right hp])

@[simp]
lemma wire_put (i p B s) :
    r.wire m i p (B.put (i,none) s) = r.wire m i p B := by simp [wire]

lemma wire_box_compare
    (h : ∀ j ∈ D, j ≠ (i,none) → B j ≤ C j) (p) :
    r.wire m i p B ≤ r.wire m i p C := by
  unfold wire
  refine m.push_mono _ (m.W_compare fun j hj => ?_)
  by_cases e : j = (i,none)
  · simp [e]
  · simpa [e] using h j hj e

lemma wire_box_congr
    (h : ∀ j ∈ D, j ≠ (i,none) → B j = C j) (p) :
    r.wire m i p B = r.wire m i p C :=
  le_antisymm (r.wire_box_compare m (fun _ hj e => (h _ hj e).le) p)
    (r.wire_box_compare m (fun _ hj e => (h _ hj e).ge) p)

lemma wire_H (hi : (i,none) ∈ D) (x : ℝ) (B) :
    r.wire m i (x • H) B = m.W (B.put (i,none) (seg 0 x)) := by
  simp [wire,r.τ_H m hi]

lemma wire_H_of_eq (hi : (i,none) ∈ D) (h : B (i,none) = seg 0 x) :
    r.wire m i (x • H) B = m.W B := by
  simp only [r.wire_H m hi, ← h, Box.put_self]


lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Dial.read_put_box {z : Ribbon} (d : Dial z D A L)
    {j} (hj : j ∈ D) (B p) :
    d.read ((Ctx.box B).put j p) =
      d.push (d.tick j p) (d.W (B.put j (seg 0 p.width))) := by
  rcases le_total p.width 0 with h|h
  · rw [d.read_bot hj (by simpa), d.W_eq_bot_of_volume
      (Box.volOn_eq_zero hj (by simp [h])), d.push_bot]
  rw [← d.read_box, d.push_tick_read hj,Ctx.add_only,Ctx.box_put,Ctx.put_same]
  apply d.read_congr
  intro k _
  rcases eq_or_ne k j with rfl|e
  · rw [Ctx.put_same,Ctx.put_same,Extent.interval_seg _ _ h,Extent.center,add_sub_cancel]
  · simp [e]

lemma wire_eq_read (hi : (i,none) ∈ D) (p B) :
    r.wire m i p B = (r.dial m).read ((Ctx.box B).put (i,none) (.ordinary p)) :=
  ((r.dial m).read_put_box hi _ _).symm

lemma Rigidity.wire_inf {r : Arithmetic P} {m : Model P D A L}
    {table} (h : r.Rigidity m table) (hi : (i,none) ∈ D) (p q B) :
    r.wire m i (p ⊓ q) B = r.wire m i p B ⊓ r.wire m i q B := by
  simp only [r.wire_eq_read m hi]
  rw [← h.meets]; refine (r.dial m).read_congr fun j _ => ?_
  rcases eq_or_ne j (i,none) with rfl|e
  · simp [Extent.ordinary_inf]
  · simp [e]

lemma push_τ_wire (hi : (i,none) ∈ D) (hq : q.width = 0) (p B) :
    m.push (r.τ m i q) (r.wire m i p B) = r.wire m i (p+q) B := by
  simp only [r.wire_eq_read m hi]
  change (r.dial m).push ((r.dial m).tick (i,none) (.ordinary q)) _ = _
  have he : (Extent.ordinary q : XPole r.z).width = 0 := hq
  rw [(r.dial m).push_tick_read hi, Extent.center_of he, Ctx.add_only, Ctx.put_same]
  refine (r.dial m).read_congr fun j _ => ?_
  rcases eq_or_ne j (i,none) with rfl|e
  · simp [Extent.ordinary_add]
  · simp [e]

lemma wire_mono (hi : (i,none) ∈ D) (h : p ≤ q) (B) :
    r.wire m i p B ≤ r.wire m i q B := by
  simp only [r.wire_eq_read m hi]
  refine (r.dial m).read_compare fun j _ => ?_
  rcases eq_or_ne j (i,none) with rfl|e
  · rw [Ctx.put_same,Ctx.put_same]; exact h
  · simp [e]

lemma wire_compare (hi : (i,none) ∈ D) (hp : p ≤ q)
    (h : ∀ j ∈ D, j ≠ (i,none) → B j ≤ C j) :
    r.wire m i p B ≤ r.wire m i q C :=
  (r.wire_mono m hi hp _).trans (r.wire_box_compare m h _)

lemma wire_le_W (hi : (i,none) ∈ D) (hp : p ≤ x • H)
    (h : B (i,none) = seg 0 x) : r.wire m i p B ≤ m.W B :=
  (r.wire_mono m hi hp _).trans (r.wire_H_of_eq m hi h).le

lemma push_point_wire
    {j : Coord I K} (hj : j ∈ D) (hne : j ≠ (i,none)) (a p B) :
    m.push (m.eval (X (r.point j a))) (r.wire m i p B) =
      r.wire m i p (B + Box.only j (NonemptyInterval.pure a)) := by
  rw [wire, wire, ← m.push_mul, (r.commute_τ ..).eq, m.push_mul, r.push_point m hj,
    Box.put_add, Box.only_other hne.symm, add_zero]

/-- Any polynomial operator of controlled box shift bounds wires as well,
assuming its shift in the pole coordinate lies in a standard interval. -/
lemma push_wire_le (hi : (i,none) ∈ D) {e : P.Poly}
    (hb : m.Bounds (m.eval e) C)
    (hx : 0 ≤ x) (hc : C (i,none) ≤ seg 0 x) (p B) :
    m.push (m.eval e) (r.wire m i p B) ≤ r.wire m i (p + x • H) (B + C) := by
  rcases le_total p.width 0 with hp|hp
  · rw [r.wire_bot m hi hp, m.push_bot]; exact bot_le
  rw [wire, wire, ← m.push_mul, (r.commute_τ ..).eq, m.push_mul, r.τ_add_H m hi]
  refine m.push_mono _ ((hb _).trans (m.W_mono ?_))
  rw [Box.put_add]
  refine Box.put_mono le_rfl ((add_le_add le_rfl hc).trans ?_)
  simp [seg_add_seg hp hx]

lemma push_wire_le_plain (hi : (i,none) ∈ D) {e : P.Poly}
    (hb : m.Bounds (m.eval e) C) (hc : C (i,none) = 0) (p B) :
    m.push (m.eval e) (r.wire m i p B) ≤ r.wire m i p (B + C) := by
  simpa using r.push_wire_le m hi hb le_rfl (by simp [hc]) p B

lemma wire_split {j : Coord I K} (hj : j ∈ D) {s t : NonemptyInterval ℝ}
    (h : s.snd = t.fst) (i p) (B : Box (Coord I K)) :
    r.wire m i p (B.put j (s ⊔ t)) = r.wire m i p (B.put j s) ⊔ r.wire m i p (B.put j t) := by
  by_cases e : j = (i,none)
  · simp [e]
  · simp only [wire, Box.put_comm e]
    rw [m.W_split _ hj h, m.push_sup]

variable [DecidableEq (Coord I K)] {T : Finset (Coord I K)}

@[simp] lemma τ_freeze (h : T ⊆ D) (F i p) : r.τ (m.freeze h F) i p = r.τ m i p := rfl

lemma wire_freeze (hi : (i,none) ∈ T) (h : T ⊆ D) (F p B) :
    r.wire (m.freeze h F) i p B = r.wire m i p (Box.mix T B F) := by
  simp only [wire, Model.freeze_board, Board.freeze_gauge, τ_freeze, Board.freeze_W]
  congr 2
  funext j; by_cases e : j = (i,none)
  · simp [e,hi]
  by_cases hj : j ∈ T <;> simp [hj,e]


lemma pair_freeze {j : I} (hi : (i,none) ∈ T) (hj : (j,none) ∈ T)
    (h : T ⊆ D) (F B) (t : PairTerm x) :
    r.pair (m.freeze h F) i j B t = r.pair m i j (Box.mix T B F) t := by
  unfold pair
  congr 1
  funext l
  rcases l with ⟨_ | _,p⟩
  · exact r.wire_freeze m hi h F p B
  · exact r.wire_freeze m hj h F p B

end Arithmetic

abbrev Signal.dial {z} {P : Presentation (Coord I K)} (r : Signal z P)
    {D} {A L : Type*} [Ring A] [Lattice L] [OrderBot L]
    (m : Model P D A L) : Dial z D A L :=
  r.arithmetic.dial m

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
