module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Stature
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Ops
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalBudgetScalable
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Costs
import OAI.NumberTheory.Langlands.Tensor.Format.Map
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene

/-!
# Width allowance

Use actual scene width, enlarging support once for the initial background trial.
Use gauge to move scores to coefficients and then the bridge to scene tokens.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Amir

open Literal OC
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed (Ports)

variable {p : ℕ} [Fact p.Prime] {N : Type} {c : LocalScene p N}
variable {L : Type} {A B : Bundle c.s} {T : Tag N} {W : Finset (Book N)}

abbrev Bg (c : LocalScene p N) (L : Type) := Trial (RayStar N) c.good L

def On (x : Bg c L) (W : Finset (Book N)) : Prop :=
  x.A.On W ∧ x.B.On W ∧ x.F.On W

theorem bg_exists (x : Bg c L) (W : Finset (Book N)) :
    ∃ W' : Finset (Book N), W ⊆ W' ∧ On x W' := by
  classical
  let ports (A : Ports c.C) : Finset (Book N) :=
    (Set.finite_range fun i => (0,A.time i)).toFinset
  have on (A) : Ports.On A (ports A) := fun i =>
    (Set.Finite.mem_toFinset _).mpr ⟨i,rfl⟩
  refine ⟨ports x.A ∪ ports x.B ∪ x.F.support ∪ W, Finset.subset_union_right, ?_, ?_, ?_⟩
  · intro i; simp [on x.A i]
  · intro i; simp [on x.B i]
  · exact x.F.on_support.mono (Finset.subset_union_right.trans Finset.subset_union_left)

theorem bg_revenue [Finite L] {x : Bg c L} (hx : On x W) {M : Type} [Finite M]
    {cash : Probe c.D.data M} (h : Revenue c (c.D.ofTrial x) cash) :
    ∃ y : Bg c M, c.D.ofTrial y = cash ∧ On y W := by
  induction h with
  | single => exact ⟨x,rfl,hx⟩
  | pull _ f ih =>
    obtain ⟨y,rfl,hy⟩ := ih
    exact ⟨_,c.D.ofTrial_pull f y,hy.1,hy.2⟩
  | multiply _ _ ih ik =>
    obtain ⟨y,rfl,a,b,t⟩ := ih
    obtain ⟨z,rfl,a',b',t'⟩ := ik
    exact ⟨_,c.D.ofTrial_mul y z, Template.ports_pair a a', Template.ports_pair b b',
      t.prod t'⟩

theorem gauge_on {r f} (g : IsGauge c.budget A B r f) (ha : A.On W) : B.On W := by
  induction g with
  | iso e =>
    intro i
    obtain ⟨j,rfl⟩ := e.slot.surjective i
    rw [e.time]; exact ha j
  | trans _ _ ih ik => exact ik (ih ha)
  | pair _ _ ih ik =>
    rintro (z|z)
    · exact ih (fun i => ha (.inl i)) z
    · exact ik (fun i => ha (.inr i)) z
  | clear => exact ha

variable {I : Incarnation c.s c.C (QpBar p)}
variable {X Y : Slots c.s} {J : Type}

/-- Additivity in an incarnation on a sum of runnable blocks. -/
theorem map_sum (i : Compatible c.D.toPrice c.good c.budget I)
    (grade : (Bundle.ofSlots X).grade = (Bundle.ofSlots Y).grade)
    (g : J → Block (QpBar p) (.ofSlots X) (.ofSlots Y))
    (ok : ∀ j, Runs c.budget (.ofSlots X) (.ofSlots Y) (g j)) (s : Finset J) :
    I.map X.wire Y.wire (fun k y x => ∑ j ∈ s, g j k y x) =
      ∑ j ∈ s, I.map X.wire Y.wire (g j) := by
  let safe := Allowed c.budget (.ofSlots X) (.ofSlots Y)
  let send (b : Block (QpBar p) (.ofSlots X) (.ofSlots Y)) := I.map X.wire Y.wire b
  have lift {b} (h : safe b) : c.budget.Matrix (X := X.wire.space) (Y := Y.wire.space) b :=
    ⟨by simpa [Bundle.grade_ofSlots] using grade,h.adm⟩
  have add {a b} (ha : safe a) (hb : safe b) :
      send (fun k y x => a k y x + b k y x) = send a + send b :=
    i.incarnation.add (lift ha) (lift hb)
  suffices safe (fun k y x => ∑ j ∈ s, g j k y x) ∧
      send (fun k y x => ∑ j ∈ s, g j k y x) = ∑ j ∈ s, send (g j)
    by exact this.2
  induction s using Finset.cons_induction with
  | empty =>
    have h : safe (fun _ _ _ => 0) := Allowed.zero grade
    simp only [Finset.sum_empty]
    exact ⟨h, by simpa using add h h⟩
  | cons j s _ ih =>
    simp only [Finset.sum_cons]
    exact ⟨(ok j).allowed.add ih.1, by rw [add (ok j).allowed ih.1, ih.2]⟩

variable [Finite L] [Helpers]

abbrev lift (u : Gauge c.budget A (.ofSlots X)) (v : Gauge c.budget B (.ofSlots Y))
    (f : Entries (QpBar p) L A B T) :
    Entries (QpBar p) L (.ofSlots X) (.ofSlots Y) T :=
  fun l t k y x => v.factor k y * u.factor k x * f l t k (v.row k y) (u.row k x)

theorem lift_ok (u : Gauge c.budget A (.ofSlots X)) (v : Gauge c.budget B (.ofSlots Y))
    {f : Entries (QpBar p) L A B T} (hf : Valid c.budget _ _ _ f) :
    Valid c.budget _ _ _ (lift u v f) ∧
      c.reader.read _ _ _ (lift u v f) = c.reader.read _ _ _ f :=
  Helpers.gauge c.readerLaw hf u v (fun _ _ => .of_forall fun _ _ _ => rfl)

omit [Helpers] in
theorem majorize {a b : EReal} {e : ℝ}
    (h : ∀ d : ℝ, b ≤ d → a ≤ ↑(d + e)) : a ≤ b + ↑e := by
  by_contra! hh
  obtain ⟨t,bt,ta⟩ := EReal.exists_between_coe_real hh
  refine ta.not_ge ?_
  rw [← sub_add_cancel t e]
  apply h
  have q := add_le_add bt.le (le_refl (↑(-e) : EReal))
  rw [add_assoc, ← EReal.coe_add, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at q
  exact q

theorem allowance (bridge : Bridge c.D c.budget I c.reader)
    (inc : Compatible c.D.toPrice c.good c.budget I)
    {W' : Finset (Book N)} (sub : W ⊆ W') (bg : Bg c L) (on : On bg W') :
    Allowance c W (c.D.width W') (c.D.ofTrial bg) := by
  intro J _ A B T f grade a b t ok
  let _ := Fintype.ofFinite J
  obtain ⟨X,⟨u⟩⟩ := Helpers.gauge_exists (localBudget_scalable c.frame p) A
  obtain ⟨Y,⟨v⟩⟩ := Helpers.gauge_exists (localBudget_scalable c.frame p) B
  obtain ⟨total,read⟩ := lift_ok u v (Valid.sum grade f ok)
  have each j := (lift_ok u v (ok j)).1
  apply majorize
  intro d bound
  rw [mul_comm, ← read, bridge.read_slots X Y total]
  refine Template.bill_sum c.D bg (bridge.legal X Y total)
    (fun j => bridge.legal X Y (each j)) ?_ ?_ ?_ (t.mono sub) on.1 on.2.1 on.2.2 ?_
  · intro l z
    rw [← map_sum inc total.grade _ (fun j => (each j).runs l z)]
    congr 1
    funext k y x
    simp only [lift, finsum_eq_sum_of_fintype, Finset.mul_sum]
  · exact fun i => sub (gauge_on u.ok a i)
  · exact fun i => sub (gauge_on v.ok b i)
  · intro j
    rw [← bridge.read_slots X Y (each j), (lift_ok u v (ok j)).2, mul_comm]
    exact iSup_le_iff.mp bound j

public theorem stairs : StatureAPI where
  discharge := by
    intro p _ N _ c I bridge inc L _ x W
    change Bg c L at x
    obtain ⟨W',sub,on⟩ := bg_exists x W
    refine ⟨c.D.width W', ?_⟩
    intro M _ cash h
    obtain ⟨y,rfl,onY⟩ := bg_revenue on h
    exact allowance bridge inc sub y onY

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Amir
