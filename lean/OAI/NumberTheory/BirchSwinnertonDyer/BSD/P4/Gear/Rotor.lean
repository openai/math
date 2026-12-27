module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LegUnpin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellStamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Capture
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP.TensorCoherence


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Gear

open P2 SharedCat Log LegTwist

/-- A plot of unary axes (support may include auxiliary axes). -/
structure Rotor (C : Context) (I : Type) where
  x : I → ℝ
  mem : ∀ i, x i ∈ C.model.axes
  aux : I → Set ℝ
  self : ∀ i, x i ∈ aux i

namespace Rotor

variable {C : Context} {I : Type} (r : Rotor C I)

def core (x : I → ℝ) (h : ∀ i, x i ∈ C.model.axes) : Rotor C I :=
  ⟨x, h, fun i => {x i}, fun _ => rfl⟩

def master (C : Context) : Rotor C C.model.axes := core Subtype.val Subtype.prop

def atX (x : ℝ) : Unit ↪ ℝ := ⟨fun _ => x, Function.injective_of_subsingleton _⟩

@[instance_reducible]
def W : WX C where
  α := I
  I := Unit
  b := .basic 0
  B i := ⟨atX (r.x i), C.model.spread (r.aux i), fun _ => C.model.subset_spread _ (r.self i)⟩
  allows i := ⟨fun _ => r.mem i, fun _ => C.model.pool_subset_spread (r.self i)⟩

theorem bounded : r.W.b.Bounded := Budget.bounded_basic_const 0

@[simp] theorem range (i) : r.W.range i = {r.x i} :=
  Set.Subset.antisymm (Set.range_subset_iff.mpr fun _ => rfl)
    (Set.singleton_subset_iff.mpr ⟨(), rfl⟩)

@[simp] theorem support (i) : r.W.support i = C.model.spread (r.aux i) := rfl

def step : (master C).W.Step r.W where
  r i := ⟨_, r.mem i⟩
  e := .refl Unit
  sub i := ⟨C.model.spread_mono (Set.singleton_subset_iff.mpr (r.self i)), fun _ => rfl⟩
  linLe := Budget.LinLe.refl r.W.b

def pole (d : Pole) : r.W.P := Ctrl.const _ d

def twist (d : Pole) : r.W.T := rectangle (fun _ => r.pole d)

def cut (p : Cut Leg) : Cut r.W.L :=
  ⟨ClosedLeg.const r.bounded.light p.val, fun _ => p.prop⟩

@[instance_reducible]
def tooth (d : Pole) (w : Wrd Unit) (p : Cut Leg) : r.W.Box where
  w _ := w
  ps := [legCut () (r.cut p)]
  d := r.twist d

def addr (C : Context) (x : ℝ) (d : Pole) (w : Wrd Unit) (p : Cut Leg) : TCell where
  w := w.reaxis (atX x)
  ps := {legCut x p}
  d := rectangle (Box.single x d : C.R.Rect)

variable (d : Pole) (w : Wrd Unit) (p : Cut Leg)

theorem valid : r.W.Valid (fun _ => w) :=
  C.model.valid r.bounded.light r.W.allows (.const ..)

theorem forest : r.W.Forest true (r.tooth d w p).ps :=
  P2.Forest.mark (.leg _ rfl)

theorem sound : (r.tooth d w p).Sound :=
  (r.W.loose_bounded _ r.bounded).soundG_of_length (r.valid _) (r.forest ..)
    (Nat.card_unique (α := Unit)).symm

theorem live_single (C : Context) (x : ℝ) (d : Pole) :
    (Box.single x d : C.R.Rect).live ⊆ {x} :=
  fun _ h => not_not.mp (fun n => h (Box.single_of_ne n _))

theorem stamp (i) :
    r.W.stamp i (r.twist d) = rectangle (Box.single (r.x i) d : C.R.Rect) := by
  rw [WX.stamp_eq_iff, twist, eval_rectangle, restrict_rectangle, live_rectangle, range]
  exact ⟨congrArg _ (funext fun _ => (Box.single_self ..).symm), live_single ..⟩

theorem address (i) :
    (r.tooth d w p).addr i = addr C (r.x i) d w p := by
  refine TCell.ext rfl ?_ (r.stamp d i)
  change ({(r.W.stamp i).cut (legCut () (r.cut p))} : Multiset _) = _
  rw [WX.stamp_legCut]
  rfl

theorem matching :
    r.step.MatchBox ((master C).tooth d w p) (r.tooth d w p) := by
  refine ⟨⟨funext fun _ => WW.reaxis_id w, ?_⟩, ?_⟩
  · change List.Perm [r.step.tm.cut (legCut () ((master C).cut p))] _
    rw [WX.Step.tm_legCut]
    exact .refl _
  · change r.step.tm ((master C).twist d) = r.twist d
    exact WX.stamp_ext (fun i => by rw [WX.Step.stamp_tm, stamp, stamp]; rfl)

theorem good {x : ℝ} (hx : x ∈ C.model.axes) :
    (addr C x d w p).Good C {x} := by
  apply TCell.good_of_exists (.singleton hx)
  intro V i h
  have := h.one
  let m := master C
  have e : V.Extends i m.W ⟨x, hx⟩ :=
    ⟨by rw [range]; exact h, h.spread_subset⟩
  have k := e.step.match_box (m.tooth d w p)
  refine ⟨_, (k.addr i).symm.trans (m.address ..), e.step.sound (m.sound d w p) ?_ k⟩
  exact (V.loose_bounded _ (Budget.bounded_finite _)).blankG
    (k.valid (m.valid w)) ((m.forest d w p).step _)

theorem recognizes (C : Context) : ((master C).tooth d w p).Recognizes
    (fun x => addr C x.1 d w p) (fun x => {x.1}) :=
  ⟨(master C).sound .., fun x => good _ _ _ x.2, fun x => ((master C).range x).ge,
    (master C).address d w p, fun _ => rfl⟩

theorem can_gauge (C : Context) (d : Pole) (w : Wrd Unit) (p : Cut Leg) :
    ∃ b : ∀ x, Gauge ((addr C x d w p).raw C {x}),
      ∃ h : ((master C).tooth d w p).Captures (fun x => ⟨_, _, b x.1⟩), h.Strict := by
  classical
  have h := recognizes d w p C
  obtain ⟨X, ⟨e⟩⟩ := h.sound.repr
  obtain ⟨Y, ⟨f⟩, hy⟩ := VP.exists_iso_isConcrete X
  let rep : RepBy ((master C).tooth d w p).sec Y := (show RepBy _ X from ⟨e.symm⟩).post f.symm
  let b (x : ℝ) : Gauge ((addr C x d w p).raw C {x}) :=
    if hx : x ∈ C.model.axes then h.basis rep ⟨x, hx⟩ else ⟨_, 𝟙 _, 𝟙 _⟩
  refine ⟨b, ?_⟩
  have hb : (fun x : C.model.axes => (⟨_, _, b x.1⟩ : Dress C)) = h.dress rep := by
    funext x
    unfold b
    rw [dite_eq_left x.prop]
  erw [hb]
  exact ⟨h.captures rep, (h.captures rep).strict_of_calibrated (h.calibrated rep) hy⟩

/-- Priced unary slot: pole at this axis, reference elsewhere;
word and one leg cut at this axis. -/
def slot (C : Context) (x : ℝ) (d : Pole) (w : Wrd Unit) (p : Cut Leg) : Dress C :=
  ⟨_, _, (can_gauge C d w p).choose x⟩

@[simp] theorem cell_slot {x : ℝ} : (slot C x d w p).cell = addr C x d w p := rfl

@[simp] theorem support_slot {x : ℝ} : (slot C x d w p).support = {x} := rfl

theorem slot_strict :
    ∃ h : (r.tooth d w p).Captures (fun i => slot C (r.x i) d w p), h.Strict := by
  obtain ⟨h, s⟩ := (can_gauge C d w p).choose_spec
  exact ⟨_, h.strict_step _ (r.matching ..) (r.sound d w p).blank s⟩

theorem captures : (r.tooth d w p).Captures (fun i => slot C (r.x i) d w p) :=
  (r.slot_strict d w p).choose

theorem strict : (r.captures d w p).Strict :=
  (r.slot_strict d w p).choose_spec

theorem valid_slot {x : ℝ} (hx : x ∈ C.model.axes) : (slot C x d w p).Valid :=
  (((master C).captures d w p).sees ⟨x, hx⟩).valid

theorem twist_mono : Monotone r.twist :=
  fun _ _ h => (rectangle_le_rectangle ..).mpr fun _ _ => h

theorem twist_ref : r.twist C.R.ref = base r.W.ref := rfl

theorem twist_add (e : Pole) : r.twist (d + e) = r.twist d + r.twist e := by
  unfold twist
  rw [← map_add]
  rfl

theorem twist_unary : r.twist d = unary () (r.pole d) := by
  rw [twist, rectangle_eq_plain, unary_eq_plain, Twist.unary]
  exact congrArg _ (congrArg _ (funext fun _ => (ite_eq_left rfl).symm))

theorem twist_eq (e : Pole) : r.twist d = r.twist e + unary () (r.pole (d - e)) := by
  rw [← twist_unary, ← twist_add, add_sub_cancel]

theorem cut_mono : Monotone r.cut := fun _ _ h _ => h

end Rotor
end BSD.P4.Gear

end OAI.NumberTheory.BirchSwinnertonDyer
