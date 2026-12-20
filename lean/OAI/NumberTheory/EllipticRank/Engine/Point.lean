module
public import OAI.NumberTheory.EllipticRank.Engine.Signals
public import OAI.NumberTheory.RankCircuits.NSA.Present
public import Mathlib.GroupTheory.QuotientGroup.Defs

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

variable {x x' : H.Signal A}

namespace Motor

def signals (H : Motor b K) (o : Obs G) (A : K.Wire) : AddSubgroup (H.Signal A) where
  carrier := {x | H.Live o x}
  zero_mem' := Live.zero
  add_mem' := Live.add
  neg_mem' := Live.neg

def subgroup {P : Type 1} [AddCommGroup P] (p : P → Prop) (z : p 0)
    (sub : ∀ x y, p x → p y → p (x-y)) : AddSubgroup P :=
  AddSubgroup.ofSub {x | p x} ⟨0,z⟩ (fun x hx y hy => by
    rw [← sub_eq_add_neg]; exact sub x y hx hy)

def unseen (H : Motor b K) (o : Obs G) (A : K.Wire) : AddSubgroup (H.signals o A) :=
  subgroup (fun x => H.Silent o {see (H.eye A) 0 x.1}) (.null (H.sense_eye _) (by trop))
    (fun _ _ => Silent.sub)

/-- Live wire expressions modulo silence as tested by eye. -/
def Point (H : Motor b K) (o : Obs G) (A : K.Wire) : Type 1 :=
  H.signals o A ⧸ H.unseen o A

instance : AddCommGroup (H.Point o A) := by unfold Point; infer_instance

open Classical in
/-- Live representative to point (zero on other expressions). -/
def snap (H : Motor b K) (o : Obs G) {A} (x : H.Signal A) : H.Point o A :=
  if h : H.Live o x then QuotientAddGroup.mk (⟨x,h⟩ : H.signals o A) else 0

end Motor
namespace Market.Live

theorem snap_eq (hx : H.Live o x) (hx' : H.Live o x') :
    H.snap o x = H.snap o x' ↔ H.Silent o {see (H.eye A) 0 (x-x')} := by
  rw [snap,snap,dite_eq_left hx,dite_eq_left hx']
  exact QuotientAddGroup.eq_iff_sub_mem (N := H.unseen o A) (x := ⟨_,hx⟩) (y := ⟨_,hx'⟩)

theorem snap_add (hx : H.Live o x) (hx' : H.Live o x') :
    H.snap o (x+x') = H.snap o x + H.snap o x' := by
  simp only [snap,dite_eq_left (hx.add hx'),dite_eq_left hx,dite_eq_left hx']; rfl

theorem snap_sub (hx : H.Live o x) (hx' : H.Live o x') :
    H.snap o (x-x') = H.snap o x - H.snap o x' := by
  simp only [snap,dite_eq_left (hx.sub hx'),dite_eq_left hx,dite_eq_left hx']; rfl

end Market.Live
namespace Motor

@[simp] theorem snap_zero (H : Motor b K) (o) : H.snap o (0 : H.Signal A) = 0 := by
  rw [snap,dite_eq_left (Live.zero)]; rfl

end Motor

theorem Market.Live.snap_eq_zero (hx : H.Live o x) :
    H.snap o x = 0 ↔ H.Silent o {see (H.eye A) 0 x} := by
  rw [← H.snap_zero, hx.snap_eq (Live.zero), sub_zero]

namespace Motor

theorem Point.rep (a : H.Point o A) : ∃ x, H.Live o x ∧ H.snap o x = a :=
  QuotientAddGroup.induction_on a
    (fun x => ⟨x.1,x.2, by rw [snap,dite_eq_left (show H.Live o x.1 from x.2)]⟩)

def act (H : Motor b K) {o : Obs G} {A B} (f : K.Arr A B) (a : H.Point o A) : H.Point o B :=
  H.snap o (H.send f a.rep.choose)

end Motor

theorem Market.Live.act (hx : H.Live o x) (f : K.Arr A B) :
    H.act f (H.snap o x) = H.snap o (H.send f x) := by
  obtain ⟨hy,e⟩ := (H.snap o x).rep.choose_spec
  rw [Motor.act,(hy.send f).snap_eq (hx.send f),← send_sub]
  exact ((hy.snap_eq hx).mp e).send f

namespace Motor

theorem act_add (f : K.Arr A B) (a a' : H.Point o A) :
    H.act f (a+a') = H.act f a + H.act f a' := by
  obtain ⟨x,hx,rfl⟩ := a.rep; obtain ⟨y,hy,rfl⟩ := a'.rep
  rw [← hx.snap_add hy,(hx.add hy).act,hx.act,hy.act,send_add,
    (hx.send f).snap_add (hy.send f)]

@[simp] theorem act_id (a : H.Point o A) : H.act (Knobs.id _) a = a := by
  obtain ⟨x,h,rfl⟩ := a.rep; rw [h.act,send_id]

theorem act_add_map (f k : K.Arr A B) (a : H.Point o A) :
    H.act (f+k) a = H.act f a + H.act k a := by
  obtain ⟨x,h,rfl⟩ := a.rep
  rw [h.act,h.act,h.act,send_plus,(h.send f).snap_add (h.send k)]

theorem act_comp (k : K.Arr B C) (f : K.Arr A B) (a : H.Point o A) :
    H.act (k.comp f) a = H.act k (H.act f a) := by
  obtain ⟨x,h,rfl⟩ := a.rep; rw [h.act,h.act,(h.send f).act,send_comp]

abbrev pointSpace :=
  (internalSpace Dyn.{1}).witness

def Depicts (z : H.Signal A) (a : H.Point o A) : Prop :=
  H.Live o z ∧ H.snap o z = a

instance : Law (H.Point o A) pointSpace := Law.present Depicts

instance : AllLegal (H.Point o A) where
  legal_all a I := by
    obtain ⟨x,h,rfl⟩ := a.rep
    exact (plot_present (fun _ => Depicts) _).mpr
      ⟨fun _ => x,by legal,fun _ => ⟨h,rfl⟩⟩

section
variable {I : NSA.Obj} {W : I → K.Wire}

theorem rep_point [Testable I] {a : ∀ i, H.Point o (W i)} (h : Legal a) :
    ∃ (x : ∀ i, H.Signal (W i)),
      Legal x ∧ (∀ i, H.Live o (x i)) ∧ a = fun i => H.snap o (x i) := by
  obtain ⟨z,hz,k⟩ := (legal_family_present_iff (fun _ => Depicts) _).mp h
  exact ⟨z,hz,fun i => (k i).1,funext fun i => (k i).2.symm⟩

theorem legal_snap {x : ∀ i, H.Signal (W i)}
    (h : ∀ i, H.Live o (x i))
    (lx : Legal x := by legal) :
    Legal (fun i => H.snap o (x i)) :=
  legal_family_present (fun _ => Depicts) _ x lx
    (fun i => ⟨h i,rfl⟩)

end

@[legal] theorem Point.legal_zero : Legal (fun A => (0 : H.Point o A)) := by
  legal_intro I W hW
  simp only [plot_iff_legal,← H.snap_zero]
  exact legal_snap (x := fun i => (0 : H.Signal (W i))) (fun _ => Live.zero)

@[legal] theorem Point.legal_add :
    Legal (fun A (a b : H.Point o A) => a+b) := by
  legal_intro I A hA a ha b hb
  rw [plot_iff_legal] at *
  obtain ⟨x,_,hx,rfl⟩ := rep_point ha
  obtain ⟨y,_,hy,rfl⟩ := rep_point hb
  simp only [← fun i => (hx i).snap_add (hy i)]
  exact legal_snap (fun i => (hx i).add (hy i))

@[legal] theorem legal_act : Legal (@act _ _ _ _ H o) := by
  legal_intro I A hA B hB f hf a ha
  rw [plot_iff_legal] at *
  obtain ⟨x,_,hx,rfl⟩ := rep_point ha
  simp only [fun i => (hx i).act (f i)]
  exact legal_snap (fun i => (hx i).send (f i))
