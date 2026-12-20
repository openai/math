module
public import OAI.NumberTheory.EllipticRank.Low.Steady
public import OAI.NumberTheory.EllipticRank.Low.Admit
public import OAI.NumberTheory.RankCircuits.HX.RollPi

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

variable [h.B.Rolls] {q : Hot h.B}

namespace Film
def roll (U : Film h a) (X : r.G.R) : Film h a :=
  ⟨fun j => (U.still j).roll X,by legal⟩

def back (U : Film h a) (X : r.G.R) : Film h a :=
  ⟨fun j => (U.still j).back X,by legal⟩

@[legal] theorem legal_roll : Legal (fun a => @roll r h a _) := by unfold roll; legal
@[legal] theorem legal_back : Legal (fun a => @back r h a _) := by unfold back; legal

theorem frame_roll (U : Film h a) (X j) :
    (U.roll X).frame j = (U.frame j).roll X ⊔ h.d.get a j := rfl

theorem frame_inf_back (U V : Film h a) (X j) :
    (U ⊓ V.back X).frame j = (U.frame j).rollPre X (V.frame j) :=
  Sub.zone_inf_back (U.still j) (V.still j) X

@[simp] theorem montage_roll (U : Film h a) (X) :
    (U.roll X).montage = U.montage.roll X := (Sub.roll_pi (V := U.still) (t := X)).symm

@[simp] theorem montage_back (U : Film h a) (X) :
    (U.back X).montage = U.montage.back X := (Sub.back_pi (V := U.still) (t := X)).symm

end Film

abbrev Hot.fire (q : Hot h.B) (t : Tune r.G r.L) [Sized h t] := (Hot.spool q).low t

variable [Sized h t]

def Hot.showFilm (q : Hot h.B) (t : Tune r.G r.L) [Sized h t] (U : Film h a) :
    (q.fire t).Zone a :=
  (Hot.spool q).project t U (q.dubs t U)

theorem Hot.screen (q : Hot h.B) (t : Tune r.G r.L) [Sized h t] (U : Film h a) :
    Screens U (q.showFilm t U) := (Hot.spool q).screens ..

@[legal] theorem Hot.legal_showFilm : Legal (fun a => q.showFilm (a := a) t) := by
  unfold showFilm; legal

def turn (u : (q.fire t).Zone a) (x : r.L.R) :=
  q.showFilm t ((Screens.exists_rep u).choose.roll (t.climb x))

def returnTo (u : (q.fire t).Zone a) (x : r.L.R) :=
  q.showFilm t ((Screens.exists_rep u).choose.back (t.climb x))

variable {o : Obs r.L}

abbrev run (p : (q.fire t).Pin o a) (x : r.L.R) : (q.fire t).Pin o a :=
  El.roll p (t.climb x)

theorem mem_turn (p : (q.fire t).Pin o a) (u : (q.fire t).Zone a) (x) :
    p ∈ₕ turn u x ↔ ∃ y ∈ₕ u, run y x = p := by
  rw [turn,(q.screen t _).mem,Film.montage_roll,Sub.mem_roll]
  exact exists_congr fun y => and_congr ((Screens.exists_rep u).choose_spec.mem y).symm Iff.rfl

theorem mem_return (p : (q.fire t).Pin o a) (u : (q.fire t).Zone a) (x) :
    p ∈ₕ returnTo u x ↔ run p x ∈ₕ u := by
  rw [returnTo,(q.screen t _).mem,Film.montage_back,Sub.mem_back]
  exact ((Screens.exists_rep u).choose_spec.mem _).symm

variable [Steady h t]
variable {U : Film h a} {u : (q.fire t).Zone a} {X : r.G.R} {x : r.L.R}

theorem turns (e : Screens U u) (k : t.Fix X x) : Screens (U.roll X) (turn u x) := by
  refine (Screens.of_mem (U := U.roll (t.climb x)) (fun p => ?_)).change ?_
  · rw [mem_turn,Film.montage_roll,Sub.mem_roll]
    exact exists_congr fun y => and_congr (e.mem y) Iff.rfl
  · rw [Film.Same,Film.montage_roll,Film.montage_roll]
    exact ⟨roll_near _ (t.climb_fix _) k, roll_near _ k (t.climb_fix _)⟩

theorem returns (e : Screens U u) (k : t.Fix X x) : Screens (U.back X) (returnTo u x) := by
  refine (Screens.of_mem (U := U.back (t.climb x)) (fun p => ?_)).change ?_
  · rw [mem_return,Film.montage_back,Sub.mem_back]
    exact e.mem _
  · rw [Film.Same,Film.montage_back,Film.montage_back]
    exact ⟨back_near _ (t.climb_fix _) k, back_near _ k (t.climb_fix _)⟩

@[legal] theorem legal_turn : Legal (fun a => turn (a := a) (q := q) (t := t)) := by
  legal_intro P A hA u hu x hx
  obtain ⟨_,_,e⟩ := Screens.legal.mp hu.asLegal
  obtain ⟨_,_,k⟩ := t.legal_lift_fix hx.asLegal
  exact plot_iff_legal.mpr (Screens.legal.mpr ⟨_,by legal,fun i => turns (e i) (k i)⟩)

@[legal] theorem legal_return : Legal (fun a => returnTo (a := a) (q := q) (t := t)) := by
  legal_intro P A hA u hu x hx
  obtain ⟨_,_,e⟩ := Screens.legal.mp hu.asLegal
  obtain ⟨_,_,k⟩ := t.legal_lift_fix hx.asLegal
  exact plot_iff_legal.mpr (Screens.legal.mpr ⟨_,by legal,fun i => returns (e i) (k i)⟩)

instance : (q.fire t).Rolls where
  run := run
  push := turn
  pull u x v := u ⊓ returnTo v x
  run_nonpos x _ l := El.roll_nonpos x (t.climb_nonpos l)
  run_run x _ _ l k := by
    unfold run; rw [t.climb_add]
    exact El.roll_roll x (t.climb_pos l) (t.climb_pos k)
  run_add _ _ _ := El.add_roll ..
  act_run f _ _ := (h.shift f).apply_roll ..
  run_mem p x u := by
    obtain ⟨_,e⟩ := Screens.exists_rep u
    rw [e.mem,e.mem]; exact Sub.roll_mem _ _
  mem_push p x u := mem_turn p u x
  mem_pull p x u v := by rw [Zone.mem_inf, mem_return]
  dim_pull x u v := by
    obtain ⟨_,e⟩ := Screens.exists_rep u; obtain ⟨_,k⟩ := Screens.exists_rep v
    rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq]
    apply ((turns e (t.climb_fix x)).leak k).eq (e.leak (returns k (t.climb_fix x)))
    rw [Film.montage_roll,Film.montage_back,Sub.leak_roll]
  legal_run o x := show Legal (fun a (p : (h.box a).El (t.zoom o)) => p.roll (t.climb x)) by legal
  legal_push := legal_turn
  legal_pull := by legal
