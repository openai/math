module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Drift

/-!
# Combining cast members from two teams

Independent product, and vertical translation.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false

variable {L M : Type}

def Actor.pull (a : Actor L) (f : M → L) : Actor M :=
  ⟨a.b,a.x.pull f,a.e⟩

def Actor.lift (a : Actor L) (c : Clock) : Actor L :=
  ⟨a.b.lift c,a.x,a.e⟩

namespace Cast

def pull (R : Cast L) (f : M → L) : Cast M :=
  R.map (fun a => a.pull f)

def both (R : Cast L) (S : Cast M) : Cast (L × M) :=
  R.pull Prod.fst + S.pull Prod.snd

def lift (R : Cast L) (c : Clock) : Cast L :=
  R.map (fun a => a.lift c)

end Cast

namespace Drift

variable (D : Drift L) (E : Drift M)

def along (f : Actor L → Actor M) : Drift M :=
  D.map (fun s => (f s.1,s.2))

def pull (f : M → L) := D.along (fun a => a.pull f)

def both := D.pull Prod.fst + E.pull Prod.snd

def lift (c : Clock) := D.along (fun a => a.lift c)

set_option backward.isDefEq.respectTransparency.types false in
lemma slope_both : (D.both E).slope = D.slope + E.slope := by
  simp [both,pull,along,slope,Actor.pull]

set_option backward.isDefEq.respectTransparency.types false in
lemma slope_lift (c) : (D.lift c).slope = D.slope := by
  simp [lift,along,slope,Actor.lift]

lemma un_add {E : Drift M} {f : Actor L → Actor M} {R : Cast L} {S : Cast M}
    (h : E.cast = R.map f + S) :
    ∃ (D : Drift L) (E' : Drift M), E = D.along f + E' ∧ D.cast = R ∧ E'.cast = S := by
  induction R using Multiset.induction generalizing E with
  | empty => exact ⟨0,E,by simp [along],cast_zero,by simpa using h⟩
  | cons a R ih =>
    rw [Multiset.map_cons,Multiset.cons_add] at h
    obtain ⟨d,E,rfl,h'⟩ := split h
    obtain ⟨D,E,rfl,h₁,h₂⟩ := ih h'
    exact ⟨(a,d) ::ₘ D, E, by simp [along], by simp [h₁], h₂⟩

lemma un {E : Drift M} {f : Actor L → Actor M} {R : Cast L}
    (h : E.cast = R.map f) :
    ∃ D : Drift L, E = D.along f ∧ D.cast = R := by
  obtain ⟨D,E,rfl,h₁,h₂⟩ := un_add (h.trans (add_zero _).symm)
  have : E = 0 := by simpa [cast] using h₂
  exact ⟨D, by rw [this,add_zero], h₁⟩

lemma un_both {P : Drift (L × M)} {R : Cast L} {S : Cast M}
    (h : P.cast = R.both S) :
    ∃ (D : Drift L) (E : Drift M), P = D.both E ∧ D.cast = R ∧ E.cast = S := by
  obtain ⟨D,_,rfl,h₁,h₂⟩ := un_add h
  obtain ⟨E,rfl,h'⟩ := un h₂
  exact ⟨D,E,rfl,h₁,h'⟩

lemma un_lift {P : Drift L} {R : Cast L} {c} (h : P.cast = R.lift c) :
    ∃ D : Drift L, P = D.lift c ∧ D.cast = R :=
  un h

end Drift

variable [VerticalSystem] {V : Venue} [Finite L] [Finite M]

lemma Pad.pull_sup_map {ι : Type} (R : Multiset ι) (g : ι → Pad V L) (f : M → L) :
    Pad.pull (R.map g).sup f = (R.map fun i => (g i).pull f).sup := by
  induction R using Multiset.induction with
  | empty => simp
  | cons i R ih => simp [ih]

lemma Pad.vert_sup_map {ι : Type} (R : Multiset ι) (g : ι → Pad V L) (t) :
    Pad.vert (R.map g).sup t = (R.map fun i => (g i).vert t).sup := by
  induction R using Multiset.induction with
  | empty => simp
  | cons i R ih => simp [ih]

variable (C : Stack V L) (F : Stack V M)
variable (R : Cast L) (S : Cast M)

set_option backward.isDefEq.respectTransparency.types false in
lemma home_both :
    home (stacksBoth C F) (R.both S) = stacksBoth (home C R) (home F S) := by
  funext σ t
  simp only [home,stacksBoth,Pad.both,Pad.pull_sup,Pad.pull_sup_map,Post.pull, Cast.both,
    Cast.pull,Actor.pull,Multiset.map_add,Multiset.map_map,Multiset.sup_add]
  ac_rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma home_lift (c) :
    home (liftBy c C) (R.lift c) = liftBy c (home C R) := by
  funext σ t
  simp [home,liftBy,Pad.vert_sup_map, Cast.lift, Actor.lift]

set_option backward.isDefEq.respectTransparency.types false in
lemma walk_both (D : Drift L) (E : Drift M) (σ r) :
    walk (stacksBoth C F) (D.both E) σ r =
      (walk C D σ r).both (walk F E σ r) := by
  simp only [walk,mark,stacksBoth,Pad.both,Pad.pull_sup,Pad.pull_sup_map,Post.pull, Drift.both,
    Drift.pull,Drift.along,Actor.pull,Multiset.map_add,Multiset.map_map,Multiset.sup_add]
  ac_rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma walk_lift (D : Drift L) (c σ r) :
    walk (liftBy c C) (D.lift c) σ r = (walk C D σ r).vert (c.read σ) := by
  simp [walk,mark,liftBy,Pad.vert_sup_map,Drift.lift,Drift.along,Actor.lift]

variable {C F R S}
variable {A : Stack V L} {B : Stack V M}

lemma Live.both (h : Live C A R) (k : Live F B S) :
    Live (stacksBoth C F) (stacksBoth A B) (R.both S) where
  core := h.core.both k.core
  assembled := by rw [home_both,h.assembled,k.assembled]
  tends P e r := by
    obtain ⟨D,E,rfl,h₁,h₂⟩ := Drift.un_both e
    rw [Drift.slope_both,mul_add]
    refine ((h.tends _ h₁ r).add (k.tends _ h₂ r)).congr fun σ => ?_
    rw [walk_both, (h.core.walk ..).rate_both (k.core.walk ..), stacksBoth,
      (h.sound.base _).rate_both (k.sound.base _)]
    ring
  behind P e r _ _ _ ha hx := by
    obtain ⟨D,E,rfl,h₁,h₂⟩ := Drift.un_both e
    simp only [walk_both]
    rcases Multiset.mem_add.mp ha with l | l
    · obtain ⟨⟨a,d⟩,hm,he⟩ := Multiset.mem_map.mp l
      cases he
      filter_upwards [h.behind _ h₁ r hm hx] with σ hs
      simp only [Actor.pull, ← Post.pull]
      exact le_sup_of_le_left (Pad.pull_mono hs _)
    · obtain ⟨⟨a,d⟩,hm,he⟩ := Multiset.mem_map.mp l
      cases he
      filter_upwards [k.behind _ h₂ r hm hx] with σ hs
      simp only [Actor.pull, ← Post.pull]
      exact le_sup_of_le_right (Pad.pull_mono hs _)

lemma Live.lift (h : Live C A R) (c) :
    Live (liftBy c C) (liftBy c A) (R.lift c) where
  core := h.core.lift _
  assembled := by rw [home_lift,h.assembled]
  tends P e r := by
    obtain ⟨D,rfl,h'⟩ := Drift.un_lift e
    simp only [walk_lift,Drift.slope_lift]
    simpa [liftBy] using h.tends _ h' r
  behind P e r _ _ _ ha hx := by
    obtain ⟨D,rfl,h'⟩ := Drift.un_lift e
    obtain ⟨⟨a,d⟩,hm,he⟩ := Multiset.mem_map.mp ha
    cases he
    simp only [walk_lift,Actor.lift,Post.send_lift]
    exact (h.behind _ h' r hm hx).mono fun _ hs => Pad.vert_mono hs _

lemma Ready.both (h : Ready A R) (k : Ready B S) :
    Ready (stacksBoth A B) (R.both S) :=
  (h.choose_spec.both k.choose_spec).ready

lemma Ready.lift (h : Ready A R) (c) :
    Ready (liftBy c A) (R.lift c) :=
  (h.choose_spec.lift c).ready

variable {b : Post} {x : Code L}

lemma Pin.left (pin : Pin A b x) (B : Stack V M) :
    Pin (stacksBoth A B) b (x.pull Prod.fst) := by
  intro σ d
  rw [← Post.pull]
  exact le_sup_of_le_left (Pad.pull_mono (pin σ d) _)

lemma energy_left (s : Sound A) (t : Sound B) :
    energy (stacksBoth A B) b (x.pull Prod.fst) = energy A b x := by
  unfold energy
  congr 1
  funext σ

  have eq : query (stacksBoth A B) b (x.pull Prod.fst) σ 1 =
      (query A b x σ 1).both (B σ 0) := by
    rw [query,query,stacksBoth,Pad.both,Pad.both,Pad.pull_sup,Post.pull,sup_right_comm]
  rw [increment,increment,eq,stacksBoth,(query_nice s ..).rate_both (t.base _),
    (s.base _).rate_both (t.base _)]
  ring

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
