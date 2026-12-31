module
public import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Track
public import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Mirror
public import OAI.NumberTheory.Langlands.BlochKato.Price.Base.FinitePre

/-!
# The pre-room of a track
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Bay

open scoped Ac

variable {O : Type} [CommRing O] {A : Site O}
variable {D : Deck A} {M : Dock D}

namespace Track

variable (T : Track D) (m : Mirror A)

def land : Set ℝ := {i | i = 0 ∨ i = T.last ∨ i ∈ T.s}

lemma finite : T.land.Finite :=
  (((T.s.finite_toSet).insert T.last).insert 0)

def gate : T.land := ⟨0,.inl rfl⟩
def endgate : T.land := ⟨T.last,.inr (.inl rfl)⟩

/-- Data at a point. The two legs are meaningful at points which can
be the start resp. end of an edge, and the closer at internal points.
`select` picks one of three potential supports according to point
type. -/
structure Chair where
  S : Site O
  frame : S.Frame
  act : S.R →ₗ[O] Module.End O T.V
  leave : m.op.R → S.R
  arrive : A.R → S.R
  tie : A.R → S.R
  select : A.R → A.R → Opt D → S.R

abbrev origin : T.Chair m where
  S := m.op
  frame := m.v
  act := (Away T.toDock).val.toLinearMap.comp (T.start.comp m.back.toLinearMap)
  leave := id
  arrive _ := 0
  tie _ := 0
  select x _ _ := m.send x

abbrev endpt : T.Chair m where
  S := A
  frame := m.u
  act := T.act
  leave _ := 0
  arrive := id
  tie _ := 0
  select _ x _ := x

abbrev foyer (i : ℝ) : T.Chair m where
  S := m.optic D
  frame := m.frame D
  act := (Away T.toDock).val.toLinearMap.comp (T.mid i)
  leave := m.depart D
  arrive := m.receive D
  tie := close D
  select _ _ x := x

def chair (i : ℝ) :=
  if i = 0 then T.origin m else if i = T.last then T.endpt m else T.foyer m i

lemma chair_start : T.chair m 0 = T.origin m := ite_eq_left rfl

lemma chair_last : T.chair m T.last = T.endpt m := by
  rw [chair, ite_eq_right T.pos.ne', ite_eq_left rfl]

lemma chair_mid {i} (hi : i ∈ T.s) : T.chair m i = T.foyer m i := by
  rw [chair, ite_eq_right (T.inside hi).1.ne', ite_eq_right (T.inside hi).2.ne]

lemma origin_act (x) : (T.origin m).act x = (T.start (m.back x)).val := rfl

/-- The three point cases, with chair made explicit. -/
@[elab_as_elim] lemma cases_chair {P : ℝ → T.Chair m → Prop}
    (left : P 0 (T.origin m)) (right : P T.last (T.endpt m))
    (mid : ∀ i ∈ T.s, P i (T.foyer m i)) {i} (h : i ∈ T.land) :
    P i (T.chair m i) := by
  rcases h with rfl | rfl | h
  · rwa [chair_start]
  · rwa [chair_last]
  · rw [chair_mid T m h]; exact mid _ h

lemma compat {i j} (hi : i ∈ T.land) (hj : j ∈ T.land) :
    i ≠ j → ∀ x y, Commute ((T.chair m i).act x) ((T.chair m j).act y) := by
  have end_comm (f : Away T.toDock) a : Commute f.val (T.act a) :=
    LinearMap.ext (away_act f a)
  let incl := (Away T.toDock).val
  refine T.cases_chair m ?_ ?_ ?_ hi
  · refine T.cases_chair m ?_ ?_ ?_ hj
    · exact fun h => (h rfl).elim
    · exact fun _ x y => end_comm (T.start (m.back x)) y
    · exact fun j _ _ x y => (T.apart (m.back x) j y).map incl
  · refine T.cases_chair m ?_ ?_ ?_ hj
    · exact fun _ x y => (end_comm (T.start (m.back y)) x).symm
    · exact fun h => (h rfl).elim
    · exact fun j _ _ x y => (end_comm (T.mid j y) x).symm
  · intro i _
    refine T.cases_chair m ?_ ?_ ?_ hj
    · exact fun _ x y => ((T.apart (m.back y) i x).map incl).symm
    · exact fun _ x y => end_comm (T.mid i x) y
    · exact fun _ _ h x y => (T.apart' h x y).map incl

variable (h : T.Coherent)
include h

lemma act_law {i} (hi : i ∈ T.land) :
    ∀ x y, (T.chair m i).act (x*y) = (T.chair m i).act x * (T.chair m i).act y := by
  refine T.cases_chair m ?_ ?_ ?_ hi
  · intro x y
    rw [origin_act,m.mul,h.start_mul]; rfl
  · exact fun _ _ => LinearMap.ext (fun z => (T.law _ _ z).symm)
  · exact fun _ e _ _ => congrArg Subtype.val (h.mid_mul e ..)

lemma act_unit {i} (hi : i ∈ T.land) :
    (T.chair m i).act (T.chair m i).S.e T.u = T.u := by
  refine T.cases_chair m ?_ ?_ ?_ hi
  · rw [origin_act, show (T.origin m).S.e = m.op.e from rfl, m.e,h.start_u]
  · exact T.eu
  · exact fun _ e => h.mid_u e

lemma act_nat {i} (hi : i ∈ T.land) :
    ∀ a b x y, (T.chair m i).act ((T.chair m i).S.t a b) (T.t x y) =
      T.t ((T.chair m i).act a x) ((T.chair m i).act b y) := by
  refine T.cases_chair m ?_ ?_ ?_ hi
  · intro a b x y
    show (T.start (m.back (m.op.t a b))).val _ = _
    rw [m.t,h.start_t]; rfl
  · exact T.nat
  · exact fun _ e => h.mid_t e

@[instance_reducible]
def base (h : T.Coherent) : Base O O T.land where
  S i := (T.chair m i).S
  V := T.V
  act i := (T.chair m i).act
  law i := T.act_law m h i.2
  commute {i j} e := T.compat m i.2 j.2 (fun eq => e (Subtype.ext eq))
  u := T.u
  t := T.t

omit h

open Finset

private lemma nc_lift {X Y M N : Type} [Monoid M] [Monoid N]
    (i : X ↪ Y) (p : Finset X) {q} (hq : p.map i = q)
    (f : X → N) (g : Y → M) (j : M →* N)
    (e : ∀ x ∈ p, f x = j (g (i x))) (cf cg) :
    p.noncommProd f cf = j (q.noncommProd g cg) := by
  subst q
  rw [map_noncommProd,noncommProd_congr rfl e]
  simp [noncommProd]

section
variable [Fintype T.land]

include h

lemma op_all (a : (T.base m h).Maps) (y : ℝ → Opt D)
    (mid : ∀ i : T.land, i.val ∈ T.s →
      (T.base m h).act i (a i) = (T.mid i (y i)).val) :
    let C := T.base m h
    C.op univ a = (C.act T.gate (a T.gate) * (T.batch y).val) *
      C.act T.endgate (a T.endgate) := by
  intro C
  let p := univ.filter (fun i : T.land => i.val ∈ T.s)
  have mem (i) : i ∈ p ↔ i.val ∈ T.s := by simp [p]
  have all : univ = insert T.endgate (insert T.gate p) := by
    ext i
    simp only [mem_univ, mem_insert, mem, true_iff]
    rcases i.2 with e|e|e
    · exact .inr (.inl (Subtype.ext e))
    · exact .inl (Subtype.ext e)
    · exact .inr (.inr e)
  have ng : T.gate ∉ p := fun e => lt_irrefl (0:ℝ) (T.inside ((mem _).1 e)).1
  have ne : T.endgate ∉ insert T.gate p := by
    simp only [mem_insert,mem,not_or]
    exact ⟨fun e => T.pos.ne' (congrArg Subtype.val e),T.last_not⟩
  let v : T.land ↪ ℝ := Function.Embedding.subtype _
  have e : p.map v = T.s := by
    ext i
    simp only [mem_map, mem]
    constructor
    · rintro ⟨_,e,rfl⟩; exact e
    · exact fun h => ⟨⟨i,.inr (.inr h)⟩,h,rfl⟩
  have aux : C.op p a = (T.batch y).val :=
    nc_lift v p e _ _ (Away T.toDock).val.toMonoidHom
      (fun i hi => mid i ((mem i).1 hi)) _ _
  rw [all,C.op_insert' ne,C.op_insert ng,aux]

variable {I : Type}

omit h [Fintype T.land] in
def occupy {x : I → T.V} (c : I → A.R) (s : T.Seats x) (i : ℝ) (B : T.Chair m) (j : I) : B.S.R :=
  B.select (s.a j) (c j) (twin D (s.b i j) (s.c i j))

lemma turn (g : Turn I) (x : I → T.V) :
    let C := T.base m h
    ∃ f : I → C.Maps, (∀ j, C.Fits (x j) (f j)) ∧
      C.op univ (fun i => g.go (C.S i) (fun j => f j i)) (g.src.play T.toDock x) =
        g.tgt.play T.toDock x := by
  intro C
  choose p e using fun i => T.supp (x i)
  let c i := peb (p i)
  obtain ⟨s,hs⟩ := h.coherence g x c (fun _ => D.obj _) e
  let occ := T.occupy m c s
  let turn (i) (B : T.Chair m) := B.act (g.go B.S (occ i B))
  let f : I → C.Maps := fun j i => occ i (T.chair m i) j
  refine ⟨f, ?_, ?_⟩
  · intro j i
    let ok (i) (B : T.Chair m) := B.S.Obj (occ i B j) ∧ B.act (occ i B j) (x j) = x j
    change ok i (T.chair m i)
    refine T.cases_chair m ?_ ?_ ?_ i.2
    · refine ⟨m.send_obj (s.left j).1,?_⟩
      show (T.start (m.back (m.send _))).val _ = _
      rw [m.loop]
      exact (s.left j).2
    · exact ⟨D.obj _,e j⟩
    · intro _ hi
      exact ⟨twin_obj D (s.middle hi j).1 (s.middle hi j).2.1,(s.middle hi j).2.2⟩
  let y := fun i => twin D (g.go A (s.b i)) (g.undo A (s.c i))
  let a : C.Maps := fun i => g.go (C.S i) (fun j => f j i)
  have left : C.act T.gate (a T.gate) = (T.start (g.undo A s.a)).val := by
    change turn 0 (T.chair m 0) = _
    rw [chair_start]
    show (T.start (m.back (g.go m.op (fun j => m.send (s.a j))))).val = _
    simp only [m.go,m.loop]
  have last : C.act T.endgate (a T.endgate) = T.act (g.go A c) := by
    change turn T.last (T.chair m T.last) = _
    rw [chair_last]; rfl
  have mid : ∀ i : T.land, i.val ∈ T.s → C.act i (a i) = (T.mid i (y i)).val := by
    intro i hi
    change turn i (T.chair m i) = _
    rw [chair_mid T m hi]
    exact congrArg (fun z => (T.mid i z).val) (m.go_optic D g (s.b i) (s.c i))
  rw [T.op_all m h a y mid, left, last]
  exact hs

lemma tests : (T.base m h).Test where
  eu i := T.act_unit m h i.2
  nat i := T.act_nat m h i.2
  left x := by
    obtain ⟨_,f,e⟩ := T.turn m h (.l x) id
    exact ⟨_,f x,e⟩
  right x := by
    obtain ⟨_,f,e⟩ := T.turn m h (.r x) id
    exact ⟨_,f x,e⟩
  braid x y := by
    obtain ⟨_,f,e⟩ := T.turn m h (.b x y) id
    exact ⟨_,_,f x,f y,e⟩
  assoc x y z := by
    obtain ⟨_,f,e⟩ := T.turn m h (.a x y z) id
    exact ⟨_,_,_,f x,f y,f z,e⟩

end

@[instance_reducible]
def pre (h : T.Coherent) : Pre O O T.land where
  toBase := T.base m h
  valid := by
    let := T.finite.fintype
    exact (T.tests m h).valid
  frame i := (T.chair m i).frame
