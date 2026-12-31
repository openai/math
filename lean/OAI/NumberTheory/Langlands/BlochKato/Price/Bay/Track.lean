module
public import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Through
public import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Optic
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Basic.Real.Basic

/-!
# Finite pre-paths
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Bay

open scoped Ac

variable {O : Type} [CommRing O] {A : Site O}
variable {D : Deck A} {M : Dock D}

/-- A finite subdivision with endpoints 0,last and interiors s,
with coupon module and actions for Aᵒᵖ on the left, Opt inside
and A on right. `ticket i j` places arrows on intervals.
`test` projects to the endpoint arrows. -/
structure Track (D : Deck A) extends Dock D where
  last : ℝ
  pos : 0 < last
  s : Finset ℝ
  inside {i} : i ∈ s → 0 < i ∧ i < last
  start : A.R →ₗ[O] Away toDock
  mid (i : ℝ) : Opt D →ₗ[O] Away toDock
  apart (a i w) : Commute (start a) (mid i w)
  apart' {i j} : i ≠ j → ∀ x y, Commute (mid i x) (mid j y)
  ticket (i j : ℝ) : A.R →ₗ[O] V
  test : V →ₗ[O] A.R

namespace Track
variable (T : Track D)

/-- Outgoing site operation. -/
def put (i : ℝ) (a : A.R) : Away T.toDock :=
  if i = 0 then T.start a else T.mid i (twin D A.e a)

/-- Incoming site operation. -/
def get (i : ℝ) (a : A.R) : Module.End O T.V :=
  if i = T.last then T.act a else (T.mid i (twin D a A.e)).val

def shut (i : ℝ) (p : A.R) := T.mid i (close D p)

variable {I : Type}

structure Seats (x : I → T.V) where
  a : I → A.R
  b : ℝ → I → A.R
  c : ℝ → I → A.R
  left (j) : A.Obj (a j) ∧ (T.start (a j)).val (x j) = x j
  middle {i} : i ∈ T.s → ∀ j, A.Obj (b i j) ∧ A.Obj (c i j) ∧
    (T.mid i (twin D (b i j) (c i j))).val (x j) = x j

def batch (y : ℝ → Opt D) :=
  T.s.noncommProd (fun i => T.mid i (y i)) (fun _ _ _ _ e => T.apart' e _ _)

def sweep (g : Turn I) {x : I → T.V} (s : T.Seats x) :=
  T.start (g.undo A s.a) *
    T.batch (fun i => twin D (g.go A (s.b i)) (g.undo A (s.c i)))

structure PathLaws : Prop where
  start_mul (a b) : T.start (a*b) = T.start b * T.start a
  mid_mul {i} : i ∈ T.s → ∀ w z, T.mid i (plug w z) = T.mid i w * T.mid i z
  start_u : (T.start A.e).val T.u = T.u
  mid_u {i} : i ∈ T.s → (T.mid i (twin D A.e A.e)).val T.u = T.u
  start_t (a b x y) : (T.start (A.t a b)).val (T.t x y) =
    T.t ((T.start a).val x) ((T.start b).val y)
  mid_t {i} : i ∈ T.s → ∀ w z x y, (T.mid i (weave w z)).val (T.t x y) =
    T.t ((T.mid i w).val x) ((T.mid i z).val y)
  coherence {I : Type} (g : Turn I) (x : I → T.V) (c : I → A.R)
      (_ : ∀ i, A.Obj (c i)) (e : ∀ i, T.act (c i) (x i) = x i) :
    ∃ s : T.Seats x,
      (T.sweep g s).val (T.act (g.go A c) (g.src.play T.toDock x)) = g.tgt.play T.toDock x

structure Edge (i j : ℝ) : Prop where
  lt : i < j
  from_ : i = 0 ∨ i ∈ T.s
  to_ : j = T.last ∨ j ∈ T.s

/-- Coupon laws at a pair. -/
structure Sells (i j : ℝ) : Prop where
  unit : T.ticket i j A.e = T.u
  t (a b) : T.ticket i j (A.t a b) = T.t (T.ticket i j a) (T.ticket i j b)
  put (a b) : (T.put i b).val (T.ticket i j a) = T.ticket i j (a*b)
  get (a b) : T.get j a (T.ticket i j b) = T.ticket i j (a*b)
  quiet (k) : k ≠ i → k ≠ j → (k = 0 ∨ k ∈ T.s) →
    ∀ a, (T.put k A.e).val (T.ticket i j a) = T.ticket i j a
  silent : j ≠ T.last → ∀ a, T.act A.e (T.ticket i j a) = T.ticket i j a

structure Coherent : Prop extends PathLaws T where
  sells {i j} : T.Edge i j → T.Sells i j
  cap {i j k} : T.Edge i j → j ∈ T.s → T.Edge j k → ∀ p, A.Obj p →
    (T.put i (A.Rinv p)).val (T.get k (A.L p) ((T.shut j p).val
      (T.t (T.ticket i j p) (T.ticket j k p)))) = T.ticket i k p
  test_ticket (a) : T.test (T.ticket 0 T.last a) = a
  test_act (a x) : T.test (T.act a x) = a * T.test x

lemma last_not : T.last ∉ T.s := fun h => (T.inside h).2.false

lemma left_short {i} (h : i = 0 ∨ i ∈ T.s) : i < T.last := by
  rcases h with rfl|h
  · exact T.pos
  exact (T.inside h).2

lemma end_edge : T.Edge 0 T.last := ⟨T.pos,.inl rfl,.inl rfl⟩

lemma get_last (a) : T.get T.last a = T.act a := ite_eq_left rfl

@[instance_reducible]
def first (D : Deck A) (t : ℝ) (h : 0 < t) : Track D where
  toDock := reg D
  last := t
  pos := h
  s := ∅
  inside h := (Finset.notMem_empty _ h).elim
  start := back D
  mid _ := 0
  apart _ _ _ := Commute.zero_right _
  apart' _ _ _ := Commute.zero_right _
  ticket _ _ := LinearMap.id
  test := LinearMap.id

theorem coherent_first (D : Deck A) (t : ℝ) (h : 0 < t) :
    (first D t h).Coherent where
  start_mul a b :=
    Subtype.ext (LinearMap.ext (fun x => (mul_assoc (G:=A.R) x a b).symm))
  start_u := A.idem A.obj_e
  start_t a b x y := A.tt x y a b
  mid_mul h := (Finset.notMem_empty _ h).elim
  mid_u h := (Finset.notMem_empty _ h).elim
  mid_t h := (Finset.notMem_empty _ h).elim
  coherence g x c _ e := by
    choose a ha using fun i => D.units (x i)
    let s : (first D t h).Seats x :=
      ⟨fun i => peb (a i), 0,0, fun i => ⟨D.obj _,(ha i).2⟩,
        fun hm => (Finset.notMem_empty _ hm).elim⟩
    refine ⟨s,?_⟩
    simp only [sweep,batch,show (first D t h).s = ∅ from rfl, Finset.noncommProd_empty,mul_one]
    exact g.square c x s.a e (fun i => (ha i).2)
  cap _ hm := (Finset.notMem_empty _ hm).elim
  sells {i j} hij := by
    have hi : i = 0 := hij.from_.resolve_right (Finset.notMem_empty _)
    have hj : j = t := hij.to_.resolve_right (Finset.notMem_empty _)
    subst i; subst j
    refine ⟨rfl,fun _ _ => rfl, fun _ _ => ?_, fun _ _ => ?_, ?_, fun g => (g rfl).elim⟩
    · rw [put, ite_eq_left rfl]; rfl
    · rw [get,ite_eq_left (show t = (first D t h).last from rfl)]; rfl
    · intro k hk _ ho
      exact (hk (ho.resolve_right (Finset.notMem_empty _))).elim
  test_ticket _ := rfl
  test_act _ _ := rfl

end Track

def middle (M : Dock D) : Opt D →ₗ[O] Away (extend M) :=
  LinearMap.codRestrict (Away (extend M)).toSubmodule plug
    (fun _ => mk_away (fun _ _ => (finish_plug ..).symm))

lemma farther_commute (f : Away M) (o : Opt D) :
    Commute (farther f) (middle M o) :=
  Subtype.ext (LinearMap.ext (fun _ => far_plug ..))

namespace Track
variable (T : Track D)

def median (i : ℝ) : Opt D →ₗ[O] Away (extend T.toDock) :=
  if i = T.last then middle T.toDock else farther.toLinearMap.comp (T.mid i)

def tickets (t i j : ℝ) : A.R →ₗ[O] Break T.toDock :=
  if j = t then
    if i = T.last then plain _ T.u
    else send.comp (T.ticket i T.last)
  else ((plain _).flip A.e).comp (T.ticket i j)

@[instance_reducible]
def step {t : ℝ} (h : T.last < t) : Track D where
  toDock := extend T.toDock
  last := t
  pos := T.pos.trans h
  s := insert T.last T.s
  inside hm := by
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact ⟨T.pos,h⟩
    · exact ⟨(T.inside hm).1, ((T.inside hm).2.trans h)⟩
  start := farther.toLinearMap.comp T.start
  mid := T.median
  apart a i w := by
    by_cases e : i = T.last
    · rw [median,ite_eq_left e]; exact farther_commute (T.start a) w
    · rw [median,ite_eq_right e]; exact (T.apart a i w).map farther
  apart' := by
    intro i j e x y
    rw [median,median]
    by_cases ei : i = T.last
    · rw [ite_eq_left ei,ite_eq_right (fun g => e (ei.trans g.symm))]
      exact (farther_commute _ _).symm
    rw [ite_eq_right ei]
    by_cases ej : j = T.last
    · rw [ite_eq_left ej]
      exact farther_commute _ _
    rw [ite_eq_right ej]
    exact (T.apart' e x y).map farther
  ticket := T.tickets t
  test := T.test.comp erase

variable {t : ℝ} (h : T.last < t) {i j : ℝ}

lemma step_mid_last (w) : (T.step h).mid T.last w = middle T.toDock w :=
  congrArg (fun f : Opt D →ₗ[O] _ => f w) (ite_eq_left rfl)

lemma step_mid (hi : i ≠ T.last) (w) :
    (T.step h).mid i w = farther (T.mid i w) :=
  congrArg (fun f : Opt D →ₗ[O] _ => f w) (ite_eq_right hi)

lemma step_put (hi : i ≠ T.last) (a) : (T.step h).put i a = farther (T.put i a) := by
  by_cases e : i = 0
  · rw [put,ite_eq_left e,put,ite_eq_left e]; rfl
  · rw [put,ite_eq_right e,put,ite_eq_right e,T.step_mid _ hi]

lemma step_put_last (a) : (T.step h).put T.last a = middle T.toDock (twin D A.e a) := by
  rw [put,ite_eq_right T.pos.ne',T.step_mid_last]

lemma step_get_last (a) :
    (T.step h).get T.last a = plug (M:=T.toDock) (twin D a A.e) := by
  rw [get,ite_eq_right (show T.last ≠ (T.step h).last from h.ne),T.step_mid_last]; rfl

lemma step_get_final (a) :
    (T.step h).get t a = finish (M:=T.toDock) a :=
  (T.step h).get_last a

lemma step_shut (hi : i ≠ T.last) (a) :
    (T.step h).shut i a = farther (T.shut i a) := T.step_mid h hi _

lemma step_shut_last (a) :
    (T.step h).shut T.last a = middle T.toDock (close D a) :=
  T.step_mid_last h _

lemma step_old {j} (e : j ≠ t) (i a) :
    (T.step h).ticket i j a = plain T.toDock (T.ticket i j a) A.e := by
  change T.tickets t _ _ a = _
  rw [tickets,ite_eq_right e]; rfl

lemma step_through (e : i ≠ T.last) (a) :
    (T.step h).ticket i t a = send (T.ticket i T.last a) := by
  change T.tickets t _ _ a = _
  rw [tickets,ite_eq_left rfl,ite_eq_right e]; rfl

lemma step_end (a) :
    (T.step h).ticket T.last t a = plain T.toDock T.u a := by
  change T.tickets t _ _ a = _
  rw [tickets,ite_eq_left rfl,ite_eq_left rfl]

lemma split_mid : i ∈ (T.step h).s ↔ i = T.last ∨ i ∈ T.s := Finset.mem_insert

lemma step_edge (hij : (T.step h).Edge i j) :
    (j ≠ t ∧ T.Edge i j) ∨
    (j = t ∧ (T.Edge i T.last ∨ i = T.last)) := by
  have hi : (i = 0 ∨ i ∈ T.s) ∨ i = T.last := by
    rcases hij.from_ with a|b
    · exact .inl (.inl a)
    rcases (T.split_mid h).mp b with a|b
    · exact .inr a
    · exact .inl (.inr b)
  rcases hij.to_ with e|e
  · exact .inr ⟨e, hi.imp_left (fun a => ⟨T.left_short a,a,.inl rfl⟩)⟩
  have hj := (T.split_mid h).mp e
  have le : j ≤ T.last := hj.elim (fun e => e.le) (fun e => (T.inside e).2.le)
  exact .inl ⟨(le.trans_lt h).ne, hij.lt, hi.resolve_right ((hij.lt.trans_le le).ne), hj⟩
