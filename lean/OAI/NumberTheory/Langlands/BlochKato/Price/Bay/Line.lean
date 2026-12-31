module
public import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Track.TrackPre
public import OAI.NumberTheory.Langlands.BlochKato.Price.Room

/-!
# Strict assignment of tickets
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Bay

open scoped Ac

variable {O : Type} [CommRing O] {A : Site O}
variable {D : Deck A} {M : Dock D}

variable {K : Type} [CommRing K] [Algebra O K]
variable {s : Set ℝ} {P : Pre O K s} {m : Mirror A}

/-- Unbundled site hom. -/
structure Strict (A B : Site O) (f : A.R → B.R) : Prop where
  add (x y) : f (x+y) = f x + f y
  smul (c : O) (x) : f (c • x) = c • f x
  mul (x y) : f (x*y) = f x * f y
  obj {x} : A.Obj x → B.Obj (f x)
  t (x y) : f (A.t x y) = B.t (f x) (f y)
  e : f A.e = B.e
  L (x) : f (A.L x) = B.L (f x)
  Rho (x) : f (A.Rho x) = B.Rho (f x)
  braid (x y) : f (A.B x y) = B.B (f x) (f y)
  assoc (x y z) : f (A.A x y z) = B.A (f x) (f y) (f z)

namespace Strict

variable {B C : Site O} {f : A.R → B.R}

def hom (h : Strict A B f) : A.Hom B :=
  ⟨⟨⟨f,h.add⟩,h.smul⟩,h.mul,h.obj,h.t,h.e,h.L,h.Rho,h.braid,h.assoc⟩

lemma of_hom (g : A.Hom B) : Strict A B g :=
  ⟨map_add g.map,map_smul g.map,g.mul,g.obj,g.t,g.e,g.L,g.Rho,g.B,g.A⟩

lemma ident (A : Site O) : Strict A A id := by constructor <;> intros <;> first | rfl | assumption

lemma trans (hf : Strict A B f) {g} (hg : Strict B C g) : Strict A C (fun x => g (f x)) where
  add _ _ := by rw [hf.add,hg.add]
  smul _ _ := by rw [hf.smul,hg.smul]
  mul _ _ := by rw [hf.mul,hg.mul]
  obj h := hg.obj (hf.obj h)
  t _ _ := by rw [hf.t,hg.t]
  e := by rw [hf.e,hg.e]
  L _ := by rw [hf.L,hg.L]
  Rho _ := by rw [hf.Rho,hg.Rho]
  braid _ _ := by rw [hf.braid,hg.braid]
  assoc _ _ _ := by rw [hf.assoc,hg.assoc]

end Strict

/-- Candidate ticket assignment. Unbundled laws, so we can pass to
ultralimits as patch sizes vary. -/
structure Line (m : Mirror A) (P : Pre O K s) where
  leave (i : s) : m.op.R → (P.S i).R
  arrive (i : s) : A.R → (P.S i).R
  tie (i : s) : A.R → (P.S i).R
  ticket (i j : ℝ) : A.R → P.V

namespace Line

variable (L : Line m P)

structure Pair (i j : s) : Prop where
  leave : Strict m.op (P.S i) (L.leave i)
  arrive : Strict A (P.S j) (L.arrive j)
  unit : L.ticket i j A.e = P.u
  t (a b) : L.ticket i j (A.t a b) = P.t (L.ticket i j a) (L.ticket i j b)
  add (a b) : L.ticket i j (a+b) = L.ticket i j a + L.ticket i j b
  smul (c : O) (a) : L.ticket i j (c • a) = algebraMap O K c • L.ticket i j a
  put (a b) : P.act i (L.leave i (m.send b)) (L.ticket i j a) = L.ticket i j (a*b)
  get (a b) : P.act j (L.arrive j a) (L.ticket i j b) = L.ticket i j (a*b)
  lives (a) : P.Lives {i.val,j.val} (L.ticket i j a)

structure Trio (i j k : s) : Prop where
  left (p) : (P.S j).e * L.tie j p = L.tie j p
  right {p} : A.Obj p →
    L.tie j p * (P.S j).t (L.arrive j p) (L.leave j (m.send p)) = L.tie j p
  cap {p} : A.Obj p →
    P.act i (L.leave i (m.send (A.Rinv p)))
      (P.act k (L.arrive k (A.L p))
        (P.act j (L.tie j p)
          (P.t (L.ticket i j p) (L.ticket j k p)))) =
            L.ticket i k p

structure Good : Prop where
  pair {i j : s} : i < j → L.Pair i j
  trio {i j k : s} : i < j → j < k → L.Trio i j k

end Line

namespace Track

variable (T : Track D) (m : Mirror A)

def line (h : T.Coherent) : Line m (T.pre m h) where
  leave i := (T.chair m i).leave
  arrive i := (T.chair m i).arrive
  tie i := (T.chair m i).tie
  ticket i j := T.ticket i j

lemma bounds (i : T.land) : 0 ≤ i.val ∧ i.val ≤ T.last := by
  rcases i.2 with e|e|e
  · rw [e]; exact ⟨le_rfl,T.pos.le⟩
  · rw [e]; exact ⟨T.pos.le,le_rfl⟩
  · exact ⟨(T.inside e).1.le,(T.inside e).2.le⟩

variable {i j k : T.land}

lemma early (e : i.val ≠ T.last) : i.val = 0 ∨ i.val ∈ T.s :=
  i.2.elim Or.inl (fun h => Or.inr (h.resolve_left e))

lemma edge_of_lt (e : i < j) : T.Edge i j :=
  ⟨e,T.early ((show i.val < j.val from e).trans_le (T.bounds j).2).ne,
    j.2.resolve_left ((T.bounds i).1.trans_lt e).ne'⟩

lemma strict_leave {i} (e : i = 0 ∨ i ∈ T.s) :
    Strict m.op (T.chair m i).S (T.chair m i).leave := by
  rcases e with rfl|e
  · rw [chair_start]; exact Strict.ident _
  · rw [chair_mid T m e]; exact Strict.of_hom (m.depart D)

lemma strict_arrive {i} (e : i = T.last ∨ i ∈ T.s) :
    Strict A (T.chair m i).S (T.chair m i).arrive := by
  rcases e with rfl|e
  · rw [chair_last]; exact Strict.ident _
  · rw [chair_mid T m e]; exact Strict.of_hom (m.receive D)

lemma chair_leave {i} (e : i = 0 ∨ i ∈ T.s) (x) :
    (T.chair m i).act ((T.chair m i).leave (m.send x)) = (T.put i x).val := by
  rcases e with rfl|e
  · rw [chair_start,put,ite_eq_left rfl]
    exact congrArg (fun z => (T.start z).val) (m.loop x)
  · rw [chair_mid T m e,put,ite_eq_right (T.inside e).1.ne']
    exact congrArg (fun z => (T.mid i z).val) (m.depart_send D x)

lemma chair_arrive {i} (e : i = T.last ∨ i ∈ T.s) (x) :
    (T.chair m i).act ((T.chair m i).arrive x) = T.get i x := by
  rcases e with rfl|e
  · rw [chair_last,get_last]; rfl
  · rw [chair_mid T m e,get,ite_eq_right (T.inside e).2.ne]
    exact congrArg (fun z => (T.mid i z).val) (m.receive_apply D x)

lemma chair_tie {i} (e : i ∈ T.s) (p) :
    (T.chair m i).act ((T.chair m i).tie p) = (T.shut i p).val := by
  rw [chair_mid T m e]; rfl

variable (h : T.Coherent)

lemma lives (e : T.Edge i j) (a) :
    (T.pre m h).Lives {i.val,j.val} (T.ticket i j a) := by
  intro k ne
  have ni : k.val ≠ i.val := fun eq => ne (.inl eq)
  have nj : k.val ≠ j.val := fun eq => ne (.inr eq)
  show (T.chair m k).act (T.chair m k).S.e (T.ticket i j a) = T.ticket i j a
  by_cases g : k.val = T.last
  · rw [g,chair_last]
    exact (h.sells e).silent (fun f => nj (g.trans f.symm)) a
  · rw [← (T.strict_leave m (T.early g)).e, ← m.send_e, T.chair_leave m (T.early g)]
    exact (h.sells e).quiet k ni nj (T.early g) a

lemma pair (e : T.Edge i j) : (T.line m h).Pair i j where
  leave := T.strict_leave m e.from_
  arrive := T.strict_arrive m e.to_
  unit := (h.sells e).unit
  t := (h.sells e).t
  add := map_add (T.ticket i j)
  smul := map_smul (T.ticket i j)
  put a b := by
    show (T.chair m i).act ((T.chair m i).leave (m.send b)) _ = _
    rw [T.chair_leave m e.from_]; exact (h.sells e).put _ _
  get a b := by
    show (T.chair m j).act ((T.chair m j).arrive a) _ = _
    rw [T.chair_arrive m e.to_]; exact (h.sells e).get _ _
  lives := T.lives m h e

lemma trio (e : T.Edge i j) (f : T.Edge j k) : (T.line m h).Trio i j k := by
  have mid : j.val ∈ T.s := e.to_.resolve_left (T.left_short f.from_).ne
  constructor
  · intro p
    change (T.chair m j).S.e * (T.chair m j).tie p = (T.chair m j).tie p
    rw [chair_mid T m mid]; exact close_left D p
  · intro p hp
    change (T.chair m j).tie p *
      (T.chair m j).S.t ((T.chair m j).arrive p) ((T.chair m j).leave (m.send p))
      = (T.chair m j).tie p
    rw [chair_mid T m mid]
    show plug (close D p) (weave (m.receive D p) (m.depart D (m.send p))) = close D p
    rw [m.receive_apply,m.depart_send]
    exact close_right D hp
  · intro p hp
    show (T.chair m i).act ((T.chair m i).leave (m.send _))
      ((T.chair m k).act ((T.chair m k).arrive _)
        ((T.chair m j).act ((T.chair m j).tie p) _)) = _
    rw [T.chair_leave m e.from_, T.chair_arrive m f.to_, T.chair_tie m mid]
    exact h.cap e mid f p hp

lemma good : (T.line m h).Good where
  pair e := T.pair m h (T.edge_of_lt e)
  trio e f := T.trio m h (T.edge_of_lt e) (T.edge_of_lt f)
