module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene.Wash

/-!
# Histories of root paths

The page is short; washes needn't operate again on
the vertices seen so far. Thus the page times there
stay put. In particular a nonzero path cannot repeat
a root, giving an exact linear cutoff.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene

open CategoryTheory P3.Stars P4

variable {s : Scene} {p : Page} {d : ℕ}

namespace Path
variable (w : s.Path d)

def push (v : s.Addr) : s.Path (d+1) := Fin.cons v w

/-- Index, saturating at oldest end. -/
def read (i : ℕ) := w ⟨min i d,Nat.lt_succ_of_le (min_le_right ..)⟩

def r (i : ℕ) := (w.read i).2
def a (i : ℕ) := (w.read i).1

def seen := Finset.univ.image (fun i => (w i).2)
def todo := Finset.univ \ w.seen

lemma zero : w.read 0 = w 0 := rfl
lemma here : w.r 0 = (w 0).2 := rfl
lemma here_push (v) : (w.push v).r 0 = v.2 := rfl

lemma read_push (v i) : (w.push v).read (i+1) = w.read i := by
  unfold push read
  simp only [min_add_add_right]
  rfl

lemma r_push (v i) : (w.push v).r (i+1) = w.r i := congrArg Prod.snd (w.read_push v i)
lemma a_push (v i) : (w.push v).a (i+1) = w.a i := congrArg Prod.fst (w.read_push v i)
lemma read_fin (i : Fin (d+1)) : w.read i = w i :=
  congrArg w (Fin.ext (min_eq_left (by omega)))

lemma r_fin (i : Fin (d+1)) : w.r i = (w i).2 := congrArg Prod.snd (w.read_fin i)

lemma mem (i : ℕ) : w.r i ∈ w.seen :=
  Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩

lemma mem_seen (j) : j ∈ w.seen ↔ ∃ i, i ≤ d ∧ w.r i = j := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp h
    exact ⟨i,by omega,w.r_fin i⟩
  · rintro ⟨i,-,rfl⟩; exact w.mem i

lemma seen_push (v) : (w.push v).seen = insert v.2 w.seen := by
  ext j
  simp [seen,push,Fin.exists_fin_succ,eq_comm]

lemma todo_push (v) : (w.push v).todo = w.todo.erase v.2 := by
  ext; simp [todo, w.seen_push]

variable {w} {j : s.Node}
lemma fresh (h : j ∈ w.todo) (i) : w.r i ≠ j :=
  ne_of_mem_of_not_mem (w.mem i) (Finset.mem_sdiff.mp h).2

lemma cases_push (u : s.Path (d+1)) : ∃ w : s.Path d, ∃ v, u = w.push v :=
  ⟨Fin.tail u,u 0,(Fin.cons_self_tail u).symm⟩

def trace (p : Page) : {d : ℕ} → s.Path d → s.Region
  | 0, u => s.on p (u.a 0) (u.r 0)
  | _+1, u => s.door p (u.a 0) (u.r 1) (u.r 0) ∩ trace p (Fin.tail u)

lemma trace_zero (p) (u : s.Path 0) :
    u.trace p = s.on p (u.a 0) (u.r 0) := rfl

lemma trace_push (w : s.Path d) (p v) :
    (w.push v).trace p = s.door p v.1 (w.r 0) v.2 ∩ w.trace p := by
  rw [trace, w.r_push v 0,push,Fin.tail_cons]; rfl

lemma trace_away (p) (h : j ∈ w.todo) : (w.trace p).Away j := by
  induction d with
  | zero => exact on_away (fresh h 0)
  | succ d ih =>
    obtain ⟨u,v,rfl⟩ := cases_push w
    rw [trace_push]; rw [todo_push] at h
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp h
    exact ((first_away ne.symm (fresh h 0)).inter (on_away ne.symm)).inter (ih h)

variable {z : ℝ → ℝ}

lemma on_trace (hz : z ∈ w.trace p) (i) : z ∈ s.on p (w.a i) (w.r i) := by
  induction d generalizing i with
  | zero =>
    have e : w.read i = w.read 0 := congrArg w (Fin.ext (min_eq_right (Nat.zero_le _)))
    rw [a,r,e]
    exact hz
  | succ d ih =>
    obtain ⟨u,v,rfl⟩ := cases_push w
    rw [trace_push] at hz
    cases i
    · exact hz.1.2
    rw [a_push,r_push]
    exact ih hz.2 _

lemma adjacent (hz : z ∈ w.trace p) {i} (lt : i < d) :
    z ∈ s.first (w.r i) (w.r (i+1)) := by
  induction d generalizing i with
  | zero => omega

  | succ d ih =>
    obtain ⟨u,v,rfl⟩ := cases_push w
    rw [trace_push] at hz
    rw [r_push]
    cases i
    · exact hz.1.1
    rw [r_push]
    exact ih hz.2 (by omega)

lemma before (hz : z ∈ w.trace p) {i k} (le : i ≤ k) (hi : k ≤ d) :
    z ∈ s.first (w.r i) (w.r k) := by
  induction k,le using Nat.le_induction with
  | base => exact first_self
  | succ k le ih => exact snake (ih (by omega)) (adjacent hz (by omega))

/-- Distinct vertices. -/
def Simple (w : s.Path d) :=
  Function.Injective fun i => (w i).2

lemma Simple.card (h : w.Simple) : w.seen.card = d+1 := by
  rw [seen,Finset.card_image_of_injective _ h]
  simp

lemma Simple.inj (h : w.Simple) {i k} (hi : i ≤ d) (hk : k ≤ d)
    (e : w.r i = w.r k) : i = k := by
  have hh : (⟨i,by omega⟩ : Fin (d+1)) = ⟨k,by omega⟩ := by
    apply h
    dsimp only
    rw [← r_fin,← r_fin]
    exact e
  exact congrArg Fin.val hh

lemma Simple.lt (h : w.Simple) {i k} (le : i < k) (hk : k ≤ d) :
    w.r i ≠ w.r k :=
  fun e => le.ne (h.inj (by omega) hk e)

lemma Simple.fresh {v} (h : (w.push v).Simple) : v.2 ∈ w.todo := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hx => ?_⟩
  obtain ⟨i,hi,e⟩ := (w.mem_seen _).mp hx

  exact h.lt (Nat.succ_pos i) (by omega) ((w.r_push v i).trans e).symm

lemma simple (hz : z ∈ w.trace p)
    (ne : ∀ i, i < d → w.r i ≠ w.r (i+1)) : w.Simple := by
  have sep {i k : Fin (d+1)} (lt : i < k) (e : (w i).2 = (w k).2) : False := by
    rw [← r_fin,← r_fin] at e
    apply ne i (by omega)
    refine first_anti (adjacent hz (by omega)) ?_
    rw [e]
    exact before hz lt (by omega)
  intro i k e
  exact (lt_trichotomy i k).resolve_left (fun h => sep h e) |>.resolve_right (fun h => sep h e.symm)

end Path

namespace Booth
variable {C : Type*} [Category* C] [Preadditive C] {b : s.Booth C} {w : s.Path d}
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene.Path

lemma At.history {x : b.Op} (h : b.At (w.trace p) x) (i) :
    b.At (s.on p (w.a i) (w.r i)) x :=
  h.imp fun _ _ hz => on_trace hz i

lemma At.wash_trim {x : b.Op} (h : b.At (w.trace p) x) :
    b.wash (w.r 0) * x = b.rinse (w.r 0) w.todo * x := by
  refine wash_skip fun j hj => ?_
  simp [todo] at hj
  obtain ⟨i,_,rfl⟩ := (w.mem_seen _).mp hj
  exact (h.history 0).timely (h.history i)

/-- The walk retains the slots of all previous roots. -/
lemma At.push {x : b.Op} (h : b.At (w.trace p) x) (v) :
    b.At ((w.push v).trace p) (b.jump p (w 0) v * x) := by
  rw [trace_push]
  have a := b.jump_at p (w 0) v x
  refine (a.imp (B := s.door p v.1 (w.r 0) v.2)
    (fun _ _ m => ⟨room_first m.1 _,m.2⟩)).inter ?_
  rw [jump]
  split
  · rw [zero_mul]; exact At.zero
  rw [wave,mul_assoc, ← Path.here, h.wash_trim]
  exact (h.through (b.commute_rinse _ _ fun _ hj => trace_away p hj)).clip _

lemma walk_push (w : s.Path d) (v) :
    b.walk p (w.push v) = b.jump p (w 0) v * b.walk p w :=
  b.walk_cons ..


lemma trace_walk (b : s.Booth C) (p) (w : s.Path d) :
    b.At (w.trace p) (b.walk p w) := by
  induction d with
  | zero => exact (b.walk_at p w).right
  | succ d ih =>
    obtain ⟨u,v,rfl⟩ := cases_push w
    rw [walk_push]
    exact (ih u).push v

variable {v : s.Addr}

lemma exists_at (h : b.walk p w ≠ 0) :
    ∃ z ∈ s.times, z ∈ w.trace p := by
  by_contra! he
  exact h ((b.trace_walk p w).bot he)

lemma tail_ne (h : b.walk p (w.push v) ≠ 0) : b.walk p w ≠ 0 :=
  fun e => h (by rw [walk_push,e,mul_zero])

lemma adjacent_ne (h : b.walk p w ≠ 0) (i) (lt : i < d) : w.r i ≠ w.r (i+1) := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    obtain ⟨u,v,rfl⟩ := cases_push w
    rw [r_push]
    cases i
    · intro e
      exact h (by rw [walk_push,jump,_root_.ite_eq_left (show (u 0).2 = v.2 from e.symm),zero_mul])
    rw [r_push]
    exact ih (tail_ne h) _ (by omega)

lemma simple (h : b.walk p w ≠ 0) : w.Simple := by
  obtain ⟨_,_,hz⟩ := exists_at h
  exact Path.simple hz (adjacent_ne h)

lemma fresh (h : b.walk p (w.push v) ≠ 0) : v.2 ∈ w.todo :=
  (simple h).fresh


lemma short (h : b.walk p w ≠ 0) : d < s.n.toNat := by
  rw [← s.card_node]
  exact (simple h).card.ge.trans w.seen.card_le_univ

variable (b)

lemma block_long (p) (h : s.n.toNat ≤ d) : b.block p d = 0 :=
  Finset.sum_eq_zero fun _ _ => not_not.mp (fun ne => (short ne).not_ge h)

lemma next (p : Page) :
    b.done (p.val + 1) = b.done p.val +
      ∑ k ∈ Finset.range s.n.toNat, b.finish p * b.block p k := by
  rw [b.advance p s.n.toNat, b.block_long p le_rfl, mul_zero,add_zero]

end Booth
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene
