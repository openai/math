module

public import OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Validity

/-!
# Boolean constraints on ground terms
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand

namespace Test

@[simp] theorem eval_lit (v : Table) (b : Bool) (i : Atom) :
    (lit b i).eval v = true ↔ v i = b := by
  simp [lit]

@[simp] theorem eval_and (v : Table) (p q : Test) :
    (p.and q).eval v = true ↔ p.eval v = true ∧ q.eval v = true := by
  simp [and, lift]

@[simp] theorem eval_or (v : Table) (p q : Test) :
    (p.or q).eval v = true ↔ p.eval v = true ∨ q.eval v = true := by
  simp [or, lift]

@[simp] theorem eval_imp (v : Table) (p q : Test) :
    (p.imp q).eval v = true ↔ (p.eval v = true → q.eval v = true) := by
  cases h : p.eval v <;> simp [imp, lift, h]

@[simp] theorem eval_top (v : Table) : top.eval v = true := rfl

@[simp] theorem eval_meet (v : Table) (n : ℕ) (f : ℕ → Test) :
    (meet n f).eval v = true ↔ ∀ i < n, (f i).eval v = true := by
  have aux (l : List ℕ) :
      (l.foldr (fun i p => (f i).and p) top).eval v = true ↔ ∀ i ∈ l, (f i).eval v = true := by
    induction l with
    | nil => simp
    | cons x l ih => simp [ih]
  simp [meet, aux]

theorem options_match (v : Table) (l : List Atom) :
    ∃ u ∈ options l, ∀ i ∈ l, u i = v i := by
  induction l with
  | nil => simp [options]
  | cons i l ih =>
    obtain ⟨u, hu, hm⟩ := ih
    refine ⟨setBit i u (v i), List.mem_flatMap.mpr ⟨u, hu, ?_⟩, fun j hj => ?_⟩
    · cases v i <;> simp
    · by_cases h : j = i
      · simp [h, setBit]
      · simpa [h, setBit] using hm j ((List.mem_cons.mp hj).resolve_left h)

@[simp] theorem feasible_iff (p : Test) :
    p.feasible = true ↔ ∃ v, p.eval v = true := by
  rw [feasible, List.any_eq_true]
  constructor
  · rintro ⟨v, -, h⟩; exact ⟨v, h⟩
  · rintro ⟨v, h⟩
    obtain ⟨u, hu, hm⟩ := options_match v p.support
    exact ⟨u, hu, (p.ext _ _ hm).trans h⟩

end Test

def EqR (v : Table) (x y : ℕ) : Prop := v (x, some y) = true
def TruthR (v : Table) (x : ℕ) : Prop := v (x, none) = true

@[simp] theorem eval_eqTest (v : Table) (x y : ℕ) :
    (eqTest x y).eval v = true ↔ EqR v x y := by
  simp [eqTest, EqR]

@[simp] theorem eval_truthTest (v : Table) (x : ℕ) :
    (truthTest x).eval v = true ↔ TruthR v x := by
  simp [truthTest, TruthR]

theorem eval_laws (v : Table) (k x y z w : ℕ) :
    (laws k x y z w).eval v = true ↔
    EqR v x x ∧
    (EqR v x y → EqR v y x) ∧
    (EqR v x y → EqR v y z → EqR v x z) ∧
    (EqR v x y → EqR v (ground.un k x) (ground.un k y)) ∧
    (EqR v x y → EqR v z w → EqR v (ground.bin k x z) (ground.bin k y w)) ∧
    (EqR v x y → TruthR v x → TruthR v y) := by
  simp [laws]

theorem eval_congrTest (v : Table) (n : ℕ) :
    (congrTest n).eval v = true ↔
      ∀ k < n, ∀ x < n, ∀ y < n, ∀ z < n, ∀ w < n, (laws k x y z w).eval v = true := by
  simp [congrTest]

theorem eval_goal (v : Table) (c : Clock) (φ ψ : Fm) (p : ℕ × ℕ) (n : ℕ) :
    (goal c φ ψ p n).eval v = true ↔
      (congrTest n).eval v = true ∧
      (game n φ true [0] []).eval v = true ∧
      (game n ψ false [1] [c.num ground p.1, c.num ground p.2]).eval v = true := by
  simp [goal]

/-! ## Compatible valuation -/

structure Link (v : Table) (w : World) (g : ℕ → w.D) : Prop where
  con (k) : g (ground.con k) = w.con k
  un (k x) : g (ground.un k x) = w.un k (g x)
  bin (k x y) : g (ground.bin k x y) = w.bin k (g x) (g y)
  eq (x y) : EqR v x y ↔ g x = g y
  truth (x) : TruthR v x ↔ w.truth (g x)

namespace Link

variable {v : Table} {w : World} {g : ℕ → w.D} (L : Link v w g)
include L

theorem map_eval (t : Tm) (e : List ℕ) :
    g (t.eval ground e) = t.eval w (e.map g) := by
  induction t with
  | var i =>
    simp only [Tm.eval, List.getElem?_map]
    cases e[i]? with
    | some => rfl
    | none => exact L.con 0
  | con k => exact L.con k
  | un k t ih => rw [Tm.eval, Tm.eval, L.un, ih]
  | bin k t u ih jh => rw [Tm.eval, Tm.eval, L.bin, ih, jh]

theorem map_num (c : Clock) (n : ℕ) :
    g (c.num ground n) = c.num w n := by
  induction n with
  | zero => exact L.map_eval _ []
  | succ n ih =>
    rw [Clock.num, Clock.num, L.map_eval, List.map_cons, List.map_nil, ih]

end Link

def Sign : Bool → Prop → Prop
  | true, p => p
  | false, p => ¬ p

theorem sign_bool (x b : Bool) : Sign b (x = true) ↔ x = b := by
  cases b <;> cases x <;> simp [Sign]

theorem sign_neg (b : Bool) (p : Prop) : Sign b (¬ p) ↔ Sign (!b) p := by
  cases b <;> simp [Sign]

namespace Link

variable {v : Table} {w : World} {g : ℕ → w.D} (L : Link v w g)
include L

theorem lit_eq (b : Bool) (t u : Tm) (e : List ℕ) :
    v (t.eval ground e, some (u.eval ground e)) = b ↔
      Sign b ((Fm.eq t u).eval w (e.map g)) := by
  rw [← sign_bool, Fm.eval, ← L.map_eval, ← L.map_eval, ← L.eq, EqR]

theorem lit_truth (b : Bool) (t : Tm) (e : List ℕ) :
    v (t.eval ground e, none) = b ↔
      Sign b ((Fm.truth t).eval w (e.map g)) := by
  rw [← sign_bool, Fm.eval, ← L.map_eval, ← L.truth, TruthR]

end Link

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand
