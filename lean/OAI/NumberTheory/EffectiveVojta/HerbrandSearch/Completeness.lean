module

public import OAI.NumberTheory.EffectiveVojta.HerbrandSearch.BooleanTests
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Completeness of the validity test

Feasible tables at every stage yield an ultralimit table. Its quotient of
ground terms gives a countermodel. Existential witness terms are independent
of the stage, and each fixed universal instance eventually occurs.
-/

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand

open Function

/-! ## Tables obeying the congruence laws give models -/

def Lawful (v : Table) : Prop :=
  ∀ k x y z w, (laws k x y z w).eval v = true

theorem Lawful.exists_link {v : Table} (h : Lawful v) :
    ∃ w g, Link v w g ∧ Surjective g := by
  have H := fun k x y z w => (eval_laws ..).mp (h k x y z w)
  have hrefl := fun x => (H 0 x 0 0 0).1
  have hsym := fun x y => (H 0 x y 0 0).2.1
  have htrans := fun x y z => (H 0 x y z 0).2.2.1
  have hun := fun k x y => (H k x y 0 0).2.2.2.1
  have hbin := fun k x y z w => (H k x y z w).2.2.2.2.1
  have htruth := fun x y => (H 0 x y 0 0).2.2.2.2.2
  let s : Setoid ℕ := ⟨EqR v, hrefl, fun {_ _} => hsym _ _, fun {_ _ _} => htrans _ _ _⟩
  let w : World := {
    D := Quotient s
    con k := Quotient.mk s (ground.con k)
    un k := Quotient.map (ground.un k) (fun _ _ => hun k _ _)
    bin k := Quotient.map₂ (ground.bin k) (fun _ _ p _ _ q => hbin k _ _ _ _ p q)
    truth := Quotient.lift (TruthR v) (fun x y p =>
      propext ⟨htruth _ _ p, htruth _ _ (hsym x y p)⟩)
  }
  refine ⟨w, Quotient.mk s, ?_, Quotient.mk_surjective⟩
  exact {
    con := fun _ => rfl
    un := fun _ _ => rfl
    bin := fun _ _ _ => rfl
    eq := fun _ _ => ⟨fun h => Quotient.sound h, Quotient.exact⟩
    truth := fun _ => .rfl
  }

/-! ## Limit table -/

open Filter
local notation "∞" => hyperfilter ℕ

theorem ev_bound (i : ℕ) : ∀ᶠ n in ∞, i < n :=
  (eventually_gt_atTop i).filter_mono Nat.hyperfilter_le_atTop

variable {u : ℕ → Table} {v : Table}

def Tends (u : ℕ → Table) (v : Table) : Prop :=
  ∀ i, ∀ᶠ n in ∞, u n i = v i

theorem exists_tends (u : ℕ → Table) : ∃ v, Tends u v := by
  have main (i : Atom) : ∃ b, ∀ᶠ n in ∞, u n i = b := by
    have : ∀ᶠ n in ∞, u n i = true ∨ u n i = false :=
      Eventually.of_forall fun n => by cases u n i <;> simp
    rcases Ultrafilter.eventually_or.mp this with p|p <;> exact ⟨_, p⟩
  exact Classical.axiomOfChoice main

theorem Tends.bit (t : Tends u v) {i : Atom} {b : Bool}
    (h : ∀ᶠ n in ∞, u n i = b) :
    v i = b := by
  obtain ⟨_, h₁, h₂⟩ := ((t i).and h).exists
  exact h₁.symm.trans h₂

theorem Tends.pass (t : Tends u v) {p : Test}
    (h : ∀ᶠ n in ∞, p.eval (u n) = true) :
    p.eval v = true := by
  have many (l : List Atom) : ∀ᶠ n in ∞, ∀ i ∈ l, u n i = v i := by
    induction l with
    | nil => simp
    | cons i l ih => simpa using (t i).and ih
  obtain ⟨_, h₁, h₂⟩ := ((many p.support).and h).exists
  exact (p.ext _ _ h₁).symm.trans h₂

theorem Tends.lawful (t : Tends u v)
    (h : ∀ n, (congrTest n).eval (u n) = true) : Lawful v := by
  intro k x y z w
  apply t.pass
  filter_upwards [ev_bound k, ev_bound x, ev_bound y, ev_bound z, ev_bound w]
    with n hk hx hy hz hw
  exact (eval_congrTest ..).mp (h n) k hk x hx y hy z hz w hw

/-! ## Game to truth -/

theorem Tends.truth (t : Tends u v) {w : World} {g : ℕ → w.D}
    (L : Link v w g) (surj : Surjective g)
    (φ : Fm) (b : Bool) (path e : List ℕ)
    (win : ∀ᶠ n in ∞, (game n φ b path e).eval (u n) = true) :
    Sign b (φ.eval w (e.map g)) := by
  induction φ generalizing b path e with
  | eq =>
    rw [← L.lit_eq]
    apply t.bit
    simpa only [game, Test.eval_lit] using win
  | truth =>
    rw [← L.lit_truth]
    apply t.bit
    simpa only [game, Test.eval_lit] using win
  | neg ψ ih =>
    simp only [game] at win
    rw [Fm.eval, sign_neg]
    exact ih _ _ _ win
  | conj ψ χ ih jh =>
    rw [Fm.eval]
    specialize ih b (0 :: path) e
    specialize jh b (1 :: path) e
    cases b
    · simp [game, Ultrafilter.eventually_or] at win
      rw [Sign, not_and_or]
      exact win.imp ih jh
    · simp [game, eventually_and] at win
      exact ⟨ih win.1, jh win.2⟩
  | all ψ ih =>
    rw [Fm.eval]
    cases b
    · simp [game] at win
      rw [Sign, not_forall]
      exact ⟨g (witness path e), ih _ _ _ win⟩
    · simp [game] at win
      rw [Sign]
      intro x
      obtain ⟨i, rfl⟩ := surj x
      refine ih true (0 :: path) (i :: e) ?_
      filter_upwards [win, ev_bound i] with n wn hn
      exact wn i hn

public theorem complete {c : Clock} {φ ψ : Fm} {p : ℕ × ℕ}
    (valid : Valid c φ ψ p) :
    ∃ n, check c φ ψ p n = true := by
  by_contra h
  simp [check, eval_goal] at h
  obtain ⟨u, hu⟩ := Classical.axiomOfChoice h
  obtain ⟨v, t⟩ := exists_tends u
  obtain ⟨w, g, L, surj⟩ := (t.lawful fun n => (hu n).1).exists_link
  have hφ := t.truth L surj φ true [0] [] (Eventually.of_forall fun n => (hu n).2.1)
  have hψ := t.truth L surj ψ false [1] [c.num ground p.1, c.num ground p.2]
    (Eventually.of_forall fun n => (hu n).2.2)
  simp only [List.map_cons, List.map_nil, L.map_num, Sign] at hψ
  exact hψ (valid w hφ)

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand
