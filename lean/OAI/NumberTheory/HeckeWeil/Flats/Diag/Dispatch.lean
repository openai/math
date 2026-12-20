module

public import OAI.NumberTheory.HeckeWeil.Flats.Diag.Trial

/-!
# Witnessing the sum of two functions on a prepared graph
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Diag

open Scale
open scoped Classical

variable {c : Scale} {f : c.Fast} (u : c.Unlane) (e : Engine f)

/-- Guess rows: database, scratch, local; selector plus public bits. -/
@[oom_inline] abbrev Guesses :=
  Row c ⊕ Hidden c ⊕ Fin e.k ⊕ Option (Fin f.a)

/-- Lane-inclusive scene. -/
@[oom_inline] abbrev Here := View c (Guesses e)

/-- Database guesses. -/
@[wire_rule] def bitDB (s : Here e) : Row c → Bool :=
  fun i => advice s (.inl i)

/-- Scratch guesses. -/
@[wire_rule] def bitHidden (s : Here e) : Hidden c → Bool :=
  fun i => advice s (.inr (.inl i))

/-- Local guesses. -/
@[wire_rule] def bitLocal (s : Here e) : Bits e.k :=
  fun i => advice s (.inr (.inr (.inl i)))

/-- Selector plus public guesses. -/
def modeBits (a : Guesses e → Bool) : Bool × Bits f.a :=
  (a (.inr (.inr (.inr none))), fun i => a (.inr (.inr (.inr (some i)))))

attribute [wire_rule] modeBits

/-- Broadcast these from lane 0. -/
def broadcast (s : Here e) : Bool × Bits f.a :=
  modeBits e (s.1.2.2 0)

@[wire_rule] lemma broadcast_cost :
    Cost (start u (plaza c) (Guesses e)) (broadcast e) (c.E / c.H) := by
  refine Cost.congr (x := fun s =>
    gather (fun t (_ : Unit) => modeBits e (advice t)) s
      (fun _ => ((), laneCode c 0)) ()) ?_ ?_
  · wire; oom
  · intro; simp [gather, broadcast, advice]

/-- Echo predicate on this lane. -/
def echo (x : c.Exterior) (l : c.Lane) : Prop :=
  ∀ i, rails u x (false, i) l = rails u x (true, i) l

/-- Overall echo. -/
def echoAll (x : c.Exterior) : ℚ := if ∀ l, echo u x l then 1 else 0

/-- Dispatch by broadcast selector. If on, enforce public guesses
equal to broadcast throughout the machine trial. If off, echo, enforcing
zero guesses and exponent. -/
def dispatch (s : Here e) : SignType :=
  let m := broadcast e s
  if m.1 then
    if modeBits e (advice s) = m then
      trial e (software u s.1.1) s.1.1 (phase s)
        (tableOf (bitDB e) s.1) (back u (bitHidden e) s.1) m.2 (bitLocal e s) (pid s)
    else 0
  else
    if advice s = (fun _ => false) ∧ phase s = default ∧ echo u s.1.1 s.2 then 1 else 0

lemma dispatch_cost :
    Cost (start u (plaza c) (Guesses e)) (dispatch u e) (budget c) := by
  wire [dispatch, trial, echo, f.gates, e.gates]
  oom

lemma dispatch_sum [Fintype (c.Lane → Guesses e → Bool)] (x : c.Exterior) (j : c.GraphIndex) :
    (∑ a, ∏ l, (dispatch u e ((x, j, a), l) : ℚ)) =
      (if j = default then echoAll u x else 0) +
      ∑ w, runTrial e (software u x) x j w := by
  let term : Option (Witness e) → ℚ :=
    fun w => w.elim (if j = default then echoAll u x else 0)
      (runTrial e (software u x) x j)
  conv_rhs =>
    change term none + ∑ w, term (some w)
    rw [← Fintype.sum_option]
  let put : Witness e → c.Lane → Guesses e → Bool :=
    fun w l => Sum.elim (fun r => w.1 (r, laneCode c l))
      (Sum.elim ((scratch u).symm w.2.1 l)
        (Sum.elim (w.2.2.2 l) (fun o => o.elim true w.2.2.1)))
  let blank : c.Lane → Guesses e → Bool := fun _ _ => false
  let read a : Witness e :=
    (tableOf (bitDB e) (x, j, a), back u (bitHidden e) (x, j, a),
      (modeBits e (a 0)).2, fun l => bitLocal e ((x, j, a), l))
  have sent w l : modeBits e (put w l) = (true, w.2.2.1) := rfl
  have left w : read (put w) = w := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext i
      change w.1 (i.1, laneCode c ((laneCode c).symm i.2)) = w.1 i
      rw [Equiv.apply_symm_apply]
    · exact (scratch u).apply_symm_apply w.2.1
  let test (w : Witness e) l :=
    trial e (software u x) x j w.1 w.2.1 w.2.2.1 (w.2.2.2 l) (laneCode c l)
  have per a l : dispatch u e ((x, j, a), l) =
      if (modeBits e (a 0)).1 then
        if modeBits e (a l) = modeBits e (a 0) then test (read a) l else 0
      else if a l = blank l ∧ j = default ∧ echo u x l then 1 else 0 := by rfl
  refine sum_cert (fun w => w.elim blank put)
    (fun a => if (modeBits e (a 0)).1 then some (read a) else none)
    ?_ ?_ ?_
  · rintro (_ | w)
    · rfl
    · simp [sent, left]
  · rintro (_ | w)
    · change (∏ l, (dispatch u e ((x, j, blank), l) : ℚ)) =
        if j = default then echoAll u x else 0
      have no : ¬(modeBits e (blank 0)).1 := Bool.false_ne_true
      simp only [per, ite_eq_right no]
      rw [prod_guard]
      by_cases h : j = default <;> simp [h, echoAll]
    · change (∏ l, (dispatch u e ((x, j, put w), l) : ℚ)) = ∏ l, (test w l : ℚ)
      simp [per, sent, left]
  · intro a ha
    simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] at ha
    by_cases m : (modeBits e (a 0)).1
    · rw [ite_eq_left m]
      change a = put (read a)
      funext l i
      have h : modeBits e (a l) = modeBits e (a 0) := by
        by_contra hn
        apply ha l
        rw [per, ite_eq_left m, ite_eq_right hn]; simp
      rcases i with r | i | k | (_ | q)
      · change _ = a ((laneCode c).symm (laneCode c l)) (.inl r)
        rw [Equiv.symm_apply_apply]
      · let z := fun l => bitHidden e ((x, j, a), l)
        exact congrFun (congrFun ((scratch u).symm_apply_apply z).symm l) i
      · rfl
      · exact (congrArg Prod.fst h).trans m
      · exact congrFun (congrArg Prod.snd h) q
    · rw [ite_eq_right m]
      change a = blank
      funext l
      by_contra hn
      apply ha l
      rw [per, ite_eq_right m]
      simp [hn]

/-- Universal diagonal test graph. -/
lemma test_graph (u : c.Unlane) (f : c.Fast) :
    ∃ g : c.Prepared, ∀ x, g.eval u x =
      echoAll u x + machine (software u x) (weight f.eval x) := by
  obtain ⟨e⟩ := engine f
  obtain ⟨g, h⟩ := compile u (plaza c) (by oom) (by oom) _ (dispatch_cost u e)
  refine ⟨g, fun x => ?_⟩
  unfold Prepared.eval
  simp_rw [h, dispatch_sum, mul_add]
  rw [Finset.sum_add_distrib, trial_total]
  have z : (default : c.GraphIndex).val = 0 := rfl
  simp [z]

end OAI.NumberTheory.HeckeWeil.Flats.Diag
