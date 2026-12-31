module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe.Basic
import Mathlib.Order.Zorn
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith

/-!
# Dimension from protocols

Pick a coordinatewise minimal feasible assignment of prices by Zorn. Protocol
substitution gives a loss inequality. For product additivity, synchronize
nearly tight protocols having designated targets. As in Synthetic I §48 and UPA.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe

variable {T K A : Type} [CommRing A] {P : Palette T K A} {U V : Obj P}

structure Valid (p : Obj P → ℝ) : Prop where
  free : ∀ {U}, Obj.Free U → p U = Obj.price U
  nonneg : ∀ U, 0 ≤ p U
  quiet : ∀ {U}, (∀ x, Obj.quiet U x) → p U = 0
  loss : ∀ {U V} (f : Ar U V), p U ≤ p V + p f.fiber
  prod : ∀ U V, p (U.prod V) = p U + p V

open Ar

private def bill (p : Obj P → ℝ) (l : List (Obj P)) := (l.map p).sum

private structure Feasible (p : Obj P → ℝ) : Prop where
  nonneg : ∀ U, 0 ≤ p U
  cover : ∀ {U l}, Wins U l → U.Free → U.price ≤ bill p l

@[simp] private theorem bill_cons (p : Obj P → ℝ) (U l) :
    bill p (U :: l) = p U + bill p l := by simp [bill]

@[simp] private theorem bill_nil (p : Obj P → ℝ) : bill p [] = 0 := by simp [bill]

@[simp] private theorem bill_append (p : Obj P → ℝ) (l r) :
    bill p (l ++ r) = bill p l + bill p r := by simp [bill]

private theorem bill_mono {p q : Obj P → ℝ} (h : p ≤ q) (l) : bill p l ≤ bill q l := by
  induction l with
  | nil => simp
  | cons _ _ ih => simpa using add_le_add (h _) ih

private theorem minimal (ht : P.Tested) :
    ∃ p : Obj P → ℝ, p ≤ Obj.price ∧ Minimal Feasible p := by
  refine @zorn_le_nonempty₀ (Obj P → ℝ)ᵒᵈ _ {p | Feasible p} ?_ Obj.price
    ⟨Obj.price_nonneg, fun h => Wins.price_feasible ht h⟩
  intro (c : Set (Obj P → ℝ)) hc h q hq
  have d : DirectedOn (· ≥ ·) c := h.directedOn
  have : Nonempty c := ⟨⟨q,hq⟩⟩
  let p (U : Obj P) := ⨅ q : c, q.val U
  have nn (U) (q : c) : 0 ≤ q.val U :=
    (show Feasible q.val from hc q.property).nonneg U
  refine ⟨p, ⟨fun U => le_ciInf (nn U), ?_⟩, fun r hr U =>
    ciInf_le ⟨0,Set.forall_mem_range.mpr (nn U)⟩ (⟨r,hr⟩ : c)⟩
  suffices ∀ l b, (∀ q ∈ c, b ≤ bill q l) → b ≤ bill p l from
    fun _ _ h g => this _ _ (fun q hq => (show Feasible q from hc hq).cover h g)
  intro l
  induction l with
  | nil =>
    intro b h
    simpa using! h q hq
  | cons U l ih =>
    simp only [bill_cons]
    intro b hb
    rw [← sub_le_iff_le_add]
    apply le_ciInf
    intro r
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    apply ih
    intro q hq
    obtain ⟨z,hz,h1,h2⟩ := d _ r.property _ hq
    rw [sub_le_iff_le_add']
    exact (hb z hz).trans (add_le_add (h1 U) (bill_mono h2 l))

private theorem sharp {p : Obj P → ℝ} (mp : Minimal Feasible p)
    {l} (h : Wins U l) : p U ≤ bill p l := by
  classical
  by_contra! fail
  have nn (l) : 0 ≤ bill p l := by
    induction l with
    | nil => simp
    | cons _ _ ih => simpa using add_nonneg (mp.prop.nonneg _) ih
  let q V := if V = U then bill p l else p V
  have qp : q ≤ p := by
    intro V; dsimp [q]
    split
    · subst V; exact fail.le
    · exact le_rfl
  have sim {W r} (g : Wins W r) : ∃ s, Wins W s ∧ bill p s = bill q r := by
    induction g with
    | nil _ g => exact ⟨[], .nil _ g, rfl⟩
    | @step _ V f _ _ ih =>
      obtain ⟨s, hs, e⟩ := ih
      rw [bill_cons, ← e]
      by_cases he : V = U
      · subst V
        exact ⟨_, h.run f hs, by simp [q]⟩
      · exact ⟨_, .step f hs, by simp [q, he]⟩
  have fq : Feasible q := by
    constructor
    · intro V; dsimp [q]; split
      · exact nn _
      · exact mp.prop.nonneg _
    · intro W r hr gw
      obtain ⟨_, h, e⟩ := sim hr
      exact e ▸ mp.prop.cover h gw
  exact fail.not_ge (by simpa [q] using mp.le_of_le fq qp U)

open scoped Classical

private def Tight (p : Obj P → ℝ) (ε : ℝ) (U : Obj P) (n : ℕ) : Prop :=
  ∃ (I : Obj P) (l : List (Obj P)), I.Free ∧ Wins I l ∧
    l.count U = n ∧ bill p l ≤ I.price + n*ε

private theorem ample {p : Obj P → ℝ} (mp : Minimal Feasible p)
    {ε : ℝ} (he : 0 < ε) (U : Obj P) : ∃ n > 0, Tight p ε U n := by
  by_cases hz : p U ≤ ε
  · refine ⟨1, by decide, Obj.empty P, [U], fun _ _ => Set.mem_univ _, ?_, by simp, ?_⟩
    · exact .step (Ar.zero ..) (.nil _ (fun _ i => Empty.elim i))
    · simpa using hz.trans (le_add_of_nonneg_left (Obj.price_nonneg _))
  by_contra! fail
  -- Lowering U would preserve feasibility.
  let q V := if V = U then p V - ε else p V
  have qb (l) : bill q l = bill p l - (l.count U) * ε := by
    induction l with
    | nil => simp
    | cons V l ih =>
      rw [bill_cons, ih, bill_cons]
      by_cases heq : V = U
      · subst V
        simp [q,add_mul]
        abel
      · simp [heq,q,add_sub_assoc]
  have qp : q ≤ p := by
    intro V; dsimp [q]
    split
    · exact sub_le_self _ he.le
    · exact le_rfl
  have fq : Feasible q := by
    constructor
    · intro V; dsimp [q]; split
      · subst V; exact sub_nonneg.mpr (le_of_not_ge hz)
      · exact mp.prop.nonneg _
    · intro W r hr gw
      rw [qb]
      rcases Nat.eq_zero_or_pos (r.count U) with h | h
      · simpa [h] using mp.prop.cover hr gw
      · by_contra! g
        exact fail _ h ⟨W,r,gw,hr,rfl, (sub_lt_iff_lt_add.mp g).le⟩
  exact (sub_lt_self (p U) he).not_ge (by simpa [q] using mp.le_of_le fq qp U)

private theorem Tight.mul {p : Obj P → ℝ} {n : ℕ} {ε : ℝ} (h : Tight p ε U n) (k : ℕ) :
    Tight p ε U (n*k) := by
  induction k with
  | zero =>
    rw [mul_zero]
    refine ⟨Obj.empty P, [], fun _ _ => Set.mem_univ _, .nil _ (fun _ i => Empty.elim i),
      by simp, by simpa using Obj.price_nonneg _⟩
  | succ k ih =>
    obtain ⟨I,l,fi,hl,el,bl⟩ := ih
    obtain ⟨J,r,fj,hr,er,br⟩ := h
    rw [Nat.mul_succ]
    refine ⟨_,_,fi.prod fj,hl.prod hr, by simp [el,er], ?_⟩
    rw [bill_append, Obj.prod_price, Nat.cast_add, add_mul]
    exact (add_le_add bl br).trans_eq (add_add_add_comm ..)

private theorem advance_left {I J V : Obj P} (f : Ar I V) {s}
    (h : Wins (f.fiber.prod J) s) : Wins (I.prod J) (V :: s) := by
  let a := f.comp (fst I J)
  let b := (f.pullFiber (fst I J)).pair ((snd I J).comp a.includeFiber)
  refine .step a (h.of_reflect b ?_)
  intro x hx
  exact Obj.prod_quiet (a.includeFiber.fn x) ((fst f.fiber J).quiet hx) ((snd f.fiber _).quiet hx)

private theorem advance_right {I J V : Obj P} (g : Ar J V) {s}
    (h : Wins (I.prod g.fiber) s) : Wins (I.prod J) (V :: s) := by
  let a := g.comp (snd I J)
  let b := ((fst I J).comp a.includeFiber).pair (g.pullFiber (snd I J))
  refine .step a (h.of_reflect b ?_)
  intro x hx
  exact Obj.prod_quiet (a.includeFiber.fn x) ((fst _ g.fiber).quiet hx) ((snd I g.fiber).quiet hx)

private theorem advance_both {I J : Obj P} (f : Ar I U) (g : Ar J V) {s}
    (h : Wins (f.fiber.prod g.fiber) s) : Wins (I.prod J) (U.prod V :: s) := by
  let a := (f.comp (fst I J)).pair (g.comp (snd I J))
  let b := (f.liftFiber ((fst I J).comp a.includeFiber)
      (fun _ => (fst _ _).quiet (a.include_quiet _))).pair
    (g.liftFiber ((snd I J).comp a.includeFiber)
      (fun _ => (snd _ _).quiet (a.include_quiet _)))
  refine .step a (h.of_reflect b ?_)
  intro x hx
  exact Obj.prod_quiet (a.includeFiber.fn x)
    ((fst f.fiber _).quiet hx) ((snd _ g.fiber).quiet hx)

/-- Synchronize two protocols by interleaving. Each time a designated target
is reached, wait for the other protocol also to reach its designated target
and pair these steps. All other steps can advance independently. -/
private theorem sync (p : Obj P → ℝ) (U V : Obj P) {I J : Obj P} {l r}
    (hl : Wins I l) (hr : Wins J r) (e : l.count U = r.count V) :
    ∃ s, Wins (I.prod J) s ∧
      bill p s = bill p l + bill p r - (l.count U) * (p U + p V - p (U.prod V)) := by
  induction hl generalizing J r with
  | nil _ h => exact ⟨_,(Wins.nil _ h).prod hr, by simp⟩
  | @step _ Tgt f l hl ih =>
    by_cases ht : Tgt = U
    · subst Tgt
      induction hr with
      | nil => simp at e
      | @step _ Tgt g r hr jh =>
        by_cases h : Tgt = V
        · subst Tgt
          obtain ⟨s,w,b⟩ := ih hr (by simpa using e)
          refine ⟨_, advance_both f g w, ?_⟩
          simp [b, add_mul]
          abel
        · obtain ⟨s,w,b⟩ := jh (by simpa [h] using e)
          refine ⟨_, advance_right g w, ?_⟩
          rw [bill_cons, b, bill_cons, bill_cons]
          abel
    · obtain ⟨s,w,b⟩ := ih hr (by simpa [ht] using e)
      refine ⟨_, advance_left f w, ?_⟩
      simp [b, ht]
      abel

private theorem price_prod {p : Obj P → ℝ} (mp : Minimal Feasible p)
    (U V : Obj P) : p (U.prod V) = p U + p V := by
  apply le_antisymm
  · simpa using sharp mp ((Wins.id U).prod (Wins.id V))
  by_contra! fail
  let ε := (p U + p V - p (U.prod V))/3
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨n,hn,hU⟩ := ample mp he U
  obtain ⟨m,hm,hV⟩ := ample mp he V
  obtain ⟨I,l,fi,hl,el,bl⟩ := hU.mul m
  obtain ⟨J,r,fj,hr,er,br⟩ : Tight p ε V (n*m) := by rw [mul_comm]; exact hV.mul n
  obtain ⟨s,w,b⟩ := sync p U V hl hr (el.trans er.symm)
  have h := mp.prop.cover w (fi.prod fj)
  rw [b, el, Obj.prod_price] at h
  have pos : (0:ℝ) < (n*m:ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hn hm)
  have := mul_pos pos he
  unfold ε at *
  linarith

theorem dim_exists (ht : P.Tested) : ∃ p : Obj P → ℝ, Valid p := by
  obtain ⟨p,h,mp⟩ := minimal ht
  refine ⟨p, ?_, mp.prop.nonneg, ?_, ?_, price_prod mp⟩
  · intro U hu
    exact le_antisymm (h U) (by simpa using mp.prop.cover (Wins.id U) hu)
  · intro U hu
    exact le_antisymm (by simpa using sharp mp (.nil U hu)) (mp.prop.nonneg U)
  · intro U V f
    simpa using sharp mp (.step f (Wins.id f.fiber))

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe
