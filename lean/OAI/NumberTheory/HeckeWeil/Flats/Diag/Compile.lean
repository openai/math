module

public import OAI.NumberTheory.HeckeWeil.Flats.Diag.Net
public import OAI.NumberTheory.HeckeWeil.Flats.Diag.Slide

/-!
# Compile SIMD to prepared graph
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Diag

open Scale
open scoped Classical

/-- Input scene (external, exponent index and per-lane guesses). -/
@[oom_inline] abbrev Scene (c : Scale) (G : Type) :=
  c.Exterior × c.GraphIndex × (c.Lane → G → Bool)

/-- Signal domain. -/
@[oom_inline] abbrev View (c : Scale) (G : Type) := Scene c G × c.Lane

/-- Input bits: exterior rows, ID, exponent index, guesses. -/
@[oom_inline] abbrev Feed (c : Scale) (R G : Type) :=
  R ⊕ Fin c.dH ⊕ Pin c.GraphIndex ⊕ G

variable {c : Scale} {R G : Type}
  (u : c.Unlane) (e : c.Outer ↪ R × c.Slice)

/-- Exterior bits. -/
def outside (s : View c G) (r : R) : Bool := pick e u s.1.1 r s.2

/-- Exponent index. -/
def phase (s : View c G) : c.GraphIndex := s.1.2.1

/-- Guesses. -/
def advice (s : View c G) : G → Bool := s.1.2.2 s.2

/-- Input bits. -/
def feed : Feed c R G → View c G → Bool
  | .inl r, s => outside u e s r
  | .inr (.inl i), s => zbit (s.2 i)
  | .inr (.inr (.inl p)), s => send (phase s) p
  | .inr (.inr (.inr g)), s => advice s g

/-- Starting deck for SIMD computation. -/
def start (G : Type) : Deck (View c G) :=
  ⟨Set.range (feed u e), slideMoves _ _⟩

@[wire_rule] lemma outside_free : Cost (start u e G) (outside u e) 0 :=
  Makes.sub (by rintro _ ⟨⟨r, _⟩, rfl⟩; exact ⟨.inl r, rfl⟩)

@[wire_rule] lemma phase_free : Cost (start u e G) phase 0 :=
  Makes.sub (by rintro _ ⟨p, rfl⟩; exact ⟨.inr (.inr (.inl p)), rfl⟩)

@[wire_rule] lemma advice_free : Cost (start u e G) advice 0 :=
  Makes.sub (by rintro _ ⟨⟨g, _⟩, rfl⟩; exact ⟨.inr (.inr (.inr g)), rfl⟩)

instance : Slides (start u e G) where
  moves := Set.Subset.refl _
  pid_cost := Makes.sub (by
    rintro _ ⟨i, rfl⟩
    change Fin (Nat.clog 2 c.H) at i
    let j : Fin c.dH := ⟨i, by oom⟩
    exact ⟨.inr (.inl j), funext fun s => (laneBit s.2 j).symm⟩)

/-- Sign-factor contribution from one encoded output bit. -/
private def unary (p : Pin SignType) (b : Bool) : SignType :=
  Option.elim p (if b then 1 else 0) (fun _ => if b then -1 else 1)

local instance : Fintype (Pin SignType) := inferInstanceAs (Fintype (Option Unit))

private lemma unary_prod (s : SignType) :
    ∏ p, (unary p (send s p) : ℚ) = (s : ℚ) := by
  change ∏ p : Option Unit, (unary p (send s p) : ℚ) = _
  rw [Fintype.prod_option]
  rw [Fintype.prod_unique]
  rw [← SignType.coe_mul]
  apply congrArg
  cases s <;> rfl

/-- Row, guess, circuit budget. -/
@[oom_hint] def budget (c : Scale) := c.E / c.H * c.s ^ ⌜360⌝

/-- From a signed enumeration using a cost-bounded SIMD circuit to a prepared graph. -/
lemma compile [Finite R] [Fintype G] (r : Nat.card R ≤ budget c)
    (g : Nat.card G ≤ budget c) (f : View c G → SignType)
    (cost : Cost (start u e G) f (budget c)) :
    ∃ p : c.Prepared, ∀ x j,
      p.coeff u x j = ∑ a, ∏ l, (f ((x, j, a), l) : ℚ) := by
  let := Fintype.ofFinite (Feed c R G)
  let V := Pin SignType ⊕ Feed c R G ⊕ Fin (budget c)
  have small : 3 * Nat.card V ≤ c.graphSize := by
    have h₁ : Nat.card (Pin SignType) = 2 := width_sign
    have h₂ : Nat.card (Pin c.GraphIndex) ≤ budget c := by
      change width _ ≤ _; oom
    unfold V; oom
  obtain ⟨q, b, hq, hb⟩ := clauses (x := feed u e)
    (y := fun p s => send (f s) p) cost (.refl V)
  let inp (i : Feed c R G) : V := .inr (.inl i)
  let atR : R ↪ V := ⟨fun r => inp (.inl r), by intro _ _ h; cases h; rfl⟩
  let coord : V → Fin c.dH
    | .inr (.inl (.inr (.inl i))) => i
    | _ => ⟨0, by oom⟩
  let flag : V → c.GraphIndex → Bool
    | .inr (.inl (.inr (.inr (.inl p)))) => fun j => send j p
    | _ => fun _ => false
  have gates (v) : Gates (flag v) (c.h ^ 2) := by unfold flag; split <;> wire <;> oom
  -- Extra condition on inputs besides rule obedience:
  -- exterior / lane bit / exponent-index bit, or unconstrained.
  let suggested (v : V) (own xv : Bool) (z : ZMod 2) (jv : Bool) : Bool :=
    match v with
    | .inr (.inl (.inl _)) => xv
    | .inr (.inl (.inr (.inl _))) => zbit z
    | .inr (.inl (.inr (.inr (.inl _)))) => jv
    | _ => own
  -- Factors only on outputs, so grade product recovers f.
  let grade : V → Bool → SignType := Sum.elim unary (fun _ _ => 1)
  let N : Net c V := {
    q, small, coord, flag, gates
    pin := widen e atR
    sign v own rhs xv z jv :=
      if own = rhs ∧ own = suggested v own xv z jv then grade v own else 0
  }
  obtain ⟨p, hp⟩ := N.compile
  refine ⟨p, fun x j => ?_⟩
  let put a := b (x, j, a)
  let read (d : V → c.Lane → Bool) l g := d (inp (.inr (.inr (.inr g)))) l
  have left a : read (put a) = a := by
    funext l g
    exact ((hq _ _).mpr rfl).1 (.inr (.inr (.inr g))) l
  let req (d : V → c.Lane → Bool) v l :=
    suggested v (d v l) (pick (widen e atR) u x v l) (l (coord v)) (flag v j)
  have req_in d i l : req d (inp i) l = feed u e i ((x, j, read d), l) := by
    rcases i with r | i | p | g
    · exact pick_widen _ _ _ _ r l
    all_goals rfl
  have factor d v l :
      N.factor u x j d v l =
        if d v l = (q v).rhs d l ∧ d v l = req d v l then grade v (d v l) else 0 := rfl
  rw [hp, Net.contraction]
  refine @sum_cert _ _ ?_ _ _ _ put read left ?_ ?_
  · intro a
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro l _
    obtain ⟨hfeed, hobey⟩ := (hq _ (put a)).mpr rfl
    have ok (v) : N.factor u x j (put a) v l = grade v (put a v l) := by
      rw [factor, ite_eq_left]
      refine ⟨congrFun (hobey v) l, ?_⟩
      rcases v with p | i | w
      · rfl
      · change put a (inp i) l = req (put a) (inp i) l
        rw [req_in, left]
        exact hfeed i l
      · rfl
    simp_rw [ok]
    unfold V
    rw [Fintype.prod_sum_type]
    have bv p : put a (.inl p) l = send (f ((x, j, a), l)) p := hb _ p l
    simpa [grade, bv] using unary_prod (f ((x, j, a), l))
  · intro d h
    simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] at h
    have ok v l : d v l = (q v).rhs d l ∧ d v l = req d v l := by
      by_contra bad
      apply h v l
      rw [factor, ite_eq_right bad]; simp
    apply (hq _ d).mp
    exact ⟨fun i l => (ok _ _).2.trans (req_in d i l),
      fun v => funext fun l => (ok v l).1⟩

end OAI.NumberTheory.HeckeWeil.Flats.Diag
