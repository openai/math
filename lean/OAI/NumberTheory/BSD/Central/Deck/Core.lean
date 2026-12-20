module

public import OAI.NumberTheory.BSD.Base
public import OAI.NumberTheory.BSD.C03.Place.Defs
public import OAI.NumberTheory.BSD.C03.Strong.Scalable
public import OAI.NumberTheory.BSD.C09.Wave.Phase
public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.Central.Arith.KLin
public import OAI.NumberTheory.BSD.Cat.Neutral.Closure

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj HeckeWeil.AR

/-- Laws of code translation. -/
structure Deck.Laws (A : AC) [A.Tensor] (G : PhaseGroup)
    (Code : (B : A.Bundle) → B.Cut → Prop)
    (tr : (B : A.Bundle) → B.Cut → Z G → B.Cut) : Prop where
  -- Code closure
  code_neutral {B X} : Code B X → B.Neutral
  code_good {B X} : Code B X → B.Good X
  code_clear {B : A.Bundle} {X} : B.Clear X → Code B X
  code_tr {B X} : Code B X → ∀ z, Code B (tr B X z)
  code_inf {B X Y} : Code B X → Code B Y → Code B (X ⊓ Y)
  code_sup {B X Y} : Code B X → Code B Y → Code B (X ⊔ Y)
  code_map {B C X} (f : B ⟶ᵦ C) : Code B X → C.Neutral → Code C (f.fiber.map X)
  code_comap {B C Y} (f : B ⟶ᵦ C) : Code C Y → B.Neutral → Code B (f.fiber.comap Y)
  code_tens {B C X Y} : Code B X → Code C Y → Code (B ⊗ᵦ C) (X ⊗ₛ Y)

  -- Right action respecting PP operations
  tr_one {B X} : Code B X → tr B X 1 = X
  tr_tr {B X} : Code B X → ∀ z w, tr B (tr B X z) w = tr B X (z * w)
  tr_clear {B : A.Bundle} {X} : B.Clear X → ∀ z, tr B X z = X
  tr_inf {B X Y} : Code B X → Code B Y → ∀ z,
    tr B (X ⊓ Y) z = tr B X z ⊓ tr B Y z
  tr_sup {B X Y} : Code B X → Code B Y → ∀ z,
    tr B (X ⊔ Y) z = tr B X z ⊔ tr B Y z
  tr_map {B C X} (f : B ⟶ᵦ C) : Code B X → C.Neutral → ∀ z,
    tr C (f.fiber.map X) z = f.fiber.map (tr B X z)
  tr_comap {B C Y} (f : B ⟶ᵦ C) : Code C Y → B.Neutral → ∀ z,
    tr B (f.fiber.comap Y) z = f.fiber.comap (tr C Y z)
  tr_tens {B C X Y} : Code B X → Code C Y → ∀ z,
    tr (B ⊗ᵦ C) (X ⊗ₛ Y) z = tr B X z ⊗ₛ tr C Y z

  -- Numerical and pressure laws
  len_tr {B X} : Code B X → ∀ z, len (tr B X z) = len X
  price_tr {B X} : Code B X → ∀ z, B.price (tr B X z) = z.freq * B.price X
  lawBetween_tr {B X Y} : Code B X → Code B Y → X ≤ Y → ∀ z,
    B.D.lawBetween (tr B X z) (tr B Y z) = (B.D.lawBetween X Y).scale z.freq
  penalized_tr {B X Y} : Code B X → Code B Y → X ≤ Y →
    ∀ (p : Penalty B.Cut), (∀ W ∈ p, Code B W) → ∀ (z : Z G) t,
    (B.D.penalize ((p.push (tr B · z)).scale z.freq)).callBetween
        (tr B X z) (tr B Y z) (z.freq * t) =
      z.freq * (B.D.penalize p).callBetween X Y t

/-- A system with code translations. Only code cuts make meaningful
use of `tr`, the right action. -/
structure Deck (G : PhaseGroup) where
  A : AC
  [tensor : A.Tensor]
  [ambient : A.Ambient]
  [scalable : A.Scalable]
  k : A.KLin Kalg
  v : A.Place
  v_n : v.n = 1
  Code (B : A.Bundle) (X : B.Cut) : Prop
  tr (B : A.Bundle) (X : B.Cut) (z : Z G) : B.Cut
  laws : Deck.Laws A G Code tr

attribute [instance] Deck.tensor Deck.ambient Deck.scalable
attribute [simp] Deck.v_n

namespace Deck

variable {G : PhaseGroup} (D : Deck G)

-- Projections of laws.
theorem code_neutral : type_of% @D.laws.code_neutral := @D.laws.code_neutral
theorem code_good : type_of% @D.laws.code_good := @D.laws.code_good
theorem code_clear : type_of% @D.laws.code_clear := @D.laws.code_clear
theorem code_tr : type_of% @D.laws.code_tr := @D.laws.code_tr
theorem code_inf : type_of% @D.laws.code_inf := @D.laws.code_inf
theorem code_sup : type_of% @D.laws.code_sup := @D.laws.code_sup
theorem code_map : type_of% @D.laws.code_map := @D.laws.code_map
theorem code_comap : type_of% @D.laws.code_comap := @D.laws.code_comap
theorem code_tens : type_of% @D.laws.code_tens := @D.laws.code_tens
theorem tr_one : type_of% @D.laws.tr_one := @D.laws.tr_one
theorem tr_tr : type_of% @D.laws.tr_tr := @D.laws.tr_tr
theorem tr_clear : type_of% @D.laws.tr_clear := @D.laws.tr_clear
theorem tr_inf : type_of% @D.laws.tr_inf := @D.laws.tr_inf
theorem tr_sup : type_of% @D.laws.tr_sup := @D.laws.tr_sup
theorem tr_map : type_of% @D.laws.tr_map := @D.laws.tr_map
theorem tr_comap : type_of% @D.laws.tr_comap := @D.laws.tr_comap
theorem tr_tens : type_of% @D.laws.tr_tens := @D.laws.tr_tens
theorem len_tr : type_of% @D.laws.len_tr := @D.laws.len_tr
theorem price_tr : type_of% @D.laws.price_tr := @D.laws.price_tr
theorem lawBetween_tr : type_of% @D.laws.lawBetween_tr := @D.laws.lawBetween_tr
theorem penalized_tr : type_of% @D.laws.penalized_tr := @D.laws.penalized_tr

variable {B C : D.A.Bundle} {X Y : B.Cut}

namespace Code

variable {D}

theorem neutral (h : D.Code B X) : B.Neutral := D.code_neutral h

theorem good (h : D.Code B X) : B.Good X := D.code_good h

theorem tr (h : D.Code B X) (z) : D.Code B (D.tr B X z) := D.code_tr h z

theorem inf (h : D.Code B X) (k : D.Code B Y) : D.Code B (X ⊓ Y) := D.code_inf h k

theorem sup (h : D.Code B X) (k : D.Code B Y) : D.Code B (X ⊔ Y) := D.code_sup h k

theorem map (h : D.Code B X) (f : B ⟶ᵦ C) (hc : C.Neutral) :
    D.Code C (f.fiber.map X) :=
  D.code_map f h hc

theorem comap (h : D.Code B X) (f : C ⟶ᵦ B) (hc : C.Neutral) :
    D.Code C (f.fiber.comap X) :=
  D.code_comap f h hc

theorem tens (h : D.Code B X) {U : C.Cut} (k : D.Code C U) :
    D.Code (B ⊗ᵦ C) (X ⊗ₛ U) :=
  D.code_tens h k

end Code

theorem gap_tr (h : D.Code B X) (k : D.Code B Y) (z) :
    gap (D.tr B X z) (D.tr B Y z) = gap X Y := by
  rw [gap_eq, gap_eq, D.len_tr h, ← D.tr_inf h k, D.len_tr (h.inf k)]

theorem dist_tr (h : D.Code B X) (k : D.Code B Y) (z) :
    dist (D.tr B X z) (D.tr B Y z) = dist X Y := by
  rw [dist_eq_d1, dist_eq_d1, d1_eq, d1_eq, D.gap_tr h k, D.gap_tr k h]

theorem tr_inj (h : D.Code B X) (k : D.Code B Y) (z) :
    D.tr B X z = D.tr B Y z ↔ X = Y := by
  rw [← dist_eq_zero, D.dist_tr h k, dist_eq_zero]

theorem tr_le_tr (h : D.Code B X) (k : D.Code B Y) (z) :
    D.tr B X z ≤ D.tr B Y z ↔ X ≤ Y := by
  rw [← inf_eq_left, ← D.tr_inf h k, D.tr_inj (h.inf k) h, inf_eq_left]

private theorem clear_bot (hb : B.Neutral) : B.Clear ⊥ := ⟨hb, B.deg_bot⟩

private theorem clear_top (hb : B.Neutral) : B.Clear ⊤ :=
  ⟨hb, by rw [B.deg_top, hb.1, zero_mul]; rfl⟩

theorem code_bot (hb : B.Neutral) : D.Code B ⊥ := D.code_clear (clear_bot D hb)

theorem code_top (hb : B.Neutral) : D.Code B ⊤ := D.code_clear (clear_top D hb)

theorem tr_bot (hb : B.Neutral) (z) : D.tr B ⊥ z = ⊥ := D.tr_clear (clear_bot D hb) z

theorem tr_top (hb : B.Neutral) (z) : D.tr B ⊤ z = ⊤ := D.tr_clear (clear_top D hb) z

theorem lawOn_tr (h : D.Code B X) (z) :
    B.D.lawOn (D.tr B X z) = (B.D.lawOn X).scale z.freq := by
  simpa [D.tr_bot h.neutral] using D.lawBetween_tr (D.code_bot h.neutral) h bot_le z

theorem pressureBetween_tr (h : D.Code B X) (k : D.Code B Y)
    (hle : X ≤ Y) (p : Penalty B.Cut) (hp : ∀ W ∈ p, D.Code B W) (z : Z G) (t : ℝ) :
    B.D.pressureBetween (D.tr B X z) (D.tr B Y z) (z.freq * t)
        ((p.push (D.tr B · z)).scale z.freq) =
      z.freq * B.D.pressureBetween X Y t p := by
  unfold Degree.pressureBetween
  rw [← mul_neg, D.penalized_tr h k hle p hp]

theorem clear_of_fixed (h : D.Code B X) (e : ∀ z, D.tr B X z = X) : B.Clear X := by
  refine ⟨h.neutral, ?_⟩
  have p := D.price_tr h (Z.e 1)
  rw [e, Z.freq_e] at p
  have v : B.price X = 0 := by
    by_contra hn
    exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne
      (mul_right_cancel₀ hn ((one_mul _).trans p))
  rw [B.deg_eq h.good, v]
  rfl

instance : D.A.Ntensor where
  tens h k := ((D.code_top h).tens (D.code_top k)).neutral

instance : D.A.C.Rational := ⟨⟨(D.k.restrict (Rat.castHom Kalg)).C.toScalars⟩⟩

instance : D.A.G.Rational := ⟨⟨(D.k.restrict (Rat.castHom Kalg)).G.toScalars⟩⟩

end Deck
end OAI.NumberTheory.BSD
