module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Sizing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.AEP
open Equiv
open scoped Classical
open Leaf

open Real

variable {S I A : Type} [Finite S] [Finite I] {B : ℕ} {q : ℝ}

lemma harvest_ok (x) :
    harvest I S B (place S (Bits I) B x) = some x.1 :=
  (place S (Bits I) B).injective.extend_apply ..

lemma raw_act (g : Perm S) (X : S → A) (p : Bits I) :
    raw I B X (act S (Bits I) B g p) = raw I B (X ∘ g) p := by
  unfold raw; simp only [Function.comp_apply]
  by_cases h : p ∈ Set.range (place S (Bits I) B)
  · obtain ⟨x,rfl⟩ := h
    rw [act_place,harvest_ok,harvest_ok]
    rfl
  have t : act S (Bits I) B g p = p := by
    rw [act,dite_eq_left (inferInstance : Finite S),dite_eq_left (inferInstance : Finite (Bits I))]
    exact Perm.viaEmbedding_apply_of_notMem _ _ _ h
  have a : harvest I S B p = none :=
    Function.extend_apply' _ _ _ h
  rw [t,a]; rfl

variable [Nonempty S]

/-- Fit pulls along source permutation. -/
lemma Fits.pull {X : S → A} {c : Code I} (h : Fits B q X c) (g : Perm S) :
    Fits B q (X ∘ g) (pull c (act S (Bits I) B g)) := by
  constructor
  · rw [show H (X ∘ g) = H X from (Uniform.equiv g).H_comp X]
    exact h.1
  rw [show raw I B (X ∘ g) = raw I B X ∘ act S (Bits I) B g from
    funext fun p => (raw_act ..).symm]
  exact h.2.pull (Uniform.equiv _)

lemma raw_factor {C : Type} {X : S → A} {Y : S → C} (h : Factors X Y) :
    Factors (raw I B X) (raw I B Y) := by
  obtain ⟨f,rfl⟩ := h.extract
  have e p : raw I B (fun s => f (Y s)) p =
      Option.map (fun x => f ∘ x) (raw I B Y p) := by simp only [raw,Function.comp_apply,Option.map_map]; rfl
  intro u v k; rw [e,e,k]

lemma Fits.mono {C : Type} {X : S → A} {Y : S → C} {c : Code I}
    (h : Fits B q X c) (k : Factors X Y) : Fits B q Y c :=
  ⟨h.1.trans k.H_le, (h.2.trans (.of (raw_factor k))).mono (by rw [add_zero])⟩

lemma card_bits : Nat.card (Bits I) = 2 ^ Nat.card I := by
  let := Fintype.ofFinite I; simp [Bits,Nat.card_eq_fintype_card]

namespace Ready

lemma ratio (r : Ready S I B q) :
    (Nat.card S : ℝ)^B / Nat.card (Bits I) ≤ eps q := by
  have := Nat.card_pos (α := S)
  have := Nat.card_pos (α := Bits I)
  rw [eps, ← log_le_iff_le_exp (by positivity), log_div (by positivity) (by positivity),
    card_bits, Nat.cast_pow, Nat.cast_ofNat, log_pow, log_pow]
  linarith [r.room]

/-- Harvest within epsilon TV of uniform batch due to block packing. -/
lemma tv_harvest (r : Ready S I B q) :
    (law (harvest I S B)).tv (law (fun x : Fin B → S => some x)) ≤ eps q := by
  rw [Prob.tv_comm]
  refine (Prob.tv_le_bad _ _ (fun _ => False) (eps_pos q).le (fun o _ => ?_)).trans
    (by simp [Prob.event])
  cases o with
  | none =>
    rw [law,Prob.mass_map]
    simp [Prob.event]
    exact Prob.mass_nonneg ..
  | some x =>
    rw [law,Prob.mass_map_inj _ (fun _ _ => Option.some.inj), mass_unif, Nat.card_fun,
      Nat.card_fin, Nat.cast_pow, mass_law_card]
    have cnt : copies S (Bits I) B ≤ Nat.card {p // harvest I S B p = some x} := by
      simpa using Nat.card_le_card_of_injective
        (fun i => (⟨place S (Bits I) B (x,i),harvest_ok _⟩ : {p // harvest I S B p = some x}))
        (fun _ _ h => (Prod.mk.inj ((place ..).injective (congrArg Subtype.val h))).2)

    refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.mpr cnt) (by positivity))
    have k : Nat.card (Bits I) < (copies S (Bits I) B + 1) * (Nat.card S)^B :=
      (Nat.div_lt_iff_lt_mul (pow_pos Nat.card_pos B)).mp (Nat.lt_succ_self _)
    have u := (Nat.cast_lt (α := ℝ)).mpr k
    push_cast at u
    have ps : 0 < (Nat.card S : ℝ)^B := pow_pos (Nat.cast_pos.mpr Nat.card_pos) _
    have pi : 0 < (Nat.card (Bits I) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    rw [← div_eq_mul_inv, div_le_div_iff₀ ps pi]
    linarith [(div_le_iff₀ pi).mp r.ratio]

lemma tv_raw (r : Ready S I B q) (X : S → A) :
    (law (raw I B X)).tv ((law (rep B X)).map some) ≤ eps q :=
  (Prob.tv_map _ _ (Option.map (rep B X))).trans r.tv_harvest
