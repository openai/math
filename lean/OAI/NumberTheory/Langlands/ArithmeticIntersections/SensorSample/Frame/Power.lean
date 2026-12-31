module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Stability

/-!
# Relations between grids

Criteria for `Power` and the unit-match relation in `near`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Frame

open _root_.NumberField Function
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]
  {ι : Type} [Fintype ι] {N : ℕ} [NeZero N] {b : Bool} {c : Code ι N b}
  {ε δ : ℝ} {v v' : FinPlace F} {T : Frame ι v} {U : Frame ι v'}

omit [Fintype ι] [NeZero N] in
private lemma dbl (hv : (2 : Q v) ≠ 0) : ∃ d : Cells ι v N → Cells ι v N,
    Injective d ∧ ∀ a, (d a).1 = a.1 + a.1 :=
  ⟨Prod.map (2 * ·) id, (mul_right_injective₀ hv).prodMap injective_id, fun _ => two_mul _⟩

public lemma Stable.near (hs : Stable c F ε δ) (hv : (2 : Q v) ≠ 0)
    (hI : T.I = U.I) (hq : (v'.q : ℝ) ≤ (1+δ) * v.q)
    {u : (𝓞 F)ˣ} (hx : ∀ y, ‖T.x y‖ ≤ (N : ℝ) → ‖U.x (u * y) - T.x y‖ ≤ δ) :
    ((T.grid c).unit u).Match (U.grid c) ε := by
  refine hs T U _ id (dbl hv) (fun _ => rfl) ?_ ?_ (fun a => hx _ (T.bound_letter a)) ?_
  · exact (mul_right_injective₀ (Units.ne_zero u)).comp T.letter_injective
  · intro a
    rw [← hI]
    exact Ideal.mul_mem_left _ _ (T.mem a)
  · change _ ≤ (1+δ) * (T.grid c).amount
    rw [U.amount, T.amount, ← mul_assoc]
    gcongr

open FractionalIdeal in
public lemma Stable.power (hs : Stable c F ε δ) (hv : (2 : Q v) ≠ 0)
    {L : ℝ} {G : Lab finiteKit} {d : G → 𝓞 F} {w : FinPlace F} {a m : ℕ}
    (hd : ∀ g, d g ∈ T.I) (hm : L ≤ m * Real.log w.q) (hun : UniformMod d w m)
    {α : F} (hI : spanSingleton (𝓞 F)⁰ α * T.I =
      ((w.asIdeal ^ a * U.I : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F))
    (hi : IsCoprime T.I w.asIdeal) (hj : IsCoprime U.I w.asIdeal)
    (hq : (v'.q : ℝ) ≤ (1+δ) * (v.q * (w.q : ℝ) ^ a))
    (hx : ∀ (y y' : 𝓞 F), ‖T.x y‖ ≤ (N : ℝ) → (y' : F) = α * y →
      ‖U.x y' - T.x y‖ ≤ δ/2)
    (hl : ∀ r : Digit w a, ∃ z ∈ U.I, digit w a z = r ∧ ‖U.x z‖ ≤ δ/2) :
    (T.grid c).Power (U.grid c) L G d w a ε := by
  have hval := val_of_ideal_eq hi hj hI
  have mul (y : 𝓞 F) (hy : y ∈ T.I) : ∃ z ∈ U.I, (z : F) = α * y := by
    have : α * (y : F) ∈ spanSingleton (𝓞 F)⁰ α * T.I :=
      mem_singleton_mul.mpr ⟨_,(mem_coeIdeal _).mpr ⟨y, hy, rfl⟩,rfl⟩
    rw [hI, mem_coeIdeal] at this
    obtain ⟨z,hz,e⟩ := this
    exact ⟨z,Ideal.mul_le_right hz,e⟩
  have := finite_digit w a
  choose d' _ de using fun g => mul _ (hd g)
  choose f hf fe using fun i : Cells ι v N => mul _ (T.mem i)
  choose β hβ βr βx using hl
  let y' := fun p : Cells ι v N × Digit w a => f p.1 + β p.2
  have ye (p) : (y' p : F) = α * (T.grid c).y p.1 + β p.2 :=
    congrArg (· + (β p.2 : F)) (fe p.1)
  have he i g r : ((y' (i,r) + d' g : 𝓞 F) : F) =
      α * (((T.grid c).y i + d g : 𝓞 F) : F) + β r := by
    change (y' _ : F) + d' g = α * ((↑_ : F) + d g) + _
    rw [ye, de, mul_add, add_right_comm]
    rfl
  have hu := hun.add' (T.grid c).y
  refine ⟨Lab.ofFinite (Digit w a), y', d', α, β, m, card_digit .., ?_, hval, he,
    hm, hu, hu.power hval βr (fun _ => he ..)⟩
  refine hs T U _ Prod.fst ?_ (fun _ => rfl) ?_ (fun p => U.I.add_mem (hf p.1) (hβ p.2)) ?_ ?_
  · obtain ⟨k,kj,kr⟩ := dbl (ι := ι) (N := N) hv
    exact ⟨_, kj.prodMap injective_id, fun p => kr p.1⟩
  · have yr p : digit w a (y' p) = p.2 := (digit_low hval (ye p)).trans (βr _)
    change Injective y'
    rintro ⟨i,r⟩ ⟨j,t⟩ e
    have e' := congrArg (digit w a) e
    rw [yr, yr] at e'
    change r = t at e'
    subst t
    have h : f i = f j := add_right_cancel e
    have hα : α ≠ 0 := by
      rintro rfl
      rw [map_zero] at hval
      exact (by simp : WithZero.exp (-(a : ℤ)) ≠ 0) hval.symm
    congr 1
    apply T.letter_injective
    refine Subtype.ext (mul_left_cancel₀ hα ?_)
    change α * (T.letter i : F) = α * (T.letter j : F)
    rw [← fe, ← fe, h]
  · intro p
    change ‖U.x (f p.1 + β p.2) - T.x (T.letter p.1)‖ ≤ _
    rw [map_add, add_sub_right_comm]
    exact (norm_add_le ..).trans
      ((add_le_add (hx _ _ (T.bound_letter _) (fe _)) (βx _)).trans_eq (add_halves _))
  · rw [U.amount]
    change _ ≤ _ * (Nat.card (Cells ι v N × Digit w a) : ℝ)
    rw [Nat.card_prod, card_cells, card_digit]
    push_cast
    rw [mul_right_comm (v.q : ℝ), ← mul_assoc]
    gcongr

end OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Frame
