module

public import OAI.ArithmeticGeometry.Langlands.LAND.Profile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon.Compare

/-! # Coupon inputs to extract preliminary certificate -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands Probability.Langlands


open ArithmeticIntersections.Sep Tensor

def toll (δ : ℝ) : ℝ := δ / 1000000

variable {F S D C : Type} [Field F] [CharZero F] [Fintype D] [Fintype C]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

def shuffle (n : ℕ) (σ : Equiv.Perm I) : Equiv.Perm (Word n I) :=
  Equiv.arrowCongr σ (.refl _)

omit [Fintype I] [DecidableEq I] in
lemma shuffle_invol {σ : Equiv.Perm I} (h : Function.Involutive σ) :
    Function.Involutive (shuffle n σ) := by
  intro x
  funext i
  change x (σ.symm (σ.symm i)) = x i
  rw [← h (σ.symm (σ.symm i)), σ.apply_symm_apply, σ.apply_symm_apply]

local notation "W" => Word n I

structure Batch (r : Ruler E) (y : I → E) (p : ℕ → Equiv.Perm I → ℝ → ℝ)
    (H δ M s : ℝ) (u : RawX F S) (d : Format S D) (A : Tri F W D C) : Prop where
  nn : 0 ≤ M
  late : Late r y p H δ n
  fits : Coupon.Fits u d A (shuffle n) M s H (toll δ)
  blank (g) : Local (fun i ↦ y i = 0) g → (A.gate g).Free A
  gate (g a) : Local (fun i ↦ y i = a) g → u.val d (A.cat (A.gate g)) ≤ s*(δ/2)
  call (σ t) : u.val d (A.cat ((A.gate (move n σ)).shift (-(t*s)))) = s * p (2*n) σ t
  power (σ t) (k : ℕ) :
    let J := Fin (2^k)
    u.val (.pi fun _ ↦ d)
      ((A.pow J).cat (((A.move (shuffle n σ)).pow J).shift (-(s*√(2^k)*t)))) =
        s*√(2^k) * p (2*n+k) σ t

variable {r : Ruler E} {y : I → E} {p : ℕ → Equiv.Perm I → ℝ → ℝ}
    {H δ M s : ℝ} {u : RawX F S} {d : Format S D} {A : Tri F (Word n I) D C}
    {G Gates : Finset (MatIso (Word n I) (Word n I))}
    {B : Ac.{0}} [Tensor B] [Rows B] [QLinear B]
    {T : LMS B} {Z : Row B} {w v : T (Z.reps (Word n I))}
    (b : Batch r y p H δ M s u d A)
    (h : Coupon.Hits u d A (shuffle n) Gates M s H (toll δ) (toll δ) (Set.Ici 0) normalCall w v)
    (all : ∀ σ, move n σ ∈ Gates)

include b h all in
private lemma step (σ t) (ht : 0 ≤ t) :
    ccall s w (T.gate (move n σ) w) t ≤ p (2*n) σ t + toll δ := by
  refine (div_le_iff₀ b.fits.scale).mpr
    ((h.call _ (all σ) _ (mul_nonneg ht b.fits.scale.le)).trans ?_)
  rw [b.call]
  exact le_of_eq (by ring)

include b h in
private lemma push {σ : Equiv.Perm I} (hσ : Function.Involutive σ) (t : ℝ) (ht : 0 ≤ t) :
    peak p σ t ≤ normalCall (dist v (T.gate (move n σ) v) / s) t + 10000*toll δ := by
  apply b.late.hp.peak_le
  rw [← map_add_atTop_eq_nat (2*n), eventually_map]
  filter_upwards [h.dyadic (shuffle n σ) (shuffle_invol hσ) t ht] with k hk
  rw [Nat.add_comm]
  exact le_of_mul_le_mul_left ((b.power _ _ _).ge.trans hk) (mul_pos b.fits.scale (by positivity))

include b h all in
lemma Batch.proto (sub : G ⊆ Gates) : Proto r y G H δ M s w v where
  lo := by rw [mul_comm]; exact h.lower
  hi := h.le.trans (h.upper.trans (le_shift _ (mul_nonneg b.nn b.fits.scale.le)))
  mono := h.le
  near := h.gap_le.trans (mul_le_mul_of_nonneg_right
    (by unfold toll; linarith [b.late.hd]) b.fits.scale.le)
  blank g hg := h.fixed _ (b.blank g hg)
  gate g hg ha := by
    obtain ⟨a,ha⟩ := ha
    refine (div_le_iff₀ b.fits.scale).mpr ?_
    rw [zero_mul]
    refine (h.call _ (sub hg) _ le_rfl).trans ?_
    rw [neg_zero, show (A.gate g).shift 0 = A.gate g from
      Tri.ext rfl (by simp [Tri.shift, Tri.bump])]
    refine (add_le_add_left (b.gate g a ha) _).trans ?_
    unfold toll
    linarith only [mul_pos b.late.hd b.fits.scale]
  cut σ := by rw [mul_comm]; exact h.cap σ
  tail σ t ht _ := (step b h all σ t ht).trans (add_le_add (b.late.tail σ t ht)
    (by unfold toll; linarith [b.late.hd]))
  normal σ hσ t ht ht' := by
    obtain ⟨z,hz,le,e,e'⟩ := b.late.near σ t ht ht'
    refine ((ccall_curve b.fits.scale _ _).anti le).trans
      ((step b h all σ z hz).trans ?_)
    have pu := push b h hσ z hz
    unfold toll at pu ⊢
    linarith only [e,e',pu,b.late.hd,
      normal_lower (dist v (T.gate (move n σ) v) / s) le]
  swaps σ k a c hs := by
    rw [← b.late.hp.swaps _ _ _ _ hs]
    obtain ⟨z,hz,le,_,e⟩ := b.late.near σ _ le_rfl (by linarith [b.late.hH])
    obtain rfl := le_antisymm le hz
    constructor
    · refine (step b h all σ 0 le_rfl).trans ?_
      unfold toll
      linarith [b.late.hd]
    · refine (push b h hs.invol 0 le_rfl).trans ?_
      unfold toll
      linarith [b.late.hd]

end OAI.ArithmeticGeometry.Langlands.LAND
