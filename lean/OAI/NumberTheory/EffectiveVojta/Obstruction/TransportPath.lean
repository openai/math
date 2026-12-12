module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.ElementaryTransport
public import OAI.NumberTheory.EffectiveVojta.Obstruction.TransportSchedule
import OAI.NumberTheory.ABC.Transport.BoxMain
import OAI.NumberTheory.ABC.Transport.Match
import OAI.NumberTheory.ABC.Transport.EvenFibers
import OAI.NumberTheory.ABC.Transport.ExpansionScheduleProof

/-!
# Expansion by elementary transports

Write each mask of the larger box as a word of elementary shifts and
apply them to the smaller box. The encoded lists admit simultaneous
transport in both directions with the required congruences.

Each step has its own index set representing the two box distributions.
We compose steps on the product of the index sets, matching the neighboring
lists exactly. The size remains polynomial in `q`.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion OAI.NumberTheory.ABC.Decoder Real

variable {P : ProbeParameters} {C : Setup P} {L u v : ℝ}

/-- An arc connecting two scales, with budgets for fee and number of indices. -/
public structure Arc (b : Pad C L) (u v d : ℝ) (e : ℕ) where
  I : Type
  [fin : Fintype I]
  [nonempty : Nonempty I]
  card : Fintype.card I ≤ C.q ^ e
  left : I → Box P.s u
  right : I → Box P.s v
  even_left : EvenFibers left
  even_right : EvenFibers right
  ride : FoldableTransport C b.enc (fun i => (left i).val) (fun i => (right i).val) d

attribute [instance] Arc.fin Arc.nonempty

variable (b : Pad C L)

private lemma refl (hu : Range P u) : Nonempty (Arc b u u (costBound P u) 1) :=
  ⟨{ I := Box P.s u
     card := by rw [pow_one]; exact card_box C hu.large hu.upper
     left := id
     right := id
     even_left := EvenFibers.id
     even_right := EvenFibers.id
     ride := FoldableTransport.refl.mono (costBound_pos P u).le }⟩

private lemma compose {w d₁ d₂ d : ℝ} {e₁ e₂ : ℕ}
    (A : Arc b u v d₁ e₁) (B : Arc b v w d₂ e₂) (hd : d₁ + d₂ ≤ d) :
    Nonempty (Arc b u w d (e₁ + e₂)) := by
  refine ⟨{
    I := A.I × B.I
    card := by
      rw [Fintype.card_prod, pow_add]
      exact Nat.mul_le_mul A.card B.card
    left := A.left ∘ Prod.fst
    right := B.right ∘ Prod.snd
    even_left := A.even_left.comp EvenFibers.fst
    even_right := B.even_right.comp EvenFibers.snd
    ride := ?_ }⟩
  have mid : FoldableTransport C b.enc (Box.val ∘ A.right ∘ Prod.fst) (Box.val ∘ B.left ∘ Prod.snd) 0 :=
    .align (A.even_right.comp EvenFibers.fst) (B.even_left.comp EvenFibers.snd)
  exact (((A.ride.replicate EvenFibers.fst).trans mid).trans
    (B.ride.replicate EvenFibers.snd)).mono (by rwa [add_zero])

section Word

variable (hu : Range P u) (A : SamplingPattern C (costBound P u))
include hu

local notation "price" => delta P + costBound P u ^ 4 + delta P
local notation "boundary" => strip P.s u
local notation "letterFee" => boundary + price + boundary

/-- Traverse one letter. Insert the node offsets via a match, apply
folded moves in blocks, and remove the offsets via another match. -/
private lemma letter
    (i : Fin P.s) (t : ℤ) (ht : |(t : ℝ)| ≤ exp (2 * u))
    (x y : Box P.s u → Mask P)
    (hxy : ∀ g, y g = x g * simple i t)
    (hx : ∀ j, Match x (fun g => x g * simple i (A.node j)) boundary)
    (hy : ∀ j, Match y (fun g => y g * simple i (A.node j)) boundary) :
    FoldableTransport C b.enc (fun gj : Box P.s u × A.J => x gj.1) (fun gj => y gj.1)
      letterFee := by
  let shift (z : Box P.s u → Mask P) (gj : Box P.s u × A.J) :=
    z gj.1 * simple i (A.node gj.2)

  have into : FoldableTransport C b.enc (fun gj => x gj.1) (shift x) boundary :=
    .batch_right (fun j => .of_match (hx j))
  have along : FoldableTransport C b.enc (shift x) (shift y) price := by
    apply FoldableTransport.batch
    intro g
    simp only [shift, hxy]
    exact b.move A i (x g) t (ht.trans hu.shift)
  have out : FoldableTransport C b.enc (shift y) (fun gj => y gj.1) boundary :=
    .batch_right (fun j => .of_match (hy j).symm)
  exact (into.trans along).trans out

variable (hv : v = (1 + 1 / (8 * P.s)) * u)
include hv

/-- Follow a word reaching one large-box mask. -/
private lemma word (w : Box P.s v) :
    FoldableTransport C b.enc (fun gj : Box P.s u × A.J => gj.1.val)
      (fun gj => gj.1.val * w.val) (wordLength P.s * letterFee) := by
  obtain ⟨F, h0, hend, steps, stable⟩ := boxTheorems.exists_word (s_min P) hu.large hv w
  rw [← hend]
  generalize wordLength P.s = k
  induction k with
  | zero =>
    simp only [h0, mul_one, Nat.cast_zero, zero_mul]
    exact .refl
  | succ k ih =>
    obtain ⟨i, t, ht, step⟩ := steps k
    rw [Nat.cast_succ, add_mul, one_mul]
    refine ih.trans ?_
    exact letter b hu A i t ht
      (fun g => g.val * F k) (fun g => g.val * F (k+1))
      (fun g => by rw [step, mul_assoc])
      (fun j => stable k i _ ((A.small j).trans hu.offsets))
      (fun j => stable (k+1) i _ ((A.small j).trans hu.offsets))

/-- Batch over all large masks and remove the small mask by matching. -/
private lemma step (hv' : Range P v) : Nonempty (Arc b u v (costBound P u ^ 2) 4) := by
  obtain ⟨A⟩ := exists_samplingPattern C hu.admissible
  refine ⟨{
    I := Box P.s v × Box P.s u × A.J
    card := by
      rw [Fintype.card_prod, Fintype.card_prod, pow_succ', pow_succ' _ 2]
      exact Nat.mul_le_mul (card_box C hv'.large hv'.upper)
        (Nat.mul_le_mul (card_box C hu.large hu.upper) A.card)
    left := Prod.fst ∘ Prod.snd
    right := Prod.fst
    even_left := EvenFibers.fst.comp EvenFibers.snd
    even_right := EvenFibers.fst
    ride := ?_ }⟩
  let mid (wgj : Box P.s v × Box P.s u × A.J) := wgj.2.1.val * wgj.1.val
  have follow : FoldableTransport C b.enc (fun wgj => wgj.2.1.val) mid (wordLength P.s * letterFee) :=
    .batch (word b hu A hv)
  have matchEnd : FoldableTransport C b.enc mid (fun wgj => wgj.1.val) boundary :=
    .batch_right (fun gj => .of_match (boxTheorems.match_mul (s_min P) hu.large hv gj.1))
  exact (follow.trans matchEnd).mono hu.budget

end Word

/-- Transport through any number of steps in the given range. At each step
the increase of the cost bound covers the cost of that step. -/
public theorem path (j : ℕ)
    (hr : Range P (level P.s (span P 387) j)) :
    Nonempty (Arc b (span P 387) (level P.s (span P 387) j)
      (costBound P (level P.s (span P 387) j)) (1 + 4*j)) := by
  induction j with
  | zero =>
    simp only [level, pow_zero, one_mul] at hr ⊢
    exact refl b hr
  | succ j ih =>
    have mono : Monotone (level P.s (span P 387)) := by
      intro i k le
      unfold level
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) le) (span_pos P _).le
    have hu : Range P (level P.s (span P 387) j) :=
      ⟨by simpa [level] using mono (Nat.zero_le j), (mono j.le_succ).trans hr.2⟩
    obtain ⟨A⟩ := ih hu
    obtain ⟨B⟩ := step b hu (level_succ ..) hr
    rw [Nat.mul_succ, ← add_assoc]
    exact compose b A B (by rw [level_succ]; exact hu.growth)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
