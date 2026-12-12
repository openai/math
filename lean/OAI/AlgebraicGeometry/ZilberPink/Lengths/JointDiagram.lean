module

public import OAI.AlgebraicGeometry.ZilberPink.Lengths.Data
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.InputSlots
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.WireLabels

/-!
# Flattening a report to a period diagram

Including the seating lemma, respecting allowed bins.

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence

open PeriodBounds HodgeBounds DiagramBounds Grid Transport Arena
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped Alphabet

section
variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

/-- Change of input labels at a microscopic pattern. -/
def rearrange (e : X ≃+ Y) (p : DigitWindows.Pattern Y Z) : DigitWindows.Pattern X Z where
  L := p.L
  B := p.B
  R := p.R
  left := e.toEquiv.trans p.left
  right := p.right
  good_left := by
    refine ⟨?_, fun x y => ?_, fun x k => ?_⟩
    · change p.left (e 0) = _
      rw [map_zero,p.good_left.zero]
    · change (p.left (e (x+y))).1 = _
      rw [map_add,p.good_left.add]
      rfl
    · change (p.left (e (x + e.symm _))).2 = _
      rw [map_add,e.apply_symm_apply,p.good_left.translate]
      rfl
  good_right := p.good_right

lemma rearrange_eval (e : X ≃+ Y) (p : DigitWindows.Pattern Y Z) {A : Arena} (x : A X) :
    (rearrange e p).eval x = p.eval (run e.toEquiv x) := by
  unfold DigitWindows.Pattern.eval Arena.gradeK
  rw [← run_seq]
  rfl

end

open Groups

namespace HodgeEstimate

inductive Seat
  | first | low | high
  deriving DecidableEq

open Seat

instance : Fintype Seat where
  elems := {first, low, high}
  complete i := by cases i <;> simp

@[to_additive]
lemma prod_seat {G : Type*} [CommMonoid G] (f : Seat → G) :
    ∏ i, f i = f first * (f low * f high) := by
  have e : Finset.univ = ({first,low,high} : Finset Seat) := by
    ext i
    cases i <;> simp
  rw [e, Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]

section
variable {X : Seat → Type} [∀ i, AddCommGroup (X i)]

def sit : (∀ i, X i) ≃+ X first × (X low × X high) where
  toFun x := (x first, x low, x high)
  invFun y
    | first => y.1
    | low => y.2.1
    | high => y.2.2
  left_inv x := funext fun i => by cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

open BundleLabels in
lemma sit_run {A : Arena} (x : ∀ i, A (X i)) :
    run sit.toEquiv (packPi x) = x first ⊠ (x low ⊠ x high) := by
  apply label_injective
  rw [label_run,label_packPi,prod_seat,label_pack,label_pack]
  rfl

end

lemma displacement_anchor {A : Arena} {X : Type} [AddCommGroup X] [Alphabet X] (t : ℝ) :
    displacement id (A.anchor X t) (A.anchor X t) = 0 := by
  rw [displacement, ← A.anchor_prod, run_anchor, dist_self]

variable (n : FI) (r : Region) (L H Y Z : DigitWindows.PairedData)

abbrev Notes := n.α × Bool → Word r

abbrev Trio := Notes n r × (L.X × H.X)

def row : Seat → Type
  | first => Notes n r
  | low => L.X
  | high => H.X

instance : ∀ i, AddCommGroup (row n r L H i)
  | first => inferInstanceAs (AddCommGroup (Notes n r))
  | low => L.groupX
  | high => H.groupX

instance : ∀ i, Alphabet (row n r L H i)
  | first => inferInstanceAs (Alphabet (Notes n r))
  | low => L.alphaX
  | high => H.alphaX

def feed : (i : Seat) → Feed (JointEstimates n) PermutationBound (row n r L H i)
  | first => .seed () r () (.refl _)
  | low => .anchor false
  | high => .anchor true

def seats : Sources (JointEstimates n) PermutationBound where
  J := Seat
  X := row n r L H
  feed := feed n r L H

variable (p : DigitWindows.Pattern (Trio n r L H) Y.X) (q : DigitWindows.Pattern Y.X Z.X)

/-- The report as a diagram. -/
def stage : LengthDiagram n where
  β := 0
  Y := Y.X
  plate := ⟨seats n r L H, rearrange (sit (X := row n r L H)) p⟩
  Out := Z.X
  measure := q

variable {A : Arena} (T : ℝ) (s : BlockStates (JointEstimates n) PermutationBound A)

lemma first_emit :
    (feed n r L H first).emit T s = s () r () :=
  run_id _

lemma stage_sample :
    (stage n r L H Y Z p q).sample T s =
    p.eval (s () r () ⊠ (A.anchor L.X 0 ⊠ A.anchor H.X T)) := by
  change (rearrange (sit (X := row n r L H)) p).eval
    (packPi fun i => (feed n r L H i).emit T s) = _
  rw [rearrange_eval (sit (X := row n r L H)) p, sit_run, first_emit]
  rfl

lemma stage_self :
    let z := (stage n r L H Y Z p q).plate.src.emit T s
    displacement id z z = displacement id (s () r ()) (s () r ()) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  let x (i) := (feed n r L H i).emit T s
  change displacement (fun p i => id (p i)) (packPi x) (packPi x) ^ 2 = _
  rw [displacement_packPi_sq (fun _ => id),sum_seat]
  have h : displacement id (x low) (x low) = 0 :=
    displacement_anchor (X := L.X) 0
  have l : displacement id (x high) (x high) = 0 :=
    displacement_anchor (X := H.X) T
  have f : x first = s () r () := first_emit ..
  rw [h,l,f]
  simp
  rfl

def Slim (k : ℝ) (N : ℕ) (X : Type) [AddCommGroup X] [Alphabet X] : Prop :=
  width X ≤ N * Real.log k ∧ AddGroup.rank X ≤ N

open Seating Positioned

lemma reserved {k : ℝ} (one : 1 ≤ k) (N : ℕ) (three : 3 ≤ N)
    (sz : Slim k N (Notes n r)) (sl : Slim k N L.X) (sh : Slim k N H.X)
    (len : r.len ≤ N * Real.log k) :
    ∃ p' : TestPlan, p'.N = N ∧ p'.Fits r ∧
      Ready k (stage n r L H Y Z p q).plate p'.plan := by
  have slim : ∀ i, Slim k N (row n r L H i)
    | first => sz
    | low => sl
    | high => sh
  have fits : (seats n r L H).Fits N k := by
    refine ⟨⟨?_,fun i => (slim i).1, ?_⟩, fun i => (slim i).2⟩
    · change Nat.card Seat ≤ N
      rw [Nat.card_eq_fintype_card, show Fintype.card Seat = 3 from by decide]
      exact three
    · rintro (_|_|_)
      · exact len
      · trivial
      · trivial
  obtain ⟨p',fp,res,f,-,hit,miss⟩ :=
    positioned (fun _ => ()) one (seats n r L H) fits.toSmall
  refine ⟨⟨N,p'⟩,rfl, ?_,one,fits,fp,res⟩
  intro z
  change (p'.bin z).r = r ∨ (p'.bin z).r = _
  by_cases hz : Sum.inl z ∈ Set.range
      (fun j => place ((seats n r L H).feed j).color (f j))
  · obtain ⟨(_|_|_),e⟩ := hz
    · have ez : ((), f first) = z := Sum.inl.inj e
      subst z
      have h := hit first
      change p'.entry (.inl ((),f first)) = _ at h
      left
      unfold Plan.bin
      rw [h]
      rfl
    · cases e
    · cases e
  · right
    unfold Plan.bin
    rw [miss _ hz]
    rfl

end HodgeEstimate
end OAI.AlgebraicGeometry.ZilberPink.Lengths
