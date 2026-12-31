module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.OnCuts
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

/-!
# Moving cuts

Slots with varying width: any cuts transported by all radices have
affine degree as a function of width. We also bound both sub and quotient
rates from below.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape

open Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}

/-- A family of rational slot cuts moving equivariantly. -/
structure Moving (t : Tape P L) (B : Box L) (X : (w : ℝ) → (t.S B w).Cut) : Prop where
  rat (w) : (t.S B w).Rational (X w)
  rad {p u w} : p ∈ t.uses → u ≤ w →
    (t.radSG p B u w).pull (X w) = X u

namespace Moving

variable {B : Box L} {X : (w : ℝ) → (t.S B w).Cut}
variable (m : t.Moving B X) (ht : t.Valid)

abbrev sub (w) := (m.rat w).subbundle
abbrev quot (w) := (m.rat w).quotBundle

abbrev subRad (p : Nat.Primes) (u w) : Mor (m.sub u).obj (m.sub w).obj :=
  (m.rat u).subLift (m.rat w) (t.radS p B u w)

abbrev quotRad (p : Nat.Primes) (u w) : Mor (m.quot u).obj (m.quot w).obj :=
  (m.rat u).quotLift (m.rat w) (t.radS p B u w)

include ht
variable {p : Nat.Primes} {u w : ℝ}

lemma tailLE_sub (hp : p ∈ t.uses) (le : u ≤ w) :
    (P.place p).TailLE (m.subRad p u w) (t.radS p B u w) :=
  (m.rat u).tailLE_sub (m.rat w) _ (ht.sharp B hp le).generic (m.rad hp le)

lemma lower_sub (hp : p ∈ t.uses) (le : u ≤ w) :
    (P.place p).VanishesTo (m.subRad p u w) (B.lowerDepth p (w-u)) :=
  (m.rat u).vanishesTo_sub (m.rat w) (m.rad hp le).ge (ht.lower B hp le)

lemma tailLE_quot (hp : p ∈ t.uses) (le : u ≤ w) :
    (P.place p).TailLE (m.quotRad p u w) (t.radS p B u w) :=
  (m.rat u).tailLE_quot (m.rat w) _ (ht.sharp B hp le).generic (m.rad hp le)

lemma lower_quot (hp : p ∈ t.uses) (le : u ≤ w) :
    (P.place p).VanishesTo (m.quotRad p u w) (B.lowerDepth p (w-u)) :=
  (m.rat u).vanishesTo_quot (m.rat w) (m.rad hp le).ge (ht.lower B hp le)

/-- Width slope in quotient degrees. -/
def rate := (m.quot 1).deg - (m.quot 0).deg

lemma runs_quot : RunsAt (fun w => (m.quot w).deg) m.rate := by
  obtain ⟨p,hp,_⟩ := ht.exists_large 0
  obtain ⟨q,hq,ne⟩ := ht.exists_other p
  refine Place.runsAt_deg (ht.places.coprime hq hp ne) (fun w => (m.quot w).obj)
    (m.quotRad p) (m.quotRad q)
    (fun _ _ le => (m.tailLE_quot ht hp le).sharp (ht.sharp B hp le))
    (fun _ _ le => (m.tailLE_quot ht hq le).sharp (ht.sharp B hq le)) ?_
  intro a b s ab hs
  have ha : a ≤ a+s := by linarith
  have hb : b ≤ b+s := by linarith
  have le : a+s ≤ b+s := by linarith
  unfold quotRad
  rw [← (m.rat a).quotLift_seq _ _ (m.rad hp ha).ge (m.rad hq le).ge,
    ← (m.rat a).quotLift_seq _ _ (m.rad hq ab).ge (m.rad hp hb).ge,
    ht.radS_comm B hp hq ha ab (by ring)]

lemma runs_sub : RunsAt (fun w => (m.sub w).deg) (t.mult * B.moment - m.rate) := by
  have eq : (fun w => (m.sub w).deg) =
      (fun w => (t.S B w).deg - (m.quot w).deg) := by
    funext w
    rw [(m.rat w).deg_quot,(m.rat w).deg_sub,sub_sub_cancel]
  rw [eq]
  exact (ht.runsAt_deg B).sub (m.runs_quot ht)

private lemma rate_lower (B : Box L) (A : ℝ → R.Bundle) {k}
    (r : RunsAt (fun w => (A w).deg) k)
    (hp : p ∈ t.uses) (f : (w : ℝ) → Mor (A 0).obj (A w).obj)
    (iso : ∀ w, 0 ≤ w → (R.η.map (f w)).IsIso)
    (van : ∀ w, 0 ≤ w → (P.place p).VanishesTo (f w) (B.lowerDepth p (w-0))) :
    B.band.lower * (A 0).rank ≤ k := by
  rw [Bundle.rank_eq_rk]
  refine r.rate_lower (B.age * logPrime p * B.band.lower * R.rk (A 0).obj) ?_
  intro w hw
  have depth : 0 ≤ B.lowerDepth p (w-0) := mul_nonneg (le_max_right ..) B.band.lower_pos.le
  refine le_trans ?_ ((van w hw).loss_lower (iso w hw) depth)
  rw [ht.places.weight hp,one_mul,Box.lowerDepth,sub_zero]
  nlinarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left (w-B.age*logPrime p) 0)
      B.band.lower_pos.le) (R.rk_nonneg (A 0).obj)]

lemma rate_quot_lower : B.band.lower * (m.quot 0).rank ≤ m.rate := by
  obtain ⟨p,hp,_⟩ := ht.exists_large 0
  exact rate_lower ht _ _ (m.runs_quot ht) hp (m.quotRad p 0)
    (fun _ le => (m.tailLE_quot ht hp le).left)
    (fun _ le => m.lower_quot ht hp le)

lemma rate_sub_lower : B.band.lower * (m.sub 0).rank ≤ t.mult * B.moment - m.rate := by
  obtain ⟨p,hp,_⟩ := ht.exists_large 0
  exact rate_lower ht _ _ (m.runs_sub ht) hp (m.subRad p 0)
    (fun _ le => (m.tailLE_sub ht hp le).left)
    (fun _ le => m.lower_sub ht hp le)

end Moving
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} (hl : l.Valid) (ht : t.Valid)
variable {f g : Profile G} {B C : Box L} {w : ℝ}

/-- Slot quotient rate per multiplier. -/
def qrate (l : t.Label G) (B : Box L) (f : Profile G) : ℝ := l.qdeg B 1 f - l.qdeg B 0 f

namespace Regular

variable (r : l.Regular f)

/-- The slot quotient by the profile kernel. -/
abbrev quot (B w) := (r B w).quotBundle

include ht

lemma deg_quot (B w) : (r.quot B w).deg = t.mult * l.qdeg B w f := by
  rw [(r B w).deg_quot,qdeg,mul_div_cancel₀ _ ht.mult_pos.ne']

variable [LengthComplete R.G]
include hl

lemma rank_quot (B w) :
    (r.quot B w).rank = t.mult * (f ⊓ B.profile).mass := by
  rw [(r B w).rank_quot,← (hl.slot_laws ht B w).rank f,Sb.rk_top]
  rfl

include r

lemma moving (B) : t.Moving B (fun w => l.slotK B w f) where
  rat w := r B w
  rad hp le := hl.slot_rad_pull ht hp B le f

lemma rate (B) : (r.moving hl ht B).rate = t.mult * l.qrate B f := by
  rw [qrate,mul_sub, ← r.deg_quot ht, ← r.deg_quot ht]
  rfl

lemma runs_qrate (B) : RunsAt (fun w => l.qdeg B w f) (l.qrate B f) := by
  intro w
  apply mul_left_cancel₀ ht.mult_pos.ne'
  rw [mul_add,mul_left_comm _ w, ← r.rate hl ht, ← r.deg_quot ht, ← r.deg_quot ht]
  exact (r.moving hl ht B).runs_quot ht w

lemma qrate_lower (B : Box L) :
    B.band.lower * (f ⊓ B.profile).mass ≤ l.qrate B f := by
  apply le_of_mul_le_mul_left _ ht.mult_pos
  rw [mul_left_comm, ← r.rank_quot hl ht _ 0, ← r.rate hl ht]
  exact (r.moving hl ht B).rate_quot_lower ht

lemma qrate_sub_lower (B : Box L) :
    B.band.lower * (B.mass - (f ⊓ B.profile).mass) ≤ B.moment - l.qrate B f := by
  apply le_of_mul_le_mul_left _ ht.mult_pos
  rw [mul_sub t.mult,mul_left_comm,mul_sub,← ht.rankS B 0,← r.rank_quot hl ht _ 0,
    (r B 0).rank_quot, sub_sub_cancel, ← r.rate hl ht]
  exact (r.moving hl ht B).rate_sub_lower ht

end Regular
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
