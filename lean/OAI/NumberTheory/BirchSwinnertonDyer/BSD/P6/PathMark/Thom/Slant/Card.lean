module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant.Wind

/-!
# Critical-line tables
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant

open Plate Dia CategoryTheory

open scoped Classical

open Common

variable {m d : ℤ} (b : Beat m)
variable {R : Type} [CommRing R] {T D : Dia (VI R)} {c : footD R d ⟶ᵈ T}
variable (f : c.cone ⟶ᵈ D)

open Beat Crown

abbrev tip : f.cone.I := .inl (.inl ())

/-- Input for geometric critical-line reading, assembled from the
integral VI certificate. -/
structure Card (k r : ℕ) where
  rk : (r:ℤ)-m = k
  ed : d = 2*m-2
  rankT : ∀ i, (T.X i).rank = r
  degT : ∀ i, T.deg i ∈ Set.Icc 0 d
  slope : ∀ i, 2*(r:ℤ) ≤ D.deg i + 2*(D.X i).rank
  height : ∀ i, D.deg i < 2*m
  crit : b.X → D.I
  inj : Function.Injective crit
  spans : ∀ i, 2*(r:ℤ) = D.deg i + 2*(D.X i).rank → ∃ x, crit x = i
  deg : ∀ x, D.deg (crit x) = 2 * low b x
  rank : ∀ x, ((D.X (crit x)).rank:ℤ) = (r:ℤ) - low b x
  t : Tip D
  M : ℤ
  nz : M ≠ 0
  L : ∀ y, Shift f.cone D (b.wt y)
  score : ∀ x y z, b.wt x = b.wt y + low b z →
    Crown.coeff (L y) (badge b crit x) (crit z) =
      (M:ℚ) ^ (b.wt y).toNat * sign b x * Beat.head b x y z

namespace Card

variable {b f} {k r : ℕ} (s : Card b f k r)
local notation "A" => f.cone

abbrev label (x : b.X) := (badge b s.crit x : (A).I)
abbrev dee (x : b.X) := (s.M:ℚ) ^ (b.wt x).toNat
abbrev fee (x : b.X) := s.dee x * sign b x
abbrev bill : ℤ := s.M ^ m.toNat

lemma star : s.crit b.star = s.t.cell :=
  s.t.unique _ (by rw [s.deg,low,_root_.ite_eq_left rfl,mul_zero])

lemma label_star : s.label b.star = tip f := _root_.ite_eq_left rfl

lemma label_of {x} (h : x ≠ b.star) : s.label x = .inr (s.crit x) := _root_.ite_eq_right h

include s in
lemma nearTip : (A).deg (tip f) = 2*m := by
  change ((0+d)+1)+1 = _
  rw [s.ed]; omega

include s in
lemma highTip (i : (A).I) (h : 2*m ≤ (A).deg i) : i = tip f := by
  rcases i with ((_ | i) | i)
  · rfl
  · change _ ≤ T.deg i + 1 at h
    have := s.ed; have := (s.degT i).2
    omega
  · exact ((s.height i).not_ge h).elim

lemma fee_ne (x) : s.fee x ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero _ (by exact_mod_cast s.nz))
  unfold sign; split <;> norm_num

lemma dg (x) : (A).deg (s.label x) = 2 * b.wt x := by
  by_cases e : x = b.star
  · rw [e,s.label_star,b.top,s.nearTip]
  rw [s.label_of e]
  exact (s.deg x).trans (by rw [low,_root_.ite_eq_right e])

lemma litD (x) : Bright r k (D.X (s.crit x)) (low b x) := by
  have := s.rank x; constructor <;> omega

lemma lit (x) : Bright r k ((A).X (s.label x)) (b.wt x) := by
  by_cases e : x = b.star
  · rw [e,s.label_star,b.top]
    unfold Bright
    rw [s.rk,show ((A).X (tip f)).rank = 0 from rfl]
    omega
  rw [s.label_of e]
  change Bright r k (D.X (s.crit x)) _
  simpa [low,e] using s.litD x

include s in
lemma slopeA (i : (A).I) (hne : i ≠ tip f) :
    2*(r:ℤ) ≤ (A).deg i + 2*((A).X i).rank := by
  rcases i with ((_ | i) | i)
  · exact (hne rfl).elim
  · change _ ≤ T.deg i + 1 + 2*(T.X i).rank
    rw [s.rankT]
    have := (s.degT i).1; omega
  · exact s.slope i

lemma costar (x y) (e : b.wt x = b.wt y) :
    Crown.coeff (s.L y) (s.label x) (s.crit b.star) =
      if x = y then s.fee x else 0 := by
  rw [s.score _ _ _ (by rw [low,_root_.ite_eq_left rfl,e,add_zero]),Beat.head,_root_.ite_eq_left rfl]
  simp [fee,dee,e]

lemma cost (x y z) (hz : z ≠ b.star) (e : b.wt x = b.wt y + b.wt z) :
    Crown.coeff (s.L y) (s.label x) (s.crit z) * s.dee z = b.q x y z * s.fee x := by
  rw [s.score _ _ _ (by rw [low,_root_.ite_eq_right hz,e]),Beat.head,_root_.ite_eq_right hz]
  unfold fee dee
  rw [e,Int.toNat_add (b.pos y).le (b.pos z).le,pow_add]
  ring

include s in
lemma lowA : Floor (A) 0 := by
  rintro ((i|i)|i)
  · rw [show (Sum.inl (Sum.inl i)) = tip f from rfl,s.nearTip]
    have := b.top; have := b.pos b.star; omega
  · exact add_nonneg (s.degT i).1 zero_le_one
  · exact s.t.pos i

end Card
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant
