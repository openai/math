module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatOperations

/-!
# Constructing a good specialization with the subdivision and tensor tests for strips
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open scoped Ac

variable {R : Arith}

open Place

variable {v : R.Place}

theorem good_of_strips (s : Specialization v)
    (len : ∀ a b (A : R.Bundle) (X : A.Cut),
      v.len (s.sp a b A X).obj = width a b * R.rank X.obj)
    (push : ∀ a b (A B : R.Bundle) {X : A.Cut} {Y : B.Cut} (f : Mor A.obj B.obj),
      (A.map B f).push X ≤ Y → ((v.reduce a b).map f).push (s.sp a b A X) ≤ s.sp a b B Y)
    (inf : ∀ {a b c}, a ≤ b → b ≤ c → ∀ (A : R.Bundle) (X : A.Cut),
      s.strip a c A X ⊓ v.scalarLat A b = s.strip a b A X)
    (sup : ∀ {a b c}, a ≤ b → b ≤ c → ∀ (A : R.Bundle) (X : A.Cut),
      s.strip a c A X ⊔ v.scalarLat A b = s.strip b c A X)
    (tensor : ∀ b d h, 0 ≤ h → ∀ (A B : R.Bundle) (X : A.Cut) (Y : B.Cut),
      (s.strip (b - h) b A X).tensor (s.strip (d - h) d B Y) ≤
        s.strip (b + d - h) (b + d) (A.tensor B) (X.tensor Y)) :
    s.Good where
  len_sp' := len
  push_sp_le' := push
  pull_star' {a b c} hab hbc A X := by
    have t := congrArg (fun x => Lat.part x c) (inf hab hbc A X)
    rw [Lat.part_inf (s.strip_upper a c A X) (Lat.scalar_mono hbc),
      Lat.part_scalarLat hbc, ← Lat.trans_push_part hbc (s.strip_upper a b A X),
      part_strip, part_strip, ← Mor.push_pull] at t
    have e := congrArg (v.trans b c A.obj).pull t
    simpa only [(v.trans_monic hbc A.obj).pull_push] using e
  star_sup_range' {a b c} hab hbc A X := by
    have t := congrArg (fun x => Lat.part x c) (sup hab hbc A X)
    rwa [Lat.part_sup (s.strip_upper a c A X) (Lat.scalar_mono hbc),
      Lat.part_scalarLat hbc, part_strip, part_strip] at t
  star_tensor' b d h hh A B X Y i hi := by
    have lx := s.strip_upper (b - h) b A X
    have ly := s.strip_upper (d - h) d B Y
    have q := (Lat.part_le_part (Lat.tensor_upper lx ly)
      (s.strip_upper _ _ _ _)).mpr (tensor b d h hh A B X Y)
    rw [Lat.part_tensor lx ly i hi, part_strip, part_strip, part_strip] at q
    exact q

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
