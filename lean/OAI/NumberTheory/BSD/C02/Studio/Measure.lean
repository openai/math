module

public import OAI.NumberTheory.BSD.C02.Studio.View
import OAI.NumberTheory.BSD.C02.RowCalc

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Studio

variable {I : Type 1} {K Z : Type} [Field K] {a : Atmos I K} {cat : Catalog Z}
variable {P : Panel a cat} {N : Paint P}
variable {R S T : Rack cat} {A B C D E : Row I}


open Mat (inl inr fst snd)

/-! ### The test model -/

private def yon (a : Atmos I K) (C : Row I) : RowModel a where
  V B := Mat a B C
  map m := { toFun := (m * ·), map_zero' := Mat.mul_zero _, map_add' := Mat.mul_add m }
  one_map := Mat.one_mul
  mul_map := Mat.mul_assoc
  add_map := Mat.add_mul

/-- Model of witnesses from a chosen tensor. Precomposition by
`r` will emulate a quotient by the equation rows. -/
private def scope (x : P.T R C) (r : Mat a C C) : View P R where
  F := yon a C
  see {B} y := {
    carrier := {f | ∃ w : Mat a B C, P.post w x ≤ y ∧ w * r = f}
    zero_mem' := ⟨0, by rw [P.post_zero]; exact bot_le, Mat.zero_mul _⟩
    add_mem' := by
      rintro _ _ ⟨w,h,rfl⟩ ⟨w',h',rfl⟩
      exact ⟨w+w', (P.post_add w w' x).trans (sup_le h h'), Mat.add_mul ..⟩
    neg_mem' := by
      rintro _ ⟨w,h,rfl⟩
      exact ⟨-w, by rwa [P.post_neg], Mat.neg_mul ..⟩
  }
  respects := by
    rintro _ _ m _ _ h _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨m*w, by rw [P.post_mul]; exact (P.post_mono _ hw).trans h, Mat.mul_assoc ..⟩

namespace Sheet

public abbrev image (s : Sheet N R A) : P.T R (s.E + A) := P.post s.π s.x

private theorem witness (s t : Sheet N R A) (h : ∀ M, s.oval M ≤ t.oval M) :
    ∃ k : Mat a (t.E+A) s.E, P.post (k.copair (inr a t.E A)) s.image ≤ t.image := by
  obtain ⟨i,hi⟩ := s.onto
  let e := i * inl a s.E A
  let r := (1 : Mat a s.D s.D) - e * fst a s.E A * s.π
  have he : s.π * e = inl a s.E A := by rw [← Mat.mul_assoc, hi, Mat.one_mul]
  have hπ : s.π * r = inr a s.E A * (snd a s.E A * s.π) := by
    rw [Mat.mul_sub, Mat.mul_one, ← Mat.mul_assoc, ← Mat.mul_assoc, he]
    exact sub_eq_of_eq_add (by rowcalc)
  let M := scope s.x r
  have test : snd a s.E A * s.π ∈ s.oval M :=
    ⟨r, ⟨1, (P.post_one _).le, Mat.one_mul _⟩, hπ⟩
  obtain ⟨_,⟨w,hw,rfl⟩,hw'⟩ := h M test
  change t.π * (w*r) = inr a t.E A * (snd a s.E A * s.π) at hw'
  let k := t.π * w * e

  have hk : k.copair (inr a t.E A) * s.π = t.π * w := by
    rw [Mat.copair_eq, Mat.add_mul, Mat.mul_assoc (inr ..), ← hw']
    unfold r k
    rw [← Mat.mul_assoc t.π, Mat.mul_sub, Mat.mul_one]
    simp only [← Mat.mul_assoc, e, add_sub_cancel]
  refine ⟨k, ?_⟩
  rw [image, ← P.post_mul, hk, P.post_mul]
  exact P.post_mono _ hw

end Sheet

@[expose] public def mass (N : Paint P) (x : P.T R A) : ℝ := Row.wt a.U A * N.v x

variable [CharZero K] [a.Air] [N.Valid]

public theorem mass_act {x : P.T R A} (hx : N.Good x) (g : Change a A B) :
    mass N (P.act g x) = mass N x + Row.wt a.U A * N.delta R g := by
  rw [mass, N.v_act_delta _ hx, ← g.wt_eq, mul_add, mass]

/-- The heart of charge monotonicity. -/
private theorem compare (ha : Row.Match a.U E A) (hb : Row.Match a.U B A)
    {x : P.T R (E+A)} {y : P.T R (B+A)} (hx : N.Good x) (hy : N.Good y)
    (k : Mat a (B+A) E) (h : P.post (k.copair (inr a B A)) x ≤ y) :
    mass N x - mass N (P.post (fst a E A) x) ≤
      mass N y - mass N (P.post (fst a B A) y) := by
  let x₀ := P.post (fst a E A) x
  let g := (Change.lower k).symm.trans (Change.perm a (
    ((Row.Iso.refl E).sum (Row.sumComm B A)).trans (Row.sumAssoc E A B).symm))
  let z := P.act g (P.sum x₀ y)
  have gd : N.delta R g = 0 := by simp [g, N.delta_trans]
  have gh : Row.Match a.U E (B+A) := ha.trans hb.right
  have gj : Row.Match a.U (E+A) B := ha.right.symm.trans hb.symm
  have hxy := N.good_sum gh (N.good_fst ha hx) hy
  have hz : N.Good z := N.good_act _ hxy

  -- On first coordinates, z contains x.
  have hz₁ : P.post (inl a (E+A) B) x ≤ z := by
    rw [P.le_act, P.le_sum]
    simp only [Panel.act, ← P.post_mul]
    constructor
    · rw [show fst a E (B+A) * (g.symm.hom * _) = fst a E A by rowcalc]
    · rw [show snd a E (B+A) * (g.symm.hom * _) = k.copair (inr a B A) by rowcalc]
      exact h
  -- And its projection contains the projection of y.
  have hz₂ : P.post (fst a B A) y ≤ P.post (snd a (E+A) B) z := by
    unfold z
    rw [Panel.act, ← P.post_mul, P.post_sum,
      show snd a (E+A) B * g.hom * inr a E (B+A) = fst a B A by rowcalc]
    exact le_sup_right

  rw [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le]
  calc
    _ ≤ mass N x + mass N (P.post (snd a (E+A) B) z) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (N.v_mono (N.good_fst hb hy) (N.good_snd gj hz) hz₂) (Row.wt_pos ..).le)
    _ ≤ mass N z := N.face gj hx hz hz₁
    _ = mass N (P.sum x₀ y) := by rw [mass_act hxy, gd, mul_zero, add_zero]
    _ = _ := (N.v_sum gh (N.good_fst ha hx) hy).trans (add_comm ..)

public section

namespace Sheet

theorem good_image (s : Sheet N R A) : N.Good s.image :=
  s.onto.good (s.da.trans s.ea.right) (N.good_of_gen s.gen)

@[expose] def value (s : Sheet N R A) :=
  mass N s.image - mass N (P.post (fst a s.E A) s.image)

theorem value_le {s t : Sheet N R A} (h : Dot.mk s ≤ Dot.mk t) :
    s.value ≤ t.value := by
  rw [Dot.le_iff] at h
  simp only [Dot.eval_mk] at h
  obtain ⟨k,hk⟩ := s.witness t h
  exact compare s.ea t.ea s.good_image t.good_image k hk

end Sheet

namespace Dot

/-- `V₀` in total units (normalize by the row weight). -/
def value (x : Dot N R A) := x.exists_sheet.choose.value

theorem value_mk (s : Sheet N R A) : (mk s).value = s.value :=
  let h := (mk s).exists_sheet.choose_spec
  le_antisymm (Sheet.value_le h.ge) (Sheet.value_le h.le)

theorem value_mono : Monotone (value (N := N) (R := R) (A := A)) := by
  intro x y h
  obtain ⟨s,rfl⟩ := x.exists_sheet
  obtain ⟨t,rfl⟩ := y.exists_sheet
  rw [value_mk, value_mk]
  exact Sheet.value_le h

end Dot

end

end OAI.NumberTheory.BSD.C02.Studio
