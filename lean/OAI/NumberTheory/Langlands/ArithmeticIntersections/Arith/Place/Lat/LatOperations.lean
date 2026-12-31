module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormOperations
import Mathlib.Tactic.Ring

/-!
# Tensor products and direct sums of lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat

open scoped Ac

variable {R : Arith} {v : R.Place} {A B : R.Bundle}

theorem rank_bip (x : v.Lat A) (y : v.Lat B) :
    Ranked.rk (x.bip y) = Ranked.rk x + Ranked.rk y := by
  rw [rank_eq, rank_eq, rank_eq, form_bip, Form.deg_bip, ← Bundle.deg_form (A.bip B),
    ← Bundle.bip_form, Form.deg_bip, Bundle.deg_form, Bundle.deg_form]
  ring

theorem sup_bip (x x' : v.Lat A) (y y' : v.Lat B) :
    (x ⊔ x').bip (y ⊔ y') = x.bip y ⊔ x'.bip y' :=
  form_injective <| (Form.lub_bip (x.isLUB_form x') (y.isLUB_form y')).unique
    ((x.bip y).isLUB_form (x'.bip y'))

theorem bip_interval {x x' : v.Lat A} {y : v.Lat B} {z : v.Lat (A.bip B)}
    (h : x.bip y ≤ z) (k : z ≤ x'.bip y) : ∃ t : v.Lat A, z = t.bip y := by
  rw [← form_le_form, form_bip] at h k
  obtain ⟨T, ht⟩ := Form.bip_interval h k
  rw [ht, Form.bip_le_bip_iff] at h k
  obtain ⟨a, ha⟩ := x.exists_scalar_le
  obtain ⟨b, hb⟩ := x'.exists_le_scalar
  exact ⟨⟨T, a, b, (form_le_form.mpr ha).trans h.1, k.1.trans (form_le_form.mpr hb)⟩,
    form_injective ht⟩

theorem gap_shear (x y : v.Lat A) (z : v.Lat (A.bip A))
    (h : z.form = (x.bip y).form.reframe (bip.shear (aid _))) :
    gap z (x.bip y) = gap x y := by
  have u : z ⊔ x.bip y = x.bip (x ⊔ y) := by
    apply form_injective
    apply (z.isLUB_form (x.bip y)).unique
    rw [h]
    exact Form.lub_shear (x.isLUB_form y)
  rw [gap_eq, gap_eq, u, rank_bip, rank_bip, add_sub_add_left_eq_sub]

theorem tensor_mono {x x' : v.Lat A} {y y' : v.Lat B} (h : x ≤ x') (k : y ≤ y') :
    x.tensor y ≤ x'.tensor y' :=
  Form.tensor_mono h k

theorem scalar_tensor (a b : ℝ) :
    (v.scalarLat A a).tensor (v.scalarLat B b) = v.scalarLat (A.tensor B) (a + b) := by
  apply form_injective
  simp only [form_tensor, form_scalarLat, Form.shift_tensor_shift, Bundle.tensor_form]

theorem sup_tensor (x z : v.Lat A) (y : v.Lat B) :
    (x ⊔ z).tensor y = x.tensor y ⊔ z.tensor y :=
  form_injective <| (Form.lub_tensor (x.isLUB_form z) y.form).unique
    ((x.tensor y).isLUB_form (z.tensor y))

theorem tensor_sup (x : v.Lat A) (y z : v.Lat B) :
    x.tensor (y ⊔ z) = x.tensor y ⊔ x.tensor z :=
  form_injective <| (Form.tensor_lub (y.isLUB_form z) x.form).unique
    ((x.tensor y).isLUB_form (x.tensor z))

theorem rank_tensor (x : v.Lat A) (y : v.Lat B) :
    Ranked.rk (x.tensor y) = A.rank * Ranked.rk y + Ranked.rk x * B.rank := by
  rw [rank_eq, rank_eq, rank_eq, form_tensor, Form.deg_tensor, ← Bundle.deg_form (A.tensor B),
    ← Bundle.tensor_form, Form.deg_tensor, Bundle.deg_form, Bundle.deg_form,
    Bundle.rank, Bundle.rank]
  ring

variable {x : v.Lat A} {y : v.Lat B} {a b : ℝ}

theorem tensor_upper (h : x ≤ v.scalarLat A a) (k : y ≤ v.scalarLat B b) :
    x.tensor y ≤ v.scalarLat (A.tensor B) (a + b) :=
  (tensor_mono h k).trans_eq (scalar_tensor ..)

theorem shift_tensor_integral (v : R.Place) (a b : ℝ) (A B : R.Bundle) :
    ((A.shift v a).tensor (B.shift v b)).Integral ((A.tensor B).shift v (a + b)) (aid _) := by
  rw [← Bundle.integral_form]
  change Form.Integral (P := A.gen ⊗ₒ B.gen) (Q := A.gen ⊗ₒ B.gen) _ _ (aid _)
  rw [← Form.le_iff, ← Bundle.tensor_form, ← Bundle.shift_form, ← Bundle.shift_form,
    ← Bundle.shift_form, Form.shift_tensor_shift, Bundle.tensor_form]

theorem part_tensor (h : x ≤ v.scalarLat A a) (k : y ≤ v.scalarLat B b)
    (i : Mor ((v.shift a A.obj) ⊗ₒ (v.shift b B.obj)) (v.shift (a + b) (A.obj ⊗ₒ B.obj)))
    (hi : ((A.shift v a).tensor (B.shift v b)).map ((A.tensor B).shift v (a + b)) i = aid _) :
    (x.tensor y).part (a + b) = i.push ((x.part a).tensor (y.part b)) := by
  have h1 := le_scalarLat_iff.mp h
  have h2 := le_scalarLat_iff.mp k
  have q : x.form.tensor y.form ≤ ((A.shift v a).tensor (B.shift v b)).form := by
    rw [← Bundle.tensor_form]
    exact Form.tensor_mono h1 h2
  have p := ((A.shift v a).tensor (B.shift v b)).push_shadow q
    ((A.tensor B).shift v (a + b)) (.refl _) i hi
  rw [Bundle.shadow_tensor _ _ h1 h2, Form.reframe_refl] at p
  exact p.symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat
