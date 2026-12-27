module
public import Mathlib.Order.ModularLattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Obj.Order


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro.Obj

variable {I : Type} {e : Macro I}
variable {X Y : I → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]

variable {x x' y y' z : e.Obj X} {u u' v : e.Obj Y}
variable {f : Wire X Y}

instance : Min (e.Obj X) := ⟨fun a b => (a.tensor b).out Wire.diff⟩
instance : Max (e.Obj X) := ⟨fun a b => (a.tensor b).ins Wire.diag⟩

lemma from_inf : (x ⊓ y).Arrow f u ↔ x.Arrow f u ∧ y.Arrow f u := by
  change ((x.tensor y).out Wire.diff).Arrow f u ↔ _
  rw [from_out e.ses_diag.surj, from_tensor]
  have h : (f.comp Wire.diff).comp Wire.inl = f := Wire.ext (by simp)
  have k : (f.comp Wire.diff).comp Wire.inr = -f := Wire.ext (by simp)
  rw [h, k, arrow_neg]

lemma to_sup : x.Arrow f (u ⊔ v) ↔ x.Arrow f u ∧ x.Arrow f v :=
  (to_ins e.ses_diag.inj).trans to_tensor

lemma leInf : x ≤ y ⊓ z ↔ x ≤ y ∧ x ≤ z :=
  from_inf (f := Wire.id X)

lemma supLe : x ⊔ y ≤ z ↔ x ≤ z ∧ y ≤ z :=
  to_sup (f := Wire.id X)

instance : Lattice (e.Obj X) where
  inf := min
  sup := max
  inf_le_left _ _ := (leInf.mp le_rfl).1
  inf_le_right _ _ := (leInf.mp le_rfl).2
  le_inf _ _ _ h k := leInf.mpr ⟨h,k⟩
  le_sup_left _ _ := (supLe.mp le_rfl).1
  le_sup_right _ _ := (supLe.mp le_rfl).2
  sup_le _ _ _ h k := supLe.mpr ⟨h,k⟩

lemma inf_def (x y : e.Obj X) : x ⊓ y = (x.tensor y).out Wire.diff := rfl

lemma sup_def (x y : e.Obj X) : x ⊔ y = (x.tensor y).ins Wire.diag := rfl

lemma valuation (x y : e.Obj X) :
    (x ⊔ y).len + (x ⊓ y).len = x.len + y.len := by
  rw [sup_def, inf_def, len_ses _ e.ses_diag, len_tensor]

lemma defect_inf_le (x y : e.Obj X) (f : Wire X Y) (u : e.Obj Y) :
    (x ⊓ y).defect f u ≤ x.defect f u + y.defect f u := by
  rw [inf_def, defect_out _ _ e.ses_diag.surj]
  have h : (f.comp Wire.diff).comp Wire.inl = f := Wire.ext (by simp)
  have k : (f.comp Wire.diff).comp Wire.inr = -f := Wire.ext (by simp)
  exact (defect_tensor ..).trans_eq (by rw [h, k, defect_neg])

lemma D_mono (h : x ≤ x') (k : y ≤ y') : x.D y' ≤ x'.D y := by
  dlinarith [D_triangle x x' y', D_triangle x' y y', D_eq_zero.mpr h, D_eq_zero.mpr k]

lemma D_len_inf (x y : e.Obj X) : x.D y = x.len - (x ⊓ y).len := by
  rw [← D_of_ge inf_le_left]
  apply le_antisymm (D_mono le_rfl inf_le_right)
  exact (defect_inf_le x y (Wire.id X) x).trans_eq (by
    rw [show x.defect (Wire.id X) x = 0 from id_arrow _, zero_add]; rfl)

lemma D_len_sup (x y : e.Obj X) : x.D y = (x ⊔ y).len - y.len := by
  dlinarith [D_len_inf x y, valuation x y]

instance : IsModularLattice (e.Obj X) where
  sup_inf_le_assoc_of_le {x} y {z} h := by
    have hl : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
      le_inf (sup_le_sup le_rfl inf_le_left) (sup_le h inf_le_right)
    apply le_of_eq
    symm
    refine eq_of_len hl ?_
    have a : (x ⊔ y) ⊔ z = y ⊔ z := by
      rw [sup_comm x, sup_assoc, sup_eq_right.mpr h]
    have b : x ⊓ (y ⊓ z) = x ⊓ y := by
      rw [inf_comm y, ← inf_assoc, inf_eq_left.mpr h]
    have c := valuation (x ⊔ y) z
    rw [a] at c
    have d := valuation x (y ⊓ z)
    rw [b] at d
    dlinarith [c, d, valuation x y, valuation y z]

lemma out_inf (x y : e.Obj X) (hf : e.Surj f) :
    (x ⊓ y).out f = x.out f ⊓ y.out f :=
  eq_of_forall_le_iff fun _ => by rw [le_out hf, le_inf_iff, le_out hf, le_out hf, from_inf]

lemma ins_sup (u v : e.Obj Y) (hf : e.Inj f) :
    (u ⊔ v).ins f = u.ins f ⊔ v.ins f :=
  eq_of_forall_ge_iff fun _ => by rw [ins_le hf, sup_le_iff, ins_le hf, ins_le hf, to_sup]

lemma tensor_inf (x y : e.Obj X) (u v : e.Obj Y) :
    (x ⊓ y).tensor (u ⊓ v) = x.tensor u ⊓ y.tensor v :=
  eq_of_forall_le_iff fun _ => by
    rw [le_inf_iff, ← arrow_id, from_tensor, from_inf, from_inf, and_and_and_comm]
    rw [← from_tensor, ← from_tensor, arrow_id, arrow_id]

lemma tensor_sup (x y : e.Obj X) (u v : e.Obj Y) :
    (x ⊔ y).tensor (u ⊔ v) = x.tensor u ⊔ y.tensor v :=
  eq_of_forall_ge_iff fun _ => by
    rw [sup_le_iff, ← arrow_id, to_tensor, to_sup, to_sup, and_and_and_comm]
    rw [← to_tensor, ← to_tensor, arrow_id, arrow_id]

lemma D_tensor (x y : e.Obj X) (u v : e.Obj Y) :
    (x.tensor u).D (y.tensor v) = x.D y + u.D v := by
  rw [D_len_inf, D_len_inf, D_len_inf, ← tensor_inf, len_tensor, len_tensor]
  abel

lemma inf_shift (x y : e.Obj X) (t : ℝ) :
    (x ⊓ y).shift t = x.shift t ⊓ y.shift t :=
  eq_of_forall_le_iff fun z => by
    obtain ⟨_,rfl⟩ := shift_surjective t z
    simp only [shift_le_shift, le_inf_iff]

lemma sup_shift (x y : e.Obj X) (t : ℝ) :
    (x ⊔ y).shift t = x.shift t ⊔ y.shift t :=
  eq_of_forall_ge_iff fun z => by
    obtain ⟨_,rfl⟩ := shift_surjective t z
    simp only [shift_le_shift, sup_le_iff]

lemma Caps.inf {a b : ℝ} (hx : x.Caps a b) (hy : y.Caps a b) :
    (x ⊓ y).Caps a b :=
  ⟨hx.le, le_inf hx.lo hy.lo, inf_le_left.trans hx.hi⟩

lemma Caps.sup {a b : ℝ} (hx : x.Caps a b) (hy : y.Caps a b) :
    (x ⊔ y).Caps a b :=
  ⟨hx.le, hx.lo.trans le_sup_left, sup_le hx.hi hy.hi⟩

/-! ## Squares

Pythagorean identities, via the nonexpansive comparator.
-/

lemma d2_compare (x y x' y' : e.Obj X) :
    (x ⊓ y).d2 (x' ⊓ y') + (x ⊔ y).d2 (x' ⊔ y') ≤ x.d2 x' + y.d2 y' := by
  rw [add_comm, ← d2_tensor x x']
  exact d2_ses _ _ e.ses_diag

lemma monge (h : x ≤ y) (k : x' ≤ y') :
    x.d2 x' + y.d2 y' ≤ x.d2 y' + y.d2 x' := by
  simpa [inf_eq_left.mpr h, sup_eq_right.mpr h, inf_eq_right.mpr k, sup_eq_left.mpr k]
    using d2_compare x y y' x'

lemma d2_chain (h : x ≤ y) (k : y ≤ z) : x.d2 y + y.d2 z ≤ x.d2 z := by
  simpa using monge h k

lemma d2_opposite (x y : e.Obj X) :
    (x ⊓ y).d2 x = y.d2 (x ⊔ y) := by
  apply le_antisymm
  · simpa using d2_compare x y x (x ⊔ y)
  · simpa using d2_compare (x ⊓ y) y x y

lemma d2_via_inf (x y : e.Obj X) :
    x.d2 y = (x ⊓ y).d2 x + (x ⊓ y).d2 y := by
  apply le_antisymm
  · simpa [d2_comm x (x ⊓ y), add_comm] using
      monge (show x ⊓ y ≤ x from inf_le_left) (show x ⊓ y ≤ y from inf_le_right)
  · rw [d2_opposite, d2_comm y, add_comm]
    simpa using d2_compare x y y y

lemma d2_via_sup (x y : e.Obj X) :
    x.d2 y = x.d2 (x ⊔ y) + y.d2 (x ⊔ y) := by
  rw [d2_via_inf x y, d2_opposite, inf_comm, d2_opposite, sup_comm y, add_comm]

lemma d2_diamond (x y : e.Obj X) :
    (x ⊓ y).d2 (x ⊔ y) = x.d2 y := by
  apply le_antisymm
  · have q := d2_quad (x ⊓ y) (x ⊔ y) x y
    rw [d2_comm (x ⊔ y) x, d2_comm (x ⊔ y) y] at q
    dlinarith [q, d2_via_inf x y, d2_via_sup x y]
  · rw [d2_via_inf x y, d2_opposite, add_comm]
    exact d2_chain inf_le_right le_sup_right

lemma d2_shift_right (x y : e.Obj X) (t : ℝ) :
    x.d2 (y.shift t) = x.d2 y + (2*t) • (y.len - x.len) + t^2 • e.span X := by
  rw [d2_comm, d2_shift_left, d2_comm y x]

@[simp] lemma d2_shift (x y : e.Obj X) (t : ℝ) :
    (x.shift t).d2 (y.shift t) = x.d2 y := by
  rw [d2_shift_left, d2_shift_right, len_shift]
  dlinarith

lemma d2_shift_self (x : e.Obj X) (t : ℝ) :
    x.d2 (x.shift t) = t^2 • e.span X := by simp [d2_shift_right]

lemma d2_bound_ord {t : ℝ} (h : x ≤ y) (k : y ≤ x.shift t) :
    x.d2 y ≤ t • (y.len - x.len) := by
  have m := d2_chain h k
  rw [d2_shift_self, d2_shift_right, d2_comm y] at m
  dlinarith [m]

variable {a b t : ℝ}

lemma Caps.gap (hx : x.Caps a b) (hy : y.Caps a b) : y ≤ x.shift (b-a) := by
  have h := (hx.shift (b-a)).lo
  rw [add_sub_cancel] at h
  exact hy.hi.trans h

lemma Caps.D_bound (hx : x.Caps a b) (hy : y.Caps a b) :
    x.D y + y.D x ≤ (b-a) • e.span X := by
  rw [D_len_sup x y, D_len_inf y x, inf_comm]
  dlinarith [(hx.sup hy).len_upper, (hx.inf hy).len_lower]

lemma Caps.d2_bound (hx : x.Caps a b) (hy : y.Caps a b) :
    x.d2 y ≤ (b-a) • (x.D y + y.D x) := by
  rw [← d2_diamond, D_len_sup x y, D_len_inf y x, inf_comm y, sub_add_sub_cancel]
  exact d2_bound_ord (inf_le_left.trans le_sup_left) ((hx.inf hy).gap (hx.sup hy))

lemma Caps.d2_bound_span (hx : x.Caps a b) (hy : y.Caps a b) :
    x.d2 y ≤ (b-a)^2 • e.span X := by
  rw [sq, ← smul_smul]
  exact (hx.d2_bound hy).trans
    (smul_le_smul_of_nonneg_left (hx.D_bound hy) (sub_nonneg.mpr hx.le))

lemma caps_pair (x y : e.Obj X) : ∃ a b, x.Caps a b ∧ y.Caps a b := by
  obtain ⟨a,b,h⟩ := x.exists_caps
  obtain ⟨c,d,k⟩ := y.exists_caps
  exact ⟨min a c,max b d,h.mono (min_le_left ..) (le_max_left ..),
    k.mono (min_le_right ..) (le_max_right ..)⟩

lemma D_small (x y : e.Obj X) (hs : (e.span X).Small) : (x.D y).Small := by
  rw [D_len_inf]
  exact (x.len_small hs).sub ((x ⊓ y).len_small hs)

lemma d2_small (x y : e.Obj X) (hs : (e.span X).Small) : (x.d2 y).Small := by
  obtain ⟨_,_,h,k⟩ := caps_pair x y
  exact (hs.smul _).of_nonneg_le (d2_nonneg ..) (h.d2_bound_span k)

/-- Ad (D8), shifted step bound (we drop the residual square). -/
lemma D_step (x y : e.Obj X) (t : ℝ) :
    (2*t) • x.D (y.shift t) ≤ x.d2 y := by
  let j := x ⊔ y.shift t
  have h := d2_compare x (y.shift t) y y
  rw [inf_idem, sup_idem, d2_comm (y.shift t), d2_shift_self] at h
  have k := d2_nonneg j (y.shift t)
  rw [d2_shift_right] at k
  rw [D_len_sup, len_shift]
  change (2*t) • (j.len - _) ≤ _
  change _ + j.d2 y ≤ _ at h
  dlinarith [h,k,d2_nonneg (x ⊓ y.shift t) y]

lemma le_shift_of_d2_zero (h : x.d2 y = 0) (ht : 0 < t) :
    x ≤ y.shift t := by
  rw [← D_eq_zero]
  by_contra hn
  have d : 0 < x.D (y.shift t) := lt_of_le_of_ne (D_nonneg ..) (Ne.symm hn)
  exact ((D_step x y t).trans_eq h).not_gt (smul_pos (by linarith) d)

lemma le_of_le_all_shift (hs : (e.span X).Small)
    (h : ∀ t : ℝ, 0 < t → x ≤ y.shift t) : x ≤ y := by
  rw [← D_eq_zero]
  apply le_antisymm _ (D_nonneg ..)
  apply Dim.le_of_eps_smul hs
  intro t ht
  rw [zero_add]
  refine (D_mono (h t ht) le_rfl).trans ?_
  rw [D_of_ge (y.le_shift ht.le), len_shift]
  simp

lemma eq_of_d2_zero (hs : (e.span X).Small) (h : x.d2 y = 0) : x = y :=
  le_antisymm (le_of_le_all_shift hs fun _ => le_shift_of_d2_zero h)
    (le_of_le_all_shift hs fun _ => le_shift_of_d2_zero ((d2_comm ..).trans h))

lemma d2_triangle' (x y z : e.Obj X) :
    x.d2 z ≤ (2:ℝ) • (x.d2 y + y.d2 z) := by
  dlinarith [d2_triangle x z y (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)]

lemma d2_zero_trans (h : x.d2 y = 0) (k : y.d2 z = 0) : x.d2 z = 0 := by
  dlinarith [d2_triangle' x y z, h, k, d2_nonneg x z]

lemma d2_inf_le (x y z : e.Obj X) : (x ⊓ z).d2 (y ⊓ z) ≤ x.d2 y := by
  have h := d2_compare x z y z
  rw [d2_self, add_zero] at h
  exact (le_add_of_nonneg_right (d2_nonneg ..)).trans h

lemma d2_sup_le (x y z : e.Obj X) : (x ⊔ z).d2 (y ⊔ z) ≤ x.d2 y := by
  have h := d2_compare x z y z
  rw [d2_self, add_zero] at h
  exact (le_add_of_nonneg_left (d2_nonneg ..)).trans h

/-- Squaring aside, the contraction inequalities for directed D follow
already from monotonicity and length conservation. -/
lemma D_compare (x y x' y' : e.Obj X) :
    (x ⊓ y).D (x' ⊓ y') + (x ⊔ y).D (x' ⊔ y') ≤ x.D x' + y.D y' := by
  have h : ((x ⊓ x') ⊔ (y ⊓ y')) ≤ (x ⊔ y) ⊓ (x' ⊔ y') :=
    le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right)
  simp only [D_len_inf]
  rw [inf_inf_inf_comm x y]
  dlinarith [len_mono h, valuation x y, valuation (x ⊓ x') (y ⊓ y')]

lemma D_inf_le (x y z : e.Obj X) : (x ⊓ z).D (y ⊓ z) ≤ x.D y := by
  dlinarith [D_compare x z y z, D_self z, D_nonneg (x ⊔ z) (y ⊔ z)]

lemma D_sup_le (x y z : e.Obj X) : (x ⊔ z).D (y ⊔ z) ≤ x.D y := by
  dlinarith [D_compare x z y z, D_self z, D_nonneg (x ⊓ z) (y ⊓ z)]

end BSD.Ad.Macro.Obj

end OAI.NumberTheory.BirchSwinnertonDyer
