module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalPlace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatBT

/-!
# Reversal on local lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects

open scoped Ac

variable {R : Arith} {S : Arith} {r : Reversal R S}
  {v : R.Place} {w : S.Place} (h : r.Reflects v w) {A B : R.Bundle}

include h

theorem near_form_iff {P : R.G} (L M : Form P) :
    w.Near (r.form L) (r.form M) ↔ v.Near L M := by
  constructor
  · rintro ⟨a, b, ha, hb⟩
    rw [← h.form_shift L (neg_add_cancel _), r.form_le_form] at ha hb
    exact ⟨_, _, hb, ha⟩
  · rintro ⟨a, b, ha, hb⟩
    refine ⟨-b, -a, ?_, ?_⟩
    · rw [← h.form_shift L (add_neg_cancel _), r.form_le_form]
      exact hb
    · rw [← h.form_shift L (add_neg_cancel _), r.form_le_form]
      exact ha

def lat (x : v.Lat A) : w.Lat (r.bundle A) :=
  ⟨r.form x.form, by rw [← r.form_form]; exact (h.near_form_iff _ _).mpr x.near⟩

open Place

@[simp] theorem form_lat (x : v.Lat A) : (h.lat x).form = r.form x.form := rfl

theorem lat_surjective : Function.Surjective (h.lat (A := A)) := by
  intro y
  obtain ⟨L, e⟩ := r.form_surjective (P := A.gen) y.form
  refine ⟨⟨L, ?_⟩, Lat.ext e⟩
  rw [← h.near_form_iff, e, form_form]
  exact y.near

theorem lat_le_lat {x y : v.Lat A} : h.lat x ≤ h.lat y ↔ y ≤ x :=
  show r.form x.form ≤ r.form y.form ↔ y.form ≤ x.form from r.form_le_form

theorem lat_injective : Function.Injective (h.lat (A := A)) :=
  fun _ _ e => le_antisymm ((h.lat_le_lat).mp e.ge) ((h.lat_le_lat).mp e.le)

def latEquiv (A : R.Bundle) : v.Lat A ≃o (w.Lat (r.bundle A))ᵒᵈ where
  toEquiv := Equiv.ofBijective h.lat ⟨h.lat_injective, h.lat_surjective⟩
  map_rel_iff' := h.lat_le_lat

@[simp] theorem lat_zero : h.lat (0 : v.Lat A) = 0 := Lat.ext (r.form_form A)

variable (x y : v.Lat A)

theorem lat_move {a b : ℝ} (e : a + b = 0) : h.lat (x.move a) = (h.lat x).move b :=
  Lat.ext (h.form_shift x.form e)

theorem lat_scalar {a b : ℝ} (e : a + b = 0) :
    h.lat (v.scalarLat A a) = w.scalarLat (r.bundle A) b := by
  rw [scalarLat, h.lat_move 0 e, lat_zero]
  rfl

@[simp] theorem lat_inf : h.lat (x ⊓ y) = h.lat x ⊔ h.lat y :=
  (h.latEquiv A).map_inf x y

@[simp] theorem lat_sup : h.lat (x ⊔ y) = h.lat x ⊓ h.lat y :=
  (h.latEquiv A).map_sup x y

theorem rk_lat : Ranked.rk (h.lat x) = - Ranked.rk x := by
  rw [Lat.rank_eq, form_lat, deg_form, deg_bundle, h.weight, Lat.rank_eq]
  ring

theorem lat_shift (a : ℝ) : h.lat (BT.shift x a) = BT.shift (h.lat x) (-a) :=
  h.lat_move x (add_neg_cancel _)

theorem gap_lat : gap (h.lat x) (h.lat y) = gap y x := by
  rw [gap_eq, ← lat_inf, rk_lat, rk_lat, gap, inf_comm]
  abel

theorem gap_lat_shift (a : ℝ) :
    gap (h.lat x) (BT.shift (h.lat y) a) = gap y (BT.shift x a) := by
  rw [gap_shift_right, ← h.lat_shift, gap_lat]

theorem sqGap_lat : sqGap (h.lat x) (h.lat y) = sqGap y x := by
  simp only [sqGap, gap_lat_shift]

theorem isometry_lat : Isometry (h.lat (A := A)) :=
  Isometry.of_dist_eq fun x y => by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [BTMetric.dist_sq, sqGap_lat, sqGap_lat, add_comm, ← BTMetric.dist_sq]

theorem form_symm_lat_lat :
    (h.symm.lat (h.lat x)).form = x.form.reframe (r.bounce A.gen) :=
  r.symm_form_form x.form

theorem form_lat_tensor (z : v.Lat B) :
    (h.lat (x.tensor z)).form =
      ((h.lat x).tensor (h.lat z)).form.reframe (r.mul A.gen B.gen) :=
  r.form_tensor x.form z.form

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects
