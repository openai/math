module

public import OAI.AlgebraicGeometry.Langlands.Betti.Exterior

/-!
Splitting of the exterior derivative and compatibility with bidegrees.
The component raising p is denoted dp, the one raising q is dq.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open scoped ContDiff

variable {n : ℕ}

namespace Cot

def hol : Cot n →ₗ[ℂ] Cot n :=
  iso.toLinearMap ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ iso.symm.toLinearMap

def anti : Cot n →ₗ[ℂ] Cot n :=
  iso.toLinearMap ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ iso.symm.toLinearMap

lemma hol_apply (u : Cot n) :
    hol u = iso ((iso.symm u).1, 0) := rfl

lemma anti_apply (u : Cot n) :
    anti u = iso (0, (iso.symm u).2) := rfl

lemma hol_add_anti (u : Cot n) : hol u + anti u = u := by
  rw [hol_apply, anti_apply, ← map_add]
  simp

lemma hol_z (i : Fin n) : hol (z i) = z i := by
  rw [← iso_z, hol_apply, LinearEquiv.symm_apply_apply]

lemma hol_complex (u : V n →L[ℂ] ℂ) :
    hol (u.restrictScalars ℝ) = u.restrictScalars ℝ := by
  simp only [of_complexLinear, map_sum, map_smul, hol_z]

lemma anti_complex (u : V n →L[ℂ] ℂ) :
    anti (u.restrictScalars ℝ) = 0 := by
  have h := hol_add_anti (u.restrictScalars ℝ)
  rwa [hol_complex, add_eq_left] at h

end Cot

namespace Blade

lemma paint_add (f g : ℕ → ℕ → ℂ) (a : Blade n) :
    paint (fun p q => f p q + g p q) a = paint f a + paint g a :=
  ext fun _ => by rw [coeff_paint, map_add, coeff_paint, coeff_paint, add_mul]

lemma paint_hol_mul (f : ℕ → ℕ → ℂ) (u : Cot n) (a) :
    paint f (cov (Cot.hol u) * a) =
      cov (Cot.hol u) * paint (fun p q => f (p+1) q) a := by
  rw [Cot.hol_apply, cov_iso]
  simp [Finset.sum_mul, paint_dz_mul]

lemma paint_anti_mul (f : ℕ → ℕ → ℂ) (u : Cot n) (a) :
    paint f (cov (Cot.anti u) * a) =
      cov (Cot.anti u) * paint (fun p q => f p (q+1)) a := by
  rw [Cot.anti_apply, cov_iso]
  simp [Finset.sum_mul, paint_db_mul]

variable {a : V n → Blade n} {x : V n}

lemma δ_split (a : V n → Blade n) (x) :
    δ .id a x = δ Cot.hol a x + δ Cot.anti a x := by
  simp only [δ, ← Finset.sum_add_distrib, ← add_mul, ← map_add,
    Cot.hol_add_anti, LinearMap.id_apply]

lemma pd_paint (f : ℕ → ℕ → ℂ) (v : V n) (ha : ContDiffAt ℝ ∞ a x) :
    pd v (fun y => paint f (a y)) x = paint f (pd v a x) :=
  pd_lin v ((paint f).restrictScalars ℝ) ha

lemma paint_δ_hol (f : ℕ → ℕ → ℂ) (ha : ContDiffAt ℝ ∞ a x) :
    paint f (δ Cot.hol a x) =
      δ Cot.hol (fun y => paint (fun p q => f (p+1) q) (a y)) x := by
  simp only [δ, map_sum, paint_hol_mul, pd_paint _ _ ha]

lemma paint_δ_anti (f : ℕ → ℕ → ℂ) (ha : ContDiffAt ℝ ∞ a x) :
    paint f (δ Cot.anti a x) =
      δ Cot.anti (fun y => paint (fun p q => f p (q+1)) (a y)) x := by
  simp only [δ, map_sum, paint_anti_mul, pd_paint _ _ ha]

lemma paint_p_δ (ha : ContDiffAt ℝ ∞ a x) :
    paint (fun p _ => p) (δ .id a x) -
      δ .id (fun y => paint (fun p _ => p) (a y)) x =
      δ Cot.hol a x := by
  rw [δ_split, map_add, paint_δ_hol _ ha, paint_δ_anti _ ha, δ_split,
    add_sub_add_right_eq_sub]
  simp only [Nat.cast_add, Nat.cast_one, paint_add, paint_const, one_smul]
  rw [δ_add _ (cdLinC _ ha) ha, add_sub_cancel_left]

end Blade

namespace Form
variable {X : Type} [TopologicalSpace X] [PlotSpace X]

/-- Holomorphic component of the exterior derivative. -/
@[no_expose] def dp : Form X →ₗ[ℂ] Form X :=
  paint (fun p _ => p) ∘ₗ d - d ∘ₗ paint (fun p _ => p)

/-- Antiholomorphic component of the exterior derivative. -/
@[no_expose] def dq : Form X →ₗ[ℂ] Form X := d - dp

lemma dp_apply (a : Form X) :
    dp a = paint (fun p _ => p) (d a) - d (paint (fun p _ => p) a) := by rfl

lemma dq_apply (a : Form X) : dq a = d a - dp a := by rfl

lemma d_split (a : Form X) : d a = dp a + dq a := by rw [dq_apply]; abel

variable {p : V n → X} {z : V n}

lemma ev_paint' (f : ℕ → ℕ → ℂ) (a : Form X) (p : V n → X) :
    (paint f a).ev p = fun y => Blade.paint f (a.ev p y) :=
  funext (ev_paint f a p)

lemma ev_dp (a : Form X) (hp : Plot p z) :
    (dp a).ev p z = Blade.δ Cot.hol (a.ev p) z := by
  rw [dp_apply, ev_sub, ev_paint, ev_d _ hp, ev_d _ hp, ev_paint', Blade.paint_p_δ (a.cd hp)]

lemma ev_dq (a : Form X) (hp : Plot p z) :
    (dq a).ev p z = Blade.δ Cot.anti (a.ev p) z := by
  rw [dq_apply, ev_sub, ev_d _ hp, ev_dp _ hp, Blade.δ_split, add_sub_cancel_left]

lemma paint_dp (f : ℕ → ℕ → ℂ) (a : Form X) :
    paint f (dp a) = dp (paint (fun p q => f (p+1) q) a) :=
  ext fun _ _ _ hp => by
    rw [ev_paint, ev_dp _ hp, ev_dp _ hp, ev_paint', Blade.paint_δ_hol f (a.cd hp)]

lemma paint_dq (f : ℕ → ℕ → ℂ) (a : Form X) :
    paint f (dq a) = dq (paint (fun p q => f p (q+1)) a) :=
  ext fun _ _ _ hp => by
    rw [ev_paint, ev_dq _ hp, ev_dq _ hp, ev_paint', Blade.paint_δ_anti f (a.cd hp)]

lemma paint_total_d (f : ℕ → ℂ) (a : Form X) :
    paint (fun p q => f (p+q)) (d a) = d (paint (fun p q => f (p+q+1)) a) := by
  rw [d_split, map_add, paint_dp, paint_dq, d_split]
  simp only [Nat.add_right_comm _ 1, ← Nat.add_assoc]

lemma paint_add (f g : ℕ → ℕ → ℂ) (a : Form X) :
    paint (fun p q => f p q + g p q) a = paint f a + paint g a :=
  ext fun _ _ _ _ => by rw [ev_add, ev_paint, ev_paint, ev_paint, Blade.paint_add]

lemma paint_const (r : ℂ) (a : Form X) :
    paint (fun _ _ => r) a = r • a :=
  ext fun _ _ _ _ => by rw [ev_paint, Blade.paint_const, ev_smul]

lemma dq_comm (a : Form X) :
    dq a = paint (fun _ q => q) (d a) - d (paint (fun _ q => q) a) := by
  rw [d_split, map_add, paint_dp, paint_dq, d_split]
  simp only [Nat.cast_add, Nat.cast_one, paint_add, paint_const, one_smul, map_add]
  abel

lemma dp_cc (a : Form X) : dp (cc a) = cc (dq a) := by
  rw [dp_apply, d_cc, paint_cc, paint_cc, d_cc, dq_comm, map_sub]
  simp

lemma dq_cc (a : Form X) : dq (cc a) = cc (dp a) := by
  rw [← cc_cc (dq _), ← dp_cc, cc_cc]

lemma dp_mul (a b : Form X) :
    dp (a*b) = dp a * b + flip a * dp b :=
  ext fun _ _ _ hp => by
    rw [ev_dp _ hp, ev_add, ev_mul, ev_mul, ev_flip, ev_dp _ hp, ev_dp _ hp]
    exact Blade.δ_mul _ (a.cd hp) (b.cd hp)

lemma dq_mul (a b : Form X) :
    dq (a*b) = dq a * b + flip a * dq b :=
  ext fun _ _ _ hp => by
    rw [ev_dq _ hp, ev_add, ev_mul, ev_mul, ev_flip, ev_dq _ hp, ev_dq _ hp]
    exact Blade.δ_mul _ (a.cd hp) (b.cd hp)

@[simp] lemma dp_dp (a : Form X) : dp (dp a) = 0 :=
  ext fun _ _ _ hp => by
    rw [ev_dp _ hp, Blade.δ_congr _ (hp.eventually.mono fun _ => ev_dp a),
      Blade.δ_δ _ (a.cd hp), ev_zero]

@[simp] lemma dq_dq (a : Form X) : dq (dq a) = 0 := by
  rw [← cc_cc (dq _), ← dp_cc, ← dp_cc, dp_dp, map_zero]

lemma dp_dq (a : Form X) : dp (dq a) = -dq (dp a) := by
  rw [eq_neg_iff_add_eq_zero]
  have h := d_d a
  rwa [d_split, d_split, map_add, map_add, dp_dp, dq_dq, zero_add, add_zero] at h

variable {P Q : ℕ → ℕ → Prop} {a : Form X}

lemma dp_mem_band (ha : a ∈ band X P) (h : ∀ ⦃p q⦄, P p q → Q (p+1) q) :
    dp a ∈ band X Q := by
  rw [mem_band']
  intro f hf
  rw [paint_dp, mem_band'.mp ha, map_zero]
  exact fun _ _ hp => hf (h hp)

lemma dq_mem_band (ha : a ∈ band X P) (h : ∀ ⦃p q⦄, P p q → Q p (q+1)) :
    dq a ∈ band X Q := by
  rw [mem_band']
  intro f hf
  rw [paint_dq, mem_band'.mp ha, map_zero]
  exact fun _ _ hp => hf (h hp)

lemma d_mem_band (ha : a ∈ band X P)
    (h : ∀ ⦃p q⦄, P p q → Q (p+1) q ∧ Q p (q+1)) :
    d a ∈ band X Q := by
  rw [d_split]
  exact (band X Q).add_mem
    (dp_mem_band ha (fun _ _ hp => (h hp).1))
    (dq_mem_band ha (fun _ _ hp => (h hp).2))

lemma d_mem_grade {k} (ha : a ∈ grade X k) :
    d a ∈ grade X (k+1) :=
  d_mem_band ha (by intros; omega)

lemma d_mem_fil {k} (ha : a ∈ fil X k) :
    d a ∈ fil X k :=
  d_mem_band ha (fun _ _ h => ⟨Nat.le_succ_of_le h, h⟩)

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
