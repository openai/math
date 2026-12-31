module

public import OAI.AlgebraicGeometry.Langlands.Betti.Blade.Bands
public import OAI.AlgebraicGeometry.Langlands.Betti.Agreement

/-!
More calculus with gradings. Total degree projectors.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace Form
variable {X : Type} [TopologicalSpace X] [PlotSpace X]
  {a b : Form X} {P Q R : ℕ → ℕ → Prop} {k l : ℕ}

lemma band_univ (a : Form X) : a ∈ band X (fun _ _ => True) :=
  fun _ _ _ _ => Blade.band_univ _

lemma band_and (ha : a ∈ band X P) (hb : a ∈ band X Q)
    (h : ∀ ⦃p q⦄, P p q → Q p q → R p q) :
    a ∈ band X R := by
  intro _ _ _ hp w hw
  by_cases hw' : P w.p w.q
  · exact hb hp w (mt (h hw') hw)
  · exact ha hp w hw'

lemma band_eq_zero (ha : a ∈ band X P) (h : ∀ ⦃p q⦄, ¬ P p q) :
    a = 0 :=
  ext fun _ _ _ hp => Blade.ext fun w => (ha hp w (@h _ _)).trans (map_zero _).symm

lemma paint_mem_band {f : ℕ → ℕ → ℂ} (ha : a ∈ band X P)
    (h : ∀ ⦃p q⦄, P p q → f p q ≠ 0 → Q p q) :
    paint f a ∈ band X Q := by
  intro _ _ _ hp
  rw [ev_paint]
  exact Blade.paint_mem_band (ha hp) h

lemma paint_congr {f g : ℕ → ℕ → ℂ} (ha : a ∈ band X P)
    (h : ∀ ⦃p q⦄, P p q → f p q = g p q) :
    paint f a = paint g a :=
  ext fun _ _ _ hp => by
    rw [ev_paint, ev_paint]; exact Blade.paint_congr (ha hp) h

lemma paint_mul {f g r : ℕ → ℕ → ℂ} (ha : a ∈ band X P) (hb : b ∈ band X Q)
    (h : ∀ ⦃p q p' q'⦄, P p q → Q p' q' → r (p+p') (q+q') = f p q * g p' q') :
    paint r (a*b) = paint f a * paint g b :=
  ext fun _ _ _ hp => by
    rw [ev_paint, ev_mul, ev_mul, ev_paint, ev_paint]
    exact Blade.paint_mul (ha hp) (hb hp) h

lemma paint_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℕ → ℂ) (a : Form X) :
    paint (fun p q => ∑ i ∈ s, f i p q) a = ∑ i ∈ s, paint (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [paint_const]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, paint_add, ih]

lemma paint_smul (r : ℂ) (f : ℕ → ℕ → ℂ) (a : Form X) :
    paint (fun p q => r * f p q) a = r • paint f a := by
  rw [← paint_const, paint_paint]

lemma comm_of_even (ha : flip a = a) (b : Form X) :
    a*b = b*a :=
  ext fun _ _ _ _ => by
    rw [ev_mul, ev_mul]
    exact Blade.comm_of_even (by rw [← ev_flip, ha]) _

lemma comm_of_odd (ha : flip a = -a) (b : Form X) :
    a*b = flip b * a :=
  ext fun _ _ _ _ => by
    rw [ev_mul, ev_mul, ev_flip]
    exact Blade.comm_of_odd (by rw [← ev_flip, ha]; rfl) _

lemma pow_mem_grade (ha : a ∈ grade X k) (l : ℕ) :
    a^l ∈ grade X (k*l) := by
  induction l with
  | zero => simpa using (one_mem_grade (X := X))
  | succ l ih =>
    rw [pow_succ, Nat.mul_succ]
    exact mul_mem_grade ih ha

lemma pow_mem_fil (ha : a ∈ fil X k) (l : ℕ) :
    a^l ∈ fil X (k*l) := by
  induction l with
  | zero => rw [Nat.mul_zero]; exact mem_fil_zero _
  | succ l ih =>
    rw [pow_succ, Nat.mul_succ]
    exact mul_mem_fil ih ha

lemma d_flip (a : Form X) : d (flip a) = -flip (d a) := by
  unfold flip
  rw [paint_total_d (fun k => (-1)^k)]
  simp only [pow_succ', paint_smul, neg_one_smul, map_neg, neg_neg]

lemma d_mul_zero (ha : d a = 0) (hb : d b = 0) : d (a*b) = 0 := by
  rw [d_mul, ha, hb, mul_zero, zero_mul, zero_add]

lemma d_pow_zero (ha : d a = 0) (k : ℕ) : d (a^k) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact d_mul_zero ih ha

/-! ### Total degree -/

/-- Project to total degree k. -/
def proj (k : ℕ) : Form X →ₗ[ℂ] Form X :=
  paint fun p q => if p+q=k then 1 else 0

lemma proj_mem_grade (k) (a : Form X) : proj k a ∈ grade X k :=
  paint_mem_band (band_univ a) (fun _ _ _ => by simp)

lemma proj_eq (ha : a ∈ grade X k) : proj k a = a := by
  rw [proj, paint_eq_of_mem_band (r := 1) ha (fun _ _ h => ite_eq_left h), one_smul]

lemma proj_eq_zero (ha : a ∈ grade X k) (h : k ≠ l) : proj l a = 0 :=
  mem_band'.mp ha _ (fun _ _ e => ite_eq_right (e ▸ h))

lemma proj_mem_fil (ha : a ∈ fil X k) (l) : proj l a ∈ fil X k :=
  paint_mem_band ha (fun _ _ h _ => h)

lemma proj_cc (k) (a : Form X) : proj k (cc a) = cc (proj k a) := by
  rw [proj, paint_cc]
  simp only [apply_ite (starRingEnd ℂ), map_one, map_zero, Nat.add_comm]

lemma pull_proj {Y : Type} [TopologicalSpace Y] [PlotSpace Y]
    {f : X → Y} (hf : Holo f) (k) (a : Form Y) :
    pull hf (proj k a) = proj k (pull hf a) :=
  pull_paint ..

lemma proj_d (k) (a : Form X) : proj (k+1) (d a) = d (proj k a) := by
  simpa [proj] using paint_total_d (fun l => if l=k+1 then 1 else 0) a

lemma proj_zero_d (a : Form X) : proj 0 (d a) = 0 := by
  simpa [proj, paint_const] using paint_total_d (fun l => if l=0 then 1 else 0) a

lemma proj_d_zero (ha : d a = 0) (k) : d (proj k a) = 0 := by
  rw [← proj_d, ha, map_zero]

lemma paint_total_mul_left (f : ℕ → ℂ) (ha : a ∈ grade X k) (b : Form X) :
    paint (fun p q => f (p+q)) (a*b) =
      a * paint (fun p q => f (k+(p+q))) b := by
  rw [paint_mul (f := fun _ _ => 1) (g := fun p q => f (k+(p+q))) ha (band_univ b),
    paint_const, one_smul]
  intro _ _ _ _ h _
  rw [add_add_add_comm, h, one_mul]

lemma paint_total_mul_right (f : ℕ → ℂ) (a : Form X) (hb : b ∈ grade X k) :
    paint (fun p q => f (p+q)) (a*b) =
      paint (fun p q => f (p+q+k)) a * b := by
  rw [paint_mul (f := fun p q => f (p+q+k)) (g := fun _ _ => 1) (band_univ a) hb,
    paint_const, one_smul]
  intro _ _ _ _ _ h
  rw [add_add_add_comm, h, mul_one]

lemma proj_mul_left (ha : a ∈ grade X k) (b : Form X) (l) :
    proj (k+l) (a*b) = a * proj l b := by
  simpa [proj] using paint_total_mul_left (fun m => if m=k+l then 1 else 0) ha b

lemma proj_mul_right (a : Form X) (hb : b ∈ grade X l) (k) :
    proj (k+l) (a*b) = proj k a * b := by
  simpa [proj] using paint_total_mul_right (fun m => if m=k+l then 1 else 0) a hb

lemma proj_ext (h : ∀ k, proj k a = proj k b) : a = b := by
  apply ext
  intro n p z _
  apply Blade.ext
  intro w
  have e := congrArg (fun c : Form X => Blade.coeff w (c.ev p z)) (h (w.p+w.q))
  simpa [proj, Blade.coeff_paint] using e

lemma fil_grade_eq_zero (hg : a ∈ grade X k) (hf : a ∈ fil X l) (h : k < l) :
    a = 0 := by
  have : a ∈ band X (fun _ _ => False) := band_and hg hf (by intros; omega)
  exact band_eq_zero this (by simp)

/-! ### Finite (bounded) dimension -/

lemma mem_band_of_patch {n : ℕ} [PureDim X n]
    (h : ∀ (e : Patch X n), ∀ z ∈ e.source, a.ev e z ∈ Blade.band n P) :
    a ∈ band X P := by
  intro _ p z hp
  obtain ⟨e, hx⟩ := PureDim.patch (n := n) (p z)
  rw [a.patch hp hx,
    ((e.holoAt_symm hx).plot hp).analyticAt.differentiableAt.fderiv_restrictScalars ℝ]
  exact Blade.pull_mem_band (h e _ (e.map_target hx)) _

variable (n : ℕ) [PureDim X n]

lemma ext_patch (h : ∀ (e : Patch X n), ∀ z ∈ e.source, a.ev e z = b.ev e z) :
    a = b := by
  apply eq_of_agree
  intro x
  obtain ⟨e, hx⟩ := PureDim.patch (n := n) x
  exact (agree_patch hx).mpr (h e _ (e.map_target hx))

lemma band_dim (a : Form X) : a ∈ band X (fun p q => p ≤ n ∧ q ≤ n) :=
  mem_band_of_patch (n := n) (fun _ _ _ => Blade.band_dim _)

lemma band_eq_zero_dimension (ha : a ∈ band X P)
    (h : ∀ ⦃p q⦄, p ≤ n → q ≤ n → ¬ P p q) :
    a = 0 := by
  have : a ∈ band X (fun _ _ => False) :=
    band_and (band_dim n a) ha (fun _ _ hp => h hp.1 hp.2)
  exact band_eq_zero this (by simp)

lemma grade_eq_zero (ha : a ∈ grade X k) (h : 2*n < k) : a = 0 :=
  band_eq_zero_dimension n ha (by intros; omega)

lemma fil_eq_zero (ha : a ∈ fil X k) (h : n < k) : a = 0 :=
  band_eq_zero_dimension n ha (by intros; omega)

lemma proj_sum (a : Form X) :
    ∑ k ∈ Finset.range (2*n+1), proj k a = a := by
  simp only [proj, ← paint_sum]
  rw [paint_eq_of_mem_band (r := 1) (band_dim n a), one_smul]
  intro p q h
  simp [show p+q < 2*n+1 by omega]

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
