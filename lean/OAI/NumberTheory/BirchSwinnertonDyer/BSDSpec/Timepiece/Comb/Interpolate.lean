module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Filtered

/-!
# From finite precision to full compatibility

Across auxiliary-index choices. Use residue interpolation
(Horner scheme), then completeness.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open scoped Ring

structure Stereo (I : Type*) (R : I → Type*) (S : I → I → Type*)
    [∀ i, Ring (R i)] [∀ i, Filtered (R i)]
    [∀ i j, Ring (S i j)] [∀ i j, Filtered (S i j)] where
  left (i j) : R i →+* S i j
  right (i j) : R j →+* S i j
  fil_left (i j) : ∀ ⦃a x⦄, Fil a x → Fil a (left i j x)
  fil_right (i j) : ∀ ⦃a x⦄, Fil a x → Fil a (right i j x)

namespace Stereo

variable {I : Type*} {R : I → Type*} {S : I → I → Type*}
    [∀ i, Ring (R i)] [∀ i, Filtered (R i)]
    [∀ i j, Ring (S i j)] [∀ i j, Filtered (S i j)]
    {D : Stereo I R S}
    {x y z t : ∀ i, R i}
    {a b h : ℝ}

variable (D) in
/-- Agreement to a precision. -/
def Focus (a : ℝ) (x : ∀ i, R i) : Prop :=
  ∀ i j, Fil a (D.left i j (x i) - D.right i j (x j))

variable (D) in
def Match (x : ∀ i, R i) : Prop :=
  ∀ i j, D.left i j (x i) = D.right i j (x j)

lemma Match.focus (hx : D.Match x) : D.Focus a x := by
  intro i j
  rw [hx, sub_self]
  exact Fil.zero

lemma Focus.mono (hx : D.Focus a x) (e : b ≤ a) : D.Focus b x :=
  fun i j => (hx i j).mono e

lemma Focus.sub (hx : D.Focus a x) (hy : D.Focus a y) : D.Focus a (fun i => x i - y i) := by
  intro i j; dsimp
  rw [map_sub, map_sub, sub_sub_sub_comm]
  exact (hx i j).sub (hy i j)

lemma Focus.add (hx : D.Focus a x) (hy : D.Focus a y) : D.Focus a (fun i => x i + y i) := by
  intro i j; dsimp
  rw [map_add, map_add, add_sub_add_comm]
  exact (hx i j).add (hy i j)

/-- Compare right quotients: x = z * t.
Suppose offsets share relative precision a. -/
lemma Focus.of_mul (ht : ∀ i, Strong h (t i)) (hz : ∀ i, Fil b (z i))
    (f : D.Focus (a+b+h) (fun i => z i * t i)) (ft : D.Focus (a+h) t) :
    D.Focus (a+b) z := by
  intro i j
  have r := f i j
  simp only [map_mul] at r
  have s := (D.fil_right i j (hz j)).mul (ft i j).symm
  rw [mul_sub, show b + (a+h) = a+b+h by ring] at s
  have p := r.trans s
  rw [← sub_mul] at p
  have st := (ht i).map _ (D.fil_left i j)
  simpa only [mul_assoc, st.mul_inverse, mul_one, add_neg_cancel_right] using p.mul st.inverse.fil

lemma Focus.integral_mul (hz : ∀ i, Fil 0 (z i)) (ht : ∀ i, Fil 0 (t i))
    (fz : D.Focus a z) (ft : D.Focus a t) : D.Focus a (fun i => z i * t i) := by
  intro i j
  dsimp only
  rw [map_mul, map_mul]
  have q := (fz i j).mul (D.fil_left i j (ht i))
  have r := (D.fil_right i j (hz j)).mul (ft i j)
  rw [add_zero, sub_mul] at q
  rw [zero_add, mul_sub] at r
  exact q.trans r

variable (D) in
/-- Can choose compatible representatives of common residues. -/
def Digits (h : ℝ) : Prop :=
  ∀ x : ∀ i, R i, (∀ i, Fil 0 (x i)) → D.Focus h x →
    ∃ c : ∀ i, R i, D.Match c ∧ ∀ i, Fil h (x i - c i)

lemma Digits.interpolate (d : D.Digits h) (hp : 0 < h)
    (ht : ∀ i, Strong h (t i)) (ft : D.Focus a t)
    (n : ℕ) (e : (n+1)*h ≤ a)
    (hx : ∀ i, Fil h (x i)) (fx : D.Focus ((n+1)*h) x) :
    ∃ y : ∀ i, R i, (∀ i, Fil h (y i)) ∧ D.Focus a y ∧
      ∀ i, Fil ((n+1)*h) (x i - y i) := by
  induction n generalizing x with
  | zero =>
    exact ⟨fun _ => 0, fun _ => Fil.zero, Match.focus (by intro i j; simp), fun i => by simpa using hx i⟩
  | succ n ih =>
    push_cast at *
    let z (i) := x i * (t i)⁻¹ʳ
    have hz (i) : Fil 0 (z i) := ((hx i).mul (ht i).inverse.fil).mono (by linarith)
    have div (i) : z i * t i = x i := by rw [show z i = _ from rfl, mul_assoc, (ht i).inverse_mul, mul_one]
    have fz : D.Focus ((n+1)*h) z := by
      rw [← add_zero ((n+1)*h)]
      refine Focus.of_mul ht hz ?_ (ft.mono (by linarith))
      simp only [div]
      exact fx.mono (by linarith)
    have head : h ≤ (n+1)*h := by nlinarith only [hp, Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨c, common, digit⟩ := d z hz (fz.mono head)
    obtain ⟨w, hw, fw, q⟩ := ih (by linarith) digit (fz.sub common.focus)
    have s (i) : Fil 0 (c i + w i) :=
      ((digit i).symm.mono hp.le |>.of_sub (hz i)).add ((hw i).mono hp.le)
    refine ⟨fun i => (c i + w i)*t i, fun i => ?_, Focus.integral_mul s
      (fun i => (ht i).fil.mono hp.le) (common.focus.add fw) ft, fun i => ?_⟩
    · simpa using (s i).mul (ht i).fil
    · rw [← div, ← sub_mul, ← sub_sub]
      exact ((q i).mul (ht i).fil).mono (by linarith)

open Filter

lemma Digits.compatible [∀ i, Filtered.Complete (R i)] (d : D.Digits h) (hp : 0 < h)
    (finite : ∀ m : ℕ, ∃ t : ∀ i, R i, (∀ i, Strong h (t i)) ∧ D.Focus (m*h) t) :
    ∃ t : ∀ i, R i, (∀ i, Strong h (t i)) ∧ D.Match t := by
  let P (n : ℕ) (u : ∀ i, R i) := (∀ i, Strong h (u i)) ∧ D.Focus ((n+2)*h) u
  have zero : ∃ u, P 0 u := by simpa [P] using finite 2
  have next (n) (u) (hu : P n u) :
      ∃ v, P (n+1) v ∧ ∀ i, Fil ((n+2)*h) (u i - v i) := by
    obtain ⟨t, s, f⟩ := finite (n+3)
    push_cast at f
    have step : ((↑(n+1:ℕ):ℝ)+1)*h ≤ (n+3)*h := by push_cast; linarith
    obtain ⟨v, _, g, e⟩ := d.interpolate hp s f (n+1) step (fun i => (hu.1 i).fil)
      (hu.2.mono (by push_cast; linarith))
    rw [Nat.cast_add_one, add_assoc] at e
    norm_num at e
    exact ⟨v, ⟨fun i => (hu.1 i).perturb (e i)
      (by nlinarith only [hp, Nat.cast_nonneg (α := ℝ) n]), g.mono (by push_cast; linarith)⟩, e⟩
  let T : (n : ℕ) → {u // P n u} := Nat.rec ⟨zero.choose, zero.choose_spec⟩
    (fun n x => ⟨_, (next n x.1 x.2).choose_spec.1⟩)
  have step (n : ℕ) (i) : Fil ((n+2)*h) ((T n).1 i - (T (n+1)).1 i) :=
    (next n _ (T n).2).choose_spec.2 i
  have large (a : ℝ) : ∀ᶠ n : ℕ in atTop, a ≤ (n+2)*h := by
    obtain ⟨k, hk⟩ := exists_nat_gt (a/h)
    refine eventually_atTop.mpr ⟨k, fun n hn => (div_le_iff₀ hp).mp (hk.le.trans ?_)⟩
    linarith [show (k:ℝ) ≤ n by exact_mod_cast hn]
  have lim (i) : ∃ t, Fil.Lim (fun n => (T n).1 i) t :=
    (Fil.cauchy_of_step fun a => (large a).mono fun n e => (step n i).symm.mono e).lim
  choose t ht using lim
  refine ⟨t, fun i => ?_, fun i j => Fil.eq fun a => ?_⟩
  · obtain ⟨n, e⟩ := (ht i (h+1)).exists
    exact ((T n).2.1 i).perturb e (by linarith)
  · obtain ⟨n, en, ei, ej⟩ := ((large a).and ((ht i a).and (ht j a))).exists
    have l := D.fil_left i j ei.symm
    have r := D.fil_right i j ej
    rw [map_sub] at l r
    exact l.trans ((((T n).2.2 i j).mono en).trans r)

variable (D) in
/-- Strong through one order, in focus through another. -/
def Resolution (lo hi : ℝ) : Prop :=
  ∃ x : ∀ i, R i, (∀ i, Strong lo (x i)) ∧ D.Focus hi x

lemma Resolution.relax {b'} (r : D.Resolution a b) (e : b' ≤ b) :
    D.Resolution a b' :=
  let ⟨x, s, f⟩ := r
  ⟨x, s, f.mono e⟩

lemma Resolution.divide (r : D.Resolution (a+b) (h+a+b)) (s : D.Resolution b (h+b)) :
    D.Resolution a (h+a) := by
  obtain ⟨x, sx, fx⟩ := r
  obtain ⟨y, sy, fy⟩ := s
  let z (i : I) := x i * (y i)⁻¹ʳ
  have sz (i) : Strong a (z i) := by
    simpa using (sx i).mul (sy i).inverse
  refine ⟨z, sz, Focus.of_mul sy (fun i => (sz i).fil) ?_ fy⟩
  have e (i) : z i * y i = x i := by rw [show z i = _ from rfl, mul_assoc, (sy i).inverse_mul, mul_one]
  simp_rw [e]; exact fx

/-- In giving the criterion, the top-break witness can be chosen independently
of the lower break. -/
lemma Digits.compatible_of_trace
    [∀ i, Filtered.Complete (R i)] (d : D.Digits h) (hp : 0 < h)
    (p : ℕ) (pp : 1 < p)
    (trace : ∀ B : ℕ, ¬ p ∣ B → ∀ b < B, ¬ p ∣ b → p ∣ (b+B) →
      D.Resolution ((-b + (p-1)*B)*(h/p)) ((-(b:ℝ)/p + (p-1)*B)*(h/p))) :
    ∃ t : ∀ i, R i, (∀ i, Strong h (t i)) ∧ D.Match t := by
  apply d.compatible hp
  intro m
  let b := m*p*p+1
  let B := b+p+(p+p-2)
  have lt : b+p < B := by omega
  have nb : ¬ p ∣ b := by
    rw [show b = 1+m*p*p from add_comm .., ← Nat.dvd_add_iff_left (dvd_mul_left ..), Nat.dvd_one]
    omega
  have tie : p ∣ b+B := by
    use m*p + (m*p+3)
    rw [mul_add, mul_add, mul_comm p (m*p)]
    dsimp [B, b]
    omega

  have nB : ¬ p ∣ B := fun d => nb ((Nat.dvd_add_iff_left d).mpr tie)
  let A (k : ℕ) : ℝ := (-k + (p-1)*B)*(h/p)
  have p2 : 2 ≤ (p : ℝ) := by exact_mod_cast pp
  have p0 : (0:ℝ) < p := by linarith
  have ratio : p*(h/p) = h := mul_div_cancel₀ _ p0.ne'
  have useT (k : ℕ) (g : b ≤ k) (l : k < B) (t : p ∣ k+B) :
      D.Resolution (A k) (m*h + A k) := by
    have nk : ¬ p ∣ k := fun d => nB ((Nat.dvd_add_iff_right d).mpr t)
    apply (trace B nB k l nk t).relax
    dsimp [A]
    rw [show (m:ℝ)*h = (m*p)*(h/p) by rw [mul_assoc, ratio], ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← add_assoc]
    refine add_le_add_left ((le_div_iff₀ p0).mpr ?_) _
    nlinarith only [show (m:ℝ)*p*p+1 ≤ k by exact_mod_cast g,
      mul_le_mul_of_nonneg_left p2 (Nat.cast_nonneg (α := ℝ) k)]
  have e : A b = h + A (b+p) := by dsimp [A]; push_cast; linarith only [ratio]
  have num := useT b le_rfl (by omega) tie
  rw [e, ← add_assoc] at num
  have den := useT _ (by omega) lt (by rw [add_right_comm b]; exact dvd_add tie dvd_rfl)
  exact (num.divide den).relax (by linarith)

end Stereo

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
