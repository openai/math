module

public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Signature
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Frame

/-!
# First page coordinates

Initial page ('source') and residual pages ('target') with chosen elliptic frames.
The target's multiplicity and axis degrees give exactly the relative volume density.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster.Scene

open Jet FA OAI.NumberTheory.HeckeWeil Tape Filter Topology

variable (s : Scene)

lemma Rpos : 0 < (s.p.R : ℝ) := Nat.cast_pos.mpr s.p.Rpos
lemma Wpos : 0 < (s.p.W : ℝ) := Nat.cast_pos.mpr s.p.Wpos

lemma copies_pos (n) : 0 < s.copies n :=
  Nat.pos_of_mul_pos_left (s.weight n 0 ▸ (s.T n).M.pos 0)

section Common

variable (n : ℕ) {shape : Shape (Fin s.p.g)}

lemma ratio_limit {b : ℕ} (hv : shape.Valid) (ha : ∀ i, shape.aux i = b * s.copies n) :
    Tendsto (shape.ratio (s.T n).M) limFilter
      (𝓝 (s.p.scale * b / absDeg (s.T n).K * ∏ i, shape.span i)) := by
  refine shape.tendsto_ratio ?_ hv.tendsto
  refine tendsto_const_nhds.congr fun i => ?_
  unfold Shape.slack
  rw [s.weight, ha]
  simp only [Triple.scale, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, mul_pow]
  rw [← absDeg]
  field_simp [(absDeg_pos (s.T n).K).ne', (n_pos_real i).ne',
    (Nat.cast_pos (α := ℝ) |>.mpr (s.copies_pos n)).ne', s.Rpos.ne', s.Wpos.ne']

lemma toBd {b : ℕ} (hv : shape.Valid) (ha : ∀ i, shape.aux i = b * s.copies n) :
    shape.Bd (s.T n).M :=
  shape.bd_of_tendsto (s.ratio_limit n hv ha)

lemma density (page : Page (s.T n) s.E (Fin s.p.g)) {b : ℕ} (hv : page.Valid)
    (ha : ∀ i, page.aux i = b * s.copies n) :
    page.rho = s.p.scale * b * ∏ i, page.span i := by
  unfold Page.rho First.factor
  rw [page.rack.dim_ratio (s.ratio_limit n hv.toValid ha)]
  field_simp [(absDeg_pos (s.T n).K).ne']

end Common
section Source

def sourceShape (n : ℕ) : Shape (Fin s.p.g) where
  span _ := s.p.R
  deg i _ := Tape.n i * s.p.R
  aux _ := s.copies n

lemma sourceShape_valid (n) : (s.sourceShape n).Valid where
  pos _ := s.Rpos
  dvd _ := (eventually_dvd_n 8 (by decide)).mono fun _ h => dvd_mul_of_dvd_left h _
  tendsto _ := tendsto_const_nhds.congr fun i => by
    simp [sourceShape, mul_div_cancel_left₀, (n_pos_real i).ne']

def source : s.Pages :=
  fun n => ⟨s.sourceShape n,
    s.toBd n (s.sourceShape_valid n) (b := 1) (fun _ => (one_mul _).symm)⟩

lemma source_valid (n) : (s.source n).Valid := ⟨s.sourceShape_valid n⟩

lemma source_span (n i) : (s.source n).span i = s.p.R := rfl

lemma source_rho (n) : (s.source n).rho = (s.p.W : ℝ)⁻¹ := by
  rw [s.density n _ (s.source_valid n) (b := 1) (fun _ => (one_mul _).symm)]
  simp [source_span, Triple.scale]
  field_simp [s.Rpos.ne']

lemma initial (n) : (s.source n).Initial s.p.W s.p.R (s.stage n) :=
  ⟨s.source_valid n, s.source_span n, s.source_rho n, s.field n, s.Rpos, s.Wpos⟩

end Source
section Target

private lemma eventually_nat_mul {a : ℝ} (ha : 0 ≤ a) (hr : RatReal a) :
    ∀ᶠ i in limFilter, ∃ k : ℕ, (Tape.n i : ℝ) * a = k := by
  obtain ⟨q, rfl⟩ := hr
  have hp : 0 ≤ q := Rat.cast_nonneg.mp ha
  filter_upwards [eventually_dvd_n q.den q.den_pos] with i hi
  obtain ⟨k, hk⟩ := hi
  refine ⟨q.num.toNat * k, ?_⟩
  have hm : (q.den : ℝ) * q = (q.num : ℝ) := by
    exact_mod_cast q.den_mul_eq_num
  rw [hk, Nat.cast_mul, mul_right_comm, hm, Nat.cast_mul, ← Int.cast_natCast (R := ℝ) q.num.toNat,
    Int.toNat_of_nonneg (Rat.num_nonneg.mpr hp)]

private lemma eventually_floor_sub {a : ℝ} (ha : 0 < a) (hr : RatReal a) (m : ℕ) :
    ∀ᶠ i in limFilter, 8 ∣ ⌊Tape.n i * a⌋₊ - 8 * m ∧
      (↑(⌊Tape.n i * a⌋₊ - 8 * m : ℕ) : ℝ) = Tape.n i * a - 8 * m := by
  have ht : Tendsto (fun i => Tape.n i * (a / 8)) limFilter atTop :=
    tendsto_n_real.atTop_mul_const (by positivity)
  filter_upwards [eventually_nat_mul (a := a / 8) (by positivity) (hr.div (by simp)),
    ht.eventually (eventually_ge_atTop (m : ℝ))] with i hi hmi
  obtain ⟨k, hk⟩ := hi
  have heq : (Tape.n i : ℝ) * a = (↑(8*k : ℕ) : ℝ) := by push_cast; rw [← hk]; ring
  have hmk : m ≤ k := Nat.cast_le (α := ℝ) |>.mp (hk ▸ hmi)
  rw [heq, Nat.floor_natCast]
  constructor
  · rw [← Nat.mul_sub]
    exact dvd_mul_right _ _
  · rw [Nat.cast_sub (Nat.mul_le_mul_left _ hmk)]
    push_cast
    rfl

def targetShape (r : Frame s.p.g) (m n : ℕ) : Shape (Fin s.p.g) where
  span := r.a
  deg i j := ⌊Tape.n i * r.a j⌋₊ - 8 * m
  aux _ := r.b * s.copies n

variable {r : Frame s.p.g}

lemma targetShape_valid (hr : r.Valid) (m n) : (s.targetShape r m n).Valid where
  pos := hr.apos
  dvd j := (eventually_floor_sub (hr.apos j) (hr.arat j) m).mono fun _ h => h.1
  tendsto j := by
    have ht := (tendsto_const_nhds (x := r.a j)).sub (tendsto_const_div_n (8 * m))
    rw [sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_floor_sub (hr.apos j) (hr.arat j) m] with i hi
    dsimp [targetShape]
    rw [hi.2, sub_div, mul_div_cancel_left₀ _ (n_pos_real i).ne']

def target (hr : r.Valid) (m : ℕ) : s.Pages :=
  fun n => ⟨s.targetShape r m n, s.toBd n (s.targetShape_valid hr m n) (fun _ => rfl)⟩

lemma target_valid (hr : r.Valid) (m n) : (s.target hr m n).Valid :=
  ⟨s.targetShape_valid hr m n⟩

lemma target_span (hr : r.Valid) (m n i) : (s.target hr m n).span i = r.a i := rfl

lemma target_rho (hr : r.Valid) (m n) :
    (s.target hr m n).rho = s.p.scale * r.b * ∏ i, r.a i :=
  s.density _ _ (s.target_valid hr m n) (fun _ => rfl)

end Target
end OAI.NumberTheory.BSD.RADCOM.C04.Raster.Scene
