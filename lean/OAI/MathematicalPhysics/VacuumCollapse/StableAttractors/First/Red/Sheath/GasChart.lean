module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.GeoAtlasAppendEquiv

-- internal

/-!
# Packing gas fields: chart geometry

The coordinate change behind `pack`. Away from x = 0: a single
vector `y` packages `(x,p)` by juxtaposing `x` with `|x|p` (see `furl`),
so conic necks in `y` correspond to bounded shells in `|p|`. Basic
packing laws with a general radial cutoff `φ`, using homogeneity in
the momentum.

For regularity and the standard cutoff see `GasPack` and `Packing`.
The chart API (`furl`, `unfurl`) partly originated in work on the
`First.Cycle` modules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Sheath

set_option autoImplicit false
public section
noncomputable section

open Function

variable {d : ℕ}

@[expose] section

-- These two are `X.fst`, `X.snd` specialized to d + 3.

def spac (y : X (d+3)) : X d := fun i => y (i.castAdd 3)
def last (y : X (d+3)) : X 3 := fun j => y (j.natAdd d)
def mom (y : X (d+3)) : X 3 := (len (spac y))⁻¹ • last y

def furl (z : X d × X 3) : X (d+3) := Fin.append z.1 (len z.1 • z.2)
def unfurl (y : X (d+3)) : X d × X 3 := (spac y, mom y)

/-- Closed conic strip, including the origin. -/
def neck (a b : ℝ) : Set (X (d+3)) :=
  {y | a * len (spac y) ≤ len (last y)} ∩ {y | len (last y) ≤ b * len (spac y)}

def rad (y : X (d+3)) : ℝ := len (mom y)

/-- As `furl`, but first scale momentum to radius R. -/
def lift (R : ℝ) (z : X d × X 3) : X (d+3) :=
  Fin.append z.1 (len z.1 • ((R / len z.2) • z.2))

def packWith (φ : ℝ → ℝ) (b : X d → X 3 → ℝ) (y : X (d+3)) : ℝ :=
  φ (rad y) * b (spac y) (mom y)

open Classical in
/-- Extract at fixed radius then extend homogeneously. -/
def unpackAt (w : ℕ) (ρ : ℝ) (f : X (d+3) → ℝ) (x : X d) (p : X 3) : ℝ :=
  if x = 0 ∨ p = 0 then 0 else (ρ / len p)^w * f (lift ρ (x, p))

end

variable {w : ℕ} {a c ρ : ℝ} {φ : ℝ → ℝ} {b : X d → X 3 → ℝ}
  {f : X (d+3) → ℝ} {x : X d} {p : X 3} {y : X (d+3)}
  {R : ℝ} {z : X d × X 3}

theorem ext (y z : X (d+3)) (hx : spac y = spac z) (hp : last y = last z) : y = z := /-impl-/
  X.ext_append hx hp

theorem spac_furl (z : X d × X 3) : spac (furl z) = z.1 := /-impl-/
  X.fst_append ..

theorem last_furl (z : X d × X 3) : last (furl z) = len z.1 • z.2 := /-impl-/
  X.snd_append ..

theorem furl_ne (hx : z.1 ≠ 0) : furl z ≠ 0 := /-impl-/
  fun e => hx (by rw [← spac_furl, e]; rfl)

theorem mom_furl (hx : z.1 ≠ 0) : mom (furl z) = z.2 := /-impl-/ by
  rw [mom, spac_furl, last_furl, inv_smul_smul₀ (len_ne_zero.mpr hx)]

theorem unfurl_furl (hx : z.1 ≠ 0) : unfurl (furl z) = z := /-impl-/ by
  rw [unfurl, spac_furl, mom_furl hx]

theorem furl_unfurl (hx : spac y ≠ 0) : furl (unfurl y) = y := /-impl-/ by
  apply ext
  · exact spac_furl _
  · rw [last_furl]
    exact smul_inv_smul₀ (len_ne_zero.mpr hx) _

/-! ## Radius and necks -/

theorem len_mom : len (mom y) = len (last y) / len (spac y) := /-impl-/ by
  rw [mom, len_smul, abs_of_nonneg (inv_nonneg_of_nonneg (len_nonneg _)), div_eq_inv_mul]

theorem mom_smul (y : X (d+3)) (t : ℝ) (ht : 0 < t) : mom (t • y) = mom y := /-impl-/ by
  change (len (t • spac y))⁻¹ • (t • last y) = _
  rw [len_smul, abs_of_pos ht, mul_inv_rev, smul_smul, inv_mul_cancel_right₀ ht.ne']
  rfl

theorem rad_smul (y : X (d+3)) (t : ℝ) (ht : 0 < t) :
    rad (t • y) = rad y := /-impl-/ by
  rw [rad, mom_smul _ _ ht]; rfl

theorem neck_closed (a c : ℝ) : IsClosed (neck (d := d) a c) := /-impl-/ by
  unfold neck spac last
  apply IsClosed.inter <;> apply isClosed_le <;> fun_prop

theorem neck_mono {a' c' : ℝ} (ha : a' ≤ a) (hc : c ≤ c') :
    neck (d := d) a c ⊆ neck a' c' := /-impl-/
  fun _ h => ⟨(mul_le_mul_of_nonneg_right ha (len_nonneg _)).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right hc (len_nonneg _))⟩

theorem neck_zero (a c : ℝ) : (0 : X (d+3)) ∈ neck a c := /-impl-/ by
  simp [neck, show spac (0 : X (d+3)) = 0 from rfl,
    show last (0 : X (d+3)) = 0 from rfl]

theorem spac_of_neck (h : y ∈ neck a c) (hy : y ≠ 0) : spac y ≠ 0 := /-impl-/ by
  intro e
  have v : len (last y) ≤ 0 := by simpa [e] using h.2
  exact hy (ext _ _ e (len_eq_zero.mp (v.antisymm (len_nonneg _))))

theorem neck_iff_rad (h : spac y ≠ 0) : y ∈ neck a c ↔ rad y ∈ Set.Icc a c := /-impl-/ by
  rw [rad, len_mom]
  exact and_congr (le_div_iff₀ (len_pos.mpr h)).symm (div_le_iff₀ (len_pos.mpr h)).symm

theorem rad_of_neck (h : y ∈ neck a c) (hy : y ≠ 0) : rad y ∈ Set.Icc a c := /-impl-/
  (neck_iff_rad (spac_of_neck h hy)).mp h

theorem mom_of_neck (ha : 0 < a) (h : y ∈ neck a c) (hy : y ≠ 0) : mom y ≠ 0 := /-impl-/
  len_pos.mp (ha.trans_le (rad_of_neck h hy).1)

theorem neck_of_rad (ha : 0 < a) (h : rad y ∈ Set.Icc a c) :
    y ∈ neck a c ∧ y ≠ 0 := /-impl-/ by
  have e : spac y ≠ 0 := by
    intro v
    have pos := ha.trans_le h.1
    simp [rad, len_mom, v] at pos
  exact ⟨(neck_iff_rad e).mpr h, fun z => e (by rw [z]; rfl)⟩

/-! ## Lift -/

theorem lift_eq (R : ℝ) (z : X d × X 3) :
    lift R z = furl (z.1, (R / len z.2) • z.2) := /-impl-/ rfl

theorem spac_lift : spac (lift R (x, p)) = x := /-impl-/ by rw [lift_eq, spac_furl]

theorem last_lift : last (lift R (x, p)) = len x • ((R / len p) • p) := /-impl-/ by
  rw [lift_eq, last_furl]

theorem lift_ne (hx : x ≠ 0) : lift R (x, p) ≠ 0 := /-impl-/ by
  rw [lift_eq]
  exact furl_ne hx

theorem mom_lift (hx : x ≠ 0) :
    mom (lift ρ (x, p)) = (ρ / len p) • p := /-impl-/ by
  rw [lift_eq]
  exact mom_furl hx

theorem rad_lift (hr : 0 < ρ) (hx : x ≠ 0) (hp : p ≠ 0) :
    rad (lift ρ (x, p)) = ρ := /-impl-/ by
  rw [rad, mom_lift hx, len_smul, abs_of_pos (div_pos hr (len_pos.mpr hp)),
    div_mul_cancel₀ _ (len_ne_zero.mpr hp)]

theorem lift_rad (hx : spac y ≠ 0) (hp : mom y ≠ 0) :
    lift (rad y) (spac y, mom y) = y := /-impl-/ by
  rw [lift_eq, rad, div_self (len_ne_zero.mpr hp), one_smul]
  exact furl_unfurl hx

theorem lift_smul_right {t : ℝ} (ht : 0 < t) :
    lift ρ (x, t • p) = lift ρ (x, p) := /-impl-/ by
  rw [lift_eq, lift_eq, len_smul, abs_of_pos ht, smul_smul,
    mul_comm t, ← div_div, div_mul_cancel₀ _ ht.ne']

theorem lift_smul_left {t : ℝ} (ht : 0 < t) :
    lift ρ (t • x, p) = t • lift ρ (x, p) := /-impl-/ by
  unfold lift
  rw [len_smul, abs_of_pos ht, mul_smul]
  exact X.append_smul ..

/-! ## Packing -/

theorem pack_eq (b : X d → X 3 → ℝ) (y : X (d+3)) :
    pack b y = window (len (mom y)) * b (spac y) (mom y) := /-impl-/ rfl

theorem unpackAt_eq (hx : x ≠ 0) (hp : p ≠ 0) :
    unpackAt w ρ f x p = (ρ / len p)^w * f (lift ρ (x, p)) := /-impl-/ by simp [unpackAt, hx, hp]

theorem unpackAt_rep (f : X (d+3) → ℝ) (w : ℕ) (ρ : ℝ) :
    RepGas w (unpackAt w ρ f) := /-impl-/ by
  refine ⟨by simp [unpackAt], by simp [unpackAt], fun x p t ht => ?_⟩
  by_cases hx : x = 0
  · simp [unpackAt, hx]
  by_cases hp : p = 0
  · simp [unpackAt, hp]
  rw [unpackAt_eq hx (smul_ne_zero ht.ne' hp), unpackAt_eq hx hp,
    len_smul, abs_of_pos ht, lift_smul_right ht, ← mul_assoc, ← mul_pow]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

theorem unpackAt_rad (hx : spac y ≠ 0) (hp : mom y ≠ 0) :
    unpackAt w (rad y) f (spac y) (mom y) = f y := /-impl-/ by
  rw [unpackAt_eq hx hp, lift_rad hx hp, rad, div_self (len_ne_zero.mpr hp), one_pow, one_mul]

theorem unpackAt_packWith (hb : RepGas w b) (hr : 0 < ρ) :
    unpackAt w ρ (packWith φ b) = φ ρ • b := /-impl-/ by
  have r := unpackAt_rep (packWith φ b) w ρ
  funext x p
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hx : x = 0
  · rw [hx, r.zeroX, hb.zeroX, mul_zero]
  by_cases hp : p = 0
  · rw [hp, r.zeroP, hb.zeroP, mul_zero]
  have ht := div_pos hr (len_pos.mpr hp)
  rw [unpackAt_eq hx hp, packWith, rad_lift hr hx hp, spac_lift, mom_lift hx, hb.hom x p _ ht,
    mul_left_comm, inv_pow, ← mul_assoc _ _ (b x p)]
  simp [pow_ne_zero _ ht.ne']

theorem unpackAt_pack (hb : RepGas w b) (hr : 0 < ρ) :
    unpackAt w ρ (pack b) = window ρ • b := /-impl-/
  unpackAt_packWith hb hr

theorem support_packWith (ha : 0 < a) (h : Function.support φ ⊆ Set.Icc a c)
    (hy : packWith φ b y ≠ 0) : y ∈ neck a c ∧ y ≠ 0 := /-impl-/
  neck_of_rad ha (h (left_ne_zero_of_mul hy))

/-- Reassemble from extractions at each radius. -/
theorem recover (ha : 0 < a) (h : Function.support φ ⊆ Set.Icc a c)
    (hf : ∀ y, f y ≠ 0 → y ∈ neck a c ∧ y ≠ 0)
    (he : ∀ ρ ∈ Set.Icc a c, unpackAt w ρ f = φ ρ • b) :
    f = packWith φ b := /-impl-/ by
  funext y
  by_cases hy : y ∈ neck a c ∧ y ≠ 0
  · rw [← unpackAt_rad (f := f) (w := w) (spac_of_neck hy.1 hy.2)
      (mom_of_neck ha hy.1 hy.2), he _ (rad_of_neck hy.1 hy.2)]
    rfl
  exact (not_ne_iff.mp (mt (hf y) hy)).trans
    (not_ne_iff.mp (mt (support_packWith ha h) hy)).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Sheath
