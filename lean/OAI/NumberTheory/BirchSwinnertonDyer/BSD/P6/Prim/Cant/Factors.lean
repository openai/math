module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Through
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Clean

/-!
# Factors: Kummer gauge, Euler, smoothing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)
local notation "c" => qbarConj

variable [Palette]
variable {R S : Type} [CommRing R] [CommRing S]

/-! ## Gauge factor -/

variable (T : Tint R) (o : Gauge)

def factor : R := (1 - T.val o.σ).norm

theorem map_factor (f : R →+* S) : f (factor T o) = factor (T.move f) o := by
  rw [factor, factor, ← norm_gMap, map_sub, map_one]
  rfl

theorem σ_mem : o.σ ∈ gSub := (gChar_eq_one _).mp (o.kills gChar)

omit [Palette] in
theorem flip_σ : flip o.σ = o.σ⁻¹ := by
  rw [flip, mul_assoc, o.σ_conj, ← mul_assoc, qbarConj_mul_qbarConj, one_mul]

theorem factor_in :
    algebraMap R (Gauss R) (factor T o) = 2 - (T.val o.σ + T.val o.σ⁻¹) := by
  rw [factor, gN_in, star_sub, star_one, ← T.vic (σ_mem o), flip_σ]
  linear_combination T.inverse (σ_mem o)

/-! ## Euler factor -/

open Classical in
def fee (q : Primes) : Gauss R :=
  let F := (ratPlace q).arithFrob
  if F ∈ gSub then (1 - T.val F) * (1 - star (T.val F)) else 1 - T.val (F^2)

theorem map_fee (q : Primes) (f : R →+* S) :
    gMap f (fee T q) = fee (T.move f) q := by
  simp only [fee]; split <;> simp [Tint.move_val]

section Det
open _root_.Matrix Matrix
local notation "J" => refE.cofShape

private theorem two (M : Matrix J J R) : (1 - M).det = 1 - M.trace + M.det := by
  let e := Fintype.equivFinOfCardEq refE.card_shape
  have tr : (reindex e e M).trace = M.trace := Equiv.sum_comp e.symm (fun j => M j j)
  rw [← det_reindex_self e (1-M), ← det_reindex_self e M, ← tr, det_fin_two,
    det_fin_two, trace_fin_two]
  simp [reindex_apply]
  ring

open Classical in
private theorem raw_det (g : Γ) :
    (1 - raw T g).det =
      if g ∈ gSub then (1 - T.val g).norm else 1 - (T.val g).norm := by
  obtain ⟨d,t⟩ := semilinear (cross R).symm g (raw T g) (T.val g) (by
    intro v
    obtain ⟨z,rfl⟩ := (cross R).surjective v
    rw [raw_at, ← act_eq, mat_act, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply])
  rw [two, d, t]
  split
  · simp [(gChar_eq_one g).mpr ‹_›, gN_formula, gTrace_apply]
    ring
  · simp [(gChar_eq_neg g).mpr ‹_›, sub_eq_add_neg]

theorem raw_det_pos {g : Γ} (hg : g ∈ gSub) : (1 - raw T g).det = (1 - T.val g).norm :=
  (raw_det T g).trans (_root_.ite_eq_left hg)

theorem fee_det (q : Primes) :
    fee T q = algebraMap R (Gauss R) ((1 - raw T (ratPlace q).arithFrob).det) := by
  rw [raw_det]
  simp only [fee]
  split
  · rw [gN_in, star_sub, star_one]
  · rw [map_sub, map_one, gN_in, sq, T.mul, skew_neg ‹_›]

end Det

/-! ## Smoothing factor -/

def frank (a : Gauss ℤ) : Γ := Classical.epsilon (fun g => Stamps g a)

theorem stamp_frank {a : Gauss ℤ} (ha : IsMain a) : Stamps (frank a) a :=
  Classical.epsilon_spec (beta_realize ha)

def toll (a : Gauss ℤ) : Gauss R := gNorm a - T.val (frank a)⁻¹

theorem map_toll (a) (f : R →+* S) :
    gMap f (toll T a) = toll (T.move f) a := by
  rw [toll, map_sub, map_natCast]
  rfl

variable {T} {p : Primes} {a : Gauss ℤ} {d t : ℕ}

/-- An allowed smoothing parameter for base `t`. -/
structure Fits (p : Primes) (a : Gauss ℤ) (t : ℕ) : Prop extends Cleans p a where
  base : gConductor ∣ t
  clean : (gNorm a).Coprime t

theorem fit (ha : Cleans p a) : Fits p a gConductor :=
  ⟨ha,dvd_rfl,ha.main.coprime⟩

theorem Fits.starred (ha : Fits p a t) : Fits p (star a) t :=
  ⟨ha.toCleans.star,ha.base,by simpa using ha.clean⟩

/-- At one finite level. -/
structure Good (a : Gauss ℤ) (d : ℕ) : Prop where
  mild : Mild a
  main : IsMain a
  base : gConductor ∣ d
  clean : (gNorm a).Coprime d

theorem Good.starred (ha : Good a d) : Good (star a) d :=
  ⟨by simpa only [Mild, gNorm_star] using ha.mild,ha.main.star,
   ha.base,by simpa using ha.clean⟩

theorem Fits.good (ha : Fits p a t) (n) : Good a (height p t n) :=
  ⟨ha.mild,ha.main,ha.base.trans (dvd_height ..), ha.clean.mul_right (ha.coprime.pow_right _)⟩

theorem Sight.toll_eq [TopologicalSpace R] [NeZero t] (ht : Sight p T t)
    (ha : Fits p a t) {g} (hg : Stamps g a) :
    toll T a = gNorm a - T.val g⁻¹ := by
  have h := stamp_frank ha.main
  have e : T.val (frank a) = T.val g :=
    ht.factors h.mem hg.mem
      (Units.ext (by rw [h.beta p ha.coprime, hg.beta p ha.coprime]))
      (Subtype.ext (Units.ext (by rw [val_chip,val_chip,
        h.betaMod (NeZero.ne t) ha.clean, hg.betaMod (NeZero.ne t) ha.clean])))
  rw [toll]
  congr 1
  linear_combination T.val (frank a)⁻¹ * -(T.inverse hg.mem)
     + T.val g⁻¹ * T.inverse h.mem - T.val g⁻¹ * T.val (frank a)⁻¹ * e

theorem Sight.toll_star [TopologicalSpace R] [NeZero t] (ht : Sight p T t)
    (ha : Fits p a t) :
    toll T (star a) = star (toll T a) := by
  rw [ht.toll_eq ha.starred (stamp_frank ha.main).star, mul_inv_rev, mul_inv_rev,
    inv_inv, inv_qbarConj, ← mul_assoc, ← flip, T.vic (inv_mem (stamp_frank ha.main).mem),
    gNorm_star, toll, star_sub, star_natCast]

/-! ## Feeding the gauge -/

/-- `Dark` criterion used for thetas and for the ray-field Kummer calculation. -/
theorem dark_of_comm {x : Qa} (hx : x ≠ 0)
    (h : ∀ g ∈ gSub, ∀ j ∈ gSub, j (g x) = g (j x)) :
    o.Dark x := by
  have pos {g : Γ} (hg : g ∈ gSub) : o.D (g x) = g (o.D x) := by
    rw [Gauge.D_apply, Gauge.D_apply, map_div₀, map_mul, map_pow,
      h g hg o.σ (σ_mem o), h g hg _ (inv_mem (σ_mem o))]
  refine ⟨hx, fun g => ?_⟩
  rcases gSub_cases g with hg|hg
  · exact pos hg
  apply qbarConj.injective
  rw [← o.D_conj, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]
  exact pos hg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
