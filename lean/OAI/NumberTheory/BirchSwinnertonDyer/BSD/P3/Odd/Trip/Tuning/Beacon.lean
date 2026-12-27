module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Tuning.Finance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI

/-!
# Seam-pin propagation constants

Coarse linear estimates for all guards, plus the sharper arch bound
by mass + small excess as the pin duration decreases, using the
quadratic level.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip

open P2 P4 Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

namespace Tuning

open Common

open NumberField in
def gaussianLevel : Level where
  field := {
    toIntermediateField := gaussian
    finiteDimensional := inferInstanceAs (FiniteDimensional ℚ gaussian)
    isGalois := inferInstanceAs (IsGalois ℚ gaussian) }
  isTotallyComplex := by
    -- As for Level.exists_mem
    change IsTotallyComplex gaussian
    let j : gaussian := ⟨iQbar, iQbar_mem_gaussian⟩
    have hj : j ^ 2 = -1 := Subtype.ext iQbar_sq
    constructor
    intro w
    rw [← InfinitePlace.not_isReal_iff_isComplex]
    intro hw
    let f := InfinitePlace.embedding_of_isReal hw
    have hx : f j ^ 2 = -1 := by rw [← map_pow, hj, map_neg, map_one]
    exact not_le.mpr (by norm_num : (-1 : ℝ) < 0) (hx ▸ sq_nonneg (f j))

lemma gaussianDegree : gaussianLevel.degree = 2 := gaussian_finrank

lemma lit_res {g : GQ} (h : gaussianLevel.res g = 1) : gaussChar g = 1 := by
  rw [gaussChar_eq_one, mem_gaussSub]
  have e := Level.coe_res g (⟨iQbar, iQbar_mem_gaussian⟩ : gaussianLevel)
  rw [h] at e
  exact e.symm

lemma reverse_scale (a : ℝ) (S : Seam) : rev (a • S) = a • rev S := by
  apply Seam.ext
  intro z
  exact congrArg (fun p : Profile => p z) (Profile.transpose_smul S.toProfile a)

lemma rev_mu (S : Seam) : (rev S).mu = S.nu := S.mu_transpose
lemma rev_nu (S : Seam) : (rev S).nu = S.mu := S.nu_transpose
lemma mu_scale (a : ℝ) (S : Seam) : (a • S).mu = a * S.mu := S.mu_smul a
lemma nu_scale (a : ℝ) (S : Seam) : (a • S).nu = a * S.nu := S.nu_smul a
lemma mu_nn {S : Seam} (h : 0 ≤ S) : 0 ≤ S.mu := Profile.mu_nonneg h
lemma nu_nn {S : Seam} (h : 0 ≤ S) : 0 ≤ S.nu := Profile.nu_nonneg h

structure Rate (S : Seam) (P : Pole) where
  c : ℝ
  nn : 0 ≤ c
  use {a s d : ℝ} : 0 ≤ a → 0 ≤ s → c * (a+s) ≤ d →
    costPin (a • S) (s • P) (d • P)

structure Capped (S : Seam) (b : ℝ) : Prop where
  nn : 0 ≤ S
  level : S.AtLevel gaussianLevel
  top {t} : 0 < S t → t.t ≤ b

variable {S S' : Seam} {b b' : ℝ}

lemma Capped.scale (h : Capped S b) {a : ℝ} (ha : 0 ≤ a) : Capped (a • S) b :=
  ⟨smul_nonneg ha h.nn, h.level.smul _, fun ht => h.top (exposed ha ht)⟩

lemma Capped.add (h : Capped S b) (h' : Capped S' b') : Capped (S+S') (max b b') := by
  refine ⟨add_nonneg h.nn h'.nn, h.level.add h'.level, ?_⟩
  intro t ht
  change 0 < S t + S' t at ht
  by_cases h1 : 0 < S t
  · exact (h.top h1).trans (le_max_left ..)
  · exact (h'.top (by linarith)).trans (le_max_right ..)

lemma Capped.has_rate (h : Capped S b) (v : Place ℚ) : Nonempty (Rate S (Pole.atBase v)) := by
  let l := 1 + log v.size
  let n := S.decayNorm (1 / 2) 1
  have hl : 0 ≤ l := add_nonneg zero_le_one (log_nonneg (by exact_mod_cast v.size_pos))
  have hn : 0 ≤ n := Profile.decayNorm_nonneg ..
  refine ⟨exp b * max 1 (6*n*l), by positivity, ?_⟩
  intro a s d ha hs hd
  have h' := h.scale ha
  have g := guard_pin_decay h'.nn h'.level (a • S).smooth (exp_pos _).le
    (fun _ ht => exp_le_exp.mpr (h'.top ht)) hs v
  rw [Seam.costPin_pole]
  refine ⟨smul_nonneg hs (Pole.atBase_nonneg v), (Pole.isPin_atBase v).smul _,
    g.guards.mono ?_ ((Pole.isPin_atBase v).smul _)⟩
  apply smul_le_smul_of_nonneg_right _ (Pole.atBase_nonneg _)
  refine le_trans ?_ hd
  rw [mul_assoc (exp b)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have z : (a • S).decayNorm (1/2) 1 ≤ a*n := by
    simpa [n, abs_of_nonneg ha] using (S.smooth.hasDecay le_rfl).norm_smul a 1
  change s + _ * l ≤ _
  linarith only [mul_le_mul_of_nonneg_right z hl,
    mul_le_mul_of_nonneg_right (le_max_left 1 (6*n*l)) hs,
    mul_le_mul_of_nonneg_left (le_max_right 1 (6*n*l)) ha]

def Capped.rateA (h : Capped S b) : Rate S A := (h.has_rate _).some
def Capped.rateB (h : Capped S b) : Rate S B := (h.has_rate _).some
def Capped.rateH (h : Capped S b) : Rate S Pole.H := (h.has_rate _).some

lemma Capped.sharp_base (h : Capped S 0) {T d L : ℝ} (hT : 0 < T) (hd : 0 ≤ d)
    (e : exp T * d + S.nu / (1 - exp (-T)) ≤ L) :
    costPin S (d • Pole.H) (L • Pole.H) := by
  have hn := nu_nn h.nn
  have : 0 < 1 - exp (-T) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hT))
  have hl : 0 ≤ L := le_trans (by positivity) e
  rw [Seam.costPin_pole]
  have hpin := Pole.isPin_atBase (.infinite ())
  have hnn := Pole.atBase_nonneg (.infinite ())
  have hf := Pole.atLevel_atBase (.infinite ()) gaussianLevel
  refine ⟨smul_nonneg hd hnn, hpin.smul _, gaussianLevel, smul_nonneg hl hnn, hpin.smul _,
    (Rx.atLevel_ofSeam ..).mpr h.level, (Rx.atLevel_ofX ..).mpr (hf.smul _), hf.smul _, ?_⟩
  intro w
  cases w with
  | finite w =>
      rw [cost_zero_pin]
      · exact zero_le
      · intro x _
        rw [Pole.down_smul, Pole.H, Pole.down_atBase, Place.below_smul, Place.below_finite,
          ite_eq_right (by simp), mul_zero]
        exact lt_irrefl _
  | infinite w =>
      refine (cost_arch_mass_pin (S := d) hT h.nn h.level (fun _ => h.top) ?_).trans ?_
      · intro g
        rw [Pole.down_smul, Pole.H, Pole.down_atBase, Place.below_smul, Place.below_infinite,
          ite_eq_left (by rfl), mul_one]
      · apply ENNReal.ofReal_le_ofReal
        rw [Pole.down_smul, Pole.H, Pole.down_atBase, Place.below_infinite,
          ite_eq_left (by rfl), mul_one, gaussianDegree, Nat.cast_ofNat, zero_sub]
        rw [show 2 * S.nu / 2 = S.nu by ring]
        exact e

lemma Capped.sharp (h : Capped (rev S) 0) {a δ d L : ℝ}
    (ha : 0 ≤ a) (hp : 0 < δ) (hb : δ ≤ 1/2)
    (hn : 0 ≤ d) (hd : d ≤ a * δ^2)
    (he : a * S.mu + a * δ * (1 + 2*S.mu) ≤ L) :
    costPin (rev (a • S)) (d • Pole.H) (L • Pole.H) := by
  rw [reverse_scale]
  apply (h.scale ha).sharp_base
    (neg_pos_of_neg (log_neg hp (by linarith))) hn
  rw [neg_neg, exp_neg, exp_log hp, nu_scale, rev_nu]
  have hm := nu_nn h.nn
  rw [rev_nu] at hm
  have aux : 1 ≤ (1 + 2*δ) * (1 - δ) := by
    nlinarith
  calc
    _ ≤ a * δ + a * S.mu * (1 + 2*δ) := by
      apply add_le_add
      · rw [inv_mul_le_iff₀ hp]
        exact hd.trans (by ring_nf; rfl)
      · rw [div_le_iff₀ (by linarith), mul_assoc]
        exact le_mul_of_one_le_right (by positivity) aux
    _ = _ := by ring
    _ ≤ _ := he

/-!
## Seams for the square and pulse plans

High-mass plateau on the identity color at the quadratic level.
In both applications its support as oriented here is on the
nonnegative half-line. (In the square it will be reversed.)
-/



structure Beacon where
  S : Seam
  D : ℝ
  nn : 0 ≤ D
  lit : Lit S
  cap : Capped S D
  supp (t) : S t ≠ 0 → 0 ≤ t.t
  height (t) : S t ≤ 1
  tall : 2*G+5 ≤ S.mu

lemma beacon : Nonempty Beacon := by
  let c := 1+2*(2*G+5)
  let S := Seam.colPlateau gaussianLevel 1 0 1 c (c+1)
  refine ⟨S, c+1, by unfold c; linarith [G_nonneg], fun t h =>
    lit_res (Seam.colPlateau_support h.ne').2,
    ⟨Seam.colPlateau_nonneg _ _ _ _ _ _, Seam.colPlateau_atLevel _ _ _ _ _ _,
      fun h => (Seam.colPlateau_support h.ne').1.2.le⟩,
    fun t h => (Seam.colPlateau_support h).1.1.le, fun t => ?_, ?_⟩
  · rw [Seam.colPlateau_apply]
    split
    · exact trPlateau.le_one ..
    · exact zero_le_one
  · rw [Seam.colPlateau_mu, gaussianDegree]
    have := Seam.le_plateau_mu (by norm_num : (0:ℝ) < 1) (by linarith : c < c+1)
    push_cast
    linarith

lemma rev_val (S : Seam) (t : TimeAxis) :
    rev S t = exp (t⁻¹).t * S (t⁻¹) := by
  change S.toProfile.transpose t = _
  rw [Profile.transpose_apply, show (t⁻¹).t = -t.t from rfl, exp_neg]
  rfl

lemma seen {S : Seam} {t : TimeAxis} (h : 0 < rev S t) : 0 < S (t⁻¹) := by
  rw [rev_val] at h
  exact pos_of_mul_pos_right h (exp_pos _).le

lemma more_lit {S : Seam} (h : Lit S) {a : ℝ} (ha : 0 ≤ a) : Lit (a • S) :=
  fun _ ht => h _ (exposed ha ht)

lemma lit_rev {S : Seam} (h : Lit S) : Lit (rev S) := by
  intro t ht
  have := h _ (seen ht)
  change Common.gaussChar (t.g⁻¹) = 1 at this
  simpa using this

namespace Beacon

variable (b : Beacon)

lemma rev_cap : Capped (rev b.S) 0 where
  nn := (Profile.transpose_nonneg _).mpr b.cap.nn
  level := b.cap.level.transpose
  top ht := neg_nonneg.mp (b.supp _ (seen ht).ne')

lemma mu_le : b.S.mu ≤ b.S.nu := by
  simpa using Profile.mu_le_of_support b.cap.nn b.supp

lemma mu_large : 5 ≤ b.S.mu := by linarith [b.tall, G_nonneg]

lemma rev_height (t) : rev b.S t ≤ exp b.D := by
  by_cases ht : 0 < rev b.S t
  · rw [rev_val]
    exact (mul_le_of_le_one_right (exp_pos _).le (b.height _)).trans
      (exp_le_exp.mpr (b.cap.top (seen ht)))
  · exact (not_lt.mp ht).trans (exp_pos _).le

lemma forward {a c d : ℝ} (ha : 0 < a) (hc : a ≤ c) (hd : 0 < d) (hle : d ≤ c) :
    Forward (a • b.S) (log c) (log d) := by
  intro t ht
  rw [exp_log (ha.trans_le hc), smul_val]
  exact ⟨(mul_le_of_le_one_right ha.le (b.height _)).trans hc,
    (log_le_log hd hle).trans (le_add_of_nonneg_right (b.supp _ (exposed ha.le ht).ne'))⟩

lemma rev_forward {a : ℝ} (ha : 0 < a) :
    Forward (a • rev b.S) (log (exp b.D * a)) (log a) := by
  intro t ht
  have h := b.cap.top (seen (exposed ha.le ht))
  change -t.t ≤ b.D at h
  rw [exp_log (mul_pos (exp_pos _) ha), log_mul (exp_pos _).ne' ha.ne', log_exp,
      smul_val, mul_comm (exp b.D) a]
  exact ⟨mul_le_mul_of_nonneg_left (b.rev_height _) ha.le, by linarith⟩

lemma span : HasSpan b.S b.D := by
  simpa only [sub_zero] using HasSpan.of_Icc (E := b.S)
    (fun t ht => ⟨b.supp t ht.ne', b.cap.top ht⟩)

lemma lit_constant {S : Seam} (h : Lit S) : GaussConstant S :=
  fun _ _ ht hu => (h _ ht).trans (h _ hu).symm

lemma fee (T : Primary) :
    ∃ u : Backdrop, 0 ≤ u.pole ∧ ∀ a : ℝ, 0 ≤ a → Pays T (a • b.S) true (a • u.pole) :=
  transport b.nn zero_le_one b.span b.height (lit_constant b.lit) T T.eventually_goodAt

lemma rev_fee (T : Primary) :
    ∃ u : Backdrop, 0 ≤ u.pole ∧ ∀ a : ℝ, 0 ≤ a → Pays T (a • rev b.S) true (a • u.pole) :=
  transport b.nn (exp_pos b.D).le b.span.transpose b.rev_height
    (lit_constant (lit_rev b.lit)) T T.eventually_goodAt

end Beacon

structure Replica (S P : Seam) (b : ℝ) : Prop where
  null : (P-S).IsNull
  cap : Capped (rev P) b

lemma Replica.nn {S P : Seam} {b : ℝ} (h : Replica S P b) : 0 ≤ P :=
  (Profile.transpose_nonneg _).mp h.cap.nn

lemma Replica.scale {S P : Seam} {b : ℝ} (h : Replica S P b) (a : ℝ) :
    (a • P - a • S).IsNull := by
  rw [← smul_sub]
  exact h.null.smul _

lemma pulseReplica (b : Beacon) :
    ∃ P, Replica b.S P 0 ∧ P.mu ≤ 1/2 := by
  refine ⟨b.S.pad (1/2) 0,
    ⟨Seam.pad_nulls .., (Profile.transpose_nonneg _).mpr (Seam.pad_nonneg _ _ _),
      (Seam.pad_atLevel b.cap.level _ _).transpose, ?_⟩, Seam.pad_mu _ _ _ (by norm_num)⟩
  intro t ht
  have h := Seam.pad_support (seen ht).ne'
  change _ ≤ -t.t at h
  linarith

lemma squareReplica {S : Seam} (hf : S.AtLevel gaussianLevel) :
    ∃ P b, Replica S P b ∧ P.nu = 1 := by
  let E := (rev S).padUpper 1 0
  refine ⟨rev E, (rev S).padBound 1 0 - 1, ⟨?_, ?_⟩, ?_⟩
  · have hz : (E - rev S).IsNull := Seam.padUpper_nulls ..
    have hr : (rev (E - rev S)).IsNull := hz.transpose
    rw [map_sub, SeamFlip.rev_rev] at hr
    exact hr
  · rw [SeamFlip.rev_rev]
    exact ⟨Seam.padUpper_nonneg _ _ _, Seam.padUpper_atLevel hf.transpose _ _,
      fun ht => Seam.padUpper_below ht.ne'⟩
  · rw [rev_nu]
    exact Seam.padUpper_mu _ _ _ zero_lt_one

end Tuning

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
