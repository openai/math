module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.Music.Balance

/-!
# Read the band by orthogonal projection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Sonar.Trim.Center.Music

open Abelian Choir Filter Set Real
open scoped Topology ComplexConjugate
open Recovery Matrix

variable {R Y : ℝ} {F : ℝ → ℂ}

def track (V : Sheet R) : Finset (Grid R × Grid R) :=
  Finset.univ.filter fun k => V k.1 k.2 ≠ 0

def cost (U V : Sheet R) :=
  ∑ k ∈ track V, ‖U k.1 k.2‖ ^ 2

def pluck (U V : Sheet R) :=
  (∑ k ∈ track V, U k.1 k.2 * conj (V k.1 k.2)) / Moment.hs V

lemma cost_nonneg (U V : Sheet R) : 0 ≤ cost U V := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma moments (U : Sheet R) :
    Moment.hs U = ∑ k : Grid R × Grid R, ‖U k.1 k.2‖^2 := by
  rw [Moment.hs, Fintype.sum_prod_type]

lemma mem_track (V : Sheet R) (k) : k ∈ track V ↔ V k.1 k.2 ≠ 0 := by simp [track]

lemma cost_self (V : Sheet R) : cost V V = Moment.hs V := by
  rw [moments]
  exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by
    rw [mem_track, not_not] at hk; rw [hk]; simp

lemma pluck_cost (U V : Sheet R) (hv : 0 < Moment.hs V) :
    ‖pluck U V‖^2 * Moment.hs V ≤ cost U V := by
  rw [pluck, norm_div, div_pow, Complex.norm_real, norm_of_nonneg hv.le, sq (Moment.hs V),
    ← div_div, div_mul_cancel₀ _ hv.ne', div_le_iff₀ hv, ← cost_self]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _) ?_
  simp_rw [norm_mul, RCLike.norm_conj]
  exact Finset.sum_mul_sq_le_sq_mul_sq ..

lemma pluck_exact {U V : Sheet R} {z : ℂ} (hv : 0 < Moment.hs V)
    (h : ∀ i j, V i j ≠ 0 → U i j = z * V i j) :
    pluck U V = z := by
  rw [pluck, div_eq_iff (by exact_mod_cast hv.ne'), ← cost_self, cost,
    Complex.ofReal_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk => by
    rw [h _ _ ((mem_track _ _).mp hk), mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma pluck_sub (U W V : Sheet R) :
    pluck (U-W) V = pluck U V - pluck W V := by
  simp [pluck, sub_mul, Finset.sum_sub_distrib, sub_div]

def project (R Y : ℝ) (F : ℝ → ℂ) (U : Sheet R) : Table :=
  fun p => pluck U (key R F (q p)) / level R Y p

structure Clear (R : ℝ) : Prop where
  wide : Wide R
  paid : Moment.fee / sqrt R ≤ 1 / 6

lemma clear_day : ∀ᶠ R in atTop, Clear R := by
  filter_upwards [eventually_wide, fee_tendsto.eventually (ge_mem_nhds
    (show (0:ℝ) < 1/6 by norm_num))] with R r h using ⟨r, h⟩

namespace Clear

variable (r : Clear R) (hf : Env R F) {p : Site}

include r

lemma pitch_band (hp : p ∈ primes R) : pitch R p ∈ Icc 5.5 6.5 := by
  rw [primes_tray, mem_tray] at hp
  exact ⟨(le_div_iff₀ r.wide.Lpos).mpr hp.1, (div_le_iff₀ r.wide.Lpos).mpr hp.2⟩

lemma tray_band (hp : p ∈ primes R) : p ∈ tray R 4 8 := by
  rw [primes_tray, mem_tray] at hp
  have := r.wide.Lpos
  exact mem_tray.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩

lemma terms_band (hp : p ∈ primes R) : q p ∈ Moment.terms (L R) :=
  (Finset.mem_filter.mp (tray_in (r.tray_band hp))).1

lemma weight_level (hp : p ∈ primes R) :
    weight R p ≤ dial^2 * ‖level R Y p‖ ^ 2 := by
  rw [level_norm r.wide, mul_div_cancel₀ _ (sq_pos_of_pos dial_pos).ne', toll]
  exact le_mul_of_one_le_right (r.wide.weight_pos p).le (by linarith [(r.pitch_band hp).1])

include hf

lemma key_band (hp : p ∈ primes R) :
    count R / 3 ≤ Moment.hs (key R F (q p)) := by
  obtain ⟨a, b⟩ := r.pitch_band hp
  have t : 1 / 2 ≤ Moment.Q * tent (pitch R p) := by
    have w : 1 / 2 ≤ tent (pitch R p) := by
      apply le_sup_of_le_left
      cases abs_cases (pitch R p - 6) <;> linarith
    exact w.trans (le_mul_of_one_le_left (by linarith) Moment.diagonals.one_le_Q)
  have e := (abs_le.mp ((key_error r.wide hf (q p)).trans r.paid)).1
  rw [← pitch, hs_norm] at e
  rw [← mul_one_div, ← le_div_iff₀' r.wide.scale.dpos]
  linarith

lemma key_pos (hp : p ∈ primes R) : 0 < Moment.hs (key R F (q p)) :=
  (div_pos r.wide.scale.dpos (by norm_num)).trans_le (r.key_band hf hp)

lemma total_cost (U : Sheet R) :
    ∑ p ∈ primes R, cost U (key R F (q p)) ≤ Moment.hs U := by
  have disj : (primes R : Set Site).PairwiseDisjoint (fun p => track (key R F (q p))) := by
    intro p hp v hv h
    refine Finset.disjoint_left.mpr fun k hk lk => ?_
    exact h (q_inj ((estimates r.wide hf).disjoint (r.terms_band hp) (r.terms_band hv)
      ((mem_track _ _).mp hk) ((mem_track _ _).mp lk)))
  rw [moments]
  unfold cost
  rw [← Finset.sum_biUnion disj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

lemma line (hp : p ∈ primes R) (c : ℕ → ℂ) :
    pluck (core R F c) (key R F (q p)) = c (q p) := by
  refine pluck_exact (r.key_pos hf hp) fun i j hij => ?_
  rw [core, Moment.core, Matrix.sum_apply,
    Finset.sum_eq_single_of_mem _ (tray_in (r.tray_band hp)) _]
  · rfl
  · intro n hn hnp
    have e : key R F n i j = 0 := by
      by_contra hk
      exact hnp ((estimates r.wide hf).disjoint (Finset.mem_filter.mp hn).1 (r.terms_band hp) hk hij)
    change c n * key R F n i j = 0
    rw [e, mul_zero]

lemma bessel (U : Sheet R) :
    ∑ p ∈ primes R, weight R p * ‖project R Y F U p‖ ^ 2 ≤
      (3 * dial^2) * hs U ^ 2 := by
  rw [hs_norm, mul_div_assoc', le_div_iff₀ r.wide.scale.dpos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (r.total_cost hf U) (by positivity))
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  set V := key R F (q p)
  have t := r.key_band hf hp
  have dc : count R ≤ 3 * Moment.hs V := by linarith
  calc
    _ ≤ dial^2 * ‖level R Y p‖ ^ 2 * ‖project R Y F U p‖^2 * (3 * Moment.hs V) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (r.weight_level hp) (sq_nonneg _)) dc
        r.wide.scale.dpos.le (by positivity)
    _ = 3 * dial^2 * (‖pluck U V‖^2 * Moment.hs V) := by
      rw [project, norm_div]
      have := norm_ne_zero_iff.mpr (level_ne r.wide Y p)
      dsimp only [V]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pluck_cost U V (r.key_pos hf hp)) (by positivity)

variable {I : Type} [Fintype I] (X : I → Voice)

lemma project_truth (a : I → ℂ) (hp : p ∈ primes R) :
    project R Y F (core R F (coeff R Y X a)) p = truth X a p := by
  rw [project, r.line hf hp, prime_coeff (r.tray_band hp)]
  exact mul_div_cancel_left₀ _ (level_ne r.wide _ _)

lemma distance (U : Sheet R) (a : I → ℂ) :
    errSq R (project R Y F U) (truth X a) ≤
      (3 * dial^2) * hs (U - core R F (coeff R Y X a)) ^ 2 := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (r.bessel (Y:=Y) hf _)
  intro p hp
  rw [← r.project_truth (Y:=Y) hf X a hp]
  simp only [project, pluck_sub, sub_div]

end Clear

end BSDSpec.Sonar.Trim.Center.Music

/-!
# Table accuracy
-/

namespace BSDSpec.Sonar.Trim.Center.Music

open Abelian Choir Filter Set Real
open scoped Topology ComplexConjugate
open Recovery Matrix

def sizeSq (R : ℝ) (x : Table) := ∑ p ∈ primes R, weight R p * ‖x p‖ ^ 2

variable {R : ℝ} {x y x' y' : Table} {M L₂ : ℝ}

lemma size_nonneg (r : Wide R) (x : Table) : 0 ≤ sizeSq R x :=
  Finset.sum_nonneg fun p _ => mul_nonneg (r.weight_pos p).le (sq_nonneg _)

lemma paired_self : paired R x x = sizeSq R x := by
  simp [paired, sizeSq, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma cs (r : Wide R) (hm : 0 ≤ M) (hn : 0 ≤ L₂)
    (hx : sizeSq R x ≤ M^2) (hy : sizeSq R y ≤ L₂^2) :
    ‖paired R x y‖ ≤ M * L₂ := by
  apply le_of_sq_le_sq _ (mul_nonneg hm hn)
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul hx hy (size_nonneg r _) (sq_nonneg _))
  let f (x : Table) (p : Site) := sqrt (weight R p) * ‖x p‖
  have e (x) : sizeSq R x = ∑ p ∈ primes R, f x p ^ 2 :=
    Finset.sum_congr rfl fun p _ => by dsimp only [f]; rw [mul_pow, sq_sqrt (r.weight_pos p).le]
  rw [e, e]
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq ..)
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => by
    dsimp only [f]
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, norm_of_nonneg (r.weight_pos p).le,
      mul_mul_mul_comm (sqrt _), mul_self_sqrt (r.weight_pos p).le])

lemma comparison (r : Wide R) (hm : 0 ≤ M) (hn : 0 ≤ L₂)
    (hx : sizeSq R x ≤ M^2) (hy : sizeSq R y ≤ M^2)
    (ex : errSq R x' x ≤ L₂^2) (ey : errSq R y' y ≤ L₂^2) :
    ‖paired R x' y' - paired R x y‖ ≤ L₂*M + M*L₂ + L₂*L₂ := by
  have e : paired R x' y' - paired R x y =
      paired R (x'-x) y + paired R x (y'-y) + paired R (x'-x) (y'-y) := by
    simp only [paired, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Pi.sub_apply, map_sub]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change sizeSq R (x'-x) ≤ _ at ex
  change sizeSq R (y'-y) ≤ _ at ey
  rw [e]
  refine (norm_add_le ..).trans (add_le_add ?_ (cs r hn hn ex ey))
  exact (norm_add_le ..).trans (add_le_add (cs r hn hm ex hy) (cs r hm hn hx ey))

variable {I : Type} [Fintype I] (X : I → Voice)

lemma sized : ∀ᶠ R in atTop, ∀ a, sizeSq R (truth X a) ≤ 2 * h X a ^ 2 := by
  filter_upwards [paired_accuracy X zero_lt_one] with R h' a
  specialize h' a a
  rw [paired_self, pairing_self, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
    Complex.norm_real, norm_eq_abs, one_mul, ← sq] at h'
  linarith [(abs_le.mp h').2]

abbrev target (R Y : ℝ) (F : ℝ → ℂ) (a : I → ℂ) : Sheet R :=
  core R F (coeff R Y X a)

structure Close (R H ε η : ℝ) : Prop where
  close (Y) (F) (hf : Env R F) (a b : I → ℂ) (U V : Sheet R) :
    h X a ≤ H → h X b ≤ H →
    hs (U - target X R Y F a) ≤ η →
    hs (V - target X R Y F b) ≤ η →
    errSq R (project R Y F U) (truth X a) < ε^2 ∧
      ‖paired R (project R Y F U) (project R Y F V) - pairing X a b‖ < ε

lemma close {H ε : ℝ} (hp : 0 ≤ H) (he : 0 < ε) :
    ∃ η > 0, ∀ᶠ R in atTop, Close X R H ε η := by
  let M := 2*H
  let C := sqrt (3*dial^2)
  obtain ⟨η, hη, e1, e2⟩ : ∃ η > 0, (C*η)^2 < ε^2 ∧
      C*η*M + M*(C*η) + C*η*(C*η) + η*H*H < ε := by
    have f : ∀ᶠ η in 𝓝 (0:ℝ), (C*η)^2 < ε^2 := by
      exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (by simp [sq_pos_of_pos he])
    have g : ∀ᶠ η in 𝓝 (0:ℝ), C*η*M + M*(C*η) + C*η*(C*η) + η*H*H < ε :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa)
    have pos : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
    exact (pos.and ((f.and g).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨η, hη, ?_⟩
  filter_upwards [clear_day, sized X, paired_accuracy X hη] with R r s p
  refine ⟨fun Y F hf a b U V ha hb hu hv => ?_⟩
  have size (a) (ha : h X a ≤ H) : sizeSq R (truth X a) ≤ M^2 := by
    unfold M; nlinarith [s a, h_nonneg X a]
  have err (a U) (hu : hs (U - target X R Y F a) ≤ η) :
      errSq R (project R Y F U) (truth X a) ≤ (C*η)^2 := by
    unfold C
    rw [mul_pow, sq_sqrt (by positivity)]
    refine (r.distance hf X U a).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact pow_le_pow_left₀ (sqrt_nonneg _) hu _
  refine ⟨(err a U hu).trans_lt e1, ?_⟩
  apply lt_of_le_of_lt _ e2
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    (comparison r.wide (by unfold M; positivity) (by unfold C; positivity)
      (size a ha) (size b hb) (err a U hu) (err b V hv))
    ((p a b).trans (mul_le_mul (mul_le_mul_of_nonneg_left ha hη.le) hb (h_nonneg ..)
      (by positivity))))

end BSDSpec.Sonar.Trim.Center.Music

/-!
# Assembling the two moments and projection
-/

namespace BSDSpec.Sonar.Trim.Center.Music

open Abelian Choir Filter Set Real
open scoped Topology ComplexConjugate
open Recovery Matrix

variable {R : ℝ} (Y : ℝ) {F : ℝ → ℂ} (hf : Shape R F)
variable {I : Type} [Fintype I] (X : I → Voice)

include hf

lemma orchestra_eq (hw : Wide R) (a : I → ℂ) :
    orchestra X R Y F a = full R F (coeff R Y X a) := by
  ext i j
  rw [full, Moment.total_apply, orchestra, Matrix.of_apply]
  let s := Moment.terms (L R)
  let t := s.preimage (size q) size_inj.injOn

  rw [← Finset.sum_preimage _ (Moment.terms (L R)) size_inj.injOn _
    (fun n _ hn => by rw [coeff, broadcast_out X a hn]; simp)]
  rw [finsum_eq_sum_of_support_subset (s := t) _ _]
  · refine Finset.sum_congr rfl fun k _ => ?_
    change _ = _ * F (time q k - shift R i j)
    rw [probe, coeff]
    split
    next =>
      rw [broadcast_size, amp, Complex.ofReal_mul]
      unfold time
      ring
    next h =>
      have z := hf.zero _ (lt_of_not_ge fun w => h
        (hw.time_range (t := time q k) (i := i) (j := j) w))
      rw [z, mul_zero, mul_zero, mul_zero]
  · intro k hk
    have p : probe R Y F i j (time q k) ≠ 0 :=
      right_ne_zero_of_mul (Function.mem_support.mp hk)
    have h := hw.probe_range Y hf i j (subset_tsupport _ p)
    exact Finset.mem_preimage.mpr (term_in (by exact_mod_cast size_pos k) h.2)

omit hf

theorem concert : Score := by
  refine ⟨total, ratio, ratio_ge, project, ?_⟩
  intro I _ X H ε hp he
  have hp' : 0 < H := zero_lt_one.trans_le hp
  obtain ⟨η, hη, c⟩ := close X hp'.le he
  refine ⟨η, hη, fun t ht => ?_⟩
  filter_upwards [eventually_wide, loud X (div_pos ht hp'), c] with R hw l cl Y F hf
  specialize l Y F hf.envelope
  refine ⟨target X R Y F, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; exact (l a).upper.trans ((mul_le_mul_iff_right₀ (by norm_num)).mpr ha)
  · exact fun a _ => (l a).fourth
  · intro a ha
    rw [orchestra_eq Y hf X hw]
    exact (l a).loss.trans ((mul_le_mul_of_nonneg_left ha (div_pos ht hp').le).trans
      (div_mul_cancel₀ t hp'.ne').le)
  · intro a ha M h
    exact (cl.close Y F hf.envelope a a M M ha ha h h).1
  · intro a b ha hb M M' h h'
    exact (cl.close Y F hf.envelope a b M M' ha hb h h').2

end BSDSpec.Sonar.Trim.Center.Music

end OAI.NumberTheory.BirchSwinnertonDyer
