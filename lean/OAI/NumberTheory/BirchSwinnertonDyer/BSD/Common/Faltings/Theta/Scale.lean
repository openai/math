module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Recipe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNormExistsImpl

/-!
Finite-prime integrality of individual terms, after scaling the section.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta

open scoped LocalNorm
open Filter

abbrev K (q : Nat.Primes) := AlgebraicClosure ℚ_[q]

variable {M : GS ℚ} [M.IsAV] (P : Biext M M)

def Small (s : (diag P).Section) : Prop :=
  ∀ (q : Nat.Primes), let f := algebraMap ℚ (K q)
    ∀ x : (P.obj f).E, (P.obj f).fst x = (P.obj f).snd x → P.logNorm f x = 0 →
      ‖ev P s x‖ ≤ 1

namespace Recipe

section

variable {F : Type} [NormedField F] {f : ℚ →+* F} {n p m : ℕ}

local notation "Q" => P.obj f
local notation "N" => P.logNorm f

lemma log_hor (y : M.pt f) {x : M.pt f} (hx : n • x = 0) :
    N (hor P n y x) = 0 := by
  rw [hor,_root_.dite_eq_left hx,P.split_local,FrameGrid.splitFrame,P.logNorm_smul,
    Units.val_inv_eq_inv_val,norm_inv,Real.log_inv,P.logNorm_ratio f (by simp) (by simp [hx])]
  simp

lemma log_vert (y : M.pt f) {x : M.pt f} (hx : n • x = 0) :
    N (vert P n y x) = 0 := by
  rw [← P.logNorm_flip]
  exact log_hor P.flip y hx

lemma log_block (a : ℕ) {y z : M.pt f} (hy : m^2 • y = 0) (hz : p • z = 0)
    {b : (Q).E} (fb : (Q).fst b = z) (sb : (Q).snd b = z) (nb : N b = 0) :
    N (block P (p*m) a y z b) = 0 := by
  obtain ⟨hu,hv⟩ := annihilation hy hz a
  simp (maxDischargeDepth := 8) [block,hu,hv,fb,sb,log_hor,log_vert,nb]

lemma exists_wt [IsAlgClosed F] {z : M.pt f} (hp : p ≠ 0) (hz : p • z = 0) :
    ∃ b, (Q).fst b = z ∧ (Q).snd b = z ∧ wt P p b = 1 ∧ N b = 0 := by
  let u := wt P p (P.pick z z)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (↑u : F) (Nat.pos_of_ne_zero hp)
  let r := Units.mk0 c (fun h ↦ u.ne_zero (by rw [← hc,h,zero_pow hp]))
  have hr : r^p = u := Units.ext hc
  let b := r⁻¹ • P.pick z z
  have sb : (Q).snd b = z := by simp [b]
  have wb : wt P p b = 1 := by
    rw [show b = _ from rfl, wt_smul P (by simp [hz]),inv_pow,hr]
    exact inv_mul_cancel u
  refine ⟨b, by simp [b],sb,wb,?_⟩
  have : Real.log ‖(wt P p b : F)‖ = 0 := by simp [wb]
  rw [wt,P.logNorm_ratio f (by simp) (by simp [sb,hz])] at this
  simpa [hp] using this

end

lemma norm_term {s : (diag P).Section} (hs : Small P s) (q : Nat.Primes)
    {p m : ℕ} (hp : p ≠ 0) {a} (ha : p ∣ size a)
    {y : Fin 3 → M.pts (K q)} {z : M.pts (K q)}
    (hy : m^2 • y = 0) (hz : p • z = 0) :
    ‖term P s p m a y z‖ ≤ 1 := by
  obtain ⟨b,fb,sb,wb,nb⟩ := exists_wt P hp hz
  rw [term_eq P s ha hy hz fb sb,value,wb,Units.val_one, one_pow,one_mul,norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ ?_)
  have h : m^2 • y j = 0 := congrFun hy j
  exact hs q _ (diagonal P _ h hz fb sb) (log_block P _ h hz fb sb nb)

end Recipe

private lemma album_bound (D : Album ℚ) (s : (diag P).Section) :
    ∃ c : D.V →₀ ℝ, ∀ i (x : (P.obj (D.embed i)).E),
      (P.obj _).fst x = (P.obj _).snd x → P.logNorm _ x = 0 →
        ‖ev P s x‖ ≤ Real.exp (c (D.v i)) := by
  let J := (i : D.I) × {x : (P.obj (D.embed i)).E //
    (P.obj _).fst x = (P.obj _).snd x ∧ P.logNorm _ x = 0}
  let B := D.reindex (fun j : J ↦ j.1)
  let f (j : J) : (P.obj (B.embed j)).E := j.2.1
  have hd j : (P.obj _).fst (f j) = (P.obj _).snd (f j) := j.2.2.1
  obtain ⟨a,ha⟩ := M.lift_album B (fun j ↦ (P.obj _).fst (f j))
  obtain ⟨y,y₁,y₂,he⟩ := P.lift_album B f
    (B.tame_zero.congr fun j ↦ j.2.2.2.symm)
    a a ha (fun j ↦ (ha j).trans (hd j))
  obtain ⟨c,hc⟩ := B.bound (ev P s y)
  refine ⟨c,fun i x e h ↦ ?_⟩
  let j : J := ⟨i,x,e,h⟩
  specialize hc j
  rw [ev_map P s _ (B.comm j) (y₁.trans y₂.symm), he] at hc
  exact hc

private lemma norm_rational (q) (a : ℚ) :
    ‖algebraMap ℚ (K q) a‖ = ‖algebraMap ℚ ℚ_[q] a‖ := by
  rw [IsScalarTower.algebraMap_apply ℚ ℚ_[q] (K q),norm_algebraMap']

/-- Compare `primes` in BlochBoundedImpl. -/
private def primes : Album ℚ where
  V := Nat.Primes
  I := Nat.Primes
  v := id
  F := K
  embed q := algebraMap ℚ _
  add_bound := ⟨0,fun _ x y ↦ by simpa using IsUltrametricDist.norm_add_le_max x y⟩
  const_bound a := by
    by_cases h : a = 0
    · exact ⟨0,by simp [h]⟩
    let f (q : Nat.Primes) := Real.log ‖algebraMap ℚ ℚ_[q] a‖
    have e : ∀ᶠ q : Nat.Primes in cofinite, ‖algebraMap ℚ ℚ_[q] a‖ = 1 :=
      FPlace.eventually_norm_eq_one h
    have hf : ∀ᶠ q in cofinite, f q = 0 :=
      e.mono fun q hq ↦ by simp only [f,hq,Real.log_one]
    exact ⟨Finsupp.ofSupportFinite f hf, fun q ↦ by
      rw [norm_rational]
      exact (Real.exp_log (norm_pos_iff.mpr ((map_ne_zero _).mpr h))).symm.le⟩

private lemma clear_scale (c : Nat.Primes →₀ ℝ) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ q : Nat.Primes, ‖(d : ℚ_[q])‖ * Real.exp (c q) ≤ 1 := by
  have each (q : Nat.Primes) :
      ∃ n : ℕ, n ≠ 0 ∧ ‖(n : ℚ_[q])‖ * Real.exp (c q) ≤ 1 := by
    have ht : Tendsto (fun k : ℕ ↦ ‖(q.val : ℚ_[q])‖ ^ k * Real.exp (c q)) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
        (Padic.norm_p_lt_one (p := q.val))).mul_const (Real.exp (c q))
    obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
    exact ⟨q.val ^ k,pow_ne_zero _ q.2.ne_zero, by rw [Nat.cast_pow,norm_pow]; exact hk.le⟩
  choose n hn h using each
  refine ⟨∏ q ∈ c.support, n q, Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ hn _),fun q ↦ ?_⟩
  have aux (m : ℕ) : ‖(m : ℚ_[q])‖ ≤ 1 := by
    simpa using Padic.norm_int_le_one (p := q.val) (m : ℤ)
  by_cases e : c q = 0
  · rw [e,Real.exp_zero,mul_one]; exact aux _
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem n (Finsupp.mem_support_iff.mpr e)
  rw [hk, Nat.cast_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (aux _)) (Real.exp_pos _).le).trans (h q)

lemma small_scale (s : (diag P).Section) :
    ∃ d : ℕ, d ≠ 0 ∧ Small P ((d : ℚ) • s) := by
  obtain ⟨c,hc⟩ := album_bound P primes s
  obtain ⟨d,hd,hs⟩ := clear_scale c
  refine ⟨d,hd,?_⟩
  intro q _ x hx nx
  rw [ev_scale P _ _ hx, norm_mul,norm_rational,map_natCast]
  exact (mul_le_mul_of_nonneg_left (hc q x hx nx) (norm_nonneg _)).trans (hs q)

lemma norm_sq_away {s : (diag P).Section} (hs : Small P s) {p q : Nat.Primes} (ne : q ≠ p)
    {a} (ha : p.val ∣ Recipe.size a)
    {L : Type} [AddGroup L] [Fintype L] (kill : ∀ b : L, p.val • b = 0)
    {m : ℕ} {y : Fin 3 → M.pts (K q)} (hy : m^2 • y = 0)
    {z : L → M.pts (K q)} (hz : ∀ b, p.val • z b = 0) :
    ‖∑ b, Recipe.term P s p m a y (z b)‖^2 ≤ ‖(Fintype.card L : K q)‖ := by
  have unit : ‖(Fintype.card L : K q)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[q] (K q)), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff,q.2.coprime_iff_not_dvd]
    intro dvd
    obtain ⟨b,e⟩ := exists_prime_addOrderOf_dvd_card _ dvd
    have d := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (kill b)
    rw [e,Nat.prime_dvd_prime_iff_eq q.2 p.2] at d
    exact ne (Subtype.ext d)
  rw [unit]
  exact pow_le_one₀ (norm_nonneg _)
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun b _ ↦
      Recipe.norm_term P hs q p.2.ne_zero ha hy (hz b)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta
