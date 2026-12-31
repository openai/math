module

public import OAI.AlgebraicGeometry.Langlands.Stability.Ribbon
public import OAI.AlgebraicGeometry.Langlands.Stability.Cartesian

/-! Linear slopes after recentering an AS class on a small disk. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

open Polynomial

variable {K : Type} [NormedField K]

def Flat (r : ℝ) (f : K[X]) : Prop :=
  ∀ i : ℕ, ‖f.coeff (i+1)‖ * r^(i+1) < ‖f.coeff 0‖

variable [IsUltrametricDist K] {r : ℝ}

lemma Flat.linear (hr : 0 < r) {f : K[X]} (h : Flat r f) {a : K} (ha : r < ‖a‖) :
    Flat r (f * (X + C a)) := by
  intro i
  rw [mul_add,coeff_add,coeff_add,coeff_mul_X,coeff_mul_X_zero,
    coeff_mul_C,coeff_mul_C,zero_add,norm_mul]
  apply lt_of_le_of_lt
  · exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (by positivity)
  rw [norm_mul, max_mul_of_nonneg _ _ (by positivity)]
  apply max_lt
  · rw [pow_succ, ← mul_assoc]
    refine mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ?_ ha hr.le ?_
    · cases i
      · simp
      · exact (h _).le
    · exact lt_of_le_of_lt (by positivity) (h 0)
  · rw [mul_right_comm]
    exact mul_lt_mul_of_pos_right (h i) (hr.trans ha)

variable [IsAlgClosed K]

lemma flat_taylor (hr : 0 < r) {c : K} {f : K[X]} (hf : f ≠ 0)
    (h : ∀ a ∈ f.roots, r < ‖c-a‖) : Flat r (taylor c f) := by
  rw [(IsAlgClosed.splits f).eq_prod_roots]
  generalize f.roots = s at h ⊢
  induction s using Multiset.induction with
  | empty =>
    rw [Multiset.map_zero,Multiset.prod_zero,mul_one,taylor_C]
    intro i
    simpa using norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hf)
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm (X - C a), ← mul_assoc, taylor_mul,
      map_sub,taylor_X,taylor_C, add_sub_assoc, ← map_sub]
    exact (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)).linear hr (h a (by simp))

variable {F : Type} [NormedField F] [IsUltrametricDist F] [NormedAlgebra K F]

def Descending (K : Type) [NormedField K] [NormedAlgebra K F] (x : F) : Prop :=
  ∀ c, ∃ d, ‖x - algebraMap K F d‖ < ‖x - algebraMap K F c‖

variable {x : F}

omit [IsAlgClosed K] [IsUltrametricDist K] [IsUltrametricDist F] in
lemma Descending.pos (hx : Descending K x) (c : K) : 0 < ‖x - algebraMap K F c‖ :=
  let ⟨_,h⟩ := hx c
  (norm_nonneg _).trans_lt h

lemma Descending.flatten (hx : Descending K x) {f : K[X]} (hf : f ≠ 0) :
    ∃ c, Flat ‖x - algebraMap K F c‖ (taylor c f) := by
  classical
  obtain ⟨v,_,h⟩ := Finset.exists_min_image (insert 0 f.roots.toFinset)
    (fun c => ‖x - algebraMap K F c‖) ⟨0,by simp⟩
  obtain ⟨c,hc⟩ := hx v
  refine ⟨c, flat_taylor (hx.pos c) hf fun a ha => ?_⟩
  have w := hc.trans_le (h a (by simp [ha]))
  rwa [← norm_algebraMap' F (c-a), map_sub,
    nclose (x := x - algebraMap K F a)
      (y := algebraMap K F c - algebraMap K F a) (by rwa [sub_sub_sub_cancel_right])]


def Strong (r : ℝ) (g : K[X]) : Prop :=
  ∀ i : ℕ, 1 ≤ i → ‖g.coeff (i+1)‖ * r^i < ‖g.coeff 1‖

variable {p : ℕ} [Fact p.Prime] [CharP K p]

omit [IsUltrametricDist K] [IsAlgClosed K] in
lemma Neat.norm {g : K[X]} (hg : Neat p g) (n i : ℕ) :
    ‖(ribbon p g n).coeff (p^n*i)‖ = ‖g.coeff (i+1)‖^(p^n) := by
  rw [hg.ribbon_coeff,norm_pow,norm_mul]
  by_cases d : p ∣ i+1
  · rw [hg _ d (by omega),norm_zero,zero_mul]
  have hp := Fact.out (p := p.Prime)
  have u : (↑(i+1 : ℕ) : K)^p = ↑(i+1 : ℕ) := map_natCast (frobenius K p) _
  have nz : 0 < ‖(↑(i+1 : ℕ) : K)‖ :=
    norm_pos_iff.mpr (mt (CharP.cast_eq_zero_iff K p _).mp d)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have t : ‖(↑(i+1 : ℕ) : K)‖ = 1 := by
    apply pow_left_inj₀ nz.le zero_le_one (n := m) (by have := hp.one_lt; omega) |>.mp
    change p = m+1 at hm
    rw [one_pow,← mul_left_inj' nz.ne',← pow_succ,← hm,← norm_pow,u,one_mul]
  rw [t,mul_one]

omit [IsUltrametricDist K] [IsAlgClosed K] in
lemma Neat.strong {g : K[X]} (hg : Neat p g) (hr : 0 < r)
    {n : ℕ} (h : Flat r (ribbon p g n)) : Strong r g := by
  intro i hi
  have hp : 0 < p^n := pow_pos (Fact.out : p.Prime).pos n
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero
    (mul_pos hp (show 0 < i from hi)).ne'
  have w := h j
  have z := hg.norm n 0
  rw [mul_zero] at z
  change p^n*i = j+1 at hj
  rw [← hj,hg.norm,z,mul_comm (p^n) i,pow_mul,← mul_pow] at w
  exact (pow_lt_pow_iff_left₀ (by positivity) (norm_nonneg _) hp.ne').mp w

omit [IsUltrametricDist K] [IsAlgClosed K] in
lemma Neat.const {g : K[X]} (hg : Neat p g) {n : ℕ} (h : ribbon p g n = 0) :
    g = C (g.coeff 0) := by
  ext i
  rw [coeff_C]
  cases i with
  | zero => simp
  | succ i =>
    have z := hg.norm n i
    rw [h,coeff_zero,norm_zero] at z
    simp
    by_contra q
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr q) z.symm

variable (p) in
theorem center_AS (hx : Descending K x) (f : K[X]) :
    ∃ (c : K) (g h : K[X]), taylor c f = g + (h^p-h) ∧
      (Strong ‖x - algebraMap K F c‖ g ∨ g = C (g.coeff 0)) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt f.natDegree (Fact.out : p.Prime).one_lt
  by_cases t : ribbon p f n = 0
  · obtain ⟨g,h,N,e,r⟩ := trim p n f hn
    exact ⟨0,g,h,by rwa [taylor_zero], .inr (N.const (r.symm.trans t))⟩
  obtain ⟨c,hc⟩ := hx.flatten t
  obtain ⟨g,h,N,e,r⟩ := trim p n (taylor c f) (by rwa [natDegree_taylor])
  rw [← ribbon_translate,r] at hc
  exact ⟨c,g,h,e,.inl (N.strong (hx.pos c) hc)⟩

end OAI.AlgebraicGeometry.Langlands.Stability
