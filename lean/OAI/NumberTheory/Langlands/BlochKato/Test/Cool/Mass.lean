module

public import OAI.NumberTheory.Langlands.BlochKato.Test.Basics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Zero weight: clean averaging of primes

Interval estimates, including deletion of taper regions. Cumulative PNT suffices, via
an elementary partial summation; uniformity is needed over affine translates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Test

namespace Cool

open Filter MeasureTheory Set
open scoped Topology Classical

variable {P : Type}

def mass (D : Finset P) (q w : P → ℝ) (E : Set ℝ) :=
  ∑ p ∈ D, if q p ∈ E then w p else 0

/-- Averaging over a fixed scaled range of primes. -/
structure Clean (D : Finset P) (q w : P → ℝ) (s : Scale) (d ψ : ℝ) : Prop where
  upper (E : Set ℝ) (a b : ℝ) (h : a ≤ b)
      (sub : E ⊆ Icc a b) :
    mass D q w E ≤ d*(b-a) + ψ
  lower (E : Set ℝ) (a b : ℝ) (ha : 1 ≤ a) (h : a ≤ b) (hb : b ≤ 10)
      (f g : ℝ → ℝ) (hf : Scale.Expands f) (hg : Scale.Expands g)
      (sub : ∀ x ∈ Ioo a b, f x ∉ s.rim → g x ∉ s.rim → x ∈ E) :
    d*(b-a) - ψ ≤ mass D q w E
  rim (E : Set ℝ) (f : ℝ → ℝ) (hf : Scale.Expands f)
      (sub : ∀ x ∈ E, f x ∈ s.rim) :
    mass D q w E ≤ ψ

section

variable {D : Finset P} {q w : P → ℝ} (hw : ∀ p ∈ D, 0 ≤ w p)
include hw

lemma mass_nonneg (E) : 0 ≤ mass D q w E :=
  Finset.sum_nonneg fun p hp => by split <;> [exact hw p hp; exact le_rfl]

lemma mass_mono {E F} (h : ∀ p ∈ D, q p ∈ E → q p ∈ F) :
    mass D q w E ≤ mass D q w F := by
  apply Finset.sum_le_sum
  intro p hp
  split
  · rw [ite_eq_left (h p hp ‹_›)]
  · split <;> [exact hw p hp; exact le_rfl]

lemma mass_union_le (E F) : mass D q w (E ∪ F) ≤ mass D q w E + mass D q w F := by
  rw [mass,mass,mass,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  by_cases e : q p ∈ E <;> by_cases f : q p ∈ F <;> simp [e,f,hw p hp]

lemma mass_cover {I : Type} (K : Finset I) (U : I → Set ℝ) (E)
    (h : ∀ x ∈ E, ∃ k ∈ K, x ∈ U k) : mass D q w E ≤ ∑ k ∈ K, mass D q w (U k) := by
  simp only [mass]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro p hp
  have nn (k : I) : 0 ≤ (if q p ∈ U k then w p else 0) := by
    split <;> [exact hw p hp; exact le_rfl]
  split
  · obtain ⟨k,hk,hx⟩ := h _ ‹_›
    simpa only [ite_eq_left hx] using Finset.single_le_sum (fun k _ => nn k) hk
  · exact Finset.sum_nonneg (fun k _ => nn k)

end

private theorem clean_of_cells {D : Finset P} {q w : P → ℝ} (hw : ∀ p ∈ D, 0 ≤ w p)
    (hq : ∀ p ∈ D, q p ∈ Icc 1 10) {s : Scale} {J d ψ : ℝ} (hs : s.Good J)
    (hd : d ∈ Icc 0 2) (hψ : 1024*s.φ ≤ ψ)
    (up : ∀ a b, 1 ≤ a → a ≤ b → b ≤ 10 →
      mass D q w (Icc a b) ≤ (d+s.φ)*(b-a)+s.φ/s.N)
    (dn : ∀ a b, 1 ≤ a → a ≤ b → b ≤ 10 →
      (d-s.φ)*(b-a)-s.φ/s.N ≤ mass D q w (Ioo a b)) :
    Clean D q w s d ψ := by
  have hs' := hs.fraction.1
  have np := hs.N_cast_pos
  have n1 : (1:ℝ) ≤ s.N := by exact_mod_cast hs.N_pos
  have wn := add_nonneg hd.1 hs'.le
  have crop (E : Set ℝ) (a b : ℝ) (h : a ≤ b) (sub : E ⊆ Icc a b) :
      mass D q w E ≤ (d+s.φ)*min (b-a) 9 + s.φ/s.N := by
    set l := max 1 a
    set r := min 10 b
    calc
      _ ≤ mass D q w (Icc l r) := mass_mono hw fun p hp he =>
          ⟨max_le (hq p hp).1 (sub he).1, le_min (hq p hp).2 (sub he).2⟩
      _ ≤ _ := by
        by_cases g : l ≤ r
        · refine (up _ _ (le_max_left ..) g (min_le_left ..)).trans
            (add_le_add_left (mul_le_mul_of_nonneg_left (le_min ?_ ?_) wn) _)
          · exact sub_le_sub (min_le_right ..) (le_max_right ..)
          · exact (sub_le_sub (min_le_left ..) (le_max_left ..)).trans (by norm_num)
        · have hz : mass D q w (Icc l r) = 0 := by simp [Icc_eq_empty g, mass]
          rw [hz]
          have : 0 ≤ b-a := sub_nonneg.mpr h
          positivity
  have rim (f) (hf : Scale.Expands f) : mass D q w (f ⁻¹' s.rim) ≤ 300*s.φ := by
    obtain ⟨a,ha⟩ := Scale.rim_cover hs hf
    have hk : 0 ≤ 4*s.φ/s.N := by positivity
    have we : d+s.φ ≤ 3 := by linarith only [hd.2,hs.fraction.2]
    refine (mass_cover hw _ (fun k => Icc (a k) (a k + 4*s.φ/s.N)) _ ha).trans
      ((Finset.sum_le_sum (g := fun _ => 13*s.φ/s.N) ?_).trans ?_)
    · intro k _
      apply le_trans (crop _ (a k) _ (by linarith only [hk]) le_rfl)
      rw [add_sub_cancel_left]
      calc
        _ ≤ (d+s.φ)*(4*s.φ/s.N) + s.φ/s.N :=
          add_le_add_left (mul_le_mul_of_nonneg_left (min_le_left ..) wn) _
        _ ≤ 3*(4*s.φ/s.N) + s.φ/s.N := by gcongr
        _ = _ := by ring
    · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      push_cast
      rw [←mul_div_assoc, div_le_iff₀ np]
      nlinarith only [hs',n1]
  have ne : s.φ/s.N ≤ s.φ := (div_le_iff₀ np).mpr (le_mul_of_one_le_right hs'.le n1)
  constructor
  · intro E a b h sub
    refine (crop E a b h sub).trans ?_
    linarith only [hs',hψ,ne,
      mul_le_mul_of_nonneg_left (min_le_left (b-a) 9) hd.1,
      mul_le_mul_of_nonneg_left (min_le_right (b-a) 9) hs'.le]
  · intro E a b ha h hb f g hf hg sub
    have hi : Ioo a b ⊆ E ∪ ((f ⁻¹' s.rim) ∪ (g ⁻¹' s.rim)) := by
      intro x hx
      by_cases hf : f x ∈ s.rim
      · exact Or.inr (Or.inl hf)
      by_cases hg : g x ∈ s.rim
      · exact Or.inr (Or.inr hg)
      exact Or.inl (sub x hx hf hg)
    have hc := ((dn a b ha h hb).trans (mass_mono hw (fun _ _ hx => hi hx))).trans
      (mass_union_le hw ..)
    linarith only [hc, mass_union_le hw (q:=q) (f ⁻¹' s.rim) (g ⁻¹' s.rim),
      rim f hf, rim g hg, ne,hψ,hs',
      mul_le_mul_of_nonneg_left (show b-a ≤ 9 by linarith only [ha,hb]) hs'.le]
  · intro E f hf sub
    exact le_trans (mass_mono hw (fun p _ => sub (q p))) ((rim f hf).trans
      (by linarith only [hψ,hs']))

private def inc (s : Scale) (u v : ℝ) := (Ici u).indicator (fun x => s.B x * v)

private lemma inc_integrable (s : Scale) (a b u v : ℝ) :
    IntegrableOn (inc s u v) (Icc a b) :=
  ((s.continuous_B.mul continuous_const).integrableOn_Icc).indicator measurableSet_Ici

private lemma inc_integral (s : Scale) (hx : 0 < s.X) (a b u v : ℝ) (hab : a ≤ b) :
    (∫ x in Icc a b, inc s u v x) + (inc s u v b-inc s u v a) / s.X =
      if u ∈ Ioc a b then s.B u * v / s.X else 0 := by
  rw [inc, setIntegral_indicator measurableSet_Ici, show Icc a b ∩ Ici u = Icc (max a u) b by
    ext; simp; tauto]
  by_cases hub : u ≤ b
  · have hd (x) : HasDerivAt (fun x => -(s.B x*v)/s.X) (s.B x*v) x := by
      have g := ((((hasDerivAt_id' x).mul_const s.X).neg.exp.mul_const v).neg).div_const s.X
      have e : s.B x * v = -(Real.exp (-(x*s.X)) * -(1*s.X) * v)/s.X := by
        unfold Scale.B; field_simp
      rw [e]
      exact g
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (max_le hab hub),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ _ => hd _)
        ((s.continuous_B.mul continuous_const).intervalIntegrable ..)]
    by_cases hua : u ≤ a
    · simp only [max_eq_left hua, indicator_of_mem (mem_Ici.mpr hua),
        indicator_of_mem (mem_Ici.mpr hub), mem_Ioc, ite_eq_right (show ¬ (a < u ∧ u ≤ b)
          from fun h => hua.not_gt h.1)]
      ring
    · simp only [max_eq_right (not_le.mp hua).le, indicator_of_notMem (mt mem_Ici.mp hua),
        indicator_of_mem (mem_Ici.mpr hub), ite_eq_left (mem_Ioc.mpr ⟨not_le.mp hua,hub⟩)]
      ring
  · have hua : ¬ u ≤ a := fun h => hub (h.trans hab)
    simp [hub, hua]

private lemma sum_bounds (F : Finset P) (q v : P → ℝ) {s : Scale} (hx : 0 < s.X)
    (a b d η : ℝ) (hab : a ≤ b)
    (close : ∀ x ∈ Icc a b, (∑ p ∈ F, inc s (q p) (v p) x) ∈ Icc (d-η) (d+η)) :
    mass F q (fun p => s.B (q p)*v p /s.X) (Ioc a b) ∈
      Icc ((d-η)*(b-a)-2*η/s.X) ((d+η)*(b-a)+2*η/s.X) := by
  let f := fun x => ∑ p ∈ F, inc s (q p) (v p) x
  have val : mass F q (fun p => s.B (q p)*v p /s.X) (Ioc a b) =
      (∫ x in Icc a b, f x) + (f b - f a)/s.X := by
    unfold f
    rw [integral_finsetSum F (fun p _ => inc_integrable ..),
      ← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
    simp_rw [inc_integral s hx _ _ _ _ hab]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : q x ∈ Ioc a b <;> simp [h]
  have hf : IntegrableOn f (Icc a b) := integrable_finsetSum _ (fun p _ => inc_integrable ..)
  have g (d : ℝ) : IntegrableOn (fun _ => d) (Icc a b) := continuous_const.integrableOn_Icc
  change ∀ x ∈ Icc a b, f x ∈ Icc (d-η) (d+η) at close
  have lo := setIntegral_mono_on (g (d-η)) hf measurableSet_Icc (fun x h => (close x h).1)
  have hi := setIntegral_mono_on hf (g (d+η)) measurableSet_Icc (fun x h => (close x h).2)
  rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul,
    mul_comm (b-a)] at lo hi
  have fa := close a (left_mem_Icc.mpr hab)
  have fb := close b (right_mem_Icc.mpr hab)
  rw [val]
  constructor
  · rw [sub_eq_add_neg, ← neg_div]
    exact add_le_add lo (div_le_div_of_nonneg_right (by linarith only [fa.2,fb.1]) hx.le)
  · exact add_le_add hi (div_le_div_of_nonneg_right (by linarith only [fa.1,fb.2]) hx.le)

private lemma clean_of_close {F : Finset P} {q v w : P → ℝ}
    {s : Scale} {J d ψ : ℝ} (hs : s.Good J)
    (hd : d ∈ Icc 0 2) (hψ : 1024*s.φ ≤ ψ) (hw : ∀ p ∈ F, 0 ≤ w p)
    (ew : w = fun p => s.B (q p)*v p /s.X)
    (close : ∀ x ∈ Icc (1/2) 10, (∑ p ∈ F, inc s (q p) (v p) x) ∈
      Icc (d-s.φ*s.Δ/2) (d+s.φ*s.Δ/2)) :
    Clean {p ∈ F | q p ∈ Icc 1 10} q w s d ψ := by
  have h1 : s.φ*s.Δ/2 ≤ s.φ := by nlinarith only [hs.fraction.1,hs.width.2]
  have h2 : 2*(s.φ*s.Δ/2)/s.X = s.φ/s.N := by
    have := hs.width.1
    rw [hs.XΔ]
    field_simp
  have eq (E : Set ℝ) (h : E ⊆ Icc 1 10) :
      mass {p ∈ F | q p ∈ Icc 1 10} q w E = mass F q w E := by
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro p hp hn
    exact ite_eq_right (fun e => hn (Finset.mem_filter.mpr ⟨hp,h e⟩))
  have cell (a b : ℝ) (ha : 1/2 ≤ a) (h : a ≤ b) (hb : b ≤ 10) :
      mass F q w (Ioc a b) ∈ Icc ((d-s.φ)*(b-a)-s.φ/s.N) ((d+s.φ)*(b-a)+s.φ/s.N) := by
    rw [ew,←h2]
    refine Icc_subset_Icc ?_ ?_ (sum_bounds F q v hs.X_pos a b d (s.φ*s.Δ/2) h
      (fun x hx => close x (Icc_subset_Icc ha hb hx)))
    · gcongr
    · gcongr
  apply clean_of_cells (fun p hp => hw p (Finset.mem_filter.mp hp).1)
    (fun p hp => (Finset.mem_filter.mp hp).2) hs hd hψ
  · intro a b ha h hb
    rw [eq _ (Icc_subset_Icc ha hb)]
    have hc : Continuous (fun x => (d+s.φ)*(b-x)+s.φ/s.N) := by fun_prop
    apply ge_of_tendsto ((hc.tendsto a).mono_left (nhdsWithin_le_nhds (s:=Iio a)))
    filter_upwards [Ioo_mem_nhdsLT (show 1/2 < a by linarith only [ha])] with x hx
    exact (mass_mono hw (F:= Ioc x b) (fun _ _ e => ⟨hx.2.trans_le e.1,e.2⟩)).trans
      (cell x b hx.1.le (hx.2.le.trans h) hb).2
  · intro a b ha h hb
    rw [eq _ (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha hb))]
    rcases h.eq_or_lt with rfl | h
    · apply le_trans _ (mass_nonneg hw _)
      rw [sub_self,mul_zero]
      exact sub_nonpos.mpr (div_nonneg hs.fraction.1.le hs.N_cast_pos.le)
    have hc : Continuous (fun x => (d-s.φ)*(x-a)-s.φ/s.N) := by fun_prop
    apply le_of_tendsto ((hc.tendsto b).mono_left (nhdsWithin_le_nhds (s:=Iio b)))
    filter_upwards [Ioo_mem_nhdsLT h] with x hx
    exact (cell a x (by linarith only [ha]) hx.1.le (hx.2.le.trans hb)).1.trans
      (mass_mono hw (fun _ _ e => ⟨e.1,e.2.trans_lt hx.2⟩))

def q (i : Input P) (s : Scale) (p : P) := i.len p / s.X

def ν (i : Input P) (s : Scale) (p : P) := i.len p * s.B (q i s p) / s.L

def primes {i : Input P} (hi : i.Good) (s : Scale) :=
  {p ∈ (hi.locallyFinite (10*s.X)).toFinset | q i s p ∈ Icc 1 10}

lemma q_mem {i : Input P} {hi : i.Good} {s : Scale} {p : P}
    (h : p ∈ primes hi s) : q i s p ∈ Icc 1 10 := (Finset.mem_filter.mp h).2

lemma ν_pos {i : Input P} (hi : i.Good) {s : Scale} (hs : s.Good i.J) (p) :
    0 < ν i s p := div_pos (mul_pos (hi.len_pos p) (s.B_pos _)) hs.L_pos

private lemma sum_inc {i : Input P} (hi : i.Good) {s : Scale} (hs : s.Good i.J)
    (r : P → ℝ) {x : ℝ} (hx : x ≤ 10) :
    (∑ p ∈ (hi.locallyFinite (10*s.X)).toFinset,
      inc s (q i s p) (i.J*(i.len p*r p)) x) =
    i.J * (Real.exp (-(x*s.X)) * ∑ p ∈ (hi.locallyFinite (x*s.X)).toFinset, i.len p*r p) := by
  have sub : (hi.locallyFinite (x*s.X)).toFinset ⊆ (hi.locallyFinite (10*s.X)).toFinset :=
    fun _ hp => by
      rw [Set.Finite.mem_toFinset] at *
      exact le_trans hp (mul_le_mul_of_nonneg_right hx hs.X_pos.le)
  have mem (p) : x ∈ Ici (q i s p) ↔ p ∈ (hi.locallyFinite (x*s.X)).toFinset := by
    rw [mem_Ici,q,div_le_iff₀ hs.X_pos,Set.Finite.mem_toFinset]
    rfl
  rw [← Finset.sum_subset sub, Finset.mul_sum, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun p hp => by
      rw [inc,indicator_of_mem ((mem p).mpr hp),Scale.B]
      ring
  · intro p _ hp
    rw [inc, indicator_of_notMem (mt (mem p).mp hp)]

theorem eventually_clean {i : Input P} (hi : i.Good) {T Δ φ d ψ : ℝ} (ht : 0 < T)
    (hd : Δ ∈ Ioo 0 (1/10)) (hf : φ ∈ Ioo 0 (1/4)) (hψ : 1024*φ ≤ ψ)
    (hdens : d ∈ Icc 0 2)
    {r : P → ℝ} (hr : ∀ p, 0 ≤ r p) (pnt : i.Mean hi.locallyFinite r d) :
    ∀ᶠ n : ℕ in atTop,
      let s := Scale.seq i.J T Δ φ n
      Clean (primes hi s) (q i s) (fun p => ν i s p * r p) s d ψ := by
  have lim := (show Tendsto _ _ _ from pnt).const_mul i.J
  rw [mul_div_cancel₀ _ hi.J_pos.ne'] at lim
  have hp := half_pos (mul_pos hf.1 hd.1)
  obtain ⟨a,ha⟩ := eventually_atTop.mp (lim.eventually (Icc_mem_nhds
    (sub_lt_self d hp) (lt_add_of_pos_right d hp)))
  have lim' : Tendsto (fun n => (Scale.seq i.J T Δ φ n).X) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hd.1
  filter_upwards [lim'.eventually (eventually_ge_atTop (2*a)), eventually_gt_atTop 0]
    with n hX hn
  intro s
  have hs : s.Good i.J := Scale.good_seq hi.J_pos ht hd hf hn
  refine clean_of_close (v:=fun p => i.J*(i.len p*r p)) hs hdens hψ
    (fun p _ => mul_nonneg (ν_pos hi hs p).le (hr p)) ?_ ?_
  · funext p
    have l := hs.L_pos
    have j := hi.J_pos
    rw [ν,hs.XL]
    field_simp
  · intro x hx
    rw [sum_inc hi hs r hx.2]
    exact ha (x*s.X) (le_trans (by change 2*a ≤ s.X at hX; linarith only [hX])
      (mul_le_mul_of_nonneg_right hx.1 hs.X_pos.le))

end Cool

end OAI.NumberTheory.Langlands.BlochKato.Test
