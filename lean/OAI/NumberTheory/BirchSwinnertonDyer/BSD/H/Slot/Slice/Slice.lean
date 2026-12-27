module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Branch

/-!
# Cell-ideal comparisons on slices
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot

open P2 P2.Count P2.Primary Model

open Real NumberField
namespace Slice

section Slab
variable {p : Nat.Primes} {R : Type*} [CommRing R] [Algebra (Ink p) R]
  {a b x : R} {t d : ℝ} {m l q : ℕ}

theorem slab_pow_mul (hx : x ∈ slab p a t) (ht : 0 ≤ t)
    (hd : d ≤ (m + l + 1 - (q:ℝ)) * t) :
    x^m * a^l ∈ slab p (a^q) d := by
  obtain ⟨y,z,rfl⟩ := (mem_slab p).mp hx
  rw [Algebra.smul_def,add_pow,Finset.sum_mul]
  refine Ideal.sum_mem _ fun i hi => ?_
  rw [mul_pow,mul_pow]
  rcases le_or_gt q (i+l) with h|h
  · refine Ideal.mem_of_dvd _ ((pow_dvd_pow a h).trans ?_) (slab_mem p _ d)
    rw [pow_add]
    exact mul_dvd_mul_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
  · have hi : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hq : (i:ℝ)+l+1 ≤ q := by exact_mod_cast h
    have e : d ≤ ((m-i:ℕ):ℝ) * t := hd.trans <| mul_le_mul_of_nonneg_right
      (by rw [Nat.cast_sub hi]; linarith only [hq]) ht
    refine Ideal.mem_of_dvd _ ((map_dvd _ (Ink.shade_dvd p e)).trans ?_) (shade_mem_slab p _ d)
    rw [Ink.shade_nat_mul,map_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_mul_right ..) _) _) _

theorem slab_mul {y : R} (hx : y * a ∈ slab p b d) (hy : x ∈ slab p a d) :
    y*x ∈ slab p b d := by
  obtain ⟨z,w,rfl⟩ := (mem_slab p).mp hy
  rw [Algebra.smul_def,mul_add,← mul_assoc]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx)
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (shade_mem_slab p _ _)))

theorem slab_coprime (h : IsCoprime a b) : slab p a t ⊔ slab p b d = ⊤ := by
  obtain ⟨x,y,e⟩ := h
  rw [Ideal.eq_top_iff_one,← e]
  exact Ideal.add_mem _
    (Ideal.mul_mem_left _ _ ((show slab p a t ≤ _ from le_sup_left) (slab_mem p _ _)))
    (Ideal.mul_mem_left _ _ ((show slab p b d ≤ _ from le_sup_right) (slab_mem p _ _)))

theorem slab_cancel (h : IsCoprime a b) (hx : b*x ∈ slab p a t) :
    x ∈ slab p a t := by
  obtain ⟨y,z,e⟩ := h
  rw [← one_mul x,← e,add_mul,mul_assoc z]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (slab_mem p _ _)))
    (Ideal.mul_mem_left _ _ hx)
theorem slab_pow_le (hx : b ∈ slab p a t) (ht : 0 ≤ t)
    (hd : d ≤ (m + 1 - (q:ℝ)) * t) :
    slab p (b^m) d ≤ slab p (a^q) d := by
  refine (slab_le _).mpr ⟨?_,shade_mem_slab _ _ _⟩
  rw [← mul_one (b^m), ← pow_zero a]
  exact slab_pow_mul hx ht (by rwa [Nat.cast_zero,add_zero])
end Slab

section Geometry
variable {p : Nat.Primes} {r : ℝ} {B C : FreqBox} {j j' : ℤ}

theorem at_band (hr : 0 < r) :
    r ∈ slice p B j ↔ -(j * logPeriod p + log r) ∈ B.band := by
  rw [mem_slice, ← B.exp_mem (mul_pos (stretch_pos ..) hr),
    Real.log_mul (stretch_pos ..).ne' hr.ne', Real.log_zpow]
  rfl

theorem at_slice {t : ℝ} (h : r ∈ slice p B j)
    (ht : t ≤ exp B.x * logPeriod p * r) :
    stretch p j * t ≤ logPeriod p := by
  refine (mul_le_mul_of_nonneg_left ht (stretch_pos ..).le).trans ?_
  calc
    _ = stretch p j * r * (exp B.x * logPeriod p) := by ring
    _ ≤ exp (-B.x) * (exp B.x * logPeriod p) := mul_le_mul_of_nonneg_right
      ((mem_slice ..).mp h).2 (mul_nonneg (exp_pos _).le (logPeriod_pos _).le)
    _ = _ := by rw [exp_neg, inv_mul_cancel_left₀ (exp_pos _).ne']

theorem trans_slice {i : ℤ} (hr : 0 < r)
    (band : (B.trans (i * logPeriod p)).band = C.band)
    (h : r ∈ slice p B j) : r ∈ slice p C (j - i) := by
  rw [at_band hr,← band,B.mem_trans_band,Int.cast_sub,
    show -(((j:ℝ)-i)*logPeriod p + log r) - i*logPeriod p = -(j * logPeriod p + log r)
      by ring]
  exact (at_band hr).mp h

theorem period_unique {x : ℝ}
    (h : -(j * logPeriod p + log r) ∈ Set.Ico x (x + logPeriod p))
    (h' : -(j' * logPeriod p + log r) ∈ Set.Ico x (x + logPeriod p)) : j = j' := by
  suffices (j:ℝ) < j' + 1 ∧ (j':ℝ) < j + 1 by
    have : j < j' + 1 ∧ j' < j + 1 := by exact_mod_cast this
    omega
  constructor <;> apply lt_of_mul_lt_mul_right _ (logPeriod_pos p).le <;>
    linarith only [h.1,h.2,h'.1,h'.2]
end Geometry

section Rounding
variable (σ : Scale) (n : ℕ)
theorem le_round (x : ℝ) : σ.k n * x ≤ rounds σ x n := Nat.le_ceil _
theorem round_le {x : ℝ} (hx : 0 ≤ x) :
    (rounds σ x n : ℝ) ≤ σ.k n * x + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le
end Rounding

variable {F : Level}
section Branch
variable (v : FPlace F)
theorem single_dvd (s : Shade F) {g} (hg : g ∈ s.colors) (j) :
    (.single F g : Shade F).beta v j ∣ s.beta v j := by
  let b : F →+* CPlus v.p := (Shade.single F g).branch v
  have e : s.branch v = b.comp s.incl.toRingHom :=
    RingHom.ext fun x => (congrArg (CPlus.embed v) (s.mem_colors.mp hg x)).symm
  change Twist.raise (Ink v.p) (.id F) (Ink.beta j b) ∣ _
  rw [Twist.raise_id,Shade.beta,e]
  exact Twist.beta_dvd_raise ..

theorem separate {s t : Shade F} (h : Separate v.p s t) (j : ℤ) :
    IsCoprime (s.beta v j) (t.beta v j) := by
  obtain ⟨E,he,un,g,k,hne,rfl,rfl⟩ := h
  obtain ⟨x,hx⟩ := Shade.residue v he un hne
  exact (Echo.coprime_beta j ((Shade.ofTint (.single E k) he).small v) hx).map
    (Twist.raise (Ink v.p) (Level.incl he).toRingHom).toRingHom

theorem inc_coprime (s : Shade F) {x : 𝓞 s.K} (hx : 1 ≤ v.abs (s.τ x)) (j : ℤ) :
    IsCoprime (s.beta v j)
      (Twist.inc (Ink v.p) (RingOfIntegers.mapRingHom s.incl.toRingHom x)) := by
  rw [← Twist.raise_inc]
  exact (Echo.coprime_inc j (s.branch v) (by rwa [s.norm_branch])).map _

private theorem mem_raise {K : Type} [Field K] (f : K →+* F)
    {a b : Twist (Ink v.p) K} {t : ℝ}
    (h : ∃ r s, b = a*r + algebraMap _ _ (Ink.shade v.p t) * s) :
    Twist.raise (Ink v.p) f b ∈ slab v.p (Twist.raise (Ink v.p) f a) t := by
  obtain ⟨r,s,rfl⟩ := h
  rw [map_add,map_mul,map_mul,AlgHom.commutes]
  exact (mem_slab _).mpr ⟨_,_,by rw [Algebra.smul_def]⟩

theorem p_mem (s : Shade F) (j : ℤ) {t : ℝ} (ht : 0 ≤ t)
    (h : stretch v.p j * t ≤ logPeriod v.p) :
    (v.p : Twist (Ink v.p) F) ∈ slab v.p (s.beta v j) t := by
  have e := mem_raise v s.incl.toRingHom (Echo.span_p j (s.branch v) ht h)
  rw [map_natCast] at e
  exact e

theorem turn_mem (a : Route) (ok : a.tint.Good F) (hv : InPart v a.sec)
    (hr : a.Unram) (j i : ℤ) {t : ℝ} (ht : 0 ≤ t)
    (h : stretch v.p j * t ≤ logPeriod v.p)
    (h' : stretch v.p (j-i) * t ≤ logPeriod v.p) :
    (Shade.ofTint (a.turn i) (a.turn_allowed ok i)).beta v (j-i) ∈
      slab v.p ((Shade.ofTint a.tint ok).beta v j) t := by
  cases a with
  | whole p =>
    have hs := (Shade.ofTint .all trivial).small v
    exact mem_raise v _ (Echo.span_echo hs hs (Shade.pair_all v j i) ht h h')
  | single E w g =>
    change E ≤ F at ok
    have hs (b) : Echo.Small (Shade.selected v ok b) :=
      (Shade.ofTint (.single E b) ok).small v
    exact mem_raise v (Level.incl ok).toRingHom (Echo.span_echo (hs _) (hs _)
      (Shade.pair_selected v ok w hv hr g j i) ht h h')
end Branch

variable (σ : Scale) (v : FPlace F)

abbrev RingV := Twist (Ink v.p) F

abbrev ideal (D : ℝ) (B : FreqBox) (s : Shade F) (n : ℕ) (r : ℝ) : Ideal (RingV v) :=
  cellIdeal v.p σ (s.beta v) D B n r

variable (D : ℝ) {B C : FreqBox} {r : ℝ} (n : ℕ)

theorem ideal_single (s : Shade F) {g} (hg : g ∈ s.colors) :
    ideal σ v D B s n r ≤ ideal σ v D B (.single F g) n r :=
  iInf_mono fun _ => iInf_mono fun _ =>
    slab_mono _ (pow_dvd_pow_of_dvd (single_dvd v s hg _) _) le_rfl

theorem ideal_anti (hr : 0 < r) (h : B ≤ C) (s : Shade F) :
    ideal σ v D C s n r ≤ ideal σ v D B s n r :=
  iInf_mono fun _ => le_iInf fun hj =>
    iInf_le_of_le ((at_band hr).mpr (h.1 ((at_band hr).mp hj)))
      (slab_mono _ (pow_dvd_pow _ (rounds_mono h.2 n)) le_rfl)

theorem ideal_coprime {x : ℝ} {s t : Shade F} (hr : 0 < r)
    (hb : B.band ⊆ Set.Ico x (x + logPeriod v.p))
    (hc : C.band ⊆ Set.Ico x (x + logPeriod v.p))
    (h : Disjoint B.band C.band ∨ Separate v.p s t) :
    ideal σ v D B s n r ⊔ ideal σ v D C t n r = ⊤ := by
  unfold ideal
  by_cases he : ∀ j, r ∉ slice v.p B j
  · rw [cell_off _ _ _ _ _ he,top_sup_eq]
  by_cases he' : ∀ j, r ∉ slice v.p C j
  · rw [cell_off _ _ _ _ _ he',sup_top_eq]
  push Not at he he'
  obtain ⟨j,hj⟩ := he
  obtain ⟨j',hj'⟩ := he'
  rw [cell_on _ _ _ _ _ hj,cell_on _ _ _ _ _ hj']
  rw [at_band hr] at hj hj'
  obtain rfl := period_unique (hb hj) (hc hj')
  exact slab_coprime (separate v (h.resolve_left (fun h => Set.disjoint_left.mp h hj hj')) j).pow

theorem ideal_cross (hr : 0 < r)
    (a : Route) (ok : a.tint.Good F) (hv : InPart v a.sec) (hun : a.Unram) (i : ℤ)
    (band : (B.trans (i * logPeriod v.p)).band = C.band)
    (dur : D ≤ B.crossDur v.p C) :
    ideal σ v D C (.ofTint (a.turn i) (a.turn_allowed ok i)) n r ≤
      ideal σ v D B (.ofTint a.tint ok) n r := by
  let t := min (exp B.x) (exp C.x) * logPeriod v.p * r
  have hp := logPeriod_pos v.p
  have ht : 0 ≤ t := by unfold t; positivity
  refine le_iInf₂ fun j hj => ?_
  have hj' := trans_slice hr band hj
  refine iInf₂_le_of_le (j-i) hj' ?_
  refine slab_pow_le (turn_mem v a ok hv hun j i ht (at_slice hj ?_) (at_slice hj' ?_)) ht ?_
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left ..) hp.le) hr.le
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right ..) hp.le) hr.le
  · refine (mul_le_mul_of_nonneg_left dur (by positivity)).trans ?_
    rw [show (σ.k n:ℝ) * r * B.crossDur v.p C =
      (σ.k n*C.h - σ.k n*B.h)*t by unfold FreqBox.crossDur t; ring]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [le_round σ n C.h,round_le σ n B.pos.le]) ht

/-! For the row criterion we shift to a thicker box with
payment by p-powers. Zero starting thickness allowed. -/

@[expose] def drop (x h h' : ℝ) : ℕ :=
  if h < h' then rounds σ ((D / exp x + (h' - h) * logPeriod v.p) / logPeriod v.p) n else 0

theorem pay {s : Shade F} {h h' : ℝ} (hh : 0 ≤ h) (hh' : 0 < h')
    {z : RingV v} (hr : 0 < r)
    (hz : ∀ hh : 0 < h, z ∈ ideal σ v D (B.resize h hh) s n r) :
    (v.p : RingV v)^drop σ v D n B.x h h' * z ∈ ideal σ v D (B.resize h' hh') s n r := by
  rw [drop]
  split
  case isFalse f =>
    have he := not_lt.mp f
    rw [pow_zero,one_mul]
    have he' : B.resize h' hh' ≤ B.resize h (hh'.trans_le he) := ⟨Set.Subset.rfl,he⟩
    exact ideal_anti σ v D n hr he' s (hz (hh'.trans_le he))
  case isTrue =>
    refine Ideal.mem_iInf.mpr fun j => Ideal.mem_iInf.mpr fun hj => ?_
    have he : z ∈ slab v.p (s.beta v j ^ rounds σ h n) (σ.k n * r * D) := by
      rcases hh.eq_or_lt with rfl|hpos
      · simp only [rounds,mul_zero,Nat.ceil_zero,pow_zero]
        exact Ideal.mem_of_dvd _ (one_dvd _) (slab_mem _ _ _)
      · exact Ideal.mem_iInf.mp (Ideal.mem_iInf.mp (hz hpos) j) hj
    have hp := logPeriod_pos v.p
    have ht : 0 ≤ exp B.x * logPeriod v.p * r := by positivity
    change r ∈ slice v.p B j at hj
    refine slab_mul (slab_pow_mul (p_mem v s j ht (at_slice hj le_rfl)) ht ?_) he
    let a := (D / exp B.x + (h'-h)*logPeriod v.p) / logPeriod v.p
    rw [FreqBox.resize_h]
    calc
      _ = (σ.k n * a + σ.k n * h - σ.k n * h') * (exp B.x * logPeriod v.p * r) := by
        unfold a
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        change _ ≤ (rounds σ a n:ℝ) + _ + _ - _
        linarith only [le_round σ n a,le_round σ n h,round_le σ n hh'.le]) ht

theorem ideal_cancel {s : Shade F} {x : 𝓞 s.K} (hx : 1 ≤ v.abs (s.τ x)) {z : RingV v}
    (hz : Twist.inc _ (RingOfIntegers.mapRingHom s.incl.toRingHom x) * z ∈ ideal σ v D B s n r) :
    z ∈ ideal σ v D B s n r :=
  Ideal.mem_iInf.mpr fun j => Ideal.mem_iInf.mpr fun h =>
    slab_cancel (inc_coprime v s hx j).pow_left (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hz j) h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Slice
