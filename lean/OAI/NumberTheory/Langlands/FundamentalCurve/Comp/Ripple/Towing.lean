module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Treasure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Swell

/-! Carrying a cargo across a local window embedding. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple
open ArithmeticIntersections Arith FundamentalCurve.Toric
open scoped Ac

variable {B : Base} [Venue B] {X Y Z : B.R.Bundle}
variable {H : Axes B.R} {D : BrPkt H} {w : ℝ}


section
variable {A : Type*} [CompleteLattice A] [Ranked A]

lemma drift_rk {x y u : A} (h : x ≤ y) (k : x ≤ u) (v) :
    rk x ≤ rk (y ⊓ v) + gap u v :=
  calc rk x = rk (x ⊓ v) + gap x v := by rw [gap]; ring
       _ ≤ _ := add_le_add (rk_mono (inf_le_inf h le_rfl)) (gap_mono_left k _)

end

lemma Cargo.arrive {q : Nat.Primes} {T : ℝ} {a : Canal X} {t : Till X} {y}
    (hy : Cargo H w a q t y)
    (n : 0 ≤ T) :
    let s := sounding B q T
    ton*(s.time*X.rank)*rk y ≤
      rk (bank s a (lag H w) θ ⊓ s.sp _ (t.demand.tensor y)) := by
  intro s
  obtain ⟨Δ,r,h⟩ := hy.hit
  refine le_trans ?_ (rk_mono
    (le_inf ((s.mono _ inf_le_left).trans (r T n)) (s.mono _ inf_le_right)))
  rw [s.size]
  linear_combination mul_le_mul_of_nonneg_left h (show 0 ≤ s.time from le_max_right ..)

def dribble : ℝ := 0.000001
def towTon : ℝ := 0.000996

def NoLeak (s : Span B) (t : Till X) :=
  gap (t.toll s) (s.sp X t.demand) ≤ dribble * (s.time*X.rank)

lemma no_leak {s : Span B} {t : Till X} (k : t.Clean)
    (n : t.cash ⊤ ≤ dribble * (s.time*X.rank)) : NoLeak s t := by
  have e := t.next_le s ⊤
  have i := (t.claim_one X.rational_top k.bill.rat s).trans n
  rw [Till.loss] at i
  rw [s.top,top_inf_eq,Till.next,top_inf_eq] at i e
  rwa [NoLeak,gap,inf_eq_right.mpr e]

structure Tow (s : Span B) (a : Canal X) (a' : Canal Y) (t : Till X) (t' : Till Y) where
  map : Mor (s.red Y.obj) (s.red X.obj)
  mono : map.Monic
  row (ζ d) : map.push (a'.head s ζ d) ≤ a.head s (ζ^s.r.val) d
  owe : map.push (s.sp Y t'.demand) ≤ t.toll s
  ratio : 0.9999 * X.rank ≤ Y.rank

namespace Tow
variable {s : Span B} {a : Canal X} {a' : Canal Y} {t : Till X} {t' : Till Y}
  (v : Tow s a a' t t')

abbrev tug (Z) := s.place.lftMap Y Z X v.map

omit [Venue B] in
lemma tug_mono (Z) : (v.tug Z).Monic := by
  rw [Mor.monic_iff_ker,tug,Place.lftMap_ker,v.mono.ker,Place.lft_bot]

lemma tug_rect (y) {z} (h : Z.Rational z) :
    (v.tug Z).push (s.sp _ (Sb.tensor y z)) =
      s.L X Z (v.map.push (s.sp Y y)) ⊓ s.R X Z (s.sp Z z) := by
  rw [s.rect]
  exact s.place.canSpec.lftMap_inf_sp _ _ _ _ _ _ _ h _ _

lemma tug_tide {c : Canal Z} (l : c.Law) :
    (v.tug Z).push (bank s a' c θ) ≤ tide s a c := by
  rw [Mor.push_le_iff]
  refine iSup_le fun j => Mor.push_le_iff.mp ?_
  rw [Raft.tile,v.tug_rect _ (l.rat ..)]
  apply le_iSup_of_le j
  rw [s.rect]
  exact inf_le_inf ((s.L X Z).monotone (v.row ..)) le_rfl

lemma tug_demand {z} (h : Z.Rational z) :
    gap ((v.tug Z).push (s.sp _ (t'.demand.tensor z))) (s.sp _ (t.demand.tensor z)) ≤
      rk z * gap (t.toll s) (s.sp X t.demand) := by
  rw [v.tug_rect _ h,s.rect]
  refine (gap_mono_left (inf_le_inf ((s.L X Z).monotone v.owe) le_rfl) _).trans ?_
  rw [←s.gapL X Z h,gap,inf_inf_inf_comm,inf_idem,gap,inf_right_comm]

include v

lemma gain {c : Canal Z} {z} (l : c.Law) (h : Z.Rational z)
    (m : ton*(s.time*Y.rank)*rk z ≤ rk (bank s a' c θ ⊓ s.sp _ (t'.demand.tensor z)))
    (n : NoLeak s t) :
    towTon*(s.time*X.rank)*rk z ≤ rk (tide s a c ⊓ s.sp _ (t.demand.tensor z)) := by
  have i := drift_rk
    (le_trans (Mor.push_mono _ inf_le_left) (v.tug_tide l))
    (Mor.push_mono _ (inf_le_right (b:=s.sp _ (t'.demand.tensor z))))
    (s.sp _ (t.demand.tensor z))
  have eq (u) : rk ((v.tug Z).push u) = rk u := B.R.deg_push_of_monic (v.tug_mono Z) u
  rw [eq] at i
  have k := (v.tug_demand h).trans (mul_le_mul_of_nonneg_left n (rk_nonneg z))
  have coef : towTon+dribble ≤ ton*0.9999 := by norm_num [towTon,dribble,ton]
  have x : 0 ≤ X.rank := B.R.rank_nonneg _
  have y := mul_nonneg (show 0 ≤ s.time from le_max_right ..) (rk_nonneg z)
  linear_combination m + i + k +
    mul_le_mul_of_nonneg_right coef (mul_nonneg x y) +
    mul_le_mul_of_nonneg_left v.ratio (mul_nonneg (show 0 ≤ ton by norm_num [ton]) y)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Tow
