module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Trim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Limit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Sensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LenRank

/-!
# Exact masks from rank reduction

Precompose each increment of the coarse mask with a trim.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Log

open _root_.CategoryTheory CategoryTheory Subobject Preadditive
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Topology SharedCat

variable {R : Type*} [Ring R] {L : Plot R} {r : Rank R}
    {I : Type} {b : Budget I} {S : I → Subring R}
    {X Y : I → Raw R}

lemma Complete.tidy (hc : Complete L r) (hs : ∀ i, r.Closed ↑(S i))
    (f : ∀ i, ℕ → (X i ⟶ Y i))
    (hf : L.Tidy b.bump (fun t => S t.1) (fun t => f t.1 t.2))
    (hd : ∀ i n, r.raw (f i (n+1) - f i n) ≤ Real.exp (-scale (b.T i) * n)) :
    ∃ x, L.Tidy b S x ∧ ∀ i, r.TendsRaw (f i) atTop (x i) := by
  obtain ⟨x,hg,t⟩ := hc.raw (X := X) (Y := Y) _ hf.good hd
  exact ⟨x, ⟨hg, fun i => (t i).over (hs i) (fun n => hf.over (i,n))⟩, t⟩

variable {D : Type*} {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]
    {E : SensorSystem R C}

namespace Rank.TendsRaw
variable {Z W : Raw R} {f : ℕ → (Z ⟶ W)} {g : Z ⟶ W}

lemma eval (ht : r.TendsRaw f atTop g) (hm : E.Measures r) (d : D) :
    Tendsto (fun n => (E.len d).rk ((E.eval d).map (f n - g))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => zero_le) (fun _ => hm.rk_le _ d)
  rw [← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal ht

end Rank.TendsRaw

end BSD.Log

namespace BSD.P4.Seed
open _root_.CategoryTheory CategoryTheory Category P2 P3 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace Enhance

abbrev Rate := {C : ℝ // 0 ≤ C}

variable {R : Realization} {p : Nat.Primes}
    (C : Rate) (w : Loom R p) (j : ℕ)

def den := 1 + (Phase.period p)⁻¹ + C.val * (1+w.d)

lemma facts : 1 ≤ den C w ∧ (Phase.period p)⁻¹ ≤ den C w ∧
    C.val * (1+w.d) ≤ den C w := by
  have : 0 ≤ C.val * (1+w.d) :=
    mul_nonneg C.prop (add_nonneg zero_le_one w.h)
  unfold den
  constructor
  · linarith [inv_pos.mpr (Phase.period_pos p)]
  constructor <;> linarith [inv_pos.mpr (Phase.period_pos p)]

lemma pos : 0 < den C w := zero_lt_one.trans_le (facts C w).1

lemma e : Real.exp (-(j:ℝ)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

def fuzz : Fuzz p where
  δ := Real.exp (-(j:ℝ)) / den C w
  pos := div_pos (Real.exp_pos _) (pos ..)
  one := (div_le_one (pos ..)).mpr ((e j).trans (facts C w).1)
  le := (div_le_iff₀ (pos ..)).mpr ((e j).trans
    ((inv_le_iff_one_le_mul₀' (Phase.period_pos p)).mp (facts C w).2.1))


lemma succ : (fuzz C w (j+1)).δ ≤ (fuzz C w j).δ :=
  div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
    (neg_le_neg (by exact_mod_cast Nat.le_succ j))) (pos ..).le

lemma small : C.val * (1+w.d) * (fuzz C w j).δ ≤ Real.exp (-(j:ℝ)) := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (facts C w).2.2 (fuzz C w j).pos.le).trans
    (div_mul_cancel₀ _ (pos ..).ne').le

lemma cheap {I : Type} {B : Budget I} {W : I → Loom R p}
    (h : Loom.OK B W) (k : I → ℕ) (hk : Poly B.v (fun i => k i)) :
    ScaledModerate B.v B.T (fun i => (fuzz C (W i) (k i)).δ⁻¹) := by
  have d : ScaledModerate B.v B.T (fun i => den C (W i)) :=
    (ScaledModerate.const _ _ (1 + (Phase.period p)⁻¹)).add
      ((ScaledModerate.const ..).mul ((ScaledModerate.const _ _ 1).add h))
  apply (d.mul (hk.exp.scaled _)).congr
  intro i
  change _ = (Real.exp _ / _)⁻¹
  rw [inv_div,Real.exp_neg,div_inv_eq_mul]

variable [R.World] (n : ℕ) (s : ℝ) (t : Stamp p)

abbrev Pack := ∀ j, Trim C.val w n s t (fuzz C w j)

variable {C w n s t} (a : Pack C w n s t)

def step (k) := (a k).gain (fuzz C w (k+1))

def approx (j : ℕ) :=
  w.blur n s t (fuzz C w 0) + ∑ k : Fin j, step a k


lemma more (j) : approx a (j+1) = approx a j + step a j := by
  rw [approx,Fin.sum_univ_castSucc, ← add_assoc]
  rfl

lemma drift (j) :
    R.rankA.raw (approx a (j+1) - approx a j) ≤ Real.exp (-(j:ℝ)) := by
  rw [more,add_sub_cancel_left]
  exact ((a j).gain_small _).trans (small ..)

lemma read (hn : 1 ≤ n) (j) :
    (R.eye p n).map (approx a j) =
    (R.eye p n).map (w.blur n s t (fuzz C w j)) := by
  induction j with
  | zero => simp [approx]
  | succ j ih =>
      rw [more,Functor.map_add,ih,step,(a j).gain_eq hn (succ C w j),
        add_sub_cancel]

open Filter Topology

lemma finish (hn : 1 ≤ n) {g} (hg : R.rankA.TendsRaw (approx a) atTop g) :
    (R.eye p n).map g = w.ticket n s (cap p t) := by
  let l := R.eyes.len (p,n)
  have lim : Tendsto (fun j : ℕ => ENNReal.ofReal (Real.exp (-(j:ℝ))))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  rw [← sub_eq_zero, ← l.rk_eq_zero (R.eyes_faithful (p,n)),
    ← nonpos_iff_eq_zero, ← add_zero (0:ENNReal)]
  refine ge_of_tendsto' ((hg.eval R.eyes_measures (p,n)).add lim) (fun j => ?_)

  refine (l.rk_sub_triangle _ ((R.eye p n).map (approx a j)) _).trans
    (add_le_add ?_ ?_)
  · rw [l.rk_sub_comm,← Functor.map_sub]
    exact le_rfl
  · rw [read a hn, ← (a j).err hn]
    exact (l.rk_comp_le_left ..).trans
      ((R.eyes_measures.rk_le _ (p,n)).trans
        (ENNReal.ofReal_le_ofReal ((a j).small.trans (small ..))))


variable {I : Type} {u : I → ℝ} {S : I → Set ℝ} {W : I → Loom R p} {N : I → ℕ}
    (h : Stage u S W N) (l : I → ℝ) (d : I → Stamp p)
include h

abbrev b (u : I → ℝ) := (Budget.basic u).bump

omit [R.World] in
lemma bumped : Stage (b u).v (S ∘ Prod.fst) (W ∘ Prod.fst) (N ∘ Prod.fst) :=
  h.reindex _ (Budget.basic u).le_bump.rel


lemma tidyBlur (C : Rate) (k : I × ℕ → ℕ) (hk : Poly (b u).v (fun i => k i)) :
    Tight R (b u) (S ∘ Prod.fst)
      (fun j => (W j.1).blur (N j.1) (l j.1) (d j.1) (fuzz C (W j.1) (k j))) :=
  let g := bumped h
  g.toNice.blur _ _ (cheap C g.ok k hk) g.poly

lemma showOf (A : ∀ i, Pack C (W i) (N i) (l i) (d i))
    (ha : Tight R (b u) (S ∘ Prod.fst) (fun j => (A j.1 j.2).cut)) :
    Shown R p N u S (fun i => (W i).ticket (N i) (l i) (cap p (d i))) := by
  have k := (Budget.basic u).bump_bound.poly
  have start := tidyBlur h l d C (fun _ => 0) (Poly.const ..)
  have hs : Tight R (b u) (S ∘ Prod.fst) (fun j => step (A j.1) j.2) :=
    ha.comp ((tidyBlur h l d C (fun j => j.2+1)
      (by push_cast; exact k.add (Poly.const ..))).sub (tidyBlur h l d C _ k))
  have hap : Tight R (b u) (S ∘ Prod.fst) (fun j => approx (A j.1) j.2) := by
    refine start.add (Plot.Tidy.sum start.src start.tgt ?_ (fun j (k : Fin j.2) => step (A j.1) k.val)
      (hs.reindex (fun z : Σ j : I × ℕ, Fin j.2 => (z.1.1,z.2.val))
        (Budget.bump_le ((Budget.basic u).le_bump.comp Sigma.fst)
          ((k.comp Sigma.fst).of_le (fun z => ?_)))))

    · simpa using k.moderate.scaled (b u).T
    · simp
  obtain ⟨g,hg,lim⟩ := Complete.tidy R.complete_plot (b := .basic u)
    (S := fun i => R.live (S i))
    (fun i => R.palette_closed _) (fun i => approx (A i)) hap (by
      intro i j
      change _ ≤ Real.exp (-scale 0 * (j:ℝ))
      rw [scale_zero, neg_one_mul]
      exact drift ..)
  exact ⟨g,hg,fun i => finish (A i) (h.pos i) (lim i)⟩

end Enhance

open Enhance

public theorem enhance {R : Realization} [R.World] {p : Nat.Primes}
    (trim : Trims R p) : Clear R p := by
  obtain ⟨c,hc,all⟩ := trim
  let C : Rate := ⟨c,hc⟩
  intro I u S W n h t s low
  obtain ⟨A,ha⟩ := all (bumped h) (s ∘ Prod.fst) (t ∘ Prod.fst) _
    ((low.comp Prod.fst).mono (Budget.basic u).le_bump.rel)
    (cheap C (bumped h).ok Prod.snd (Budget.basic u).bump_bound.poly)
  exact showOf (C := C) h s t (fun i j => A (i,j)) ha

end BSD.P4.Seed

end OAI.NumberTheory.BirchSwinnertonDyer
