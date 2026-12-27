module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Asymptotic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.CostRank

/-!
# Bootstrapping sharp estimates

A rank-approximation lemma without prior mildness. Suitable when
the problem is stable under padding the scale (asking for higher
accuracy). We converge pointwise at high accuracy; then sum the
differences at sharp prices (after shrinking on low-rank images).
Includes the sum rules also for the exponentially damped series.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Real Filter
namespace BSD.P5

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound P3.Vol
open scoped ENNReal Topology

/-- Scale padding, with the second parameter indexing extra desired
accuracy. -/
@[expose] def boostedScale {I : Type*} (u : I → ℝ) : I × ℝ → ℝ :=
  fun z => |u z.1| + |z.2|

variable {I : Type*} (u : I → ℝ)

lemma pace_boostedScale (z) : pace (boostedScale u z) = pace (u z.1) + |z.2| := by
  rw [pace,boostedScale,abs_of_nonneg (by positivity),pace,add_assoc]

lemma lin_boostedScale : Lin (boostedScale u) (u ∘ Prod.fst) :=
  (Lin.refl _).of_le' fun _ => le_add_of_nonneg_right (abs_nonneg _)

variable {u}

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

private lemma exp_small (x y : ℝ) :
    exp x * (y - x + 1) ≤ exp y :=
  (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos x).le).trans (by
    rw [← exp_add, add_sub_cancel])

private lemma half_budget {x y z : ℝ} (h : x+1 ≤ z) (k : y+1 ≤ z) :
    exp x + exp y ≤ exp z := by
  have e := exp_small x (x+1)
  have f := exp_small y (y+1)
  linarith [exp_le_exp.mpr h, exp_le_exp.mpr k]

namespace Flurry

@[expose] def fee (n : ℕ) := ell n + ell ((n:ℝ)+1)

lemma fee_le (n : ℕ) : fee n ≤ 2*ell n + 1 := by
  unfold fee
  have : ell ((n:ℝ)+1) ≤ ell n + 1 := by
    rw [← exp_le_exp, exp_add,exp_ell,exp_ell,
      abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    nlinarith [add_one_le_exp 1]
  linarith

-- Same telescoping shares as in P3 Weight's sum rule.
lemma budget (s : ℝ) (m : ℕ) :
    ∑ n ∈ Finset.range m, exp (s - fee n) ≤ exp s := by
  let g (n : ℕ) := exp s / (1 + (n:ℝ))
  have h n : exp (s - fee n) = g n - g (n+1) := by
    simp [g,fee,exp_sub,exp_add, abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)]
    field_simp
    ring
  simp only [h,Finset.sum_range_sub']
  exact (sub_le_self _ (by dsimp [g]; positivity)).trans (by simp [g])

/-- Price the sum via individual prices with summable fees. -/
lemma series {X Y : C} {d : ℕ → (X ⟶ Y)} {f : X ⟶ Y} {s b : ℝ}
    (lim : Tendsto (fun m => ∑ n ∈ Finset.range m, d n) atTop (𝓝 f))
    (h : ∀ n, price (d n) (s - fee n) (exp (b - fee n))) :
    price f (s+1) (exp b) :=
  ⟨(exp_pos _).le, ocost_le_of_tendsto lim (lt_add_one s)
    (.of_forall fun m => (price_iff_ocost.mp (price_mono
      (price_sum (fun n _ => h n) (budget s m)) le_rfl (budget b m))).2)⟩

@[expose] def index (u : I → ℝ) (x : I × ℕ) := |u x.1| + ell x.2

lemma pace_index (u : I → ℝ) (x : I × ℕ) :
    pace (index u x) = pace (u x.1) + ell x.2 := by
  rw [pace,index,abs_of_nonneg (by positivity),pace,add_assoc]

lemma lin (u : I → ℝ) : Lin (index u) (u ∘ Prod.fst) := lin_inflate _ _
lemma nat (u : I → ℝ) : ExpLin (index u) (fun x => x.2) := inflate_expLin _ _

private lemma sublinear (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, ∀ n : ℕ, K * ell n ≤ c + δ*n := by
  let r := pace K / δ
  have hr : 0 < r := by unfold r; positivity
  refine ⟨pace K * ell r,fun n => ?_⟩
  have hn : ell n ≤ ell r + n/r := by
    nth_rw 1 [← mul_div_cancel₀ (n:ℝ) hr.ne']
    exact (ell_mul ..).trans (add_le_add le_rfl ((ell_le _).trans
      (abs_of_nonneg (by positivity)).le))
  rw [show δ*n = pace K * (n/r) by unfold r; field_simp,← mul_add]
  gcongr
  exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)

variable {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]
  {X Y : I → C} {d : ∀ i, ℕ → (X i ⟶ Y i)} {f : ∀ i, X i ⟶ Y i}

/-- Exponential decay beats any fixed linear price in the index log. -/
lemma decay (p : Cheap (index u) (fun x => d x.1 x.2))
    {a : I → ℕ → 𝕜} {δ : ℝ} (hδ : 0 < δ) (b : ℝ)
    (ha : ∀ i n, ‖a i n‖ ≤ exp (b - δ*n))
    (lim : ∀ i, HasSum (fun n => a i n • d i n) (f i)) :
    Cheap u f := by
  intro M
  obtain ⟨K,p⟩ := cheap_iff.mp p (|M|+2)
  obtain ⟨c,hc⟩ := sublinear (K+2) hδ
  have h : Lin u (fun i => K*pace (u i) + (c+b+1) + 1) :=
    (((lin_pace u).const_mul _).add (.const _ _)).add (.const _ _)
  refine ⟨_,h,fun i => series (lim i).tendsto_sum_nat (fun n => ?_)⟩
  specialize p (i,n)
  rw [pace_index] at p
  refine price_mono (price_smul p _ ((mul_le_mul_of_nonneg_right (ha i n)
    (exp_pos _).le).trans ?_)) le_rfl (exp_le_exp.mpr ?_)
  · rw [← exp_add,exp_le_exp]
    linarith [fee_le n,hc n]
  · nlinarith [le_abs_self M,abs_nonneg M,one_le_pace (u i),ell_nonneg n,fee_le n]

end Flurry

section
variable {X Y : C}

private lemma shorter {x y : X ⟶ Y} {v : ℝ}
    (a : CostShrink (x - y) (exp (-7*v))) (hv : 4 ≤ v) :
    ocost (x - y) (-2*v) ≤
      ocost x (exp v) + ocost y (exp v) + ENNReal.ofReal (exp (-5*v)) := by
  have hg : ocost (x - y) (exp v+1) ≤ ocost x (exp v) + ocost y (exp v) := by
    rw [sub_eq_add_neg,← ocost_neg y]
    exact ocost_add _ _ (half_budget le_rfl le_rfl)
  rw [show -2*v = (exp v+1) - (exp v+1 + 2*v) by ring]
  refine (a.shrink ..).trans (add_le_add hg (ENNReal.ofReal_le_ofReal ?_))
  have : exp v+1 + 2*v + 1 ≤ exp v * exp v := by nlinarith [add_one_le_exp v]
  rw [abs_of_nonneg (by linarith [exp_pos v])]
  refine (mul_le_mul_of_nonneg_left this (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add]
  exact exp_le_exp.mpr (by linarith)

private structure Eddy (f : X ⟶ Y) (g : ℕ → (X ⟶ Y)) (v : ℝ) : Prop where
  large : 4 ≤ v
  rank (n) : CostShrink (g n - f) (exp (-8*(v+n)))
  cost (n) : ocost (g n) (exp ((v+n)/2)) ≤ ENNReal.ofReal (exp (-6*(v+n)))

variable {f : X ⟶ Y} {g : ℕ → (X ⟶ Y)} {v : ℝ}

private lemma Eddy.lim (h : Eddy f g v) : Tendsto g atTop (𝓝 f) := by
  have V : Tendsto (fun n : ℕ => v+(n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have e (a : ℝ) (ha : a < 0) :
      Tendsto (fun n : ℕ => ENNReal.ofReal (exp (a*(v+n)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_exp_atBot.comp (V.const_mul_atTop_of_neg ha))
  have k := ((e (-6) (by norm_num)).add
    ((ocost_tendsto f).comp (tendsto_exp_atTop.comp V))).add (e (-5) (by norm_num))
  rw [zero_add,zero_add] at k
  refine tendsto_iff_ocost.mpr (fun t =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds k (.of_forall fun _ => bot_le) ?_)
  filter_upwards [V.eventually (eventually_ge_atTop (-t/2))] with n hn
  have vn : 4 ≤ v+n := h.large.trans (le_add_of_nonneg_right (by positivity))
  have s := shorter ((h.rank n).mono (exp_le_exp.mpr (by linarith))) vn
  exact (ocost_mono _ (by linarith)).trans (s.trans
    (add_le_add (add_le_add ((ocost_mono _ (exp_le_exp.mpr
      (by linarith))).trans (h.cost n)) le_rfl) le_rfl))

private lemma Eddy.jump (h : Eddy f g v)
    (ranks : ∀ x : X ⟶ Y, ∃ r, IsCostRank x r) (n : ℕ) :
    price (g (n+1) - g n) (-2*(v+n)) (exp (-4*(v+n))) := by
  have vn : 4 ≤ v+n := h.large.trans (le_add_of_nonneg_right (by positivity))
  have vn' : v+((n+1:ℕ):ℝ) = v+n+1 := by push_cast; ring
  obtain ⟨r,c⟩ := ranks (g (n+1) - g n)
  have b := (h.rank (n+1)).growth.add (h.rank n).growth.neg
  rw [← sub_eq_add_neg,sub_sub_sub_cancel_right] at b
  have d := shorter (c.toCostShrink.mono
    ((c.least b).trans (half_budget (by linarith) (by linarith)))) vn
  refine ⟨(exp_pos _).le,d.trans ?_⟩
  have prev := (ocost_mono _ (s:=exp ((v+n)/2)) (t:=exp (v+n))
    (exp_le_exp.mpr (by linarith))).trans (h.cost n)
  have next := (ocost_mono _ (t:=exp (v+n))
    (exp_le_exp.mpr (by linarith))).trans (h.cost (n+1))
  refine (add_le_add (add_le_add next prev) le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((add_le_add (half_budget (z:= -5*(v+n))
    (by linarith) (by linarith)) le_rfl).trans (half_budget (by linarith) (by linarith)))

private lemma Eddy.price_at (h : Eddy f g v)
    (ranks : ∀ x : X ⟶ Y, ∃ r, IsCostRank x r)
    {s : ℝ} (p : price (g 0) s (exp (-6*v))) :
    price f (|s|+2) (exp (-v)) := by
  have hv := h.large
  have q : price (f - g 0) (0+1) (exp (-2*v)) := by
    refine Flurry.series (d:=fun n => g (n+1) - g n) ?_ (fun n => ?_)
    · simp only [Finset.sum_range_sub]
      exact h.lim.sub_const _
    · have : ell n ≤ n := (ell_le _).trans (Nat.abs_cast _).le
      have := Flurry.fee_le n
      exact price_mono (h.jump ranks n) (by linarith) (exp_le_exp.mpr (by linarith))
  have a := price_add q p (r:=|s|+2) (half_budget
    (by linarith [abs_nonneg s]) (by linarith [le_abs_self s]))
  rw [sub_add_cancel] at a
  exact price_mono a le_rfl (half_budget (by linarith) (by linarith))

end

variable {X Y : I → C} {f : ∀ i, X i ⟶ Y i} {r : Rate}

/-- For padded scale v = 1 + |u| + |n|, suppose we have approximants
up to rank error exp(-8v), of price growing at most according to rate r.
Then we have affordability at rate r for f itself. -/
theorem Affordable.bootstrap
    (ranks : ∀ i (x : X i ⟶ Y i), ∃ a, IsCostRank x a)
    (approx :
      ∃ g : ∀ z : I × ℝ, X z.1 ⟶ Y z.1,
        Affordable r (boostedScale u) g ∧
        ∀ᶠ z in large (boostedScale u),
          CostShrink (g z - f z.1) (exp (-8 * pace (boostedScale u z)))) :
    Affordable r u f := by
  obtain ⟨g,hg,ha⟩ := approx
  obtain ⟨s,hs,pg⟩ := hg 6
  obtain ⟨c,hc⟩ := eventually_large.mp
    (ha.and (hs.poly.eventually_le_exp (a:=1/2) (by norm_num)))
  intro M
  let z (i : I) (n : ℕ) := (i,4+|c| + |M| * pace (u i) + n)
  have lz : Lin u (fun i => boostedScale u (z i 0)) :=
    (Lin.refl u).abs.add (((Lin.const _ (4+|c|)).add
      ((lin_pace _).const_mul _)).add (.const _ _)).abs
  refine ⟨_,(((hs.comp (fun i => z i 0)).mono lz).abs.add (.const _ _ 2)), fun i => ?_⟩
  let v := pace (u i) + (4+|c| + |M| * pace (u i))
  have e n : pace (boostedScale u (z i n)) = v+n := by
    simp only [pace_boostedScale,z,v]
    rw [abs_of_nonneg (by positivity),← add_assoc]
  have vv : 4+|c| ≤ v := (le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_left (pace_pos _).le)
  have cv n : c ≤ pace (boostedScale u (z i n)) := by rw [e]; linarith [le_abs_self c]
  have h : Eddy (f i) (fun n => g (z i n)) v :=
    { large := by linarith [abs_nonneg c]
      rank := fun n => by rw [← e]; exact (hc _ (cv n)).1
      cost := fun n => by
        rw [← e,div_eq_inv_mul,← one_div]
        exact (ocost_mono _ ((le_abs_self _).trans (hc _ (cv n)).2)).trans (pg _).2 }
  have p := pg (z i 0)
  rw [e,Nat.cast_zero,add_zero] at p
  refine price_mono (h.price_at (ranks _) p) le_rfl (exp_le_exp.mpr ?_)
  unfold v
  nlinarith [pace_pos (u i),abs_nonneg c,le_abs_self M]

end BSD.P5

end OAI.NumberTheory.BirchSwinnertonDyer
