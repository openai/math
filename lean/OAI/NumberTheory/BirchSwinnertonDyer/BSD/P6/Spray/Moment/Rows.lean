module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment.Cake
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Comets
import Mathlib.NumberTheory.ZetaValues

/-!
# Horizontal integration: rows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.P6.Esis BSD.P6.Esis.Polar
open Complex
open scoped Real

def dust (D t : ℕ) : ℂ :=
  D^t * (t+1).factorial / (2*π*I)^(t+2)

variable {D : ℕ} [NeZero D]

private lemma frost_zero (P : Tile D) (n : ℤ) :
    frost P (tile D ![0,n]) =
      fourier n (↑(((P 0).val : ℝ) / D) : UnitAddCircle) := by
  have h : box P (tile D ![0,n]) = (↑((P 0).val * n : ℤ) : ZMod D) := by
    change P 0 * ↑n - P 1 * ↑(0:ℤ) = _
    simp
  rw [frost,h,ZMod.stdAddChar_coe,fourier_coe_apply]
  push_cast
  congr 1
  ring

private lemma frost_row (P : Tile D) (t : ℕ) :
    HasSum (fun n : ℤ =>
      dust D t * D * frost P (tile D ![0,n]) / n^(t+2))
      (-↑(crumb t D (P 0).val) : ℂ) := by
  have hD : 0 < (D:ℝ) := by exact_mod_cast NeZero.pos D
  have hx : ((P 0).val : ℝ) / D ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by positivity, (div_le_one hD).mpr ?_⟩
    exact_mod_cast (ZMod.val_lt (P 0)).le
  have h := (hasSum_one_div_pow_mul_fourier_mul_bernoulliFun
    (show 2 ≤ t + 2 by omega) hx).mul_left (dust D t * D)
  have he : bernoulliFun (t+2) (((P 0).val : ℝ) / D) =
      algebraMap ℚ ℝ ((Polynomial.bernoulli (t+2)).eval (↑(P 0).val / ↑D)) := by
    rw [bernoulliFun, Polynomial.eval_map, ← Polynomial.eval₂_at_apply,
      map_div₀, map_natCast, map_natCast]
  rw [he] at h
  convert! h using 1
  · funext n; rw [frost_zero]; ring
  · rw [crumb, Nat.factorial_succ, dust, eq_ratCast]
    push_cast
    have hn : ((t+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have ht : (t:ℂ) + 2 ≠ 0 := by exact_mod_cast (show t+2 ≠ 0 by omega)
    rw [show (t:ℂ)+1+1 = t+2 by ring]
    field_simp
    ring

def horizon (D : ℕ) (s : ℝ) : ℂ := I + (D:ℂ)*s

omit [NeZero D] in
@[simp] lemma horizon_im (s) : (horizon D s).im = 1 := by simp [horizon]

def watch (t : ℕ) (c : Tile D → ℂ) (v : Row ℤ) : ℂ :=
  dust D t * D * ∫ s : ℝ in 0..1, comet (t+2) c (horizon D s) v

/-- The residue recipe (before a minus sign) for a combination of
tiles: evaluate the normalized Bernoulli polynomial on each. -/
def psalm (t : ℕ) (M : Label D) (h : Tile D → ℚ) : ℚ :=
  ∑ P, h P * crumb t D (display M P 0).val

lemma psalm_bean (t c : ℕ) (M : Label D) (P : Tile D) :
    psalm t M (bean (t+1) c P) = cake t c (display M P 0) := by
  simp [psalm,bean_succ,dot,sub_mul,Finset.sum_sub_distrib,cake, -nsmul_eq_mul,map_nsmul]

theorem zero_row (M : Label D) (h : Tile D → ℚ) (t : ℕ) :
    HasSum (fun n : ℤ => watch t (glint M h) ![0,n])
      (-↑(psalm t M h) : ℂ) := by
  have hsum := hasSum_sum (s:=Finset.univ)
    (fun P _ => (frost_row (display M P) t).mul_left (h P:ℂ))
  simp only [mul_neg,Finset.sum_neg_distrib] at hsum
  rw [psalm]
  push_cast
  apply hsum.congr_fun
  intro n
  simp [watch,comet,vz,glint_apply]
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

open Filter Topology

/-- Symmetric partial sums (used *inside* glaze for the row calculation). -/
def pan (N : ℕ) : (ℤ → ℂ) →ₗ[ℂ] ℂ where
  toFun f := (∑ i ∈ Finset.range N, (f i + f (-i))) - f 0
  map_add' _ _ := by simp [Finset.sum_add_distrib]; abel
  map_smul' _ _ := by simp [mul_add, mul_sub, Finset.sum_add_distrib, Finset.mul_sum]

lemma pan_tendsto {f : ℤ → ℂ} {v : ℂ} (h : HasSum f v) :
    Tendsto (fun N => pan N f) atTop (𝓝 v) := by
  simpa [pan] using h.nat_add_neg.tendsto_sum_nat.sub (tendsto_const_nhds (x:=f 0))

private lemma pan_step (f : ℤ → ℂ) (k : ℤ) (N : ℕ) :
    pan N (fun n => f (n+k+1) - f (n+k)) = f (N+k) - f (-↑N+k+1) := by
  simp only [pan, LinearMap.coe_mk, AddHom.coe_mk]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_sub_right_comm, ih]
    push_cast
    rw [show (N:ℤ) + 1 + k = N+k+1 by ring, show -((N:ℤ)+1)+k+1 = -↑N+k by ring]
    abel

private lemma pan_diff {f : ℤ → ℂ} (hp : Tendsto f atTop (𝓝 0))
    (hm : Tendsto f atBot (𝓝 0)) (k l : ℤ) :
    Tendsto (fun N => pan N (fun n => f (n+k) - f (n+l))) atTop (𝓝 0) := by
  let g (i : ℤ) (N : ℕ) := pan N (fun n => f (n+i))
  have step (i : ℤ) : Tendsto (fun N => g (i+1) N - g i N) atTop (𝓝 0) := by
    have h₁ := hp.comp (tendsto_atTop_add_const_right _ i tendsto_natCast_atTop_atTop)
    have h₂ := hm.comp (tendsto_atBot_add_const_right _ 1 (tendsto_atBot_add_const_right _ i
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)))
    rw [← sub_self (0:ℂ)]
    apply (h₁.sub h₂).congr
    intro N
    dsimp [g]
    simp only [← map_sub, ← add_assoc]
    exact (pan_step f i N).symm
  suffices Tendsto (fun N => g k N - g l N) atTop (𝓝 0) by
    apply this.congr
    intro N
    unfold g; rw [← map_sub]; rfl
  induction k using Int.inductionOn' (b:=l) with
  | zero => simp
  | succ i _ ih => simpa using (step i).add ih
  | pred i _ ih =>
    simpa only [sub_add_cancel, sub_self, sub_sub_sub_cancel_left] using ih.sub (step (i-1))

omit [NeZero D] in
lemma horizon_deriv (s : ℝ) : HasDerivAt (horizon D) (D:ℂ) s := by
  unfold horizon
  simpa only [ofReal_one, mul_one] using!
    ((((hasDerivAt_id' s).ofReal_comp).const_mul (D:ℂ)).const_add I)

omit [NeZero D] in
lemma continuous_row (t : ℕ) (c : Tile D → ℂ) (v) :
    Continuous (fun s => comet (t+2) c (horizon D s) v) :=
  continuous_iff_continuousAt.mpr fun s =>
    (comet_analytic c (by simp : 0 < (horizon D s).im) v).continuousAt.comp
      (horizon_deriv _).continuousAt

private def prim (t : ℕ) (c : Tile D → ℂ) (k n : ℤ) (s : ℝ) :=
  (-c (tile D ![k,n]) / ((t+1)*k*D)) *
    ((k:ℂ)*horizon D s + n)⁻¹ ^ (t+1)

private lemma prim_deriv (t : ℕ) (c : Tile D → ℂ) (k n : ℤ) (hk : k ≠ 0) (s : ℝ) :
    HasDerivAt (prim t c k n) (comet (t+2) c (horizon D s) ![k,n]) s := by
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have hv : (k:ℂ)*horizon D s + n ≠ 0 := by
    intro h
    apply hk
    simpa using congrArg im h
  have h := ((((horizon_deriv (D:=D) s).const_mul (k:ℂ)).add_const (n:ℂ)).inv hv).pow (t+1)
  unfold prim
  convert! h.const_mul _ using 1
  have ht : (t:ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero t)
  have hD : (D:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
  simp only [Pi.inv_apply, inv_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  change c _ / ((k:ℂ)*horizon D s + n)^(t+2) = _
  rw [pow_add]
  field_simp

omit [NeZero D] in
private lemma prim_shift (t : ℕ) (c : Tile D → ℂ) (k n : ℤ) :
    prim t c k n 1 = prim t c k (n+k*D) 0 := by
  have h : tile D ![k, n + k*D] = tile D ![k,n] := by
    funext i
    fin_cases i
    · rfl
    · change (↑(n+k*D):ZMod D) = ↑n
      simp
  rw [prim, prim, h]
  congr 3
  simp [horizon]
  ring

private lemma prim_tail (t : ℕ) (c : Tile D → ℂ) (k : ℤ)
    {l : Filter ℤ} (h : Tendsto (fun n : ℤ => |(n:ℝ)|) l atTop) :
    Tendsto (fun n => prim t c k n 0) l (𝓝 0) := by
  have hi : Tendsto (fun n : ℤ => ((k:ℂ)*horizon D 0 + n)⁻¹) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_inv]
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono ?_ h)
    intro n
    simpa [horizon] using abs_re_le_norm ((k:ℂ)*horizon D 0 + n)
  have hp := hi.pow (t+1)
  rw [zero_pow (Nat.succ_ne_zero _)] at hp
  let g (v : Tile D) : ℂ := -c v / ((t+1)*k*D)
  obtain ⟨b,hb⟩ := (Set.finite_range fun v => ‖g v‖).bddAbove
  have hg : IsBoundedUnder (· ≤ ·) l (norm ∘ fun n => g (tile D ![k,n])) :=
    ⟨b, eventually_map.mpr (Eventually.of_forall fun _ => hb ⟨_,rfl⟩)⟩
  exact (hp.zero_mul_isBoundedUnder_le hg).congr (fun _ => mul_comm ..)

private lemma nonzero_row (t : ℕ) (c : Tile D → ℂ) (k l : ℤ) (hk : k ≠ 0) :
    Tendsto (fun N => pan N (fun n => watch t c ![k,n+l])) atTop (𝓝 0) := by
  have hf : (fun n => watch t c ![k,n+l]) =
      (dust D t * D) • (fun n => prim t c k (n+(l+k*D)) 0 - prim t c k (n+l) 0) := by
    ext1 n
    rw [watch, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => prim_deriv _ _ _ _ hk s)
      ((continuous_row ..).intervalIntegrable ..),
      prim_shift, add_assoc]
    rfl
  have hp : Tendsto (fun n : ℤ => |(n:ℝ)|) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_abs_self _) tendsto_intCast_atTop_atTop
  have hm : Tendsto (fun n : ℤ => |(n:ℝ)|) atBot atTop := by
    simpa [Function.comp_def] using (hp.comp tendsto_neg_atBot_atTop)
  simp only [hf, map_smul, smul_eq_mul]
  simpa using (pan_diff (prim_tail t c k hp) (prim_tail t c k hm)
    (l+k*D) l).const_mul (dust D t * D)

theorem watch_pan (M : Label D) (h : Tile D → ℚ) (t : ℕ) (k l : ℤ) :
    Tendsto (fun N => pan N (fun n => watch t (glint M h) ![k,n+l])) atTop
      (𝓝 (if k = 0 then -↑(psalm t M h) else 0)) := by
  split
  · subst k; exact pan_tendsto ((Equiv.addRight l).hasSum_iff.mpr (zero_row M h t))
  · exact nonzero_row _ _ _ _ (by assumption)

private lemma pan_avg {ι : Type} [Fintype ι] (N : ℕ) (f : ι → ℤ → ℂ) :
    pan N (fun n => avg fun i => f i n) = avg fun i => pan N (f i) := by
  let L := (pan N).restrictScalars ℝ
  change L _ = avg fun i => L (f i)
  rw [← map_avg]
  congr 1
  ext1
  simp [avg]

lemma flurry_inner {f : ℤ × ℤ → ℂ} {x : ℂ} (hf : HasFlurry f x)
    {g : ℤ → ℂ}
    (hg : ∀ k l, Tendsto (fun N => pan N (fun n => f (k,n+l))) atTop (𝓝 (g k))) :
    HasFlurry g x := by
  obtain ⟨ι,_,_,r,h⟩ := hf
  refine .of_avg (fun i => (r i).1) ?_
  refine h.prod_fiberwise fun k => ?_
  obtain ⟨z,hz⟩ := h.summable.prod_factor k
  convert! hz using 1
  symm
  refine tendsto_nhds_unique (pan_tendsto hz) ?_
  let f' (i : ι) (n : ℤ) := f (k+(r i).1,n+(r i).2)
  change Tendsto (fun N => pan N (fun n => avg fun i => f' i n)) _ _
  simp only [pan_avg]
  exact (tendsto_finsetSum _ (fun i _ => hg _ _)).const_smul _

lemma watch_eval (M : Label D) (h : Tile D → ℚ) (t : ℕ) {x : ℂ}
    (hx : HasFlurry (watch t (glint M h)) x) :
    x = -↑(psalm t M h) := by
  let e : ℤ × ℤ ≃+ Row ℤ := {
    toFun v := ![v.1,v.2]
    invFun w := (w 0,w 1)
    left_inv _ := rfl
    right_inv _ := by funext i; fin_cases i <;> rfl
    map_add' _ _ := by funext i; fin_cases i <;> rfl }
  have q := flurry_inner (hx.comp e) (watch_pan M h t)
  exact q.unique (hasSum_ite_eq _ _).hasFlurry


open MeasureTheory in
private lemma ice_span (t : ℕ) (c : Tile D → ℂ) (hc : ∑ v, c v = 0) :
    HasFlurry (fun v => ∫ s : ℝ in 0..1, comet (t+2) c (horizon D s) v)
      (∫ s : ℝ in 0..1, ice (t+2) c (horizon D s)) := by
  have hh : Continuous (horizon D) :=
    continuous_iff_continuousAt.mpr fun s => (horizon_deriv s).continuousAt
  let g v (s : ℝ) := glaze D (comet (t+2) c (horizon D s)) v
  have hg v : Continuous (g v) := by
    unfold g glaze avg
    exact continuous_const.smul (continuous_finsetSum _ fun _ _ => continuous_row ..)
  obtain ⟨a,ha,_,hb⟩ := comet_normal_glaze (m:=t+2) (by omega) hc
    ((isCompact_Icc (a:=0) (b:=1)).image hh)
    (by rintro _ ⟨s,_,rfl⟩; simp)
  have hn : HasSum (fun v => ∫ s in 0..1, g v s)
      (∫ s : ℝ in 0..1, ice (t+2) c (horizon D s)) := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    refine hasSum_integral_of_dominated_convergence (fun v _ => a v)
      (fun v => (hg v).aestronglyMeasurable) (fun v => ?_) (Eventually.of_forall fun _ => ha)
      (integrable_const _) (Eventually.of_forall fun s => ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hb _ ⟨s,Set.Ioc_subset_Icc_self hs,rfl⟩ _
    · exact (comet_summable_glaze (by omega) hc (by simp)).hasSum
  apply hasFlurry_glaze (D:=D)
  refine hn.congr_fun fun v => ?_
  unfold g glaze avg
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_finsetSum]
  · intro _ _
    exact (continuous_row ..).intervalIntegrable ..

/-- Horizontal integral computed via flurries and the Bernoulli series. -/
theorem horizon_ice (t : ℕ) (M : Label D) {h : Tile D → ℚ} (ho : h 0 = 0) :
    dust D t * D *
        (∫ s : ℝ in 0..1, ice (t+2) (glint M h) (horizon D s)) =
      -↑(psalm t M h) := by
  apply watch_eval
  exact (ice_span t _ (glint_sum_zero ho M)).smul (dust D t * D)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment
