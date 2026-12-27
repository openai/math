module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Bark.Sway
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Radius.Funded
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.StockCore

/-!
# Ordinary radius at finite places, and conjugate disks

At algebraic centers, coefficients of sheets of finite étale covers have
positive nonarchimedean radius, with finite-support slope and intercept,
slope uniform over regular functions (for the fixed cover).

There are many ways to prove this. Here is ours:
* Choose a basis over the base, and transform it to functions `y j`
  interpolating on the central fiber (one per sheet there).
* Thus each `y j` is idempotent modulo terms `∑ p j k * y k`,
  with `p j k` functions from the base (after algebraic scalar
  extension), vanishing at the center.
* The `p` are rational functions and can be made Gauss-integral by
  spending some budget in radius.
* Then `y` are themselves Gauss-integral, by elementary induction
  (`Radius.idempotent`). We can now recover all regular functions.

We don't actually transform the basis as a finite-free module over
the extended base; instead we evaluate directly on sheets throughout.

At infinite places Cauchy's inequality suffices, with slope depending
only on puncture clearance on the base at the conjugate center.
`Strip.Guard` packages clearance at that whole Galois orbit.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Laurent Radius Filter _root_.Topology Topology Plate

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)}

namespace Strip
variable (U : Strip K)

lemma K_alg (f : K →+* ℂ) (a : K) : f a ∈ Plate.alg := by
  have ha : a ∈ algebraicClosure ℚ K :=
    (map_mem_algebraicClosure_iff K.val).mp
      (mem_algebraicClosure_iff.mpr (Algebra.IsAlgebraic.isAlgebraic _))
  exact (map_mem_algebraicClosure_iff f.toRatAlgHom).mpr ha

lemma mem_alg_of_z (f : U.R →+* ℂ) (h : f U.z ∈ Plate.alg) (r : U.R) : f r ∈ Plate.alg := by
  induction r using U.induction with
  | C a => exact K_alg (f.comp U.C) a
  | z => exact h
  | add r s hr hs => rw [map_add]; exact add_mem hr hs
  | mul r s hr hs => rw [map_mul]; exact mul_mem hr hs
  | inv u hu => rw [U.unitInv]; exact inv_mem hu

open Polynomial in
private lemma fund (f : ℂ → U.R →+* ℂ)
    (ha : ∀ r, AnalyticAt ℂ (fun z => f z r) 0)
    (hc : ∀ᶠ z in 𝓝 (0:ℂ), ∀ a, f z (U.C a) = f 0 (U.C a))
    (hz : ∀ᶠ z in 𝓝 (0:ℂ), f z U.z = f 0 U.z + z)
    (hal : f 0 U.z ∈ Plate.alg) :
    ∀ᶠ a in atTop, ∀ r, Funded a (fun z => f z r) := by
  have hp (a : Bill) (p : K[X]) : Funded a (fun z => f z (U.lc p)) := by
    induction p using Polynomial.induction_on' with
    | add p q ih jh =>
      simp only [map_add]
      exact ih.add jh
    | monomial n x =>
      rw [← C_mul_X_pow_eq_monomial]
      simp only [map_mul,map_pow,U.lc_C]
      refine ((Funded.const (U.mem_alg_of_z (f 0) hal (U.C x))).mul
        (((Funded.const hal).add Funded.id).pow n)).congr ?_
      filter_upwards [hc.filter_mono nhdsWithin_le_nhds,hz.filter_mono nhdsWithin_le_nhds]
        with z hc hz
      rw [hc x, show U.lc X = U.z from rfl, hz]; rfl
  have hn z := (U.unit_lc.map (f z)).ne_zero
  filter_upwards [(hp 0 U.p).eventually_inv (ha _) (U.mem_alg_of_z (f 0) hal _) (hn 0)]
    with a hi r
  obtain ⟨n,q,hq⟩ := U.surj r
  refine ((hp a q).mul (hi.pow n)).congr (Eventually.of_forall fun z => ?_)
  change f z (U.lc q) * (f z (U.lc U.p))⁻¹ ^ n = _
  rw [← hq, map_mul, map_pow, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero n (hn z))]

end Strip

namespace Bark
variable {U : Strip K} (X : Bark U.R)

lemma mem_alg_of_z (f : X.S →+* ℂ) (h : f X.z ∈ Plate.alg) (s : X.S) : f s ∈ Plate.alg := by
  let b := (f.comp X.A).codRestrict Plate.alg (U.mem_alg_of_z (f.comp X.A) h)
  have : IsAlgClosed Plate.alg := isAlgClosure_alg.isAlgClosed
  obtain ⟨y,_,he⟩ := X.cov.point_lift b Plate.alg.val.toRingHom (x := f) rfl
  rw [← he]
  exact (y s).2

open Classical in
private lemma dual_turn {I : Type} [Fintype I] (d : Module.Basis I U.R X.S) (a : U.R →+* ℂ)
    (c : X.Leaf a → I → ℂ)
    (h : ∀ j k, ∑ i, c j i * k.val (d i) = if k = j then 1 else 0)
    (x : I → ℂ) (i : I) :
    ∑ j : X.Leaf a, j.val (d i) * (∑ l, c j l * x l) = x i := by
  let L : (X.Leaf a → ℂ) →ₗ[ℂ] ℂ := (X.crown d a).constr ℂ x
  have he l : L (X.crown d a l) = x l := by simp [L]
  have ht : ∑ j : X.Leaf a, j.val (d i) • (∑ l, c j l • X.crown d a l) = X.crown d a i := by
    ext k; simp [crown_apply,h]
  simpa [he] using congrArg L ht

open Finset
private lemma fund_sum {I : Type} [Fintype I] {f : I → ℂ → ℂ} {a : Bill}
    (hf : ∀ i, Funded a (f i)) : Funded a (fun z => ∑ i, f i z) := by
  simpa only [← Finset.sum_apply] using Funded.sum (s := univ) (fun i _ => hf i)

private lemma budget {I : Type} [Fintype I] (d : Module.Basis I U.R X.S)
    (f : ℂ → X.S →+* ℂ) (ha : ∀ s, AnalyticAt ℂ (fun z => f z s) 0)
    (hx : f 0 X.z ∈ Plate.alg)
    (a : Bill) (hf : ∀ r, Funded a (fun z => f z (X.A r))) :
    ∀ᶠ b in atTop, ∀ s, Funded b (fun z => f z s) := by
  classical
  let base z := (f z).comp X.A
  let J := X.Leaf (base 0)
  let o : J := ⟨f 0, rfl⟩
  have hmem (j : J) (s : X.S) : j.val s ∈ Plate.alg :=
    X.mem_alg_of_z _ (by rw [z,X.leaf_A]; exact hx) _
  obtain ⟨v,hv⟩ := X.exists_dual d
  let c (j : J) (i : I) := j.val (v i)
  have hc (j k : J) : ∑ i, c j i * k.val (d i) = if k = j then 1 else 0 := by
    rw [← hv (base 0)]
    exact sum_congr rfl (fun _ _ => mul_comm ..)
  let y (j : J) (z : ℂ) := ∑ i, c j i * f z (d i)
  have hy j : AnalyticAt ℂ (y j) 0 :=
    Finset.analyticAt_fun_sum _ (fun _ _ => analyticAt_const.mul (ha _))
  have hy0 j : coeff 0 (y j) = if o = j then 1 else 0 := (coeff_zero (hy j)).trans (hc j o)
  let r (s : X.S) (j : J) (z : ℂ) :=
    ∑ i, f z (X.A (d.repr s i)) * j.val (d i)
  have hra s j : AnalyticAt ℂ (r s j) 0 :=
    Finset.analyticAt_fun_sum _ (fun _ _ => (ha _).mul analyticAt_const)
  have hr s j : Funded a (r s j) :=
    fund_sum fun _ => (hf _).mul (Funded.const (hmem j _))
  have hr0 s j : r s j 0 = j.val s := (X.eval_eq_sum d _ s j).symm
  have hre s z : ∑ j, r s j z * y j z = f z s := by
    have e i : ∑ j : J, j.val (d i) * y j z = f z (d i) :=
      X.dual_turn d (base 0) c hc _ i
    unfold r
    simp_rw [sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum,e]
    exact (X.eval_eq_sum d (base z) s ⟨f z,rfl⟩).symm
  let p (j k : J) (z : ℂ) :=
    (∑ i, ∑ l, (c j i * c j l) * r (d i*d l) k z) -
        (if k = j then 1 else 0 : ℂ)
  have hsq (j : J) (x : X.S →+* ℂ) :
      (∑ i, ∑ l, (c j i * c j l) * x (d i*d l)) =
        (∑ i, c j i * x (d i)) * (∑ l, c j l * x (d l)) := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [map_mul, mul_mul_mul_comm]
  have hs j k : Starts 1 (p j k) := by
    have hpa : AnalyticAt ℂ (p j k) 0 :=
      (Finset.analyticAt_fun_sum _ (fun _ _ => Finset.analyticAt_fun_sum _
        (fun _ _ => analyticAt_const.mul (hra _ _)))).sub analyticAt_const
    refine (starts_one_iff (starts_holo hpa)).mpr ?_
    rw [coeff_zero hpa]
    unfold p
    simp only [hr0, hsq, hc]
    split <;> ring
  have hp j k : Funded a (p j k) :=
    (fund_sum fun _ => fund_sum fun _ =>
      (Funded.const (mul_mem (hmem j _) (hmem j _))).mul (hr _ _)).sub
      (Funded.const (by split <;> simp))
  have he j z : ∑ k, p j k z * y k z = y j z * y j z - y j z := by
    unfold p
    simp only [sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,_root_.ite_true]
    refine congrArg (· - y j z) ?_
    change _ = (∑ i, c j i * f z (d i)) * _
    rw [← hsq]
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← hre, mul_sum]
    exact sum_congr rfl (fun _ _ => mul_assoc ..)
  filter_upwards [eventually_ge_atTop a,
      eventually_all.mpr (fun j =>
        eventually_all.mpr (fun k => (hp j k).eventually_tight (hs j k)))]
    with b hab ht s
  have hyf (j : J) : Funded b (y j) := by
    refine Funded.of_tight fun v g =>
      idempotent (cash_nonarch v g) y p (fun i => starts_holo (hy i))
        ?_ hs (fun i j => ht i j v g) ?_ j
    · intro i; rw [hy0]; split <;> simp
    · exact fun j => Eventually.of_forall fun z => by
        simp only [Pi.sub_apply, Pi.mul_apply, Finset.sum_apply]
        exact (he j z).symm
  exact (fund_sum fun j => ((hr s j).mono hab).mul (hyf j)).congr
    (Eventually.of_forall (hre s))

lemma Bud.funded {X : Bark U.R} {f : ℂ → X.S →+* ℂ}
    (h : X.Bud f 0) (hx : f 0 X.z ∈ Plate.alg) :
    ∀ᶠ a in atTop, ∀ s, Funded a (fun z => f z s) := by
  obtain ⟨a,ha⟩ := (U.fund (fun z => (f z).comp X.A) (fun _ => h.analytic _) h.const
    (by simpa only [sub_zero] using! h.offset) hx).exists
  exact X.budget (Module.finBasis U.R X.S) f h.analytic hx a ha

end Bark
namespace Strip

variable (U : Strip K)

/-- Puncture clearance at all conjugates, in slope units. -/
@[expose] def Guard (x : ℂ) (a : ℝ) : Prop :=
  ∀ g : GalAbs ℚ, ∃ r, Real.exp (-a) < r ∧
    ∀ w : ℂ, ‖w‖ < r →
      U.p.eval₂ ((signet g).comp U.σ) (signet g x + w) ≠ 0

lemma guard [FiniteDimensional ℚ K] (x : U.U) (hx : (x:ℂ) ∈ Plate.alg) :
    ∃ a, 0 ≤ a ∧ U.Guard x a := by
  have hfin : (Set.range fun g => signet g (x:ℂ)).Finite := by
    have h := finite_signet (f := fun _ : Unit => (x:ℂ))
      ((hush_fixed.mpr hx).mono (fun _ h _ => h))
    exact (h.image fun f => f ()).subset (by rintro _ ⟨g,rfl⟩; exact ⟨_,⟨g,rfl⟩,rfl⟩)
  let F (g : GalAbs ℚ) := ((signet g).comp U.σ).toRatAlgHom
  have hp : (Set.range fun g => (F g, signet g (x:ℂ))).Finite :=
    ((Set.finite_univ (α := K →ₐ[ℚ] ℂ)).prod hfin).subset
      (by rintro _ ⟨g,rfl⟩; exact ⟨Set.mem_univ _, ⟨g,rfl⟩⟩)
  have h : ∀ᶠ a in atTop, ∀ p ∈ Set.range (fun g => (F g, signet g (x:ℂ))),
      ∃ r, Real.exp (-a) < r ∧
        ∀ w : ℂ, ‖w‖ < r → U.p.eval₂ p.1.toRingHom (p.2+w) ≠ 0 := by
    rw [eventually_all_finite hp]
    rintro _ ⟨g,rfl⟩
    have h0 : U.p.eval₂ ((signet g).comp U.σ) (signet g x) ≠ 0 := by
      rw [← Polynomial.hom_eval₂]; exact (map_ne_zero _).mpr x.2
    obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
      ((U.p.continuous_eval₂ _).continuousAt.eventually_ne h0)
    filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hr)]
      with a ha
    exact ⟨r,ha, fun w hw => h (y := signet g (x:ℂ) + w) (by simpa)⟩
  obtain ⟨a,ha,h⟩ := ((eventually_ge_atTop 0).and h).exists
  exact ⟨a,ha, fun g => h _ (Set.mem_range_self g)⟩

open Real in
lemma Guard.root {B : Latch} {a : ℝ} (h : B.plus.Guard 0 a) (e : ℕ+) :
    (B.root e).plus.Guard 0 (a/(e:ℕ)) := by
  intro g
  obtain ⟨r,hr,h⟩ := h g
  rw [map_zero] at h ⊢
  have hp := (exp_pos _).trans hr
  have he : 0 < ((e:ℕ):ℝ) := by positivity
  refine ⟨exp (log r / (e:ℕ)), ?_, fun w hw => ?_⟩
  · rw [exp_lt_exp, ← neg_div, div_lt_div_iff_of_pos_right he, lt_log_iff_exp_lt hp]
    exact hr
  · have hw' : ‖w ^ (e:ℕ)‖ < r := by
      have ht := pow_lt_pow_left₀ hw (norm_nonneg _) e.ne_zero
      rwa [← exp_nat_mul, mul_div_cancel₀ _ he.ne', exp_log hp, ← norm_pow] at ht
    simp only [zero_add] at h ⊢
    change (B.root e).p.eval₂ ((signet g).comp B.σ) w ≠ 0
    rw [B.root_eval₂]
    exact h _ hw'

end Strip

namespace Bark

variable {U : Strip K} {X : Bark U.R}
  {f f' : ℂ → X.S →+* ℂ}

lemma Bud.coeff_map (hf : X.Bud f 0) (hg : X.Bud f' 0)
    (σ : ℂ →+* ℂ) (he : f' 0 = σ.comp (f 0))
    (s : X.S) (n : ℤ) :
    σ (coeff n (fun z => f z s)) = coeff n (fun z => f' z s) := by
  by_cases hn : n < 0
  · rw [coeff_negative (hf.analytic s) hn, coeff_negative (hg.analytic s) hn, map_zero]
  obtain ⟨n,rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat,by omega⟩
  rw [coeff_nat _ (hf.analytic s), coeff_nat _ (hg.analytic s),
    hf.iter, hg.iter, map_div₀, map_natCast, he]
  rfl

open Real in
lemma Bud.bounded_arch (hf : X.Bud f 0)
    (hc : (f 0).comp X.C = U.σ) {a : ℝ} (ha : U.Guard (f 0 X.z) a)
    (s : X.S) (v : IPlace ℚ) (g : GalAbs ℚ) :
    Bounded (cash (.infinite v) g) a (fun z => f z s) := by
  obtain ⟨r,hr,h⟩ := ha g
  have hp := exp_pos (-a)
  obtain ⟨f',hf',he⟩ := X.exists_disk ((signet g).comp (f 0)) (hp.trans hr)
    (by rw [RingHom.comp_assoc,hc]; exact h)
  have ha' z (hz : ‖z‖ ≤ exp (-a)) := (hf'.bud (hz.trans_lt hr)).analytic s
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) (exp (-a))).exists_bound_of_continuousOn
    (f := fun z => f' z s) (fun z hz => (ha' z (by simpa using hz)).continuousAt.continuousWithinAt)
  refine ⟨C, (hf.analytic s).meromorphicAt, fun n => ?_⟩
  rw [cash_arch, hf.coeff_map hf'.zero _ he]
  have h := norm_coeff_le n hp (fun z _ => ha' z) (fun z hz => hC z (by simp [hz]))
  rwa [← rpow_intCast, ← exp_mul, Int.cast_neg, neg_mul_neg] at h

end Bark
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
