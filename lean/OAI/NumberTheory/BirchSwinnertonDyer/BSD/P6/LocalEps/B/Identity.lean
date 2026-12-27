module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Perf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Stock.Complete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.AInfTop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TiltExtra

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

namespace B
open Stock Filter
open scoped Topology

variable {I J : Band}


/-!
# Recovering the completion from the abstract annulus

In particular we identify a dense common subring and prove injectivity
of restriction.
-/

lemma allowed (J : Band) (a : TiltInt p) (ha : a ≠ 0) :
    IsUnit (W J (AInf.teich a)) := by
  rw [W_teich]
  exact (Ne.isUnit (fun e => ha (Subtype.ext e))).map (T J)

def center (J : Band) : Raw p →ₐ[ℚ_[p]] B p J where
  __ := Stock.lift (W J) (allowed J)
  commutes' x := lift_commutes_of_bound _
    (fun z => by rw [lift_witt]; exact W_bound ..) x

lemma center_witt (J : Band) (z : AInf p) : center J (witt z) = W J z :=
  lift_witt (W J) (allowed J) z

lemma center_τ (J : Band) (a : Tilt p) : center J (τ a) = T J a := by
  induction a using tilt_induction with
  | int => rw [τ_int, center_witt, W_teich]
  | div a b hb eb e =>
    rw [map_mul, map_mul, map_mul, eb] at e
    exact (hb.isUnit.map (T J)).mul_right_cancel e

lemma center_bound (J : Band) (z : AInf p) : ‖center J (witt z)‖ ≤ 1 := by
  rw [center_witt]; exact W_bound ..

lemma center_limit (J : Band) (c : ℚ_[p]) (a : Tilt p) (z : AInf p) :
    Tendsto (fun n => ∑ i ∈ Finset.range n,
      (c * (p:ℚ_[p])^i) • T J (a * digit z i))
      atTop (𝓝 (center J (c • (τ a * witt z)))) := by
  simpa only [center_τ] using raw_limit (center J) (center_bound J) c a z

lemma dense_center (p : Nat.Primes) (J : Band) : DenseRange (center (p:=p) J) := by
  refine (dense p J).mono (show _ ≤ (center J).toLinearMap.range from ?_)
  exact Submodule.span_le.mpr (by rintro _ ⟨a,rfl⟩; exact ⟨_,center_τ J a⟩)

lemma res_center (h : J ≤ I) (x : Raw p) : res h (center I x) = center J x := by
  obtain ⟨c,a,z,rfl⟩ := raw_shape x
  have := (continuous_res h).continuousAt.tendsto.comp (center_limit I c a z)
  simp only [Function.comp_def, map_sum, map_smul (res h), res_T] at this
  exact tendsto_nhds_unique this (center_limit J c a z)

lemma res_W (h : J ≤ I) (z : AInf p) : res h (W I z) = W J z := by
  rw [← center_witt, res_center, center_witt]

lemma agree_teich {F : Type*} [NormedCommRing F] [NormedAlgebra ℚ_[p] F]
    (f g : AInf p →+* F) (h : ∀ a, f (AInf.teich a) = g (AInf.teich a)) (r : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ r) (hg : ∀ x, ‖g x‖ ≤ r) (x : AInf p) :
    f x = g x := by
  have step (x) : f x - g x = (p:ℚ_[p]) • (f (tail x) - g (tail x)) := by
    calc
      _ = f (AInf.teich (AInf.red x) + p * tail x)
        - g (AInf.teich (AInf.red x) + p * tail x) := by rw [tail_spec]
      _ = _ := by rw [map_add, map_add, h, add_sub_add_left_eq_sub,
        map_mul, map_mul, map_natCast, map_natCast, Algebra.smul_def,
        map_natCast, mul_sub]
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  rw [← zero_mul (r+r)]
  apply ge_of_tendsto ((q_limit p).mul_const _)
  refine Eventually.of_forall fun n => ?_
  change ‖f x - g x‖ ≤ q p ^ n * (r+r)
  induction n generalizing x with
  | zero =>
    rw [pow_zero, one_mul]
    exact (norm_sub_le ..).trans (add_le_add (hf _) (hg _))
  | succ n ih =>
    rw [step, norm_smul, Padic.norm_p, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih _) (q_pos p).le

lemma phi_W (h : J.shift p ≤ I) (z : AInf p) :
    phi h (W I z) = W J (AInf.phi z) := by
  refine agree_teich ((phi h).toRingHom.comp (W I)) ((W J).comp AInf.phi.toRingHom)
    ?_ 1 ?_ (fun _ => W_bound ..) z
  · intro a
    change phi h (W I _) = W J (AInf.phi _)
    rw [AInf.phi_teich, W_teich, W_teich, phi_T]
    rfl
  · intro x
    change ‖phi h (W I x)‖ ≤ _
    rw [norm_phi, res_W]
    exact W_bound ..

lemma gal_norm (g : Gp p) (x : B p J) : ‖g • x‖ = ‖x‖ := by
  simpa using dist_smul g x 0

lemma gal_W (J : Band) (g : Gp p) (z : AInf p) :
    g • W J z = W J (g • z) := by
  refine agree_teich ((MulSemiringAction.toRingHom _ _ g).comp (W J))
    ((W J).comp (MulSemiringAction.toRingHom _ _ g))
    ?_ 1 ?_ (fun _ => W_bound ..) z
  · intro a
    change g • W J _ = W J (g • AInf.teich a)
    rw [← AInf.teich_smul, W_teich, W_teich, gal_T]
    rfl
  · intro x
    change ‖g • W J x‖ ≤ _
    rw [gal_norm]
    exact W_bound ..

lemma norm_pt_T (s : Rad) (a : Tilt p) :
    ‖T (Band.pt s) a‖ = w s a := by
  have := norm_point s {0} (fun _ => a)
  simp at this
  simpa [w] using congrArg (fun x : NNReal => (x : ℝ)) this

lemma norm_T (J : Band) (a : Tilt p) :
    ‖T J a‖ = max (w J.lo a) (w J.hi a) := by
  rw [norm_boundary, res_T, res_T, norm_pt_T, norm_pt_T]

private lemma norm_eq_fill (s : Rad) (n : ℕ) (a : ℕ → Tilt p) :
    ‖∑ i ∈ Finset.range n, ((p:ℚ_[p])^i) • T (Band.pt s) (a i)‖ =
    ‖∑ i ∈ Finset.range n, ((p:ℚ_[p])^i) • Fill.T (Band.pt s) (a i)‖ := by
  let e : ℕ ↪ ℤ := ⟨_, Int.ofNat_injective⟩
  have h := (norm_point s ((Finset.range n).map e) (fun i => a i.toNat)).trans
    (Fill.norm_point s _ _).symm
  simp [e] at h
  exact congrArg (fun x : NNReal => (x : ℝ)) h

lemma norm_pt_W (s : Rad) (z : AInf p) :
    ‖W (Band.pt s) z‖ = Stock.g s z := by
  have h1 := (digit_limit (center (Band.pt s)) (center_bound _) z).norm
  have h2 := (digit_limit (Fill.put (Band.pt s)) (Fill.bound _) z).norm
  simp only [center_τ, center_witt, norm_eq_fill] at h1
  rw [Fill.norm_put, Fill.both_pt, cost_witt] at h2
  exact tendsto_nhds_unique h1 h2

lemma norm_pt_center (s : Rad) (x : Raw p) :
    ‖center (Band.pt s) x‖ = cost s x := by
  obtain ⟨c,a,z,rfl⟩ := raw_shape x
  rw [map_smul, map_mul, norm_smul, norm_mul, center_τ, center_witt, norm_pt_T, norm_pt_W,
    cost_smul, cost_mul, cost_τ, cost_witt]

lemma norm_center (J : Band) (x : Raw p) : ‖center J x‖ = both J x := by
  rw [norm_boundary, res_center, res_center, norm_pt_center, norm_pt_center]; rfl

lemma norm_res_mid {r s t : Rad}
    (hr : Band.pt r ≤ J) (hs : Band.pt s ≤ J) (ht : Band.pt t ≤ J)
    (h : s.val + s.val = r.val + t.val) (x : B p J) :
    ‖res hs x‖ ^ 2 ≤ ‖res hr x‖ * ‖res ht x‖ := by
  induction x using (dense_center p J).induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x => simp only [res_center, norm_pt_center]; exact cost_mid h x

private lemma more_zero {r t : Rad}
    (hr : Band.pt r ≤ J) (ht : Band.pt t ≤ J) (x : B p J) (h : res hr x = 0) :
    ∃ s : Rad, dist s t = dist r t / 2 ∧ ∃ hs : Band.pt s ≤ J, res hs x = 0 := by
  let s : Rad := ⟨(r.val+t.val)/2, by have := r.2; have := t.2; positivity⟩
  have hs : Band.pt s ≤ J := by
    change J.lo.val ≤ (r.val+t.val)/2 ∧ (r.val+t.val)/2 ≤ J.hi.val
    change J.lo.val ≤ r.val ∧ r.val ≤ J.hi.val at hr
    change J.lo.val ≤ t.val ∧ t.val ≤ J.hi.val at ht
    constructor <;> linarith
  refine ⟨s, ?_,hs,?_⟩
  · rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
      show s.val - t.val = (r.val-t.val)/2 by dsimp [s]; ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  · have := norm_res_mid hr hs ht (by dsimp [s]; ring) x
    rw [h, norm_zero, zero_mul] at this
    exact norm_le_zero_iff.mp (by nlinarith)

lemma propagate {r t : Rad}
    (hr : Band.pt r ≤ J) (ht : Band.pt t ≤ J) (x : B p J) (h : res hr x = 0) :
    res ht x = 0 := by
  have cl : t ∈ closure {s : Rad | ∃ hs : Band.pt s ≤ J, res hs x = 0} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n,hn⟩ := ((tendsto_const_nhds (x:=dist r t)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)) |>.eventually (gt_mem_nhds hε)).exists
    change dist r t / 2^n < ε at hn
    induction n generalizing r with
    | zero => exact ⟨r,⟨hr,h⟩, by rw [dist_comm]; simpa using hn⟩
    | succ n ih =>
      obtain ⟨s,ds,hs,e⟩ := more_zero hr ht x h
      exact ih hs e (by rw [ds]; simpa [div_eq_mul_inv, pow_succ, mul_assoc] using hn)
  have bound (y : B p J) : ‖res ht y‖ ≤ ‖y-x‖ := by
    induction y using (dense_center p J).induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih y =>
      rw [res_center, norm_pt_center]
      refine closure_minimal ?_ (isClosed_le (cost_continuous y) continuous_const) cl
      rintro s ⟨hs,e⟩
      have := norm_res hs (center J y - x)
      rwa [map_sub, e, sub_zero, res_center, norm_pt_center] at this
  simpa using bound x

lemma res_injective_impl (h : J ≤ I) : Function.Injective (res (p:=p) h) := by
  intro x y e
  have := res_res h J.pt_lo (x-y)
  rw [map_sub, e, sub_self, map_zero] at this
  rw [← sub_eq_zero, ← norm_eq_zero, norm_boundary,
    propagate _ _ _ this.symm, propagate _ _ _ this.symm]
  simp

lemma phi_full_isometry (p : Nat.Primes) (J : Band) : Isometry (phi (le_refl (J.shift p))) :=
  Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm_sub, ← map_sub, norm_phi, res_refl, ← dist_eq_norm_sub]

lemma phi_bijective_impl (p : Nat.Primes) (J : Band) :
    Function.Bijective (phi (le_refl (J.shift p))) := by
  refine ⟨(phi_full_isometry p J).injective, ?_⟩
  let L := (phi (le_refl (J.shift p))).toLinearMap.range
  have sub : Submodule.span ℚ_[p] (Set.range (T (p:=p) J)) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := (frobeniusEquiv (Tilt p) p).surjective a
    exact ⟨T _ b, show phi _ _ = _ by rw [phi_T, ← hb]; rfl⟩
  intro y
  exact closure_minimal sub (phi_full_isometry p J).isClosedEmbedding.isClosed_range (dense p J y)

lemma norm_of_v {a : Tilt p} {v : ℝ} (h : Tilt.v a = v) : ‖a‖ = (p.val : ℝ)^(-v) := by
  have ha : a ≠ 0 := (valp_lt_top p).mp (h.trans_lt (WithTop.coe_lt_top _))
  have p1 : (1:ℝ) < p.val := by exact_mod_cast p.2.one_lt
  rw [valp_of_ne_zero p ha, WithTop.coe_eq_coe] at h
  rw [Real.rpow_def_of_pos (one_pos.trans p1), ← h, neg_div, neg_neg,
    mul_div_cancel₀ _ (Real.log_pos p1).ne', Real.exp_log (norm_pos_iff.mpr ha)]

lemma norm_flat (p : Nat.Primes) : ‖(pFlat p).val‖ = q p := by
  rw [norm_of_v (v:=1) (v_pFlat p), Real.rpow_neg_one]; rfl

lemma norm_p (p : Nat.Primes) (J : Band) : ‖(p : B p J)‖ = q p := by
  rw [← map_natCast (algebraMap ℚ_[p] (B p J)), norm_algebraMap', Padic.norm_p]; rfl

@[fun_prop] lemma continuous_W (J : Band) : Continuous (W (p:=p) J) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let U : Ideal (AInf p) := {
    carrier := {z | ‖W J z‖ < ε}
    zero_mem' := by simpa using hε
    add_mem' := fun {x y} hx hy => by
      change ‖W J (x+y)‖ < ε
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hx hy)
    smul_mem' := fun x y hy => by
      change ‖W J (x*y)‖ < ε
      rw [map_mul]
      exact lt_of_le_of_lt ((norm_mul_le ..).trans
        (mul_le_of_le_one_left (norm_nonneg _) (W_bound ..))) hy
  }
  let a := AInf.teich (pFlat p)
  have ha : pFlat p ≠ 0 := by
    intro e
    have : ‖(pFlat p).val‖ = 0 := by simp [e]
    exact (q_pos p).ne' ((norm_flat p).symm.trans this)
  have hs : ‖W J a‖ < 1 := by
    rw [W_teich, norm_T, w, w, norm_flat]
    exact max_lt (Real.rpow_lt_one (q_pos p).le (q_lt_one p) J.lo.2)
      (Real.rpow_lt_one (q_pos p).le (q_lt_one p) J.hi.2)
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hε hs
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (q_lt_one p)
  have o : IsOpen (U : Set (AInf p)) := by
    refine AInf.isOpen_of_teich_mem U (pow_ne_zero m ha) ?_ (n:=n) ?_
    · change ‖W J _‖ < ε
      rw [map_pow, map_pow]
      exact (norm_pow_le ..).trans_lt hm
    · change ‖W J _‖ < ε
      rw [map_pow, map_natCast]
      exact (norm_pow_le ..).trans_lt (by rwa [norm_p])
  simp only [dist_zero_right]
  exact o.mem_nhds U.zero_mem

@[fun_prop] lemma continuous_T (J : Band) : Continuous (T (p:=p) J) := by
  have hc : ContinuousOn (T (p:=p) J) {a | ‖a‖ ≤ 1} := by
    rw [_root_.continuousOn_iff_continuous_domRestrict]
    change Continuous (fun a : TiltInt p => T J a.val)
    simp only [← W_teich]
    exact (continuous_W J).comp AInf.continuous_teich
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨b,c,hc0,e⟩ := tilt_clear x
  have hm : {a | ‖a‖ ≤ 1} ∈ 𝓝 (x*c.val) := by
    rw [e]
    refine Metric.mem_nhds_iff.mpr ⟨1,one_pos,fun y hy => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm_sub] at hy
    change ‖y‖ ≤ 1
    rw [← sub_add_cancel y b.val]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hy.le b.property)
  have hm' : ContinuousAt (fun y => T J (y*c.val)) x :=
    (hc.continuousAt hm).comp (f:=fun y => y*c.val) (continuousAt_id.mul continuousAt_const)
  have e' : ContinuousAt (fun y => T J (y*c.val) * T J c.val⁻¹) x :=
    hm'.mul continuousAt_const
  simpa only [← map_mul, mul_inv_cancel_right₀ hc0] using e'

lemma continuous_gal_impl : ContinuousSMul (Gp p) (B p J) := by
  have raw (y : Raw p) : Continuous (fun g : Gp p => g • center J y) := by
    obtain ⟨c,a,z,rfl⟩ := raw_shape y
    simp only [map_smul, map_mul, center_τ, center_witt,
      smul_comm _ c, smul_mul', gal_T, gal_W]
    fun_prop
  refine ⟨continuous_iff_continuousAt.mpr ?_⟩
  intro z
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨y,hy⟩ := (dense_center p J).exists_dist_lt z.2 (by linarith : 0 < ε/3)
  have a : Continuous (fun w : Gp p × B p J => w.1 • center J y) :=
    (raw _).comp continuous_fst
  have b : Continuous (fun w : Gp p × B p J => dist w.2 (center J y)) :=
    continuous_snd.dist continuous_const
  filter_upwards [Metric.tendsto_nhds.mp (a.continuousAt (x:=z)) _ (show 0<ε/3 by linarith),
    (b.continuousAt (x:=z)).eventually (gt_mem_nhds hy)] with w hw hw'
  refine (dist_triangle4 _ (w.1 • center J y) (z.1 • center J y) _).trans_lt ?_
  rw [dist_smul, dist_smul, dist_comm _ z.2]
  change dist w.2 (center J y) < ε/3 at hw'
  linarith

lemma norm_le_sum {ι : Type*} (J : Band) (S : Finset ι) (c : ι → ℚ_[p]) (a : ι → Tilt p)
    (inj : ∀ i ∈ S, ∀ j ∈ S, ‖c i‖ = ‖c j‖ → ‖a i‖ = ‖a j‖ → i = j)
    (i : ι) (hi : i ∈ S) :
    ‖c i • T J (a i)‖ ≤ ‖∑ j ∈ S, c j • T J (a j)‖ := by
  simp only [← center_τ, ← map_smul, ← map_sum, norm_center]
  exact max_le_max (cost_le_sum _ _ _ _ inj i hi) (cost_le_sum _ _ _ _ inj i hi)

/-- Induct by adding with no cancellation even on all subbands. -/
lemma clean_induction (x : B p J) {P : B p J → Prop}
    (atom : ∀ (c : ℚ_[p]) (a : Tilt p), P (c • T J a))
    (add : ∀ x y, P x → P y →
      (∀ {I} (h : I ≤ J), max ‖res h x‖ ‖res h y‖ ≤ ‖res h (x+y)‖) → P (x+y))
    (closed : IsClosed {x | P x}) : P x := by
  have zero : P 0 := by simpa using atom 0 0
  induction x using (dense_center p J).induction_on with
  | hp => exact closed
  | ih x =>
    obtain ⟨c,a,z,rfl⟩ := raw_shape x
    by_cases hc : c = 0
    · simpa [hc]
    apply closed.mem_of_tendsto (center_limit J c a z)
    refine Eventually.of_forall fun n => ?_
    change P _
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Finset.sum_range_succ]
      refine add _ _ ih (atom ..) ?_
      intro I h
      rw [map_add]
      have key (u v : B p I) (hv : ‖v‖ ≤ ‖u+v‖) :
          max ‖u‖ ‖v‖ ≤ ‖u+v‖ := by
        refine max_le ?_ hv
        simpa [max_eq_left hv] using (IsUltrametricDist.norm_add_le_max (u+v) (-v))
      apply key
      simp only [map_sum, map_smul, res_T]
      rw [← Finset.sum_range_succ]
      refine norm_le_sum I _ (fun i => c * (p:ℚ_[p])^i) (fun i => a * digit z i) ?_
        n (Finset.mem_range.mpr (Nat.lt_succ_self n))
      intro i _ j _ e _
      simp only [norm_mul, norm_pow, Padic.norm_p] at e
      exact (pow_right_strictAnti₀ (q_pos p) (q_lt_one p)).injective
        (mul_left_cancel₀ (norm_ne_zero_iff.mpr hc) e)

end B
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
