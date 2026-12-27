module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Average
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TateVanishing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter
open scoped Topology

variable {K : Subgroup (Gp p)}


namespace B
open IsUltrametricDist

variable {J : Band}

/-!
# Limits of Laurent words

Rather than nesting the closed level images, we look at limits along levels.
-/

def span (u : (B p J)ˣ) : Submodule ℚ_[p] (B p J) :=
  Submodule.span _ (Set.range fun i : ℤ => (u^i).val)

lemma span_self (u : (B p J)ˣ) (i : ℤ) : (u^i).val ∈ span u :=
  Submodule.subset_span ⟨_,rfl⟩

lemma span_mul {u : (B p J)ˣ} {x y} (hx : x ∈ span u) (hy : y ∈ span u) :
    x*y ∈ span u := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ih ik => rw [add_mul]; exact add_mem ih ik
  | smul a _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ih
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    induction hy using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ih ik => rw [mul_add]; exact add_mem ih ik
    | smul a _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ih
    | mem _ h =>
      obtain ⟨j,rfl⟩ := h
      simpa [zpow_add] using span_self u (i+j)

def path (p : Nat.Primes) (J : Band) : Subalgebra ℚ_[p] (B p J) where
  carrier := {x | ∃ f : ℕ → B p J, Tendsto f atTop (𝓝 x) ∧
    ∀ᶠ n in atTop, ∀ u, u.val = X p J n → f n ∈ span u}
  add_mem' := by
    rintro _ _ ⟨f,hf,if'⟩ ⟨g,hg,ig⟩
    refine ⟨_, hf.add hg, ?_⟩
    filter_upwards [if',ig] with n h k u hu
    exact add_mem (h u hu) (k u hu)
  mul_mem' := by
    rintro _ _ ⟨f,hf,if'⟩ ⟨g,hg,ig⟩
    refine ⟨_, hf.mul hg, ?_⟩
    filter_upwards [if',ig] with n h k u hu
    exact span_mul (h u hu) (k u hu)
  algebraMap_mem' c := by
    refine ⟨_, tendsto_const_nhds, ?_⟩
    filter_upwards with n u _
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (by simpa using span_self u 0)

def algebra (p : Nat.Primes) (J : Band) := (path p J).topologicalClosure

lemma closed_algebra (p : Nat.Primes) (J : Band) :
    IsClosed (algebra p J : Set (B p J)) :=
  isClosed_closure

lemma algebra_sub (U : Submodule ℚ_[p] (B p J)) (hu : IsClosed (U : Set (B p J)))
    (base : ∀ᶠ n in atTop, ∀ (u : (B p J)ˣ), u.val = X p J n →
       ∀ i : ℤ, (u ^ i).val ∈ U) :
    (algebra p J : Set (B p J)) ⊆ U := by
  have ht : Tendsto (valX p J.hi) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (pone p))
  refine closure_minimal (s:=(path p J : Set (B p J))) ?_ hu
  rintro x ⟨f,hf,ih⟩
  apply hu.mem_of_tendsto hf
  filter_upwards [base, ih, ht.eventually (gt_mem_nhds zero_lt_one)] with n h ih hn
  obtain ⟨u,he⟩ := isUnit_X_impl n hn
  have hle : span u ≤ U := by
    rw [span, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact h u he i
  exact hle (ih _ he)

lemma recover (J : Band) (z : AInf p) :
    Tendsto (fun n : ℕ => (W J ((AInf.phi ^ (-(n:ℤ))) z)) ^ (p.val^n)) atTop
      (𝓝 (T J (AInf.red z).val)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    ((Stock.q_limit p).comp (tendsto_add_atTop_nat 1))
  let w := (AInf.phi ^ (-(n:ℤ))) z
  have he (a : TiltInt p) (i : ℕ) : (TiltInt.phi ^ (i:ℤ)) a = a^(p.val^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, ringAut_succ, ih, TiltInt.phi_apply, pow_succ, pow_mul]
  have hr : (AInf.red w)^(p.val^n) = AInf.red z := by
    rw [← he, AInf.red_phi_zpow, zpow_neg]; simp
  obtain ⟨b,hb⟩ := dvd_sub_pow_of_dvd_sub (AInf.teich_mod w) n
  rw [← map_pow AInf.teich, hr] at hb
  rw [← map_pow, ← W_teich, ← map_sub, hb, map_mul, map_pow, map_natCast]
  apply (norm_mul_le ..).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (W_bound ..)).trans
  exact (_root_.norm_pow_le ..).trans (by rw [norm_p]; exact le_rfl)

def param (p : Nat.Primes) : Tilt p := (AInf.red (AInf.d p 1)).val

lemma param_ne (p : Nat.Primes) : param p ≠ 0 := fun h =>
  AInf.red_d_ne_zero p 1 (Subtype.ext h)

lemma algebra_param_inv (p : Nat.Primes) (J : Band) :
    T J ((param p)⁻¹) ∈ algebra p J := by
  apply (path p J).le_topologicalClosure
  let v := TUnit J _ (param_ne p)
  have ct := recover J (AInf.d p 1)
  simp only [AInf.phi_zpow_d] at ct
  change Tendsto (fun n => (X p J n)^(p.val^n)) atTop (𝓝 v.val) at ct
  have ht := (NormedRing.inverse_continuousAt v).tendsto.comp ct
  rw [Ring.inverse_unit] at ht
  refine ⟨_,ht,?_⟩
  filter_upwards with n u hu
  rw [Function.comp_apply, ← hu, ← Units.val_pow_eq_pow_val, Ring.inverse_unit,
    ← zpow_natCast, ← zpow_neg]
  exact span_self _ _

lemma path_X (p : Nat.Primes) (J : Band) (m : ℕ) : X p J m ∈ path p J := by
  refine ⟨_,tendsto_const_nhds,?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn u hu
  have ho : 1 ∈ span u := by simpa using span_self u 0
  have pow {x} (h : x ∈ span u) (k : ℕ) : x^k ∈ span u := by
    induction k with
    | zero => rwa [pow_zero]
    | succ k ih => rw [pow_succ]; exact span_mul ih h
  induction hn using Nat.decreasingInduction with
  | self => rw [← hu]; simpa using span_self u 1
  | of_succ _ _ ih =>
    rw [← add_sub_cancel_left 1 (X ..), ← X_step]
    exact sub_mem (pow (add_mem ho ih) _) ho

def generated (p : Nat.Primes) : Subring (TiltInt p) :=
  (Subring.closure (Set.range fun n : ℕ => AInf.red (AInf.d p (1-n)))).topologicalClosure

lemma algebra_generated (J : Band) {a : TiltInt p} (ha : a ∈ generated p) :
    T J a.val ∈ algebra p J := by
  let S : Subring (AInf p) := ⨅ n : ℕ,
    (path p J).toSubring.comap ((W J).comp (AInf.phi ^ (-(n:ℤ))).toRingHom)
  have he : Subring.closure (Set.range fun n : ℕ => AInf.red (AInf.d p (1-n))) ≤
      S.map AInf.red := by
    rw [Subring.closure_le]
    rintro _ ⟨n,rfl⟩
    refine ⟨_, Subring.mem_iInf.mpr (fun m => ?_), rfl⟩
    change W J ((AInf.phi ^ _) _) ∈ path _ _
    rw [AInf.phi_zpow_d, show 1 - (n:ℤ) + -m = 1 - ((n+m:ℕ):ℤ) by omega]
    exact path_X ..
  refine closure_minimal ?_ ((closed_algebra p J).preimage
    ((continuous_T J).comp continuous_subtype_val)) ha
  intro b hb
  obtain ⟨z,hz,rfl⟩ := he hb
  exact (closed_algebra p J).mem_of_tendsto (recover J z) (Eventually.of_forall fun n =>
    (path p J).le_topologicalClosure ((path p J).pow_mem (Subring.mem_iInf.mp hz n) _))

end B
end BSD.P6.LocalEps

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter
open scoped Topology

variable {K : Subgroup (Gp p)}

namespace B

/-! # Cyclotomic generation in the tilt -/

lemma red_const (a : ℤ_[p]) :
    AInf.red (algebraMap ℤ_[p] (AInf p) a) ∈ generated p := by
  refine PadicInt.denseRange_natCast.induction_on a ?_ ?_
  · exact (Subring.isClosed_topologicalClosure _).preimage
      (AInf.continuous_red.comp (continuous_algebraMap _ _))
  · intro n
    rw [map_natCast, map_natCast]
    exact natCast_mem _ _

private lemma generated_exact {m : ℕ} {x : PadicAlgCl p} (hx : x ∈ layer p m) (bx : ‖x‖ ≤ 1) :
    ∃ y : AInf p, AInf.red y ∈ generated p ∧
      (AInf.θ y).val = algebraMap (PadicAlgCl p) (Cp p) x := by
  let V := ((generated p).comap AInf.red).map
    ((algebraMap (CpInt p) (Cp p)).comp AInf.θ)
  let U := V.comap (algebraMap (PadicAlgCl p) (Cp p))
  change x ∈ U
  apply (Subring.closure_le.mpr _) (layer.integral hx bx)
  rintro _ (rfl | ⟨a, ba, rfl⟩)
  · refine ⟨AInf.d p (1-(m+1:ℕ)) + 1, ?_, ?_⟩
    · change AInf.red _ ∈ generated p
      rw [map_add,map_one]
      refine add_mem (subset_closure ?_) (one_mem _)
      exact Subring.subset_closure ⟨_,rfl⟩
    · rw [map_add,map_one]
      change (AInf.θ _).val + 1 = _
      rw [AInf.θ_d_zeta,sub_add_cancel]
  · refine ⟨algebraMap ℤ_[p] _ (⟨a,ba⟩ : ℤ_[p]), red_const _, ?_⟩
    rw [RingHom.comp_apply,AInf.θ_algebraMap,← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply _ ℚ_[p]]
    rfl

lemma generated_fixed (x : TiltInt p)
    (hx : ∀ g ∈ H p, g • x.val = x.val) : x ∈ generated p := by
  have hc : IsClosed (generated p : Set (TiltInt p)) :=
    Subring.isClosed_topologicalClosure _
  apply hc.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  have eq : ‖(p:Cp p)‖ = Stock.q p := by
    rw [← map_natCast (algebraMap ℚ_[p] (Cp p)),norm_algebraMap',Padic.norm_p]
    rfl
  have pos : 0 < ‖(p:Cp p)‖ := eq.symm ▸ Stock.q_pos _
  have lt : ‖(p:Cp p)‖ < 1 := eq.symm ▸ Stock.q_lt_one _
  obtain ⟨n,hn⟩ : ∃ n : ℕ, ‖(p:Cp p)‖^(p.val^n) < ε :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one pos.le lt).comp
      (tendsto_pow_atTop_atTop_of_one_lt p.property.one_lt)).eventually
       (gt_mem_nhds hε) |>.exists
  obtain ⟨m,a,ha,d⟩ := approx_layer (x:=Tilt.coord n x.val)
    (fun g hg => by
      have : g ∈ H p := by rw [mem_H,chiQp_apply,hg]; simp
      rw [← Tilt.coord_smul,hx g this]) pos
  have ba : ‖a‖ ≤ 1 := by
    rw [← norm_algebraMap' (Cp p), ← dist_zero_right]
    refine (IsUltrametricDist.dist_triangle_max _ (Tilt.coord n x.val) _).trans ?_
    rw [dist_comm,dist_zero_right]
    exact max_le (d.trans lt).le ((Tilt.coord_int_iff _ _).mpr x.property)
  obtain ⟨y,hy,ey⟩ := generated_exact ha ba
  refine ⟨(AInf.red y)^(p.val^n), pow_mem hy _, lt_of_le_of_lt ?_ hn⟩
  rw [Subtype.dist_eq,dist_eq_norm]
  apply (Tilt.coord_close x.property ((AInf.red y ^ (p.val^n)).property) _).mp
  change ‖_ - Tilt.coord _ ((AInf.red y).val ^ _)‖ ≤ _
  rw [map_pow,Tilt.coord_pow,← dist_eq_norm]
  rw [← ey] at d
  refine (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le d.le ?_)
  rw [dist_eq_norm, ← map_natCast (algebraMap (CpInt p) (Cp p))]
  exact LocalInt.dvd_iff.mp (AInf.θ_mod y)

lemma eps_gal (g : Gp p) (k : ℕ) (h : chiQp p g = k) :
    g • epsilon p = epsilon p ^ k := by
  rw [← epsPow_natCast,epsilon,smul_epsPow,mul_one]
  congr 1
  apply Subtype.ext
  rw [PadicInt.coe_natCast]; exact h

lemma X_gal_impl (g : Gp p) (k : ℕ) (h : chiQp p g = k) (J : Band) (n : ℕ) :
    g • (1 + X p J n) = (1 + X p J n) ^ k := by
  rw [one_add_X, gal_T, ← map_pow]
  congr 1
  change (g • ((TiltInt.phi ^ _) (epsilon p))).val = _
  rw [ringAut_intertwine _ TiltInt.phi (g • ·)
      (fun x => by simp only [TiltInt.phi_apply,smul_pow']),
    eps_gal _ k h,map_pow]
  rfl

lemma param_fixed (g : Gp p) (hg : g ∈ H p) :
    g • param p = param p := by
  rw [param,AInf.d_one,AInf.u,map_sub,AInf.red_teich,map_one]
  change (g • (epsilon p - 1)).val = _
  rw [smul_sub, eps_gal g 1 (by rw [Nat.cast_one];exact hg),smul_one,pow_one]

lemma scale (x : Tilt p) : ∃ n : ℕ, ‖param p ^ n * x‖ ≤ 1 := by
  have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have h : ‖param p‖ < 1 := by
    rw [param,norm_of_v (AInf.valp_red_d ..)]
    apply Real.rpow_lt_one_of_one_lt_of_neg hp
    rw [neg_lt_zero]
    have : 0 < (p.val:ℝ)-1 := by linarith
    positivity
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h).mul_const ‖x‖
  rw [zero_mul] at t
  simp_rw [norm_mul,norm_pow]
  exact (t.eventually (ge_mem_nhds zero_lt_one)).exists

variable {J : Band}

lemma invariant_dense_impl (x : B p J) (hx : ∀ g : Gp p, chiQp p g = 1 → g • x = x)
    (U : Submodule ℚ_[p] (B p J)) (hU : IsClosed (U : Set (B p J)))
    (base : ∀ᶠ n in Filter.atTop, ∀ (u : (B p J)ˣ), u.val = X p J n →
      ∀ i : ℤ, (u ^ i).val ∈ U) : x ∈ U := by
  have closed : IsClosed (H p : Set (Gp p)) :=
    isClosed_eq (continuous_chiQp p) continuous_const
  let : CompactSpace (H p) := isCompact_iff_compactSpace.mp closed.isCompact
  refine algebra_sub U hU base (fixed_generated _ (closed_algebra ..) ?_ ?_ (sub_H' p) x
    (fun k => hx k k.property))
  · intro a ha
    obtain ⟨n,b⟩ := scale a
    have hz := algebra_generated J (generated_fixed ⟨_,b⟩ (fun g hg => by
      change g • (param p ^ n * a) = _
      rw [smul_mul',smul_pow',param_fixed g hg]
      exact congrArg _ (ha ⟨g,hg⟩)))
    rw [← inv_mul_cancel_left₀ (pow_ne_zero n (param_ne p)) a,map_mul,
      ← inv_pow,map_pow]
    exact mul_mem (pow_mem (algebra_param_inv p J) n) hz
  · intro a
    obtain ⟨n,b⟩ := scale a
    exact ⟨_,pow_ne_zero n (param_ne p),fun k => by
      change k.val • param p ^ n = _
      rw [smul_pow',param_fixed _ k.property], b⟩

end B
end BSD.P6.LocalEps

end OAI.NumberTheory.BirchSwinnertonDyer
