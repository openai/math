module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Average

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter
open scoped Topology

variable {K : Subgroup (Gp p)}

open IsUltrametricDist

variable {G E : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup E]

/-- Continuous action. -/
structure Act (G : Type*) [Group G] [TopologicalSpace G]
    (E : Type*) [NormedAddCommGroup E] where
  a : G → E →+ E
  one (x) : a 1 x = x
  mul (g h x) : a (g*h) x = a g (a h x)
  continuous : Continuous (fun v : G × E => a v.1 v.2)

namespace Act
variable (A : Act G E)

def Cross (f : G → E) : Prop := ∀ g h, f (g*h) = f g + A.a g (f h)

@[fun_prop]
lemma continuous_app {X : Type*} [TopologicalSpace X] {g : X → G} {x : X → E}
    (hg : Continuous g) (hx : Continuous x) : Continuous (fun i => A.a (g i) (x i)) :=
  A.continuous.comp (hg.prodMk hx)

def δ : E →+ C(G,E) where
  toFun x := ⟨fun g => A.a g x - x, by fun_prop⟩
  map_add' x y := ContinuousMap.ext fun g => by
    change A.a g _ - _ = _ - _ + (_ - _)
    rw [map_add]; abel
  map_zero' := ContinuousMap.ext fun g => by
    change A.a g _ - _ = 0
    simp

lemma δ_apply (x g) : A.δ x g = A.a g x - x := rfl

lemma δ_continuous : Continuous A.δ := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  unfold Function.uncurry
  simp only [δ_apply]
  fun_prop

lemma cross_delta (x) : A.Cross (A.δ x) := fun g h => by
  rw [δ_apply,δ_apply,δ_apply,mul,map_sub]; abel

lemma cross_sub {f g : C(G,E)} (hf : A.Cross f) (hg : A.Cross g) :
    A.Cross (f - g : C(G,E)) := fun u v => by
  simp only [ContinuousMap.sub_apply,hf u v,hg u v,map_sub]; abel

def sub (H : Subgroup G) : Act H E where
  a g := A.a g.val
  one := A.one
  mul g h := A.mul g h
  continuous := A.continuous_app (continuous_subtype_val.comp continuous_fst) continuous_snd

end Act

/-- Successive approximation. -/
lemma improve [CompleteSpace E] [IsUltrametricDist E]
    (loss : E → ℝ) (hc : Continuous loss) (h : ∀ x, 0 ≤ loss x)
    (b r : ℝ) (hb : 0 ≤ b) (hr : 0 ≤ r) (hr' : r < 1)
    (step : ∀ x, ∃ y, dist y x ≤ b * loss x ∧ loss y ≤ r * loss x) :
    ∃ y, ‖y‖ ≤ b * loss 0 ∧ loss y = 0 := by
  choose S hd hl using step
  let f n := S^[n] 0
  have suc n : f (n+1) = S (f n) := Function.iterate_succ_apply' ..
  have bound n : loss (f n) ≤ r^n * loss 0 := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      rw [suc,pow_succ',mul_assoc]
      exact (hl _).trans (mul_le_mul_of_nonneg_left ih hr)
  have d n : dist (f n) (f (n+1)) ≤ b * loss 0 * r ^ n := by
    rw [dist_comm,suc,mul_assoc,mul_comm (loss 0)]
    exact (hd _).trans (mul_le_mul_of_nonneg_left (bound _) hb)
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hr' d)
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const (loss 0)
  rw [zero_mul] at t
  refine ⟨y, le_of_tendsto' hy.norm ?_, le_antisymm
    (le_of_tendsto_of_tendsto' ((hc.tendsto _).comp hy) t bound) (h _)⟩
  simp_rw [← dist_zero_right]
  intro n
  induction n with
  | zero => simpa [f] using mul_nonneg hb (h 0)
  | succ n ih =>
    refine (IsUltrametricDist.dist_triangle_max ..).trans (max_le ?_ ih)
    rw [dist_comm]
    exact (d n).trans (mul_le_of_le_one_right (mul_nonneg hb (h 0))
      (pow_le_one₀ hr hr'.le))

namespace Act

variable (A : Act K E)

/-- Enough scalar operations to clear cocycles over a subgroup of H'. -/
structure Soft (J : Band) (b : ℝ) where
  w : B p J →+ E →+ E
  one (x) : w 1 x = x
  action (g z x) : A.a g (w z x) = w (g • z) (A.a g x)
  nonneg : 0 ≤ b
  norm (z x) : ‖w z x‖ ≤ b * ‖z‖ * ‖x‖

namespace Soft

variable {A} {b : ℝ} {J : Band} (S : A.Soft J b)

lemma avg (F : Grid K) (z : B p J) (hz : ∀ k ∈ F.N, k • z = z)
    (trace : ∑ i, F.rep i • z = 1)
    (f : C(K,E)) (hf : A.Cross f) (g : K) :
    f g - A.δ (- ∑ i, S.w (F.rep i • z) (f (F.rep i))) g =
      ∑ i, S.w (F.rep (g • i) • z) (f (g * F.rep i) - f (F.rep (g • i))) := by
  simp only [hf g,map_sub,map_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have perm (a : F.Ix → E) : (∑ i, a (g • i)) = ∑ i, a i :=
    Equiv.sum_comp (MulAction.toPerm g) a
  rw [perm (fun i => S.w (F.rep i • z) (f (F.rep i))),
    perm (fun i => S.w (F.rep i • z) (f g)),
    ← AddMonoidHom.finsetSum_apply,← map_sum,trace,S.one]
  rw [δ_apply,map_neg,map_sum]
  simp_rw [S.action,fun i => F.step_act g i z hz]
  abel

variable [CompactSpace K]

lemma right_uniform (f : C(K,E)) (c d : ℝ) (hd : 0 < d) :
    ∀ᶠ k in 𝓝 (1 : K), ∀ g, c * ‖f (g*k) - f g‖ ≤ d := by
  let u (k : K) : C(K,E) := ⟨fun g => f (g*k),by fun_prop⟩
  have hu : Continuous u := ContinuousMap.continuous_of_continuous_uncurry _
    (show Continuous (fun t : K × K => f (t.2*t.1)) from by fun_prop)
  have ht := ((hu.sub (g:=fun _ => f) continuous_const).norm.const_mul |c|).tendsto 1
  have he : u 1 = f := ContinuousMap.ext fun g => congrArg f (mul_one g)
  change Tendsto _ _ (𝓝 (|c| * ‖u 1 - f‖)) at ht
  simp only [he,sub_self,norm_zero,mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds hd)] with k hk g
  exact (mul_le_mul (le_abs_self _) ((u k - f).norm_coe_le_norm g)
      (norm_nonneg _) (abs_nonneg _)).trans hk

variable [IsUltrametricDist E]
include S

lemma approx (h : K ≤ H' p) (η : ℝ) (hη : 1 < η)
    (f : C(K,E)) (hf : A.Cross f) :
    ∃ y, ‖y‖ ≤ b * η * ‖f‖ ∧ ‖f - A.δ y‖ ≤ (1/2) * ‖f‖ := by
  by_cases hf0 : f = 0
  · exact ⟨0, by simp [hf0]⟩
  have hpos : 0 < (1/2) * ‖f‖ := by positivity
  obtain ⟨F,hF⟩ := grid_small h (right_uniform f (b*η) _ hpos)
  obtain ⟨z,hz,bz,tr⟩ := B.trace_one F J η hη
  have bound (i) (x) : ‖S.w (F.rep i • z) x‖ ≤ b * η * ‖x‖ := by
    refine (S.norm ..).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ S.nonneg) (norm_nonneg _))
    have e := dist_smul (F.rep i).val z 0
    rw [smul_zero, dist_zero_right,dist_zero_right] at e
    exact e.trans_le bz
  have hp : 0 ≤ b * η := mul_nonneg S.nonneg (zero_lt_one.trans hη).le
  refine ⟨- ∑ i, S.w (F.rep i • z) (f (F.rep i)), ?_,
    (ContinuousMap.norm_le _ hpos.le).mpr (fun g => ?_)⟩
  · rw [norm_neg]
    exact norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hp (norm_nonneg _)) fun i _ =>
      (bound ..).trans (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) hp)
  · rw [ContinuousMap.sub_apply, S.avg F z hz tr f hf g]
    refine norm_sum_le_of_forall_le_of_nonneg hpos.le fun i _ => (bound ..).trans ?_
    simpa only [mul_inv_cancel_left] using hF _ (F.step g i) (F.rep (g • i))

variable [CompleteSpace E]

lemma solve (h : K ≤ H' p) (η : ℝ) (hη : 1 < η)
    (f : C(K,E)) (hf : A.Cross f) :
    ∃ y, A.δ y = f ∧ ‖y‖ ≤ b * η * ‖f‖ := by
  obtain ⟨y,hy,ey⟩ := improve (fun x => ‖f - A.δ x‖)
    ((continuous_const.sub A.δ_continuous).norm)
    (fun _ => norm_nonneg _) (b*η) (1/2)
    (mul_nonneg S.nonneg (zero_lt_one.trans hη).le) (by norm_num) (by norm_num)
    (fun x => by
      obtain ⟨z,hz,ez⟩ := S.approx h η hη _ (A.cross_sub hf (A.cross_delta x))
      exact ⟨x+z, by rwa [dist_eq_norm,add_sub_cancel_left], by rwa [map_add,← sub_sub]⟩)
  exact ⟨y, (sub_eq_zero.mp (norm_eq_zero.mp ey)).symm, by simpa using hy⟩

end Soft
end Act
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
