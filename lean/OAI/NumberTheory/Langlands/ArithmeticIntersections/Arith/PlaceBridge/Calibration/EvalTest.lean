module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Calibration.EvalStats

/-!
# Calibration tests are closed under multiplication
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}


namespace PlaceBridge.Calibration

open Filter Set _root_.MeasureTheory Place Place.LenStat

variable {S : Arith} {p : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}
  {br : PlaceBridge p v w}

variable {L : ∀ i, C((v i).Eval, ℝ) →L[ℝ] ℝ} {K : C(w.Eval, ℝ) →L[ℝ] ℝ}
  {f g : ∀ i, C((v i).Eval, ℝ)} {x y : C(w.Eval, ℝ)}

/-- Bounded real observable pairs on which all calibrations converge. -/
structure Test (br : PlaceBridge p v w) (f : ∀ i, C((v i).Eval, ℝ))
    (x : C(w.Eval, ℝ)) : Prop where
  bound : U.f.IsBoundedUnder (· ≤ ·) (fun i => ‖f i‖)
  tends : ∀ ⦃L K⦄, Calibrated br L K → Tendsto (fun i => L i (f i)) U.f (𝓝 (K x))

theorem Gauge.test (a : Gauge br) : Test br a.atLeft a.atRight :=
  ⟨a.norm_isBounded,fun _ _ c => c.edge a⟩

namespace Test

theorem add (h : Test br f x) (k : Test br g y) :
    Test br (fun i => f i + g i) (x+y) where
  tends L K c := by simpa only [map_add] using (h.tends c).add (k.tends c)
  bound := by
    obtain ⟨a,ha⟩ := h.bound
    obtain ⟨b,hb⟩ := k.bound
    simp only [eventually_map] at ha hb
    exact ⟨a+b,eventually_map.mpr ((ha.and hb).mono
      fun i hi => (norm_add_le ..).trans (add_le_add hi.1 hi.2))⟩

theorem one (br : PlaceBridge p v w) :
    Test br (fun _ => 1) 1 where
  tends _ _ c := c.unit
  bound := ⟨1,eventually_map.mpr (.of_forall fun _ => norm_one.le)⟩

theorem const (br : PlaceBridge p v w) (a : ℝ) :
    Test br (fun _ => .const _ a) (.const _ a) := by
  have q (w : Type) [TopologicalSpace w] : ContinuousMap.const w a =
      a • (1 : C(w,ℝ)) := by ext; simp
  simp_rw [q]
  constructor
  · refine ⟨‖a‖,eventually_map.mpr (.of_forall fun i => ?_)⟩
    simp [norm_smul]
  · intro L K c
    simp_rw [map_smul]
    exact c.unit.const_mul _

private theorem prod_bound {a b t : I → ℝ}
    (ha : U.f.IsBoundedUnder (· ≤ ·) a) (hb : U.f.IsBoundedUnder (· ≤ ·) b)

    (ha' : ∀ i, 0 ≤ a i) (hb' : ∀ i, 0 ≤ b i) (h : ∀ i, t i ≤ a i * b i) :
    U.f.IsBoundedUnder (· ≤ ·) t := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  simp only [eventually_map] at hx hy
  exact ⟨x*y,eventually_map.mpr ((hx.and hy).mono fun i hi =>
    (h i).trans (mul_le_mul hi.1 hi.2 (hb' i) ((ha' i).trans hi.1)))⟩

private theorem shift (c : Calibrated br L K) (h : Test br f x)
    (k : ∀ a : Gauge br,
      Tendsto (fun i => L i (f i * a.atLeft i)) U.f (𝓝 (K (x * a.atRight))))
    (t : Test br g y) :
    Tendsto (fun i => L i (f i * g i)) U.f (𝓝 (K (x * y))) := by
  apply t.tends (L := fun i => (L i).comp (.mul ℝ _ (f i))) (K := K.comp (.mul ℝ _ x))
  exact {
    edge := k
    unit := by simpa using h.tends c
    bound := prod_bound c.bound h.bound (fun i => norm_nonneg (L i)) (fun i => norm_nonneg _)
      (fun i => ((L i).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.opNorm_mul_apply_le ..) (norm_nonneg (L i))))
  }


theorem mul [GoodModelAPI] [EvalSimplex] (h : Test br f x) (k : Test br g y) :
    Test br (fun i => f i * g i) (x*y) where
  tends L K c := by
    refine shift c h (fun a => ?_) k
    simp_rw [fun i => mul_comm (f i) (a.atLeft i), mul_comm x a.atRight]
    exact shift c a.test (c.product a) h
  bound := prod_bound h.bound k.bound (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun i => norm_mul_le ..)

private theorem mean_bound {S : Arith} (w : S.Place) (x : C(w.Eval, ℝ)) :
    ‖∫ e, x e ∂w.law‖ ≤ 1 * ‖x‖ := by
  simpa using norm_integral_le_of_norm_le_const
    (μ := w.law) (.of_forall fun e => x.norm_coe_le_norm e)

theorem integrable {S : Arith} {w : S.Place} (x : C(w.Eval, ℝ)) :
    Integrable x w.law :=
  x.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def mean {S : Arith} (w : S.Place) : C(w.Eval, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous {
    toFun x := ∫ e, x e ∂w.law
    map_add' x y := integral_add (integrable x) (integrable y)
    map_smul' a x := integral_const_mul a x
  } 1 (mean_bound w)

theorem average (h : Test br f x) :
    Tendsto (fun i => ∫ e, f i e ∂(v i).law) U.f (𝓝 (∫ e, x e ∂w.law)) := by
  apply h.tends (L := fun i => mean (v i)) (K := mean w)
  constructor
  · exact ⟨1,eventually_map.mpr (.of_forall fun i =>
      (mean _).opNorm_le_bound zero_le_one (mean_bound _))⟩

  · change Tendsto (fun i => ∫ _, (1:ℝ) ∂(v i).law) U.f (𝓝 (∫ _, 1 ∂w.law))
    simp
  · intro a
    change Tendsto (fun i => ∫ e, edge (a.x i) (a.y i) e ∂(v i).law)
      U.f (𝓝 (∫ e, edge a.s a.t e ∂w.law))
    simp_rw [mean_edge]
    exact a.yt.latPair.tendsto_rk.sub a.xs.latPair.tendsto_rk

end Test

def length {S : Arith} (w : S.Place) (X : S.C) : C(w.Eval, ℝ) :=
  ⟨_,Eval.continuous_len w X⟩

private theorem edge_window {S : Arith} (w : S.Place) (A : S.Bundle) (a b)
    (X : Sb (w.reduce a b A.obj)) :
    edge (w.scalarLat A (min a b)) (w.grow a b A X) = length w X.obj := by
  ext e
  rw [edge_apply, e.value_grow, e.value_scalar, add_sub_cancel_left]
  rfl

theorem test_window [GoodModelAPI] (br : PlaceBridge p v w) {A B}
    (q : Bridge p A B) (a b : ℝ) (X : ∀ i, Sb ((v i).reduce a b (A i).obj)) :
    Test br (fun i => length (v i) (X i).obj) (length w (br.win q a b X).obj) := by
  simp_rw [← edge_window]
  exact Gauge.test (br := br)
    ⟨_,_,q,fun i => (v i).scalarLat _ (min a b),_,w.scalarLat _ (min a b),_,
      BoundPair.zero.shift _, BoundPair.grow a b X, fun i => (v i).grow_lower _ _ _ _⟩

end PlaceBridge.Calibration
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
