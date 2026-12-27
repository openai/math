module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CP.BaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CP.Perturb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CP.Criterion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Melodic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.ET
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Results
import Mathlib.Tactic.Module

/-!
# Finite models of cubes

We finish the proof of CY-Free. Two pieces:

1. Compact operators over ℚp induce tiny operators after tensoring.
2. The criterion furnishes the needed change of coordinates and tiny
   perturbations to reduce to the étale case.

`tiny_push` proves the first step. For the second, `vary_box` shows that
existence of a finite free model at Frobenius parameter `1` implies existence
at every unit parameter, with the same Euler characteristic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CP

variable {p : Nat.Primes} {R : Coeff p}

section Compact
open Filter Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℚ_[p] E] [NormedSpace ℚ_[p] F]

variable {ι : Type} {e : ι → F} {c : ℝ}

def trunc (h : Frame p c e) (s : Finset ι) : F →L[ℚ_[p]] F :=
  ∑ i ∈ s, (h.coord i).smulRight (e i)

lemma trunc_apply (h : Frame p c e) (s : Finset ι) (y) :
    trunc h s y = ∑ i ∈ s, h.coord i y • e i := by simp [trunc]

/-- Truncations after a compact operator converge in operator norm. -/
lemma trunc_tendsto [IsUltrametricDist F]
    (h : Frame p c e) (f : E →L[ℚ_[p]] F) (hf : IsCompactOperator f) :
    Tendsto (fun s => (trunc h s).comp f) atTop (𝓝 f) := by
  have lim y : Tendsto (fun s => trunc h s y) atTop (𝓝 y) := by
    simp only [trunc_apply]
    exact h.hasSum y
  have bound s y : ‖trunc h s y‖ ≤ c * ‖y‖ := by
    rw [trunc_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg h.pos.le (norm_nonneg _))
      (fun _ _ => (norm_smul_le ..).trans (h.norm_coord_le ..))
  apply tendsto_sub_nhds_zero_iff.mp
  apply ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff.mpr
  rintro ⟨S,U⟩ ⟨hS,hU⟩
  obtain ⟨K,hK,sub⟩ := IsCompactOperator.image_subset_compact_of_isVonNBounded
    (f := f.toLinearMap) hf hS
  obtain ⟨ε,hε,small⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨t,-,ft,cover⟩ := hK.finite_cover_balls (div_pos hε h.pos)
  have ev : ∀ᶠ s in atTop, ∀ y ∈ t, dist (trunc h s y) y < ε :=
    ft.eventually_all.mpr (fun y _ => Metric.tendsto_nhds.mp (lim y) _ hε)
  filter_upwards [ev] with s hs x hx
  obtain ⟨y,hy,hyx⟩ := Set.mem_iUnion₂.mp (cover (sub ⟨x,hx,rfl⟩))
  change dist (f x) y < ε / c at hyx
  apply small
  change dist (trunc h s (f x) - f x) 0 < ε
  rw [dist_zero_right, ← dist_eq_norm]
  refine (dist_triangle_max _ (trunc h s y) _).trans_lt (max_lt ?_ ?_)
  · rw [dist_eq_norm, ← map_sub]
    exact (bound ..).trans_lt ((lt_div_iff₀' h.pos).mp (by rwa [← dist_eq_norm]))
  · refine (dist_triangle_max _ y _).trans_lt (max_lt (hs y hy) ?_)
    rw [dist_comm]
    exact hyx.trans_le (div_le_self hε.le h.one_le)

variable (R)

abbrev push (f : E →L[ℚ_[p]] F) : Space.box R E →L[R] Space.box R F :=
  Box.right p R f

lemma push_single (f : E →L[ℚ_[p]] F) (x) :
    push R f (Box.single p x) = Box.single p (f x) := Box.right_tmul ..

lemma push_continuous :
    Continuous fun f : E →L[ℚ_[p]] F => (push R f).restrictScalars ℚ_[p] := by
  suffices LipschitzWith ‖ContinuousLinearMap.id ℚ_[p] R‖₊ (fun f : E →L[ℚ_[p]] F =>
      (push R f).restrictScalars ℚ_[p]) from this.continuous
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  have eq : push R f - push R g = push R (f - g) :=
    Box.ext_R p _ _ (fun x => by rw [sub_apply, push_single,
      push_single, push_single, sub_apply, map_sub])
  rw [dist_eq_norm,dist_eq_norm]
  change ‖(push R f - push R g).restrictScalars ℚ_[p]‖ ≤ _
  rw [eq]
  exact Box.norm_map_le p (.id _ R) (f - g)

lemma factors_push (h : Frame p c e) (f : E →L[ℚ_[p]] F) (s : Finset ι) :
    Factors (push R ((trunc h s).comp f)) := by
  let a : E →L[ℚ_[p]] Space.free R s :=
    ContinuousLinearMap.pi fun i : s => ((h.coord i).comp f).smulRight (1 : R)
  let b : Space.free R s →L[R] Box R F := ∑ i : s,
    (ContinuousLinearMap.proj i).smulRight (Box.single p (e i))
  refine ⟨_, s, inferInstance, Pi.basisFun R s, Box.extend p a, b, Box.ext_R p _ _ fun x => ?_⟩
  rw [push_single, ContinuousLinearMap.comp_apply, Box.single_apply p x,
    Box.extend_tmul, one_smul, ContinuousLinearMap.comp_apply, trunc_apply, ← s.sum_attach,
    map_sum]
  unfold b
  rw [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (h.coord i (f x) • (1 : R)) • (Box.single p (e i) : Box R F) = _
  rw [smul_assoc, one_smul, map_smul]

/-- Compact operators induce tiny ones. -/
lemma tiny_push [IsUltrametricDist F] (f : E →L[ℚ_[p]] F) (hf : IsCompactOperator f) :
    Tiny (push R f) := by
  obtain ⟨ι,e,h⟩ := Frame.exists_frame p F one_lt_two
  exact mem_closure_of_tendsto
    ((push_continuous R).continuousAt.tendsto.comp (trunc_tendsto h f hf))
    (Eventually.of_forall fun s => ⟨_,factors_push R h f s,rfl⟩)

end Compact

section Coordinates

variable {X Z : Space R}

/-- Scale a summand picked out by the idempotent. -/
lemma scale (N : X →L[R] X) (hN : ∀ x, N (N x) = N x)
    {a : R} (ha : IsUnit a) :
    ∃ S : X ≃L[R] X, ∀ x, S x = x + (a - 1) • N x := by
  let f (a : R) : X →L[R] X := .id _ _ + (a - 1) • N
  have app a x : f a x = x + (a - 1) • N x := rfl
  have inv (a b : R) (h : a * b = 1) x : f a (f b x) = x := by
    rw [app,app,map_add,map_smul,hN]
    calc
      _ = x + (a * b - 1) • N x := by module
      _ = x := by simp [h]
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp ha
  let e : X ≃L[R] X := {
    toLinearMap := (f a).toLinearMap
    invFun := f b
    left_inv := inv b a (by rwa [mul_comm])
    right_inv := inv a b hb
    continuous_toFun := (f a).cont
    continuous_invFun := (f b).cont
  }
  exact ⟨e,app a⟩

def shear (S : X ≃L[R] X) (H : X →L[R] Z) :
    (X × Z) ≃L[R] (X × Z) where
  toFun y := (S y.1, H y.1 + y.2)
  map_add' _ _ := by ext <;> simp; exact add_add_add_comm ..
  map_smul' _ _ := by ext <;> simp
  invFun y := (S.symm y.1, y.2 - H (S.symm y.1))
  left_inv _ := by simp
  right_inv _ := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma vary (G : R → Grid X (X.prod Z) Z)
    (hx : X.Projective) (hz : Z.Projective)
    (f r : X →L[R] Z) (g v : X →L[R] X) (v' : Z →L[R] Z)
    (d : ∀ a x, (G a).d x = (v x, a • f x - r x))
    (δ : ∀ a x z, (G a).δ (x,z) = a • f x - r x - v' z)
    (s : R) (hv : ∀ x, v x = s • g x - x) (fv : ∀ x, f (v x) = v' (f x))
    (T N K : X →L[R] X) (hN : ∀ x, N (N x) = N x)
    (c : Tiny (N.comp g - g.comp N))
    (n : Tiny (r.comp N))
    (t : Tiny (f.comp (ContinuousLinearMap.id R X - T - N)))
    (Kv : ∀ x, K (v x) = T x) (vK : ∀ x, v (K x) = T x)
    {a} (ha : IsUnit a) {m} (h : (G 1).trio.Melodic m) :
    (G a).trio.Melodic m := by
  obtain ⟨S,hS⟩ := scale N hN ha
  let H := (1 - a) • f.comp K
  let A := ((1 - a) * s) • (N.comp g - g.comp N)
  let B := (1 - a) • (f.comp (ContinuousLinearMap.id R X - T - N) + r.comp N)
  have ta : Tiny A := c.smul _
  have tb : Tiny B := (t.add n).smul _
  refine (G 1).perturb_conjugate (G a) hx (hx.prod hz) hz S (shear S H) ?_ ?_ h
  · refine (ta.prod tb).congr fun x => ?_
    change (A x, B x) = (G 1).d (S x) - shear S H ((G a).d x)
    rw [d,d]
    apply Prod.ext
    · change ((1 - a) * s) • (N (g x) - g (N x)) = v (S x) - S (v x)
      simp only [hS,hv,map_add,map_sub,map_smul]
      module
    · change (1 - a) • (f (x - T x - N x) + r (N x)) =
        (1 : R) • f (S x) - r (S x) - ((1 - a) • f (K (v x)) + (a • f x - r x))
      simp only [Kv,hS,map_add,map_sub,map_smul]
      module
  · refine (tb.pre (Z := X.prod Z) (.fst ..)).congr ?_
    rintro ⟨x,z⟩
    change (1 - a) • (f (x - T x - N x) + r (N x)) =
      (G 1).δ (S x, (1 - a) • f (K x) + z) - (G a).δ (x,z)
    simp only [δ,hS,map_add,map_sub,map_smul,← fv,vK]
    module

end Coordinates

section Criterion

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℚ_[p] E] [NormedSpace ℚ_[p] F]
    [IsUltrametricDist F]

lemma tiny_of_single (f : E →L[ℚ_[p]] F) (hf : IsCompactOperator f)
    (g : Space.box R E →L[R] Space.box R F)
    (h : ∀ x, g (Box.single p x) = Box.single p (f x)) : Tiny g := by
  have eq : g = push R f := Box.ext_R p _ _ fun x => by rw [h, push_single]
  rw [eq]
  exact tiny_push R f hf

lemma vary_box [IsUltrametricDist E]
    (G : R → Grid (Space.box R E) ((Space.box R E).prod (Space.box R F)) (Space.box R F))
    (f r : E →L[ℚ_[p]] F) (g : E →L[ℚ_[p]] E)
    (v : Box R E →L[R] Box R E) (v' : Box R F →L[R] Box R F)
    (d : ∀ a x, (G a).d x = (v x, a • push R f x - push R r x))
    (δ : ∀ a x z, (G a).δ (x,z) = a • push R f x - push R r x - v' z)
    (s : R) (hv : ∀ x, v x = s • push R g x - x)
    (fv : ∀ x, push R f (v x) = v' (push R f x))
    (crit : Criterion f r g v)
    {a} (ha : IsUnit a) {m} (h : (G 1).trio.Melodic m) :
    (G a).trio.Melodic m := by
  obtain ⟨T,N,K,hN,c,n,t,Kv,vK⟩ := crit
  refine vary G (Space.projective_box R E) (Space.projective_box R F)
    (push R f) (push R r) (push R g) v v' d δ s hv fv
    (push R T) (push R N) K ?_ ?_ ?_ ?_ Kv vK ha h
  · have eq : (push R N).comp (push R N) = push R N :=
      Box.ext_R p _ _ fun x => by rw [ContinuousLinearMap.comp_apply,
        push_single,push_single,hN]
    exact fun x => DFunLike.congr_fun eq x
  · refine tiny_of_single (N.comp g - g.comp N) c _ fun x => ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    rw [push_single,push_single,push_single,push_single]
  · refine tiny_of_single (r.comp N) n _ fun x => ?_
    simp only [ContinuousLinearMap.comp_apply]
    rw [push_single,push_single]
  · refine tiny_of_single (f.comp (ContinuousLinearMap.id _ _ - T - N)) t _ fun x => ?_
    change push R f (Box.single p x - push R T (Box.single p x) - push R N (Box.single p x)) =
      Box.single p (f (x - T x - N x))
    rw [push_single,push_single,← map_sub,← map_sub,push_single]

end Criterion

open Common Common.Hodge Band

/-- The deformed cubes admit finite free models of the expected charge. -/
theorem cube_melodic [NormOneClass R]
    {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]
    (c : Coord V) (hc : c.Integral) {a w : R} (ha : IsUnit a) (hw : ‖w‖ < 1) :
    (c.cube a w).Melodic (Fintype.card c.ι) := by
  -- At a=1, transfer a model from étale cohomology.
  have h : (c.cube 1 w).Melodic (Fintype.card c.ι) :=
    ((c.et_map_quasi w hw).melodic_iff _).mpr (c.et_melodic hc hw)
  -- Now vary a, by compact perturbation.
  exact vary_box (fun a => cube c a w)
    (c.phi (core_hi p)) (c.res (core_lo p)) (c.gal (gamma p))
    (c.v w _) (c.v w _) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (1 + w) (fun _ => rfl) (c.right_v c _ _ fun _ => c.phi_gal ..)
    (c.criterion hc hw) ha h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CP
