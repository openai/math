module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.BoxFrame
public import Mathlib.Topology.MetricSpace.Ultra.Pi

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter
open scoped Topology

namespace Box

variable (p) (R : Type) [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]
  {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace ℚ_[p] X] [NormedSpace ℚ_[p] Y]

open Function in
lemma single_bij [IsUltrametricDist X] [CompleteSpace X] :
    Bijective (single p (X := X) (R := ℚ_[p])) := by
  let f : X →L[ℚ_[p]] Box ℚ_[p] X := single p
  let g := probe p (Y := X) (.id _ _)
  have i : LeftInverse g f := by
    intro x
    simp [f,g]
  have v : RightInverse g f := by
    intro y
    induction y using Box.induction with
    | tmul a x => simp [f,g,smul_t]
    | add _ _ i j => rw [map_add,map_add,i,j]
    | closed => exact isClosed_eq (by fun_prop) continuous_id
  exact ⟨i.injective,v.surjective⟩

lemma right_family {G : Type} [TopologicalSpace G] [CompactSpace G]
    (f : G → X →L[ℚ_[p]] Y) (hf : Continuous (fun t : G × X => f t.1 t.2)) :
    Continuous (fun t : G × Box R X => right p R (f t.1) t.2) := by
  let F : X →L[ℚ_[p]] C(G,Box R Y) := {
    toFun x := ⟨fun g => single p (f g x),
      (single p).continuous.comp (hf.comp (continuous_id.prodMk continuous_const))⟩
    map_add' x y := ContinuousMap.ext fun g => by
      change single p (f g _) = _
      rw [map_add,map_add]; rfl
    map_smul' r x := ContinuousMap.ext fun g => by
      change single p (f g _) = _
      rw [map_smul,map_smul]; rfl
    cont := ContinuousMap.continuous_of_continuous_uncurry _
      ((single p).continuous.comp (hf.comp continuous_swap))
  }
  let L : Box R X →L[R] C(G,Box R Y) := extend p F
  have app (g : G) : ∀ x, right p R (f g) x = L x g := by
    refine ext_cont (by fun_prop) (by fun_prop) (map_add _) (by simp) ?_
    intro r x
    simp only [right_tmul,L,extend_tmul,ContinuousMap.smul_apply]
    exact (smul_single p r _).symm
  simp only [app]
  fun_prop

lemma right_shrink (f : X →L[ℚ_[p]] Y) (h : ∀ x, ‖f x‖ ≤ ‖x‖) (x : Box R X) :
    ‖right p R f x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using
    right_bound p R f zero_le_one (fun y => by simpa only [one_mul] using h y) x

section
variable [CompleteSpace X] [IsUltrametricDist X] [CompleteSpace Y] [IsUltrametricDist Y]

lemma probe_right (f : X →L[ℚ_[p]] Y) (d : R →L[ℚ_[p]] ℚ_[p]) (x) :
    probe p d (right p R f x) = f (probe p d x) := probe_map ..

lemma right_preserve (f : X →L[ℚ_[p]] Y) (h : ∀ x, ‖f x‖ = ‖x‖)
    (x : Box R X) : ‖right p R f x‖ = ‖x‖ := by
  refine (right_shrink p R f (fun y => (h y).le) x).antisymm ?_
  simpa only [one_mul] using! le_map p f zero_le_one (by simp [h]) x

lemma right_preserve_mem (f : X →L[ℚ_[p]] Y) (h : ∀ x, ‖f x‖ = ‖x‖)
    (y) (hy : ∀ d, probe p d y ∈ Set.range f) : ∃ x, right p R f x = y :=
  map_mem p f zero_le_one (by simp [h]) y hy

end

/-! ### Coordinates over the coefficient algebra -/

variable (ι : Type) [Fintype ι] [DecidableEq ι]

def fromPi : (ι → R) →L[R] Box R (ι → ℚ_[p]) where
  toFun x := ∑ i, tmul (x i) (Pi.single i 1)
  map_add' x y := by simp [add_tmul,Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum,smul_t]
  cont := by
    change Continuous (fun x : ι → R => ∑ i, mkL p (x i) (Pi.single i (1:ℚ_[p])))
    fun_prop

lemma fromPi_apply (x) :
    fromPi p R ι x = ∑ i, tmul (x i) (Pi.single i 1) := rfl

open IsUltrametricDist

lemma fromPi_le (x) : ‖fromPi p R ι x‖ ≤ ‖x‖ := by
  rw [fromPi_apply]
  apply norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro i _
  refine (norm_tmul_le ..).trans ?_
  simpa [Pi.norm_single] using norm_le_pi_norm x i

lemma fromPi_simple (r : R) (x : ι → ℚ_[p]) :
    fromPi p R ι (fun i => x i • r) = tmul r x := by
  rw [fromPi_apply]
  have hx : ∑ i, x i • (Pi.single i 1 : ι → ℚ_[p]) = x := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  symm
  calc
    _ = mkL p r (∑ i, x i • (Pi.single i 1 : ι → ℚ_[p])) := by rw [hx,mkL_apply]
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul,mkL_apply,smul_t]

variable [CompleteSpace R]
omit [DecidableEq ι] in
private def toPi : Box R (ι → ℚ_[p]) →L[R] (ι → R) :=
  extend p {
    toFun x i := x i • (1:R)
    map_add' := by intro x y; ext; simp [add_smul]
    map_smul' := by intro r x; ext; simp [mul_smul]
    cont := by fun_prop
  }

omit [DecidableEq ι] in
private lemma toPi_tmul (r : R) (x) :
    toPi p R ι (tmul r x) = fun i => x i • r := by
  rw [toPi,extend_tmul]
  ext i
  change r • (x i • (1:R)) = _
  rw [smul_comm,smul_eq_mul,mul_one]

lemma fromPi_surjective : Function.Surjective (fromPi p R ι) := by
  intro x
  refine ⟨toPi p R ι x, ?_⟩
  induction x using induction with
  | tmul => rw [toPi_tmul, fromPi_simple]
  | add _ _ i j => rw [map_add,map_add,i,j]
  | closed => exact isClosed_eq (by fun_prop) continuous_id

lemma norm_fromPi (x) : ‖fromPi p R ι x‖ = ‖x‖ := by
  have eq : toPi p R ι (fromPi p R ι x) = x := by
    rw [fromPi_apply,map_sum]
    ext i
    simp [Finset.sum_apply,toPi_tmul,Pi.single_apply]
  have b (r y) : ‖toPi p R ι (tmul r y)‖ ≤ 1 * (‖r‖ * ‖y‖) := by
    rw [toPi_tmul,one_mul,mul_comm,pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    exact (norm_smul_le ..).trans (mul_le_mul_of_nonneg_right
      (norm_le_pi_norm y i) (norm_nonneg _))
  have := norm_le (toPi p R ι).continuous (map_add _) zero_le_one b (fromPi p R ι x)
  rw [eq,one_mul] at this
  exact (fromPi_le p R ι x).antisymm this

omit [CompleteSpace R] [IsUltrametricDist R] [DecidableEq ι] in
lemma simple_repr (x : ι → R) {P : (ι → R) → Prop}
    (simple : ∀ r (y : ι → ℚ_[p]), P (fun i => y i • r))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  classical
  let e (i : ι) : ι → ℚ_[p] := Pi.single i 1
  have h : x = ∑ i, (fun j => e i j • x i) := by
    ext
    simp [e,Finset.sum_apply,Pi.single_apply]
  rw [h]
  exact Finset.sum_induction _ _ (fun _ _ => add _ _) (by simpa using! simple 0 0)
    (fun _ _ => simple ..)

end Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
