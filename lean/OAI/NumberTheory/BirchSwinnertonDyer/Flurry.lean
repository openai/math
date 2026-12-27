module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A lattice summation convention

We need a summation method a little beyond absolute summability
(for conditionally converging weight-two series). Use averaging
over **any** finite set of shifts before summing, provided the
resulting series is absolutely summable. This is independent of
the shifts (commuting averages), linear, invariant by translation
and change of basis, and compatible with outer products.

This could also be viewed as an elementary localization of the action
of translation operators on the space of functions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

section Average

variable {ι κ E F : Type*} [Fintype ι] [Fintype κ]
variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Finite average (in a real vector space). -/
def avg (f : ι → E) : E := (Fintype.card ι : ℝ)⁻¹ • ∑ i, f i

@[simp]
lemma avg_zero : avg (fun _ : ι => (0 : E)) = 0 := by simp [avg]

lemma avg_congr {f g : ι → E} (h : ∀ i, f i = g i) : avg f = avg g :=
  congrArg _ (funext h)

@[simp]
lemma avg_const [Nonempty ι] (x : E) : avg (fun _ : ι => x) = x := by
  rw [avg, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by exact_mod_cast (Fintype.card_ne_zero))]

lemma avg_prod (f : ι × κ → E) :
    avg f = avg fun i => avg fun j => f (i, j) := by
  simp [avg, Fintype.sum_prod_type, mul_comm, Finset.smul_sum, smul_smul]

lemma avg_comm (f : ι → κ → E) :
    avg (fun i => avg (f i)) = avg fun j => avg fun i => f i j := by
  simp_rw [avg, ← Finset.smul_sum]
  rw [smul_comm, Finset.sum_comm]

lemma avg_add (f g : ι → E) :
    avg (fun i => f i + g i) = avg f + avg g := by simp [avg, Finset.sum_add_distrib]

lemma avg_sub (f g : ι → E) :
    avg (fun i => f i - g i) = avg f - avg g := by simp [avg, Finset.sum_sub_distrib, smul_sub]

lemma avg_smul {K : Type*} [Semiring K] [Module K E] [SMulCommClass ℝ K E] (c : K) (f : ι → E) :
    avg (fun i => c • f i) = c • avg f := by
  rw [avg, avg, ← Finset.smul_sum, smul_comm]

lemma avg_smul_right {K : Type*} [Ring K] [Module ℝ K] [Module K E] [IsScalarTower ℝ K E]
    (f : ι → K) (x : E) :
    avg (fun i => f i • x) = avg f • x := by
  rw [avg, avg, ← Finset.sum_smul, smul_assoc]

lemma avg_equiv (e : ι ≃ κ) (f : ι → E) (g : κ → E) (h : ∀ i, f i = g (e i)) :
    avg f = avg g := by rw [avg, avg, Fintype.sum_equiv e _ _ h, Fintype.card_congr e]

lemma map_avg {L : Type*} [FunLike L E F] [LinearMapClass L ℝ E F] (l : L) (f : ι → E) :
    l (avg f) = avg fun i => l (f i) := by rw [avg, avg, map_smul, map_sum]

end Average

variable {G H E F : Type} [AddCommGroup G] [AddCommGroup H]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f g : G → E} {x y : E}

/-- Summation convention using finite averages over shifts. -/
def HasFlurry (f : G → E) (x : E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (r : ι → G),
    HasSum (fun v => avg fun i => f (v + r i)) x

variable {ι : Type} [Fintype ι] [Nonempty ι]

lemma hasSum_spread (r : ι → G) (h : HasSum f x) :
    HasSum (fun v => avg fun i => f (v + r i)) x := by
  rw [← avg_const (ι := ι) x]
  exact (hasSum_sum fun i _ => (Equiv.addRight (r i)).hasSum_iff.mpr h).const_smul _

lemma HasFlurry.of_avg (r : ι → G) (h : HasSum (fun v => avg fun i => f (v + r i)) x) :
    HasFlurry f x :=
  ⟨ι, inferInstance, inferInstance, r, h⟩

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.HasSum.hasFlurry (h : HasSum f x) : HasFlurry f x :=
  .of_avg (fun _ : Unit => 0) (hasSum_spread _ h)

private lemma joint (h : HasFlurry f x) (h' : HasFlurry g y) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (r : ι → G),
      HasSum (fun v => avg fun i => f (v + r i)) x ∧
      HasSum (fun v => avg fun i => g (v + r i)) y := by
  obtain ⟨α, _, _, a, ha⟩ := h
  obtain ⟨β, _, _, b, hb⟩ := h'
  refine ⟨α × β, inferInstance, inferInstance, fun p => a p.1 + b p.2, ?_, ?_⟩
  · refine (hasSum_spread b ha).congr_fun fun v => ?_
    rw [avg_prod, avg_comm]
    exact avg_congr fun j => avg_congr fun i => by dsimp; rw [add_comm (a i), add_assoc]
  · refine (hasSum_spread a hb).congr_fun fun v => ?_
    simp only [avg_prod, add_assoc]

namespace HasFlurry

theorem unique (h : HasFlurry f x) (h' : HasFlurry f y) : x = y := by
  obtain ⟨_, _, _, _, hr, hr'⟩ := joint h h'
  exact hr.unique hr'

lemma eq_hasSum (h : HasFlurry f x) (h' : Summable f) : HasSum f x :=
  h.unique h'.hasSum.hasFlurry ▸ h'.hasSum

lemma congr (h : HasFlurry f x) (h' : ∀ v, f v = g v) : HasFlurry g x :=
  funext h' ▸ h

lemma congr_fun (h : HasFlurry f x) (h' : ∀ v, g v = f v) : HasFlurry g x :=
  funext h' ▸ h

lemma zero : HasFlurry (fun _ : G => (0 : E)) 0 := hasSum_zero.hasFlurry

lemma add (h : HasFlurry f x) (h' : HasFlurry g y) :
    HasFlurry (fun v => f v + g v) (x + y) := by
  obtain ⟨_, _, _, r, hr, hr'⟩ := joint h h'
  exact .of_avg r ((hr.add hr').congr_fun fun v => avg_add ..)

lemma sub (h : HasFlurry f x) (h' : HasFlurry g y) :
    HasFlurry (fun v => f v - g v) (x - y) := by
  obtain ⟨_, _, _, r, hr, hr'⟩ := joint h h'
  exact .of_avg r ((hr.sub hr').congr_fun fun v => avg_sub ..)

lemma smul {K : Type*} [Semiring K] [Module K E] [SMulCommClass ℝ K E]
    [ContinuousConstSMul K E] (c : K) (h : HasFlurry f x) :
    HasFlurry (fun v => c • f v) (c • x) := by
  obtain ⟨_, _, _, r, hr⟩ := h
  exact .of_avg r ((hr.const_smul c).congr_fun fun v => avg_smul ..)

lemma map (l : E →L[ℝ] F) (h : HasFlurry f x) :
    HasFlurry (fun v => l (f v)) (l x) := by
  obtain ⟨_, _, _, r, hr⟩ := h
  exact .of_avg r ((l.hasSum hr).congr_fun fun v => (map_avg l _).symm)

lemma linear [FiniteDimensional ℝ E] (l : E →ₗ[ℝ] F) (h : HasFlurry f x) :
    HasFlurry (fun v => l (f v)) (l x) :=
  h.map l.toContinuousLinearMap

lemma sum {J : Type*} (s : Finset J) {u : J → G → E} {z : J → E}
    (h : ∀ j ∈ s, HasFlurry (u j) (z j)) :
    HasFlurry (fun v => ∑ j ∈ s, u j v) (∑ j ∈ s, z j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

lemma comp (e : H ≃+ G) (h : HasFlurry f x) : HasFlurry (fun v => f (e v)) x := by
  obtain ⟨_, _, _, r, hr⟩ := h
  refine .of_avg (fun i => e.symm (r i)) ?_
  exact (e.toEquiv.hasSum_iff.mpr hr).congr_fun fun v => avg_congr fun i => by
    rw [map_add, AddEquiv.apply_symm_apply]
    rfl

lemma translate (a : G) (h : HasFlurry f x) : HasFlurry (fun v => f (v+a)) x := by
  obtain ⟨_, _, _, r, hr⟩ := h
  refine .of_avg (fun i => r i - a) (hr.congr_fun fun v => ?_)
  simp only [add_assoc, sub_add_cancel]

section Outer

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {f' : H → F} {x' : F}

omit [AddCommGroup G] [AddCommGroup H] [NormedSpace ℝ Z] in
private lemma joint_aux (l : E → F → Z)
    (h : HasSum f x) (h' : HasSum f' x') (C : ℝ)
    (bound : ∀ u v, ‖l u v‖ ≤ C * ‖u‖ * ‖v‖)
    (fst : HasSum (fun v => l (f v) x') (l x x'))
    (snd : ∀ u, HasSum (fun w => l u (f' w)) (l u x')) :
    HasSum (fun p : G × H => l (f p.1) (f' p.2)) (l x x') := by
  have s := h.summable.norm.mul_of_nonneg h'.summable.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  obtain ⟨z, hz⟩ : Summable (fun p : G × H => l (f p.1) (f' p.2)) := by
    refine (s.mul_left C).of_norm_bounded fun p => ?_
    rw [← mul_assoc]
    exact bound ..
  have := fst.unique (hz.prod_fiberwise fun v => snd _)
  subst z
  exact hz

omit [AddCommGroup G] [AddCommGroup H] in
private lemma joint_outer (l : E →L[ℝ] F →L[ℝ] Z) (h : HasSum f x) (h' : HasSum f' x') :
    HasSum (fun p : G × H => l (f p.1) (f' p.2)) (l x x') := by
  exact joint_aux (fun a b => l a b) h h' _ (l.le_opNorm₂) ((l.flip x').hasSum h) (fun u => (l u).hasSum h')

/-- Product rule for external products by a continuous bilinear map. -/
lemma outer (l : E →L[ℝ] F →L[ℝ] Z) (h : HasFlurry f x) (h' : HasFlurry f' x') :
    HasFlurry (fun p : G × H => l (f p.1) (f' p.2)) (l x x') := by
  obtain ⟨α, _, _, r, hr⟩ := h
  obtain ⟨β, _, _, s, hs⟩ := h'
  refine .of_avg (fun p : α × β => (r p.1, s p.2)) ?_
  refine (joint_outer l hr hs).congr_fun fun p => ?_
  rw [avg_prod]
  calc
    _ = avg fun i => l (f (p.1+r i)) (avg fun j => f' (p.2+s j)) :=
      avg_congr fun i => (map_avg _ _).symm
    _ = _ := (map_avg (l.flip _) _).symm

lemma bilinear (l : E →ₗ[ℝ] F →ₗ[ℝ] Z) (h : HasFlurry f x) (h' : HasFlurry f' x') :
    HasFlurry (fun p : G × H => l (f p.1) (f' p.2)) (l x x') :=
  h.outer (LinearMap.toContinuousLinearMap.toLinearMap.comp l).toContinuousLinearMap h'

end Outer

end HasFlurry

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
