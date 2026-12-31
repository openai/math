module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSolveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# ODE in a moving frame

We will need stability of ODEs (characteristics) in the zoom field.
For the right estimates we use a moving frame. Here we provide the
change-of-frame principle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter

variable [Zoom] {A R : Type} [AddCommGroup A] [Module K A] [Prices A]
    [Arcs A] [Cart A] [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem liftsOn_linear_family {B S X T : Type} [Reps X T]
    [AddCommGroup B] [Module K B] [Reps B S] [AddCommGroup S] [SMul ℝ S]
    [RepsGroup B S] [RepsSMul K ℝ B S]
    {U : Set X} {f : X → A} {L : X → A →ₗ[K] B}
    (hf : LiftsOn f U) (hl : ∀ u, LiftsOn (fun x => L x u) U) :
    LiftsOn (fun x => L x (f x)) U := by
  let := Fintype.ofFinite (Cart.Index A)
  have h : LiftsOn (fun x => ∑ i, Cart.coord (f x) i • L x (Cart.unit i)) U :=
    .sum fun i _ => (hf.coord.apply i).smul (hl (Cart.unit i))
  simpa only [← map_smul, ← map_sum, Cart.sum_coord] using h

/-- A family of affine changes of variables (frame to physical space). -/
structure MovingBasis (A : Type) [AddCommGroup A] [Module K A] where
  center : K → A
  center' : K → A
  J : K → A →ₗ[K] A
  J' : K → A →ₗ[K] A
  inv : K → A →ₗ[K] A

namespace MovingBasis

def space (m : MovingBasis A) (t : K) (u : A) := m.center t + m.J t u
def coord (m : MovingBasis A) (t : K) (x : A) := m.inv t (x - m.center t)

/-- Vector field in frame coordinates. -/
def pull (m : MovingBasis A) (F : K → A → A) (t : K) (u : A) :=
  m.inv t (F t (m.space t u) - m.center' t - m.J' t u)

structure Good (m : MovingBasis A) (I : Set K) : Prop where
  compact : CompactZ I
  center : LiftsOn m.center I
  center' : LiftsOn m.center' I
  J (u) : LiftsOn (fun t => m.J t u) I
  J' (u) : LiftsOn (fun t => m.J' t u) I
  inv (u) : LiftsOn (fun t => m.inv t u) I
  left {t} : t ∈ I → ∀ u, m.inv t (m.J t u) = u
  right {t} : t ∈ I → ∀ u, m.J t (m.inv t u) = u
  dif_center {t} : NearZ t I → HasDifZ m.center t 1 (m.center' t)
  dif_J {t} : NearZ t I → ∀ u, HasDifZ (fun s => m.J s u) t 1 (m.J' t u)

namespace Good

variable {m : MovingBasis A} {I : Set K} (h : m.Good I)
include h

section
omit [Arcs A] [Cart A] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

lemma space_coord {t} (ht : t ∈ I) (x) : m.space t (m.coord t x) = x := by
  rw [space, coord, h.right ht, add_sub_cancel]

lemma coord_space {t} (ht : t ∈ I) (u) : m.coord t (m.space t u) = u := by
  rw [coord, space, add_sub_cancel_left, h.left ht]

/- The pullback formula in the forward direction. -/

lemma action (F : K → A → A) {t} (ht : t ∈ I) (u) :
    m.center' t + (m.J' t u + m.J t (m.pull F t u)) = F t (m.space t u) := by
  rw [pull, h.right ht, add_sub_cancel, add_sub_cancel]

end

lemma space {X T : Type} [Reps X T] {U : Set X} {u : X → A} {t : X → K}
    (ht : LiftsOn t U) (hu : LiftsOn u U) (hi : MapsTo t U I) :
    LiftsOn (fun x => m.space (t x) (u x)) U :=
  (h.center.comp ht hi).add (liftsOn_linear_family hu fun _ => (h.J _).comp ht hi)

/-- Lifting of the pulled back field. -/
lemma lifts {X T : Type} [Reps X T] {U : Set X} {u : X → A} {t : X → K}
    (ht : LiftsOn t U) (hu : LiftsOn u U) (hi : MapsTo t U I)
    {F : K → A → A}
    (hf : LiftsOn (fun x => F (t x) (m.space (t x) (u x))) U) :
    LiftsOn (fun x => m.pull F (t x) (u x)) U :=
  liftsOn_linear_family ((hf.sub (h.center'.comp ht hi)).sub
      (liftsOn_linear_family hu fun _ => (h.J' _).comp ht hi))
    (fun _ => (h.inv _).comp ht hi)

variable {F : K → A → A}

theorem push_solution [SolveTheory] {S : Set K} {u : K → A} (hs : S ⊆ I)
    (hu : SolvesZ (m.pull F) u S) :
    SolvesZ F (fun t => m.space t (u t)) S := by
  refine .of_hasDifZ (h.space .id hu.lifts hs) ?_ ?_
  · exact ((h.center'.mono hs).add
      ((liftsOn_linear_family hu.lifts (fun _ => (h.J' _).mono hs)).add
        (liftsOn_linear_family hu.lifts_rhs (fun _ => (h.J _).mono hs)))).congr
      (fun _ ht => h.action F (hs ht) _)
  · intro t ht
    have hd := ht.mono hs
    exact ((h.dif_center hd).add ((hu.hasDifZ ht).linear_fam _ _ (h.dif_J hd))).congr_value
      (h.action F hd.mem _)

variable [GenericTheory]

/-- Inverse differentiation via difference quotients.
We use continuity of inverse columns (follows from lifting). -/
lemma dif_inv {f : K → A} {t : K} {y : A} (ht : NearZ t I)
    (hf : HasDifZ f t 1 y) :
    HasDifZ (fun s => m.inv s (f s)) t 1
      (m.inv t (y - m.J' t (m.inv t (f t)))) := by
  have lim : LimZ (puncturedZ 0) (fun s : K => t + s • (1:K)) t := HasDifZ.id.limZ_value
  have onI : ∀ᶠ s : K in puncturedZ 0, t + s • (1:K) ∈ I := lim.tendsto ht
  have di (u : A) :
      LimZ (puncturedZ 0) (fun s : K => m.inv (t + s • (1:K)) u) (m.inv t u) := by
    intro p
    obtain ⟨q,hq⟩ := h.compact.uniform (h.inv u) p
    filter_upwards [onI, lim q] with s hi hp
    exact hq _ hi _ ht.mem hp
  apply hasDifZ_iff_limZ.mpr
  apply ((hf.sub (h.dif_J ht (m.inv t (f t)))).limZ.linear_fam _ _ di).congr
  filter_upwards [onI] with s hs
  rw [h.right ht.mem, sub_self, sub_zero, map_smul, map_sub, h.left hs]

variable [SolveTheory]

theorem pull_solution {S : Set K} {x : K → A} (hs : S ⊆ I)
    (hx : SolvesZ F x S) :
    SolvesZ (m.pull F) (fun t => m.coord t (x t)) S := by
  have hl : LiftsOn (fun t => m.coord t (x t)) S :=
    liftsOn_linear_family (hx.lifts.sub (h.center.mono hs)) (fun _ => (h.inv _).mono hs)
  refine .of_hasDifZ hl (h.lifts .id hl hs ?_) ?_
  · exact hx.lifts_rhs.congr (fun t ht => congrArg (F t) (h.space_coord (hs ht) _).symm)
  · intro t ht
    have hd := ht.mono hs
    rw [pull, h.space_coord hd.mem]
    exact h.dif_inv hd ((hx.hasDifZ ht).sub (h.dif_center hd))

theorem push_flow {S : Set K} {u : K → A} (hs : S ⊆ I)
    (hu : FlowZ (m.pull F) u S) :
    FlowZ F (fun t => m.space t (u t)) S := by
  refine ⟨h.push_solution hs hu.toSolvesZ, ?_⟩
  intro a b x hab hx ha
  have hxi := h.pull_solution (hab.trans hs) hx
  have hb := hu.unique hab hxi (by rw [ha, h.coord_space (hs (hab left_mem_uIcc))])
  rw [← hb, h.space_coord (hs (hab right_mem_uIcc))]

end Good
end MovingBasis

/-! ## Lipschitz estimates -/

open Cart (size)
variable [GenericTheory] [IntegrationTheory]

lemma size_sub_le_of_hasDifZ_unit {f : K → A} {L : K} (hn : 0 ≤ L)
    (hl : LiftsOn f (Icc 0 1))
    (hd : ∀ x ∈ Ioo 0 1, ∃ d, HasDifZ f x 1 d ∧ size d ≤ L) :
    size (f 1 - f 0) ≤ L := by
  refine Cart.size_le_iff.mpr ⟨hn,fun i => ?_⟩
  have hc (x) (hx : x ∈ Ioo (0:K) 1) :
      HasDifZ (fun t => Cart.coord (f t) i) x 1 (Cart.coord (difZ f x 1) i) := by
    obtain ⟨_,h,_⟩ := hd x hx
    rw [h.difZ]
    exact (h.linear Cart.coord.toLinearMap).apply i
  obtain ⟨x,hx,h⟩ := mean_valueZ zero_lt_one (hl.coord.apply i) hc
  obtain ⟨d,h',hle⟩ := hd x hx
  rw [map_sub, Pi.sub_apply, h, h'.difZ, sub_zero, mul_one]
  exact (Cart.abs_coord_le_size _ i).trans hle

theorem size_sub_le_of_hasDifZ
    {B S : Type} [AddCommGroup B] [Module K B] [Prices B]
    [Arcs B] [Cart B] [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    {f : B → A} {x y : B} {L : K} {D : Set B}
    (hn : 0 ≤ L) (hl : LiftsOn f D)
    (hd : ∀ z ∈ D, ∀ v, size v ≤ 1 → ∃ d, HasDifZ f z v d ∧ size d ≤ L)
    (h : ∀ t ∈ Icc (0:K) 1, y + t • (x-y) ∈ D) :
    size (f x - f y) ≤ L * size (x-y) := by
  rcases eq_or_ne x y with rfl | he
  · rw [sub_self, sub_self, Cart.size_zero, Cart.size_zero, mul_zero]
  have hp : 0 < size (x-y) := (Cart.size_nonneg _).lt_of_ne'
    (mt Cart.size_eq_zero.mp (sub_ne_zero.mpr he))
  let z := fun t : K => y + t • (x-y)
  have hc (t) (ht : t ∈ Ioo (0:K) 1) :
      ∃ d, HasDifZ (fun r => f (z r)) t 1 d ∧ size d ≤ L * size (x-y) := by
    have hv : size ((size (x-y))⁻¹ • (x-y)) ≤ 1 := by
      rw [Cart.size_smul, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
    obtain ⟨d,h',hle⟩ := hd (z t) (h _ (Ioo_subset_Icc_self ht)) _ hv
    replace h' := h'.dir_smul (size (x-y))
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul] at h'
    refine ⟨_, h'.congr_line (Eventually.of_forall fun r => by simp [z, add_smul, add_assoc]), ?_⟩
    rw [Cart.size_smul, abs_of_pos hp, mul_comm L]
    exact mul_le_mul_of_nonneg_left hle hp.le
  simpa [z, add_sub_cancel] using size_sub_le_of_hasDifZ_unit (mul_nonneg hn hp.le)
    (hl.comp ((LiftsOn.const y).add (.smul .id (.const _))) (fun _ ht => h _ ht)) hc

theorem FlowSoftZ.of_unit_jacobian {F : K → A → A} {d C : ℝ} {y : K → A}
    (hl : LiftsOn (Function.uncurry F) (tubeZ (Icc 0 1) (fun t => disc d (y t))))
    (hn : 0 ≤ K.real C)
    (hf : ∀ t ∈ Icc 0 1, ∀ x ∈ disc d (y t), ∀ v, size v ≤ 1 →
      ∃ u, HasDifZ (F t) x v u ∧ size u ≤ K.real C) :
    FlowSoftZ F (Icc 0 1) (fun t => disc d (y t)) (fun _ => K.real C) := by
  refine .of_limited hl ?_ (.const _) (fun _ _ => hn) ?_
  · intro t ht x hx z hz
    have hlt : LiftsOn (F t) (disc d (y t)) := hl.comp (.pair (.const t) .id) (fun _ h => ⟨ht,h⟩)
    refine size_sub_le_of_hasDifZ hn hlt (hf t ht) ?_
    intro s hs
    rw [← disc_eq hz] at hx ⊢
    rw [mem_disc, add_sub_cancel_left]
    simpa only [zero_add] using (Price.one.of_le hs.1 hs.2).smul_high (mem_disc.mp hx)
  · intro a b hab
    have ha := hab left_mem_uIcc
    have hb := hab right_mem_uIcc
    have hd : |b-a| ≤ 1 := abs_le.mpr ⟨by linarith [ha.2,hb.1], by linarith [ha.1,hb.2]⟩
    refine ⟨C, ?_⟩
    rw [integralZ_const, boxZ_mass_k, smul_eq_mul, abs_mul, abs_of_nonneg hn]
    exact mul_le_of_le_one_left hn hd

/-! ## Stability under perturbation -/

variable [SolveTheory]

theorem FlowSoftZ.perturb
    {F G : K → A → A} {d : ℝ} {y : K → A} {L : K → K} {a : K} {x : A}
    (h : FlowSoftZ F (Icc 0 1) (fun t => disc d (y t)) L)
    (hy : SolvesZ G y (Icc 0 1))
    (hs : ∀ t ∈ Icc 0 1, High d (F t (y t) - G t (y t)))
    (ha : a ∈ Icc 0 1) (hx : x ∈ disc d (y a)) :
    FlowZ F (flowZ F a x) (Icc 0 1) ∧ ∀ t ∈ Icc 0 1, flowZ F a x t ∈ disc d (y t) := by
  refine h.ivp_disc ordConnected_Icc ha hy.lifts (fun t ht => ?_)
  let f := fun s => F s (y s) - G s (y s)
  have hl : LiftsOn f (Icc 0 1) :=
    (h.toFlowLipZ.lifts_rhs hy.lifts (fun _ _ => mem_disc_self)).sub hy.lifts_rhs
  have hi := ordConnected_Icc.uIcc_subset ha ht
  have hb : (boxZ a t).set ⊆ Icc 0 1 := by rwa [boxZ_set_k]
  have hp : Price 0 (boxZ a t).mass := by
    rw [boxZ_mass_k]
    exact (Price.one.of_le ht.1 ht.2).sub (Price.one.of_le ha.1 ha.2)
  have hg := high_integralZ_finite hp (hl.mono hb) (fun _ hw => hs _ (hb hw))
  dsimp only [f] at hg
  rw [zero_add, integralZ_sub, ← hy.sub hi] at hg
  have hm := hg.add (mem_disc.mp hx)
  have eq (v) : y t - x - v = -(v - (y t - y a) + (x - y a)) := by abel
  rwa [defectZ, eq, high_neg_iff]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
