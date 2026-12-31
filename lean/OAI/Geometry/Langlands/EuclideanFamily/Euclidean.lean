module

public import OAI.NumberTheory.Langlands.CAT0Basic
public import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Group.SeparationQuotient

/-!
# Euclidean families

Paper 7 Wv:price:euclidean. A metric on a convex family for which segments
have constant speed and midpoint CAT comparison holds comes from a positive
semidefinite quadratic form on parameter differences.

For translation invariance of distances we slightly streamline the argument:
in each parallelogram the distance across the middle is bounded by the
distance across either side; iterate bisection to reach the other side.
No relative interior needed. We output an isometric linear model.
-/

noncomputable section

namespace OAI.Geometry.Langlands
open Set Filter

universe u
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  {X : Type*} [PseudoMetricSpace X]

public structure EuclideanFamily (s : Set E) (f : E → X) : Prop where
  convex : Convex ℝ s
  speed {x y} (hx : x ∈ s) (hy : y ∈ s) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist (f ((1-t) • x + t • y)) (f x) = t * dist (f x) (f y)
  mid {x y z} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    dist (f ((1/2:ℝ) • x + (1/2:ℝ) • y)) (f z) ^ 2 ≤
      (dist (f x) (f z) ^ 2 + dist (f y) (f z) ^ 2) / 2 - dist (f x) (f y) ^ 2 / 4

namespace EuclideanFamily

open NumberTheory.Langlands

variable {s : Set E} {f : E → X} (h : EuclideanFamily s f)
    {x y z w : E}
local notation "d(" x "," y ")" => dist (f x) (f y)
local notation "m(" x "," y ")" => ((1/2:ℝ) • x + (1/2:ℝ) • y)

include h

lemma mem (hx : x ∈ s) (hy : y ∈ s) : m(x,y) ∈ s :=
  h.convex hx hy (by norm_num) (by norm_num) (by norm_num)

lemma diag (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) (hw : w ∈ s) :
    d(m(x,y),m(z,w)) ^ 2 ≤
      (d(x,z)^2 + d(x,w)^2 + d(y,z)^2 + d(y,w)^2 - d(x,y)^2 - d(z,w)^2) / 4 := by
  have l := h.mid hz hw hx
  rw [dist_comm, dist_comm (f z) (f x), dist_comm (f w) (f x)] at l
  have r := h.mid hz hw hy
  rw [dist_comm, dist_comm (f z) (f y), dist_comm (f w) (f y)] at r
  linear_combination h.mid hx hy (h.mem hz hw) + l / 2 + r / 2

lemma half (hz : z ∈ s) (hx : x ∈ s) (hy : y ∈ s) :
    d(m(z,x),m(z,y)) ≤ d(x,y) / 2 := by
  apply le_of_sq_le_sq _ (by positivity)
  have l := h.diag hz hx hz hy
  rw [dist_comm (f x) (f z),dist_self] at l
  linear_combination l

lemma half_left (hx : x ∈ s) (hy : y ∈ s) : d(m(x,y),x) = d(x,y) / 2 := by
  have l := h.speed hx hy (t := 1/2) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-1/2=1/2 by norm_num] at l
  linarith

lemma shift_le (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) (hw : w ∈ s)
    (e : x - y = z - w) : d(x,y) ≤ d(z,w) := by
  suffices b : ∀ n : ℕ, d(x,y) ≤ d(z,w) + (1/2)^n * (d(x,z) + d(w,y)) by
    simpa using ge_of_tendsto' (tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_const _)) b
  intro n
  induction n generalizing z w with
  | zero => rw [pow_zero]; linarith [dist_triangle (f x) (f z) (f y), dist_triangle (f z) (f w) (f y)]
  | succ n ih =>
    have a := h.half hx hz hw
    rw [show m(x,w) = m(y,z) by linear_combination (norm := module) (1/2:ℝ) • e] at a
    have l := ih (h.mem hx hz) (h.mem hy hw)
      (by linear_combination (norm := module) (1/2:ℝ) • e)
    rw [dist_comm (f x) (f m(x,z)), h.half_left hx hz, h.half_left hy hw, dist_comm (f y) (f w)] at l
    rw [pow_succ]
    linear_combination l + dist_triangle (f m(x,z)) (f m(y,z)) (f m(y,w)) + a + h.half hy hz hw

variable {u v : E} {r t : ℝ}

def Witness (_ : EuclideanFamily s f) (u : E) (r : ℝ) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ ∃ x ∈ s, ∃ y ∈ s, u = a • (x-y) ∧ r = a * d(x,y)

lemma stretch (hu : h.Witness u r) :
    ∀ᶠ b : ℝ in atTop, ∃ x ∈ s, ∃ y ∈ s, u = b • (x-y) ∧ r = b * d(x,y) := by
  obtain ⟨a,ha,x,hx,y,hy,rfl,rfl⟩ := hu
  filter_upwards [eventually_gt_atTop a] with b hb
  have bpos := ha.trans_lt hb
  have ht : 0 ≤ a/b := by positivity
  have ht' : a/b ≤ 1 := (div_le_one bpos).mpr hb.le
  have e : b * (a/b) = a := mul_div_cancel₀ _ bpos.ne'
  refine ⟨_, h.convex hy hx (sub_nonneg.mpr ht') ht (sub_add_cancel ..), y, hy, ?_, ?_⟩
  · linear_combination (norm := module) e • (y-x)
  · rw [h.speed hy hx ht ht', dist_comm (f y), ← mul_assoc, e]

lemma unique (hu : h.Witness u r) (hv : h.Witness u t) : r = t := by
  obtain ⟨b,hb,⟨x,hx,y,hy,rfl,rfl⟩,z,hz,w,hw,e,rfl⟩ :=
    ((eventually_gt_atTop 0).and ((h.stretch hu).and (h.stretch hv))).exists
  rw [smul_right_inj hb.ne'] at e
  rw [le_antisymm (h.shift_le hx hy hz hw e) (h.shift_le hz hw hx hy e.symm)]

lemma smul (c : ℝ) (hu : h.Witness u r) : h.Witness (c • u) (‖c‖*r) := by
  obtain ⟨a,ha,x,hx,y,hy,rfl,rfl⟩ := hu
  rw [Real.norm_eq_abs]
  refine ⟨|c| * a, by positivity, ?_⟩
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    exact ⟨x,hx,y,hy, by module, (mul_assoc ..).symm⟩
  · rw [abs_of_nonpos hc]
    exact ⟨y,hy,x,hx, by module, by rw [dist_comm,mul_assoc]⟩

/-- Exhibit a parallelogram with prescribed scaled sides. -/
lemma box (hu : h.Witness u r) (hv : h.Witness v t) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, ∃ w ∈ s,
      u = c • (x-y) ∧ u = c • (z-w) ∧ v = c • (x-z) ∧ v = c • (y-w) := by
  obtain ⟨b,hb,⟨x,hx,y,hy,rfl,-⟩,z,hz,w,hw,rfl,-⟩ :=
    ((eventually_gt_atTop 0).and ((h.stretch hu).and (h.stretch hv))).exists
  exact ⟨2*b, by positivity, _, h.mem hx hz, _, h.mem hy hz, _, h.mem hx hw,
    _, h.mem hy hw, by module, by module, by module, by module⟩

def carrier (ne : s.Nonempty) : Submodule ℝ E where
  carrier := {u | ∃ r, h.Witness u r}
  zero_mem' := by
    obtain ⟨x,hx⟩ := ne
    exact ⟨_,0,le_rfl,x,hx,x,hx,by simp,rfl⟩
  add_mem' := by
    rintro u v ⟨r,hu⟩ ⟨t,hv⟩
    obtain ⟨c,hc,x,hx,y,_,z,_,w,hw,rfl,-,-,rfl⟩ := h.box hu hv
    exact ⟨_, c,hc,x,hx,w,hw,by module,rfl⟩
  smul_mem' := by
    rintro c u ⟨r,hu⟩
    exact ⟨_,h.smul c hu⟩

variable {ne : s.Nonempty}

def N (u : h.carrier ne) : ℝ :=
  (show ∃ r, h.Witness u.val r from u.property).choose

lemma wN (u : h.carrier ne) : h.Witness u.val (h.N u) :=
  (show ∃ r, h.Witness u.val r from u.property).choose_spec

lemma N_smul (c : ℝ) (u : h.carrier ne) : h.N (c • u) = ‖c‖ * h.N u :=
  h.unique (h.wN _) (h.smul c (h.wN u))

lemma N_eq {u : h.carrier ne} (hc : 0 ≤ r) (hx : x ∈ s) (hy : y ∈ s)
    (e : u.val = r • (x-y)) : h.N u = r * d(x,y) :=
  h.unique (h.wN u) ⟨_,hc,x,hx,y,hy,e,rfl⟩

lemma laws (u v : h.carrier ne) :
    h.N (u+v) ≤ h.N u + h.N v ∧
    h.N (u+v)^2 + h.N (u-v)^2 ≤ 2 * (h.N u ^ 2 + h.N v ^ 2) := by
  obtain ⟨c,hc,x,hx,y,hy,z,hz,w,hw,a,b,d,e⟩ := h.box (h.wN u) (h.wN v)
  have plus : (u+v).val = c • (x-w) := by rw [Submodule.coe_add,a,e]; module
  have minus : (u-v).val = c • (z-y) := by rw [Submodule.coe_sub,a,d]; module
  rw [h.N_eq hc hx hw plus, h.N_eq hc hz hy minus]
  constructor
  · rw [h.N_eq hc hx hy a,h.N_eq hc hy hw e,← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle ..) hc
  · have l := (sq_nonneg _).trans (h.diag hx hw hz hy)
    rw [dist_comm (f w) (f z),dist_comm (f w) (f y)] at l
    calc
      _ ≤ (c*d(x,y))^2 + (c*d(z,w))^2 + (c*d(x,z))^2 + (c*d(y,w))^2 := by
        linear_combination 4 * c^2 * l
      _ = _ := by
        rw [← h.N_eq hc hx hy a, ← h.N_eq hc hz hw b,
          ← h.N_eq hc hx hz d, ← h.N_eq hc hy hw e]
        ring

lemma paral (u v : h.carrier ne) :
    h.N (u+v)^2 + h.N (u-v)^2 = 2 * (h.N u ^ 2 + h.N v ^ 2) := by
  apply le_antisymm (h.laws ..).2
  have l := (h.laws (u+v) (u-v)).2
  rw [show u+v+(u-v) = (2:ℝ) • u by module,
    show u+v-(u-v) = (2:ℝ) • v by module,h.N_smul,h.N_smul,
    show ‖(2:ℝ)‖ = 2 by norm_num] at l
  linear_combination l/2

omit h in
lemma hilbert (p : Seminorm ℝ E)
    (par : ∀ u v, p (u+v)^2 + p (u-v)^2 = 2 * (p u ^ 2 + p v ^ 2)) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (L : E →ₗ[ℝ] H), ∀ u, ‖L u‖ = p u := by
  let := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace ℝ E := { norm_smul_le := fun c x ↦ (map_smul_eq_mul p c x).le }
  let : InnerProductSpace ℝ (SeparationQuotient E) := InnerProductSpace.ofNorm ℝ (by
    intro x y
    obtain ⟨x,rfl⟩ := SeparationQuotient.surjective_mk x
    obtain ⟨y,rfl⟩ := SeparationQuotient.surjective_mk y
    rw [← SeparationQuotient.mk_add, ← SeparationQuotient.mk_sub]
    simp only [SeparationQuotient.norm_mk, ← sq]
    exact par _ _)
  exact ⟨_,_,_,(SeparationQuotient.mkCLM ℝ E).toLinearMap,
    fun x ↦ SeparationQuotient.norm_mk x⟩

/-- Euclidean realization. -/
public theorem model :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (L : E →ₗ[ℝ] H), ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) = dist (L x) (L y) := by
  rcases s.eq_empty_or_nonempty with rfl|ns
  · obtain ⟨H,i,j,L,-⟩ := hilbert (0 : Seminorm ℝ E) (by simp)
    exact ⟨_,i,j,L,by simp⟩
  let p : Seminorm ℝ (h.carrier ns) :=
    Seminorm.of h.N (fun u v ↦ (h.laws u v).1) h.N_smul
  obtain ⟨H,i,j,K,hK⟩ := hilbert p h.paral
  obtain ⟨L,hL⟩ := K.exists_extend
  refine ⟨_,i,j,L,fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm_sub (L x), ← map_sub]
  have w : h.Witness (x-y) d(x,y) := ⟨1,zero_le_one,x,hx,y,hy,by simp,by simp⟩
  let u : h.carrier ns := ⟨x-y,_,w⟩
  change _ = ‖(L.comp (h.carrier ns).subtype) u‖
  rw [hL,hK]
  exact h.unique w (h.wN u)

omit h in
public lemma of_interp [CAT0 X] (cs : Convex ℝ s)
    (e : ∀ x ∈ s, ∀ y ∈ s, ∀ t ∈ Icc (0:ℝ) 1,
      f ((1-t) • x + t • y) = interp (f x) (f y) t) : EuclideanFamily s f := by
  refine ⟨cs, fun {x y} hx hy {t} ht ht' ↦ ?_, fun {x y z} hx hy _ ↦ ?_⟩
  · rw [e x hx y hy t ⟨ht,ht'⟩, dist_interp_left _ _ ht ht']
  · have m : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
    have eq := e x hx y hy _ m
    rw [show (1:ℝ)-1/2=1/2 by norm_num] at eq
    rw [eq]
    linear_combination dist_interp_sq_le (f x) (f y) (f z) m.1 m.2

end EuclideanFamily
end OAI.Geometry.Langlands
