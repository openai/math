module

public import OAI.NumberTheory.Langlands.Mark.Holds
public import OAI.NumberTheory.Langlands.CAT0Line
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Transport in an ambient geometry

We identify the symmetric-pairing criterion with `GeoParallel`.
In fact if a point beats a parallel point in squared distance up to O(1)
along the line (even just summed symmetrically), it too is parallel.
Also prove tensor and line equivariance under sending circuits.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Ambient.Law

open ArithmeticIntersections.Packet Mark _root_.Filter Topology

variable {X : Type} [MetricSpace X] [Zero X] [MulAction Sym X] [MulAction Circuit X]
    {M : Ambient X} {x : X} {s : Set Wire}
variable (h : M.Law)
include h

theorem isGeoLine (hs : IsReg s) : IsGeoLine (M.line s) :=
  .of_dist _ (fun _ _ => h.dist_line _ _ hs)

theorem line_sq (hs : IsReg s) (a) :
    dist (M.line s a) 0 ^ 2 = a ^ 2 * dist (M.line s 1) 0 ^ 2 := by
  conv_lhs => rw [← h.line_zero hs]
  rw [h.dist_line _ _ hs, sub_zero, mul_pow, sq_abs]

variable [CAT0 X] [CompleteSpace X]

theorem pairing_of_geoParallel (hs : IsReg s) (hx : GeoParallel (M.line s) x) (a) :
    pairing x (M.line s a) = -a * (titsEnd (M.line s)).busemann 0 x := by
  have l := h.isGeoLine hs
  have e := l.dist_slide_sq (l.parallel 0) hx a
  rw [l.slide_line, zero_add, h.line_zero hs, dist_comm _ x, dist_comm 0 x] at e
  rw [pairing, h.line_sq hs, e]
  ring

theorem parallel_of_geoParallel (hs : IsReg s) (hx : GeoParallel (M.line s) x) :
    M.Parallel s x := by
  intro a
  rw [h.pairing_of_geoParallel hs hx, h.pairing_of_geoParallel hs hx]
  ring

theorem geoParallel_of_bdd (hs : IsReg s) (C : ℝ)
    (hx : ∀ a, C ≤ pairing x (M.line s a) + pairing x (M.line s (-a))) :
    GeoParallel (M.line s) x := by
  have l := h.isGeoLine hs
  have ht : Tendsto (fun t => (dist x 0 ^ 2 - C) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine l.parallel_of_le (le_of_tendsto_of_tendsto
    ((Tits.tendsto_Q _ _ _).add (Tits.tendsto_Q _ _ _)) ht ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht'
  have e := hx t
  rw [pairing, pairing, h.line_sq hs, h.line_sq hs (-t), even_two.neg_pow] at e
  simp only [Tits.Q, l.end_speed, l.back_speed]
  rw [l.end_ray _ ht'.le, l.back_ray _ ht'.le, zero_add, zero_sub, h.line_zero hs, ← add_div]
  rw [mul_comm 2, div_mul_eq_div_div_swap]
  apply div_le_div_of_nonneg_right _ ht'.le
  linear_combination e

theorem parallel_iff (hs : IsReg s) :
    M.Parallel s x ↔ GeoParallel (M.line s) x :=
  ⟨fun hx => h.geoParallel_of_bdd hs 0 (fun a => (hx a).ge), h.parallel_of_geoParallel hs⟩

theorem parallel_of_sq_le {y} (hs : IsReg s) (hx : M.Parallel s x)
    (C : ℝ) (hy : ∀ a, dist y (M.line s a) ^ 2 + dist y (M.line s (-a)) ^ 2 ≤
      dist x (M.line s a) ^ 2 + dist x (M.line s (-a)) ^ 2 + C) :
    M.Parallel s y := by
  rw [h.parallel_iff hs]
  apply h.geoParallel_of_bdd hs (dist y 0 ^ 2 - dist x 0 ^ 2 - C / 2)
  intro a
  have he := hx a
  rw [pairing, pairing] at he ⊢
  linear_combination (hy a) / 2 - he

theorem parallel_line (hs : IsReg s) (a) : M.Parallel s (M.line s a) :=
  h.parallel_of_geoParallel hs ((h.isGeoLine hs).parallel a)

theorem pairing_line (hs : IsReg s) (hx : M.Parallel s x) (a) :
    pairing x (M.line s a) = a * pairing x (M.line s 1) := by
  rw [h.parallel_iff hs] at hx
  rw [h.pairing_of_geoParallel hs hx, h.pairing_of_geoParallel hs hx]
  ring

end OAI.NumberTheory.Langlands.BlochKato.Ambient.Law

namespace OAI.NumberTheory.Langlands.BlochKato.Ambient.Law

open ArithmeticIntersections.Packet Mark

variable {X : Type} [MetricSpace X] [Zero X] [MulAction Sym X] [MulAction Circuit X]
variable {M : Ambient X} {x x' y y' : X} {s t : Set Wire} {c : Circuit}
variable (h : M.Law)
include h

theorem isometry_sym (g : Sym) : Isometry (fun x : X => g • x) :=
  .of_dist_eq (h.dist_sym g)

theorem isometry_circuit (c : Circuit) : Isometry (fun x : X => c • x) :=
  .of_dist_eq (h.dist_circuit c)

theorem zero_on (hs : IsReg s) : On s (0 : X) :=
  ⟨hs, fun g _ => h.zero_sym g, fun c _ => h.zero_circuit c⟩

theorem zero_tensor (hx : On s x) : M.tensor 0 x = x := by
  rw [h.tensor_comm (h.zero_on .empty) hx (Set.empty_disjoint _), h.tensor_zero hx]

theorem tensor_inj (hx : On s x) (hx' : On s x') (hy : On t y) (hy' : On t y')
    (d : Disjoint s t) (e : M.tensor x y = M.tensor x' y') :
    x = x' ∧ y = y' := by
  have hd := h.dist_tensor hx hx' hy hy' d
  rw [e, dist_self, zero_pow (by decide), eq_comm,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff, dist_eq_zero, dist_eq_zero] at hd
  exact hd

theorem zero_of_empty (hx : On ∅ x) : x = 0 := by
  have hz := h.zero_on .empty
  have d : Disjoint (∅ : Set Wire) ∅ := Set.empty_disjoint _
  exact (h.tensor_inj hx hz hz hx d (h.tensor_comm hx hz d)).1

theorem line_fixed (hs : IsReg s) (hc : Moves s c) (a) : c • M.line s a = M.line s a := by
  have d := Set.empty_disjoint s
  have e := h.control c .empty hs d (by rwa [Set.empty_union])
    (fun _ _ hw => hw.elim) (le_refl a)
  rwa [← h.line_tensor _ .empty hs d, Set.empty_union] at e

/-- Act off the second block; no control needed on resulting support. -/
theorem tensor_left (hx : On s x) (hy : On t y) (d : Disjoint s t) (hc : Moves tᶜ c) :
    c • M.tensor x y = M.tensor (c • x) y := by
  obtain ⟨u, hu, r, cb⟩ := hc.exists_reg
  exact h.tensor_circuit c (hx.mono (hx.1.union r) Set.subset_union_left) hy
    (Set.disjoint_union_left.mpr ⟨d, Set.subset_compl_iff_disjoint_right.mp hu⟩)
    (cb.mono Set.subset_union_right)

variable [Compatible X]
variable {A B : Type} {p q : Place A} {v w : Place B}

/-- Tensor transports if the first register transports wholly and the
second point lands on a disjoint register. We move the first point onto
a spare register before acting on the second. -/
theorem tensor_sends (hc : p.Sends q c)
    (hx : On p.wires x) (hy : On s y) (hy' : On t (c • y))
    (d : Disjoint p.wires s) (d' : Disjoint q.wires t) :
    c • M.tensor x y = M.tensor (c • x) (c • y) := by
  have := p.finite_type
  have : Nonempty A := ⟨p default⟩
  obtain ⟨r, hr⟩ := Place.exists_disjoint A
    ((p.isReg.union hy.1).union (q.isReg.union hy'.1)).local'
  simp only [Set.disjoint_union_right] at hr
  obtain ⟨⟨dp, ds⟩, dq, dt⟩ := hr
  let a := p.swap r dp.symm
  let b := q.swap r dq.symm
  let k := b * c * a⁻¹
  have ha : p.Sends r a := p.sends_swap ..
  have hb : q.Sends r b := q.sends_swap ..
  have hk : Moves r.wiresᶜ k :=
    (r.sends_self_iff).mp (ha.symm.trans (hc.trans hb))
  have ma : Moves sᶜ a := (p.moves_swap ..).mono
    (Set.subset_compl_iff_disjoint_right.mpr (Set.disjoint_union_left.mpr ⟨d, ds⟩))
  have mb : Moves tᶜ b := (q.moves_swap ..).mono
    (Set.subset_compl_iff_disjoint_right.mpr (Set.disjoint_union_left.mpr ⟨d', dt⟩))
  have ky : k • y = c • y := by
    unfold k; rw [mul_smul, mul_smul, hy.2.2 _ ma.invCircuit, hy'.2.2 _ mb]
  have xr := hx.sends ha
  have xx : a • x = b • c • x := by
    rw [← mul_smul]
    exact hx.2.eq_of_sends ha (hc.trans hb)
  apply MulAction.injective b
  dsimp only
  rw [h.tensor_left (hx.sends hc) hy' d' mb,
    ← mul_smul b c, show b * c = k * a by simp [k],
    mul_smul, h.tensor_left hx hy d ma,
    h.tensor_comm xr hy ds, h.tensor_left hy xr ds.symm hk, ky,
    h.tensor_comm hy' xr dt.symm, xx]

theorem tensor_pair_sends (hp : p.Sends q c) (hv : v.Sends w c)
    (hx : On p.wires x) (hy : On v.wires y)
    (d : Disjoint p.wires v.wires) (d' : Disjoint q.wires w.wires) :
    c • M.tensor x y = M.tensor (c • x) (c • y) :=
  h.tensor_sends hp hx hy (hy.sends hv) d d'

private theorem line_swap (d : Disjoint p.wires q.wires) (a) :
    p.swap q d • M.line p.wires a = M.line q.wires a := by
  have hp := p.sends_swap q d
  have hq : q.Sends p (p.swap q d) := by
    have k := (p.prod q d).sends_gate (Equiv.prodComm ..)
    rw [Place.trans_prodComm] at k
    exact Place.sends_prod_left k
  have hx := h.line_on a p.isReg
  have hy := h.line_on a q.isReg
  have e := h.line_fixed (p.isReg.union q.isReg) (p.moves_swap q d) a
  rw [h.line_tensor _ p.isReg q.isReg d, h.tensor_pair_sends hp hq hx hy d d.symm,
    h.tensor_comm hx hy d] at e
  exact (h.tensor_inj (hx.sends hp) hy (hy.sends hq) hx d.symm e).1

theorem line_sends (hc : p.Sends q c) (a) :
    c • M.line p.wires a = M.line q.wires a := by
  have := p.finite_type
  have : Nonempty A := ⟨p default⟩
  obtain ⟨r, hr⟩ := Place.exists_disjoint A (p.isReg.union q.isReg).local'
  obtain ⟨dp, dq⟩ := Set.disjoint_union_right.mp hr
  rw [(h.line_on a p.isReg).2.eq_of_sends hc
    ((p.sends_swap r dp.symm).trans (r.sends_swap q dq)), mul_smul,
    h.line_swap dp.symm, h.line_swap dq]

theorem parallel_sends (hc : p.Sends q c) (hx : M.Parallel p.wires x) :
    M.Parallel q.wires (c • x) := by
  intro a
  have e := hx a
  rw [← h.line_sends hc, ← h.line_sends hc, pairing, pairing, ← h.zero_circuit c]
  simp only [h.dist_circuit]
  exact e

end OAI.NumberTheory.Langlands.BlochKato.Ambient.Law
