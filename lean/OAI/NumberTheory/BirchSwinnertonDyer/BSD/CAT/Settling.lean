module
public import OAI.NumberTheory.BirchSwinnertonDyer.Project
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Prod

/-! # Asymptotic projection in a CAT space -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
open _root_.Filter Filter Topology Set

variable {X Z : Type*} [MetricSpace X] [MetricSpace Z]

namespace Direction

/-- Contraction test against points far out a ray. -/
theorem bus_le_of_flow [CAT0 X] [CAT0 Z] {D : Direction X} {E : Direction Z}
    (hs : E.speed = D.speed) {o x : X} {p z : Z}
    (h : ∀ᶠ t in atTop, dist z (E.flow p t) ≤ dist x (D.flow o t)) :
    E.bus p z ≤ D.bus o x := by
  apply le_of_tendsto_of_tendsto (E.q_lim p z) (D.q_lim o x)
  filter_upwards [eventually_ge_atTop 0,h] with t ht h
  simp only [q,hs]
  gcongr

theorem bus_eq_of_flow [CAT0 X] [CAT0 Z] {D : Direction X} {E : Direction Z}
    (hs : E.speed = D.speed) {o x : X} {p z : Z}
    (h : ∀ᶠ t in atTop, dist z (E.flow p t) = dist x (D.flow o t)) :
    E.bus p z = D.bus o x :=
  (bus_le_of_flow hs (h.mono fun _ => Eq.le)).antisymm
    (bus_le_of_flow hs.symm (h.mono fun _ => Eq.ge))

end Direction

/-- `p x t` is an asymptotic projection candidate at time `t`. Namely:
flow `x` and project onto the range of `i`, then within that range undo the flow.
-/
structure Settling (i : Z → X) (D : Direction X) (p : X → ℝ → Z) : Prop where
  dist_eq {t : ℝ} : 0 ≤ t → ∀ a b, dist (D.flow (i a) t) (D.flow (i b) t) = dist a b
  mem {t : ℝ} : 0 ≤ t → ∀ a, D.flow (i a) t ∈ range i
  nearest {t : ℝ} : 0 ≤ t → ∀ x, Nearest (range i) (D.flow x t) (D.flow (i (p x t)) t)

namespace Settling

variable {i : Z → X} {D : Direction X} {p : X → ℝ → Z}
    (hp : Settling i D p) {s t : ℝ}

include hp

theorem isometry : Isometry i := by
  refine Isometry.of_dist_eq fun a b => ?_
  simpa using hp.dist_eq (le_refl 0) a b

theorem step_in (ht : 0 ≤ t) (a) : p (i a) t = a := by
  have he := (hp.nearest ht (i a)).unique (Nearest.self (hp.mem ht a))
  apply dist_eq_zero.mp
  rw [← hp.dist_eq ht, he, dist_self]

variable [CAT0 X]

theorem step_short (ht : 0 ≤ t) (x y) : dist (p x t) (p y t) ≤ dist x y := by
  rw [← hp.dist_eq ht]
  exact ((hp.nearest ht x).short (hp.nearest ht y)).trans (D.short ..)

theorem drop (hs : 0 ≤ s) (hst : s ≤ t) (x) :
    dist (D.flow x t) (D.flow (i (p x t)) t) ^ 2 + dist (p x t) (p x s) ^ 2 ≤
      dist (D.flow x s) (D.flow (i (p x s)) s) ^ 2 := by
  have ht := hs.trans hst
  rw [← hp.dist_eq ht]
  apply ((hp.nearest ht x).pyth (hp.mem ht _)).trans
  conv_lhs => rw [← add_sub_cancel s t, D.flow_add _ hs (sub_nonneg.mpr hst),
    D.flow_add _ hs (sub_nonneg.mpr hst)]
  gcongr
  apply D.short

theorem cauchy (x) : CauchySeq (p x) := by
  let S := (fun t => dist (D.flow x t) (D.flow (i (p x t)) t) ^ 2) '' Ici 0
  have ne : S.Nonempty := (nonempty_Ici.image _)
  have bd : BddBelow S := ⟨0, by rintro _ ⟨s,-,rfl⟩; exact sq_nonneg _⟩
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨_,⟨s,hs,rfl⟩,hs'⟩ := exists_lt_of_csInf_lt ne
    (lt_add_of_pos_right (sInf S) (sq_pos_of_pos hε))
  refine ⟨s,fun t hst => (sq_lt_sq₀ dist_nonneg hε.le).mp ?_⟩
  have r := csInf_le bd (mem_image_of_mem _ (mem_Ici.mpr ((mem_Ici.mp hs).trans hst)))
  linarith only [hs',r,hp.drop (mem_Ici.mp hs) hst x]

variable [CompleteSpace Z] [Nonempty Z]

theorem tendsto (x) : Tendsto (p x) atTop (𝓝 (limUnder atTop (p x))) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hp.cauchy x))

theorem projection_short (x y) :
    dist (limUnder atTop (p x)) (limUnder atTop (p y)) ≤ dist x y :=
  le_of_tendsto ((hp.tendsto x).dist (hp.tendsto y))
    ((eventually_ge_atTop 0).mono fun _ ht => hp.step_short ht x y)

theorem projection_in (a) : limUnder atTop (p (i a)) = a :=
  tendsto_nhds_unique (hp.tendsto (i a)) <|
    tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun _ ht => (hp.step_in ht a).symm)

/-- The share of length assigned to the direction. On one hand projection
contracts distance to far points on the ray, hence decreases Busemann. On
the other, before undoing the flow it contracts distance to any fixed point
in range; dividing the squared-distance inequality by time gives the reverse. -/
theorem bus_projection (a x) :
    D.bus (i a) (i (limUnder atTop (p x))) = D.bus (i a) x := by
  apply le_antisymm
  · apply Direction.bus_le_of_flow rfl
    filter_upwards [eventually_ge_atTop 0] with t ht
    obtain ⟨b,hb⟩ := hp.mem ht a
    rw [← hb,hp.isometry.dist_eq]
    simpa only [hp.projection_in] using hp.projection_short x (i b)
  rw [D.bus_swap (i a) x,D.bus_swap (i a) (i _),neg_le_neg_iff]
  have : Nonempty X := ⟨x⟩
  apply le_of_tendsto_of_tendsto
    (Filter.Tendsto.directionBus tendsto_const_nhds
      ((hp.isometry.continuous.tendsto _).comp (hp.tendsto x))
      tendsto_const_nhds)
    (D.q_lim x (i a))
  filter_upwards [eventually_gt_atTop 0] with t ht
  apply (D.bus_le_q _ _ ht).trans
  unfold Direction.q
  gcongr
  have r := (hp.nearest ht.le x).pyth (mem_range_self a)
  rw [dist_comm _ (i a), dist_comm (D.flow x t) (i a)] at r
  exact le_of_sq_le_sq (le_of_add_le_of_nonneg_right r (sq_nonneg _)) dist_nonneg

end Settling
namespace Direction

variable [CAT0 X]

omit [CAT0 X] in
lemma q_distance (A : Direction X) (o x : X) {t : ℝ} (ht : 0 ≤ t) :
    A.q o x t = (dist x (A.flow o t)^2 - dist o (A.flow o t)^2) / (2*t) := by
  rw [A.dist_flow _ ht, mul_pow]
  rfl

/-- Busemann subadditivity in a common flat.
Think of directions in that flat satisfying `A + B = C + D` with D a central direction
(`h` its Busemann value); `hm` is exactly what we need from this condition. -/
lemma bus_triangle (A B C : Direction X) (o x : X) (h : ℝ)
    (hflat : ∀ t : ℝ, 0 ≤ t →
      let a := A.flow o t
      let b := B.flow o t
      dist o (mid a b) ^ 2 =
        (dist o a ^ 2 + dist o b ^ 2) / 2 - dist a b ^ 2 / 4)
    (hm : ∀ t : ℝ, 0 ≤ t →
      let m := mid (A.flow o t) (B.flow o t)
      let c := C.flow o (t/2)
      dist x m ^ 2 - dist o m ^ 2 =
        dist x c ^ 2 - dist o c ^ 2 + t * h) :
    C.bus o x + h ≤ A.bus o x + B.bus o x := by
  apply le_of_tendsto_of_tendsto
    (((C.q_lim o x).comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))).add tendsto_const_nhds)
    ((A.q_lim o x).add (B.q_lim o x))
  filter_upwards [eventually_gt_atTop 0] with t ht

  simp only [Function.comp_apply,id_eq,A.q_distance o x ht.le,B.q_distance o x ht.le,
    C.q_distance o x (show 0 ≤ t/2 by positivity)]
  field_simp
  linarith only [hflat t ht.le,hm t ht.le,
    dist_mid_sq_le x (A.flow o t) (B.flow o t)]

end Direction

variable {Y : Type*} [MetricSpace Y] [CAT0 X] [CAT0 Y] [CAT0 Z]

/-- Bookkeeping for `bus_triangle`. -/
structure MidFlat (o a b m : X) : Prop where
  eq : mid a b = m
  flat :
    dist o (mid a b) ^ 2 =
      (dist o a ^ 2 + dist o b ^ 2) / 2 - dist a b ^ 2 / 4

namespace MidFlat
variable {o a b m : X} {p c d n : Y}

lemma symm (h : MidFlat o a b m) : MidFlat o b a m where
  eq := (mid_comm ..).trans h.eq
  flat := by rw [mid_comm, h.flat, dist_comm b a, add_comm]

lemma diag (o a : X) : MidFlat o a a a :=
  ⟨mid_self _, by rw [mid_self, dist_self]; ring⟩

lemma left (e : mid a b = m) : MidFlat a a b m :=
  ⟨e, by rw [dist_mid_left,dist_self]; ring⟩

lemma tensor (h : MidFlat o a b m) (h' : MidFlat p c d n) {f : X → Y → Z}
    (hf : IsTensor f) : MidFlat (f o p) (f a c) (f b d) (f m n) := by
  have he : mid (f a c) (f b d) = f (mid a b) (mid c d) := (hf.map_mix ..).symm
  refine ⟨by rw [he,h.eq,h'.eq],?_⟩
  rw [he]
  simp only [hf.dist_sq,h.flat,h'.flat]
  ring

end MidFlat

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
