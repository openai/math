module

public import OAI.AlgebraicGeometry.Langlands.CFF.Harmonic
public import OAI.AlgebraicGeometry.Langlands.CFF.View.Unique
public import OAI.AlgebraicGeometry.Langlands.Berk.ChartBasic

/-! # Harmonic chart at Gauss -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra k K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Affinoid K A]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ}

open NumberTheory.Langlands.BLine

namespace View

open NumberTheory.Langlands

variable [IsAlgClosed K] {Γ : Frame K S A} (V : View Γ R)
  {x : BLine K} {u : (A →ₐ[K] K) → ℝ}

theorem tendsto_point (hx : x ∈ V.c.box.set) :
    Tendsto V.point (V.cn x) ((V.draw x).cn K) :=
  tendsto_comap_iff.mpr (V.tendsto_draw hx)

theorem harm (hx : x ∈ interior V.c.box.set)
    (hu : Berk.HarmAt (V.draw x) u) : HarmAt x (u ∘ V.point) := by
  have ht := V.tendsto_point (interior_subset hx)
  rw [V.cn_eq hx] at ht
  induction hu with
  | const _ => exact harmAt_const _
  | log _ ha => exact V.harm_log hx ha
  | add _ _ hu hv => exact hu.add hv
  | const_mul _ _ hu => exact hu.const_mul _
  | congr _ he hu => exact hu.congr (ht.eventually he)

def read (y : Berk A) : BLine K := (V.surjOn (mem_univ y)).choose

theorem read_mem (y : Berk A) : V.read y ∈ V.c.box.set :=
  (V.surjOn (mem_univ y)).choose_spec.1

theorem draw_read (y : Berk A) : V.draw (V.read y) = y :=
  (V.surjOn (mem_univ y)).choose_spec.2

variable (p : ℕ) [Fact p.Prime] [CharP k p] (h : LocalFinite p k)
include h

theorem read_draw (hx : x ∈ V.c.box.set) : V.read (V.draw x) = x :=
  V.injOn p h (V.read_mem _) hx (V.draw_read _)

theorem continuous_read : Continuous V.read := by
  rw [continuous_iff_isClosed]
  intro s hs
  have : V.read ⁻¹' s = V.draw '' (V.c.box.set ∩ s) := by
    refine Subset.antisymm (fun y hy => ⟨_, ⟨V.read_mem _, hy⟩, V.draw_read _⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, V.read_draw p h hx.1]
    exact hx.2
  rw [this]
  exact ((V.c.box.isCompact.inter_right hs).image_of_continuousOn
    (V.continuousOn.mono inter_subset_left)).isClosed

theorem read_pt (z) : V.read (Berk.pt z) = pt (V.coord z) := by
  have he := V.read_draw p h (V.coord_mem z)
  rwa [V.draw_pt (V.coord_mem z), V.point_coord] at he

theorem tendsto_coord (hx : x ∈ V.c.box.set) :
    Tendsto V.coord ((V.draw x).cn K) (V.cn x) := by
  apply tendsto_comap_iff.mpr
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall V.coord_mem⟩
  have ht := ((V.continuous_read p h).tendsto _).comp (Berk.tendsto_pt_cn K (V.draw x))
  rw [V.read_draw p h hx] at ht
  exact ht.congr (V.read_pt p h)

theorem log_center (hx : x ∈ V.c.box.set) (v : K) (hxg : x = gauss 0 1) :
    Berk.HarmAt (V.draw x) (fun z => Real.log (dist (V.coord z) v)) := by
  have ht (a) : Tendsto (fun z => dist (V.coord z) a) ((V.draw x).cn K) (𝓝 (x a)) :=
    (((continuous_eval a).tendsto x).comp (V.cn_pt x)).comp (V.tendsto_coord p h hx)
  subst x
  rcases lt_or_ge 1 ‖v‖ with hv|hv
  · have h0 : gauss (0 : K) 1 0 < dist (0 : K) v := by simpa
    refine (Berk.HarmAt.const (Real.log (dist (0 : K) v))).congr ?_
    filter_upwards [(ht 0).eventually (gt_mem_nhds h0)] with z hz
    exact congrArg Real.log
      (eval_of_lt_dist (x := pt (V.coord z)) hz).symm
  obtain ⟨w, hw, hc⟩ := V.D.cover v hv
  have h0 : dist v (V.D.c w) < gauss 0 1 v := hc.trans_le (le_max_right ..)
  obtain ⟨a, n, hn, ha⟩ := V.exposes p h hw
  have hp : 0 < V.draw (gauss 0 1) a := by
    rw [ha _ hx, gauss_apply]
    positivity
  refine ((Berk.HarmAt.log a hp).const_mul (n : ℝ)⁻¹).congr ?_
  filter_upwards [(ht v).eventually (lt_mem_nhds h0)] with z hz
  have he := ha _ (V.coord_mem z)
  rw [V.draw_pt (V.coord_mem z), V.point_coord, Berk.pt_apply,
    eval_of_dist_lt (x := pt (V.coord z)) hz, pt_apply] at he
  rw [he, Real.log_pow, inv_mul_cancel_left₀ (by exact_mod_cast hn.ne')]

theorem log_coord (hx : x ∈ V.c.box.set) {v} (hv : 0 < x v) :
    Berk.HarmAt (V.draw x) (fun z => Real.log (dist (V.coord z) v)) := by
  by_cases hg : x = gauss 0 1
  · exact V.log_center p h hx v hg
  obtain ⟨U, hm, w, hp⟩ := V.exists_patch hg
  obtain ⟨a, b, c, hc, he⟩ := hp.read
  obtain ⟨hb, eq⟩ := V.by_ratio hx v a b hc (eventually_of_mem hm (fun _ => he _))
  have ha := eq ▸ mul_pos hv hb
  refine ((Berk.HarmAt.log _ ha).sub (Berk.HarmAt.log _ hb)).congr ?_
  filter_upwards [(V.tendsto_coord p h hx).eventually hm,
    (Berk.tendsto_eval_cn _).eventually (lt_mem_nhds ha)] with z hz hl
  obtain ⟨he, hcz⟩ := he _ hz
  rw [V.point_coord] at he hcz
  have he' : ‖z (a - v • b)‖ = dist (V.coord z) v * ‖z b‖ := by
    rw [map_sub, map_smul, smul_eq_mul, ← he, ← sub_mul, norm_mul, dist_eq_norm_sub]
  have hl' : dist (V.coord z) v ≠ 0 := fun h0 => hl.ne' (he'.trans (by rw [h0, zero_mul]))
  rw [he', Real.log_mul hl' (hc.trans_le hcz).ne', add_sub_cancel_right]

theorem harm_iff (hx : x ∈ interior V.c.box.set) :
    Berk.HarmAt (V.draw x) u ↔ HarmAt x (u ∘ V.point) := by
  refine ⟨V.harm hx, ?_⟩
  rintro ⟨s, m, c, hs, he⟩
  refine ((Berk.HarmAt.const c).add (Berk.HarmAt.sum (fun i hi =>
    (V.log_coord p h (interior_subset hx) (hs i hi)).const_mul (m i)))).congr ?_
  have ht := V.tendsto_coord p h (interior_subset hx)
  rw [V.cn_eq hx] at ht
  filter_upwards [ht.eventually he] with z hz
  rw [Function.comp_apply, V.point_coord] at hz
  exact hz.symm

def chart : Berk.Chart K A where
  e :=
    { toFun := V.draw
      invFun := V.read
      source := interior V.c.box.set
      target := V.read ⁻¹' interior V.c.box.set
      open_source := isOpen_interior
      open_target := isOpen_interior.preimage (V.continuous_read p h)
      continuousOn_toFun := V.continuousOn.mono interior_subset
      continuousOn_invFun := (V.continuous_read p h).continuousOn
      left_inv' := fun _ hx => V.read_draw p h (interior_subset hx)
      right_inv' := fun _ _ => V.draw_read _
      map_target' := fun _ hy => hy
      map_source' := fun x hx => by
        change V.read (V.draw x) ∈ interior V.c.box.set
        rw [V.read_draw p h (interior_subset hx)]
        exact hx }
  point := V.point
  coord := V.coord
  map_pt ha := V.draw_pt (interior_subset ha)
  symm_pt _ := V.read_pt p h _
  harm_iff hx := V.harm_iff p h hx

theorem chart_center : V.draw (gauss 0 1) ∈ (V.chart p h).e.target :=
  (V.chart p h).e.map_source (V.c.inner_box V.c.center_inner)

end View

end OAI.AlgebraicGeometry.Langlands.CFF
