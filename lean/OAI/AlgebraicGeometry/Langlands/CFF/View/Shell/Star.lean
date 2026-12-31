module

public import OAI.AlgebraicGeometry.Langlands.CFF.View.Fiber
public import OAI.AlgebraicGeometry.Langlands.CFF.Scale
public import OAI.NumberTheory.Langlands.BLine.Resize
public import OAI.AlgebraicGeometry.Langlands.CFF.View.Chart
public import OAI.AlgebraicGeometry.Langlands.Berk.OpenMap
public import OAI.AlgebraicGeometry.Langlands.Berk.ChartStudy
import OAI.AlgebraicGeometry.Langlands.CFF.ModelFrames

/-! # Star for each shell -/

@[expose] public section

noncomputable section
open Topology Set Filter OAI.NumberTheory.Langlands.BLine

namespace OAI.AlgebraicGeometry.Langlands.CFF.View

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra k K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Affinoid K A]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ}
  {Γ : Frame K S A} (V : View Γ R) (P : Plane S)

open Polynomial NumberTheory.Langlands.Study

namespace Shell

open NumberTheory.Langlands

variable {V P} (c : V.Shell P)

def a : K := (c.b.strict _ c.b.pole_mem).choose
theorem norm_a : ‖c.a‖ = c.b.r V.base.pole := (c.b.strict _ c.b.pole_mem).choose_spec
theorem ne : c.a ≠ 0 := norm_pos_iff.mp (c.norm_a.symm ▸ c.b.pos _ c.b.pole_mem)

def box := c.b.box.resize c.ne

def scale : Rescale P.eqn c.a := (exists_rescale _ P.monic _ c.ne).some

def coord := algebraMap K A c.a * Γ.eval P.t

def proj' (x : BLine K) := Berk.line K c.coord (V.draw x)

theorem proj'_apply (x t) : c.proj' x (c.a*t) = ‖c.a‖ * V.proj P x t := by
  change V.draw x (c.coord - _) = ‖c.a‖ * V.draw x (Γ.eval P.t - _)
  rw [coord,map_mul, ← mul_sub,map_mul,(V.draw x).apply_algebraMap K]

theorem mem_box {x} (hx : x ∈ V.c.box.set) : c.proj' x ∈ c.box.set ↔ x ∈ c.d.box.set :=
  (c.b.box.mem_resize c.ne (c.proj'_apply x)).trans (c.mem hx).symm

variable [IsAlgClosed K]

theorem continuous_proj' : ContinuousOn c.proj' V.c.box.set :=
  (Berk.continuous_line K _).comp_continuousOn V.continuousOn

variable (p : ℕ) [Fact p.Prime] [CharP k p] (h : LocalFinite p k)

include p h

theorem bound (f) (hf : ∀ x, pt x ∈ c.d.box.set → V.reading x f ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ x, pt x ∈ c.d.box.set → d ≤ ‖V.reading x f‖ := by
  have hn : Γ.eval f ≠ 0 := by
    obtain ⟨x,hx⟩ := (denseRange_pt (K := K)).mem_nhds c.d.box_nhds
    intro e
    apply hf x hx
    change V.point x (Γ.eval f) = _
    rw [e,map_zero]
  have hp x (hx : x ∈ c.d.box.set) : 0 < V.draw x (Γ.eval f) := by
    refine lt_of_le_of_ne (apply_nonneg ..) (Ne.symm ?_)
    intro hz
    obtain ⟨z, he⟩ := Berk.classical_of_zero K (V.m.full_of_finite p h).curve hn hz
    have he' := congrArg V.read he
    rw [V.read_draw p h (interior_subset (c.region hx)), V.read_pt p h] at he'
    subst x
    apply hf _ hx
    rw [he] at hz
    change V.point _ _ = _
    rw [V.point_coord]
    exact norm_eq_zero.mp hz
  obtain ⟨d,hd,hd'⟩ := c.d.box.isCompact.exists_forall_le'
    ((Berk.continuous_eval _).comp_continuousOn
      (V.continuousOn.mono (c.region.trans interior_subset))) hp
  refine ⟨_,hd,fun x hx => ?_⟩
  have hlow : _ ≤ V.draw _ _ := hd' _ hx
  rw [V.draw_pt (interior_subset (c.region hx))] at hlow
  exact hlow

omit p h in
theorem reading_denom (x) (hx : pt x ∈ c.d.box.set) :
    V.reading x (aeval P.t P.denom) ≠ 0 := by
  rw [← aeval_algHom_apply]
  exact (c.denom ((V.proj_pt P (interior_subset (c.region hx))) ▸ c.maps hx)).ne_zero

theorem proj_bd {x} (hx : x ∈ c.d.box.set) :
    c.proj' x ∈ c.box.bd ↔ x ∈ c.d.box.bd := by
  have hx' := interior_subset (c.region hx)
  have hy := (c.mem_box hx').mpr hx
  change _ ∈ (c.box.bd : Set (BLine K)) ↔ _ ∈ (c.d.box.bd : Set (BLine K))
  rw [← Box.frontier_set, ← Box.frontier_set, frontier, frontier, Set.mem_sdiff, Set.mem_sdiff,
    and_iff_right (subset_closure hy), and_iff_right (subset_closure hx), not_iff_not]
  constructor
  · intro h
    have hn := mem_interior_iff_mem_nhds.mp (c.region hx)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hn,(c.continuous_proj'.continuousAt hn)
      (mem_interior_iff_mem_nhds.mp h)] with z hz hz'
    exact (c.mem_box hz).mp hz'
  · intro hi
    have hc : Berk.Covered K (V.draw x) := ⟨_,(V.chart p h).e.map_source (c.region hx)⟩
    refine Berk.line_local hc.mem_inner ?_
    have ht := (V.continuous_read p h).continuousAt (x := V.draw x)
    rw [ContinuousAt, V.read_draw p h hx'] at ht
    filter_upwards [ht (mem_interior_iff_mem_nhds.mp hi)] with z hz
    rw [← V.draw_read z]
    exact (c.mem_box (V.read_mem z)).mpr hz

theorem open_coord (x) (hx : pt x ∈ c.d.box.set) :
    𝓝 (c.a * V.reading x P.t) ≤ Filter.map (fun y => c.a * V.reading y P.t) (𝓝 x) := by
  have e (x) : c.a * V.reading x P.t = (V.chart p h).point x c.coord := by
    rw [coord,map_mul,AlgHom.commutes]
    rfl
  simp_rw [e]
  refine (V.chart p h).open_map (V.m.full_of_finite p h).curve (fun z he => ?_) (c.region hx)
  obtain ⟨t,rfl⟩ : ∃ t, z = c.a * t := ⟨_,(mul_div_cancel₀ _ c.ne).symm⟩
  have hp : 0 < c.proj' (gauss 0 1) (c.a*t) := by
    rw [c.proj'_apply,V.proj_center,gauss_apply]
    exact mul_pos (norm_pos_iff.mpr c.ne) (zero_lt_one.trans_le (le_max_right ..))
  change 0 < V.draw _ (c.coord - _) at hp
  rw [he,map_zero] at hp
  exact lt_irrefl _ hp

def star : Star (V.chart p h).study where
  dom := c.d.box
  region := c.region
  base := c.box
  outer_le := by
    change ‖c.a‖ * (c.b.r V.base.pole)⁻¹ ≤ _
    rw [c.norm_a,mul_inv_cancel₀ (c.b.pos _ c.b.pole_mem).ne']
  center_le := by
    change ‖c.a * 0‖ ≤ _
    simp
  z x := c.a * V.reading x P.t
  u x := c.scale.b * V.reading x P.u
  reg_z := (regOn_const c.a).mul (((V.chart p h).regOn_eval (Γ.eval P.t)).mono c.region)
  reg_u := (regOn_const c.scale.b).mul (((V.chart p h).regOn_eval (Γ.eval P.u)).mono c.region)
  proj := c.proj'
  continuous_proj := c.continuous_proj'.mono (c.region.trans interior_subset)
  proj_pt x hx := by
    rw [proj',V.draw_pt (interior_subset (c.region hx)), Berk.line_pt, coord, map_mul,
      AlgHom.commutes]
    rfl
  maps_proj := fun _ hx => (c.mem_box (interior_subset (c.region hx))).mpr hx
  proj_bd := c.proj_bd p h
  F := c.scale.eqn
  coeff_le := c.scale.coeff_le
  monic := c.scale.monic
  degree_pos := c.scale.degree.symm ▸ P.degree_pos
  equation x _ := by rw [c.scale.eval, V.reading_eqn, mul_zero]
  inj hx hy ht hu := c.inj hx hy (mul_left_cancel₀ c.ne ht) (mul_left_cancel₀ c.scale.ne_zero hu)
  surj {a b} ha he := by
    obtain ⟨t,rfl⟩ : ∃ t, a = c.a * t := ⟨_,(mul_div_cancel₀ _ c.ne).symm⟩
    obtain ⟨u,rfl⟩ : ∃ u, b = c.scale.b * u := ⟨_,(mul_div_cancel₀ _ c.scale.ne_zero).symm⟩
    rw [c.scale.eval,mul_eq_zero_iff_left (pow_ne_zero _ c.scale.ne_zero)] at he
    obtain ⟨x,hx,rfl,rfl⟩ := c.surj ((c.b.box.pt_resize c.ne t).mp ha) he
    exact ⟨x,hx,rfl,rfl⟩
  deriv_bound := by
    obtain ⟨d,hd,he⟩ := c.bound p h (aevalAeval P.t P.u (derivative P.eqn)) (fun x hx =>
      ne_zero_of_dvd_ne_zero (c.reading_denom _ hx) (map_dvd _ P.dvd))
    have hb := norm_pos_iff.mpr c.scale.ne_zero
    refine ⟨‖c.scale.b‖ ^ P.eqn.natDegree * d / ‖c.scale.b‖,
      div_pos (mul_pos (pow_pos hb _) hd) hb, fun x hx => (div_le_iff₀' hb).mpr ?_⟩
    rw [← norm_mul, c.scale.deriv, plane_nat, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (he x hx) (pow_pos hb _).le
  open_z := c.open_coord p h

theorem expandable : (V.chart p h).study.Expandable c.d.box := by
  intro U hU hu
  obtain ⟨e,he,hed,heb⟩ := c.expand hU hu
  refine ⟨e.star p h,he,hed,fun x hx => ?_⟩
  exact (e.b.box.margin_resize e.ne (e.proj'_apply x)).mpr (e.b.margin (heb (c.maps hx)))

end Shell

end OAI.AlgebraicGeometry.Langlands.CFF.View
