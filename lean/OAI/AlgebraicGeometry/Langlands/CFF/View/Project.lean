module

public import OAI.AlgebraicGeometry.Langlands.CFF.Plane
public import OAI.AlgebraicGeometry.Langlands.CFF.View.Draw
public import OAI.AlgebraicGeometry.Langlands.CFF.Fan.Shell
public import OAI.AlgebraicGeometry.Langlands.Berk.BoxModel

/-! # Projecting to the base -/

@[expose] public section

noncomputable section
open Topology Set Filter OAI.NumberTheory.Langlands.BLine

namespace OAI.AlgebraicGeometry.Langlands.CFF.View

open NumberTheory.Langlands

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra k K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Affinoid K A]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ}
  {Γ : Frame K S A} (V : View Γ R) (P : Plane S)

def base : Fan K (Option k) := baseFan V.m.rep

def proj (x : BLine K) := Berk.line K (Γ.eval P.t) (V.draw x)

variable [IsAlgClosed K] {x : BLine K}

theorem continuous_proj : ContinuousOn (V.proj P) V.c.box.set :=
  (Berk.continuous_line K _).comp_continuousOn V.continuousOn

private theorem proj_wt (hx : x ∈ V.c.box.set) (a : k) :
    V.proj P x (algebraMap k K a) = V.D.wt ((P.t:F) - algebraMap k F a) x := by
  change V.draw x (Γ.eval P.t - _) = _
  rw [← Γ.commutes, ← map_sub, V.draw_eval hx]
  · rfl
  intro h
  have e : (P.t:F) = algebraMap k F a := congrArg Subtype.val (sub_eq_zero.mp h)
  exact P.tr (by rw [e]; exact isAlgebraic_algebraMap _)

private theorem proj_zero (hx : x ∈ V.c.box.set) :
    V.proj P x 0 = V.D.wt (P.t:F) x := by simpa using V.proj_wt P hx 0

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] [IsAlgClosed K] in
theorem center_mem : gauss 0 1 ∈ V.c.box.set := mem_of_mem_nhds V.c.box_nhds

theorem proj_center : V.proj P (gauss 0 1) = gauss 0 1 := by
  rw [V.base.center_iff]
  rintro (_|a)
  · change V.base.r V.base.pole _ = _
    rw [V.base.r_pole,V.proj_zero P V.center_mem,V.D.wt_center,max_self,inv_one]
  · rw [V.base.r_ne (by intro h; cases h)]
    change min 1 (V.proj P _ (algebraMap k K a)) = _
    rw [V.proj_wt P V.center_mem,V.D.wt_center,min_self]

theorem r_proj (w : Place k F) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ V.c.box.set, V.D.r w x < 1 →
      V.base.r (w.value P.t) (V.proj P x) = V.D.r w x ^ n := by
  cases h : w.value P.t with
  | some a =>
    have := (w.value_some_ord a P.tr).mp h
    let n := (w.ord ((P.t:F) - algebraMap k F a)).toNat
    have hn : 0 < n := Int.pos_iff_toNat_pos.mp this
    refine ⟨n,hn,fun x hx hr => ?_⟩
    rw [V.base.r_ne (by intro h; cases h)]
    change min 1 (V.proj P _ (algebraMap k K a)) = _
    rw [V.proj_wt P hx,V.D.wt_of_lt _ hr, ← Int.toNat_of_nonneg this.le, zpow_natCast]
    exact min_eq_right (pow_lt_one₀ (V.D.r_nonneg ..) hr hn.ne').le
  | none =>
    have hm := w.value_none.mp h
    have hw : w ∈ V.c.S := (P.poles w).mpr hm
    have ho := not_le.mp (w.mem.not.mp hm)
    let n := (-w.ord P.t).toNat
    have hn : 0 < n := Int.pos_iff_toNat_pos.mp (neg_pos.mpr ho)
    have he : w.ord P.t = -(n : ℤ) := by unfold n; omega
    refine ⟨n,hn,fun x hx hr => ?_⟩
    have hp := (V.c.pos w hw).trans_le (V.c.mem_box.mp hx w hw)
    change V.base.r V.base.pole _ = _
    rw [V.base.r_pole, V.proj_zero P hx,V.D.wt_of_lt _ hr, he, zpow_neg, zpow_natCast,
      max_eq_right, inv_inv]
    exact (one_lt_inv₀ (pow_pos hp n)).mpr (pow_lt_one₀ hp.le hr hn.ne') |>.le

theorem center_iff (hx : x ∈ V.c.box.set) :
    V.proj P x = gauss 0 1 ↔ x = gauss 0 1 := by
  refine ⟨fun he => ?_, fun h => h ▸ V.proj_center P⟩
  by_contra hne
  obtain ⟨w,hw⟩ := V.D.exists_r_lt hne
  obtain ⟨n,hn,ee⟩ := V.r_proj P w
  have := ee x hx hw
  rw [he,V.base.r_center] at this
  exact (pow_lt_one₀ (V.D.r_nonneg ..) hw hn.ne').ne' this

structure Shell where
  b : V.base.Cap
  uniform : b.Uniform
  avoids (x : K) : x ∈ P.denom.rootSet K → pt x ∉ b.box.set
  floor_lt (w) : w ∈ S → V.c.r w < b.r V.base.pole
  d : V.D.Cap
  region : d.box.set ⊆ interior V.c.box.set
  mem {x : BLine K} : x ∈ V.c.box.set → (x ∈ d.box.set ↔ V.proj P x ∈ b.box.set)

private theorem exists_gap (I : Set (Option k)) (hI : V.base.pole ∈ I) {m : ℝ} (hm : m ≤ 1)
    (hl : ∀ w ∈ S, V.c.r w < m) (U : Set (BLine K)) (ho : IsOpen U)
    (hv : ∀ y ∈ pt '' P.denom.rootSet K ∪ V.proj P '' (V.c.box.set \ U),
      ∃ i ∈ I, V.base.r i y < m) :
    ∃ c : V.Shell P, c.d.box.set ⊆ U ∧ (∀ i ∈ c.b.S, i ∈ I) ∧ c.b.r V.base.pole < m := by
  have hc := (((P.denom.rootSet_finite K).image pt).isCompact).union
    ((V.c.box.isCompact.diff ho).image_of_continuousOn ((V.continuous_proj P).mono sdiff_subset))
  obtain ⟨w₀,hw,hmax⟩ := S.exists_max_image V.c.r P.nonempty
  obtain ⟨b,bu,hb,bm,bi,ba⟩ := V.base.buffer _ hI _ hc (V.c.pos _ hw).le (hl w₀ hw) hm hv
  have bf w (h : w ∈ S) := (hmax w h).trans_lt hb
  have bp w (h : w ∈ S) : w.value P.t = V.base.pole :=
    w.value_none.mpr ((P.poles w).mp h)
  choose e he he' using V.r_proj P
  obtain ⟨d,hd,hd'⟩ := V.D.pull_cap (fun w => w.value P.t) (bp _ V.pole)
    (Place.finite_value P.tr) _ he b
  have hl' w (h : w ∈ S) : w ∈ d.S ∧ V.c.r w < d.r w := by
    have := hd w
    rw [bp w h] at this
    exact ⟨(this b.pole_mem).1,(bf w h).trans_le (this b.pole_mem).2⟩
  have region := (V.c.subset_inner d (fun w h => (hl' w h).1)
    (fun w h => (hl' w h).2)).trans V.c.inner_box
  have mem {x} (hx : x ∈ V.c.box.set) : x ∈ d.box.set ↔ V.proj P x ∈ b.box.set := by
    by_cases h : x = gauss 0 1
    · rw [h,V.proj_center]
      exact iff_of_true (mem_of_mem_nhds d.box_nhds) (mem_of_mem_nhds b.box_nhds)
    obtain ⟨w,hw⟩ := V.D.exists_r_lt h
    exact hd' _ _ _ hw (he' w x hx hw)
  refine ⟨⟨b,bu,fun x hx => ba _ (Or.inl ⟨_,hx,rfl⟩),bf,d,region,mem⟩,?_,bi,bm⟩
  intro x hx
  have hx' := interior_subset (region hx)
  by_contra h
  exact ba _ (Or.inr ⟨x,⟨hx',h⟩,rfl⟩) ((mem hx').mp hx)

theorem exists_shell {U} (h : U ∈ 𝓝 (gauss (0:K) 1)) :
    ∃ c : V.Shell P, c.d.box.set ⊆ U := by
  obtain ⟨W, hw, ho, hg⟩ := mem_nhds_iff.mp h
  obtain ⟨c, hc, -⟩ := V.exists_gap P univ (mem_univ _) le_rfl V.c.lt W ho (by
    intro y hy
    have : y ≠ gauss 0 1 := by
      rcases hy with ⟨z,_,rfl⟩|⟨x,⟨hx,hx'⟩,rfl⟩
      · exact Fan.pt_not_center _
      · exact (V.center_iff P hx).not.mpr (fun hh => hx' (hh ▸ hg))
    obtain ⟨i,hi⟩ := V.base.exists_r_lt this
    exact ⟨_,mem_univ i,hi⟩)
  exact ⟨c,hc.trans hw⟩

namespace Shell
variable {V P} (c : V.Shell P)

omit [IsAlgClosed K] in
theorem maps (hx : x ∈ c.d.box.set) : V.proj P x ∈ c.b.box.set :=
  (c.mem (interior_subset (c.region hx))).mp hx

theorem mem_interior (hx : x ∈ interior V.c.box.set) (hy : V.proj P x ∈ interior c.b.box.set) :
    x ∈ interior c.d.box.set := by
  have hn := mem_interior_iff_mem_nhds.mp hx
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hn, ((V.continuous_proj P).continuousAt hn)
    (mem_interior_iff_mem_nhds.mp hy)] with z hz hz'
  exact (c.mem hz).mpr hz'

theorem expand {U} (ho : IsOpen U) (hu : c.d.box.set ⊆ U) :
    ∃ c' : V.Shell P, c'.d.box.set ⊆ U ∧
      c.d.box.set ⊆ interior c'.d.box.set ∧ c.b.box.set ⊆ c'.b.inner := by
  obtain ⟨c',hc,hi,hr⟩ := V.exists_gap P (c.b.S : Set (Option k)) c.b.pole_mem
    (c.b.lt _ c.b.pole_mem).le c.floor_lt U ho (by
      intro y hy
      have : y ∉ c.b.box.set := by
        rcases hy with ⟨z,hz,rfl⟩|⟨x,⟨hx,hx'⟩,rfl⟩
        · exact c.avoids _ hz
        · exact fun h => hx' (hu ((c.mem hx).mpr h))
      rw [c.b.mem_box] at this
      push Not at this
      obtain ⟨i,hi,hiy⟩ := this
      exact ⟨i,hi,(c.uniform _ hi) ▸ hiy⟩)
  have hm := c'.b.subset_inner c.b (fun _ => hi _) (fun i h => by
    rw [c'.uniform i h, c.uniform i (hi i h)]
    exact hr)
  exact ⟨c',hc,fun _ hx => c'.mem_interior (c.region hx) (c'.b.inner_box (hm (c.maps hx))),hm⟩

end Shell

end OAI.AlgebraicGeometry.Langlands.CFF.View
