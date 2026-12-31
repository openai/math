module

public import OAI.AlgebraicGeometry.Langlands.Berk.Maximum
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Rational
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import OAI.AlgebraicGeometry.Langlands.AffinoidPowerBoundedness

/-! # Maximum comparison at strict classical levels -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.AlgebraicGeometry.Langlands.Berk

open NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A] [IsAlgClosed K]

open Affinoid
variable {x : Berk A} {u v : (A →ₐ[K] K) → ℝ} {S : Set (Berk A)}

theorem frequent_region (h : IsRegion K S) (hx : x ∈ S) : ∃ᶠ z in x.cn K, pt z ∈ S := by
  obtain ⟨B,f,hf⟩ := h
  obtain ⟨y,rfl⟩ := hf.surj hx
  rintro ⟨T,hT,h⟩
  have hd := mem_closure_iff_frequently.mp (denseRange_pt (K := K) y)
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := (hd.and_eventually (((continuous_map f).tendsto y).eventually hT)).exists
  exact h (show pt (z.comp f) ∈ T from hz) (hf.mem (pt z))

variable {ι : Type*} [Finite ι]
variable (K) in
theorem frequent_levels (a : ι → A) (ha : ∀ i, 0 < x (a i))
    (hk : ∀ i, ∃ c : K, ‖c‖ = x (a i)) :
    ∃ᶠ z in x.cn K, ∀ i, pt z (a i) = x (a i) := by
  choose c hc using hk
  let b (i) := algebraMap K A (c i)⁻¹ * a i
  have hb (y : Berk A) (i) : y (b i) = 1 ↔ y (a i) = x (a i) := by
    rw [show y (b i) = _ from map_mul y _ _, y.apply_algebraMap K, norm_inv, hc,
      inv_mul_eq_one₀ (ha i).ne']
    exact eq_comm
  let s := (Set.finite_range b).toFinset
  have he : laurent s s = {y | ∀ i, y (a i) = x (a i)} := by
    ext
    simp [laurent,s, ← hb, ← forall_and, le_antisymm_iff]
  have h := isRegion_laurent K s s
  rw [he] at h
  exact frequent_region h (fun _ => rfl)

theorem WPSHAt.level (hu : WPSHAt x u) {r : ℝ} (a : A)
    (ha : 0 < x a) (hk : ∃ c : K, ‖c‖ = x a)
    (h : ∀ᶠ z in x.cn K, ‖z a‖ = x a → u z ≤ r) :
    extend u x ≤ r :=
  hu.extend_le_of_levels (fun _ : Unit => a) (fun _ => ha)
    (frequent_levels K _ (fun _ => ha) (fun _ => hk))
    (h.mono fun _ hz h' => hz (h' ()))

/-- Compare with a harmonic function on a compact set. At each frontier point
it suffices to know the classical bound nearby on a single strict level passing
through the point. -/
theorem WPSHOn.compare_level (hu : WPSHOn S u) (hc : IsCompact S) (hv : HarmOn S v)
    (h : ∀ x ∈ frontier S, ∃ a : A, 0 < x a ∧ (∃ c : K, ‖c‖ = x a) ∧
      ∀ᶠ z in x.cn K, ‖z a‖ = x a → u z ≤ v z) :
    ∀ z, pt z ∈ S → u z ≤ v z := by
  have hw : WPSHOn S (fun z => u z - v z) := by
    simp only [sub_eq_add_neg]
    exact fun x hx => (hu _ hx).add_harm (hv _ hx).neg
  intro z hz
  rw [← sub_nonpos]
  exact le_of_eq_of_le (hw _ hz).extend_pt.symm
    (hw.maximum hc (fun x hx => by
      obtain ⟨a,ha,hk,hb⟩ := h x hx
      exact (hw _ (hc.isClosed.frontier_subset hx)).level a ha hk
        (hb.mono fun _ h e => sub_nonpos.mpr (h e))) _ hz)

namespace WPSHOn
variable {a : A} {r s : ℝ}

/-- Maximum on the inverse image of a strict disk. -/
theorem disk (hu : WPSHOn {x | x a ≤ s} u)
    (hs : 0 < s) (hsk : ∃ c : K, ‖c‖ = s)
    {c : ℝ} (h : ∀ z, ‖z a‖ = s → u z ≤ c) :
    ∀ z, ‖z a‖ ≤ s → u z ≤ c := by
  have hc := isClosed_le (continuous_eval a) (continuous_const (y := s))
  refine hu.compare_level hc.isCompact (fun _ _ => HarmAt.const c) ?_
  intro x hx
  have he : x a = s := by
    refine (show x a ≤ s from hc.frontier_subset hx).eq_or_lt.resolve_right fun hl =>
      hx.2 (mem_interior_iff_mem_nhds.mpr ?_)
    exact ((continuous_eval a).tendsto x) (Iic_mem_nhds hl)
  rw [← he] at hs hsk h
  exact ⟨a,hs,hsk,Eventually.of_forall h⟩

/-- Affine comparison on the inverse image of a strict closed annulus. -/
theorem annulus (hu : WPSHOn {x | x a ∈ Icc r s} u)
    (hr : 0 < r) (hrk : ∃ c : K, ‖c‖ = r) (hsk : ∃ c : K, ‖c‖ = s)
    {c d : ℝ} (h : ∀ z, ‖z a‖ = r ∨ ‖z a‖ = s → u z ≤ c + d * Real.log ‖z a‖) :
    ∀ z, ‖z a‖ ∈ Icc r s → u z ≤ c + d * Real.log ‖z a‖ := by
  have hc : IsClosed {x : Berk A | x a ∈ Icc r s} := isClosed_Icc.preimage (continuous_eval a)
  refine hu.compare_level hc.isCompact (fun x hx =>
    (HarmAt.const c).add ((HarmAt.log a (hr.trans_le hx.1)).const_mul d)) ?_
  intro x hx
  have hm := hc.frontier_subset hx
  have he : x a = r ∨ x a = s := by
    by_contra! hn
    exact hx.2 (mem_interior_iff_mem_nhds.mpr (((continuous_eval a).tendsto x)
      (Icc_mem_nhds (hm.1.lt_of_ne hn.1.symm) (hm.2.lt_of_ne hn.2))))
  exact ⟨a, hr.trans_le hm.1, by rcases he with rfl|rfl <;> assumption,
    Eventually.of_forall fun z hz => h z (hz.symm ▸ he)⟩

end WPSHOn

/-- Any charted point is inner: on a connected chart piece, the reduction
of any power-bounded function must be constant. -/
theorem Covered.mem_inner (hx : Covered K x) : x ∈ inner K A := by
  obtain ⟨c,hc⟩ := hx
  obtain ⟨b,hb,hsub⟩ := BLine.exists_box (c.e.open_source.mem_nhds (c.e.map_target hc))
  let V := c.e '' b.set
  have hV : IsPreconnected V :=
    b.isConnected.isPreconnected.image _ (c.e.continuousOn.mono hsub)
  have hx : x ∈ V := ⟨_,interior_subset hb,c.e.right_inv hc⟩
  have hcov : ∀ y ∈ V, Covered K y := by
    rintro _ ⟨y,hy,rfl⟩; exact ⟨_,c.e.map_source (hsub hy)⟩
  obtain ⟨_,hy,z,rfl⟩ := mem_closure_iff.mp (BLine.denseRange_pt _)
    _ isOpen_interior hb
  let f := c.point z
  have hf : pt f ∈ V :=
    ⟨_, interior_subset hy,c.map_pt (hsub (interior_subset hy))⟩
  intro a ha
  let d := a - algebraMap K A (f a)
  refine ⟨f a, ?_⟩
  change x d < 1
  have hd (y : Berk A) : y d ≤ 1 := by
    unfold d
    rw [sub_eq_add_neg]
    refine (y.isNonarchimedean K _ _).trans (max_le (ha.le _) ?_)
    simpa using (show ‖f a‖ ≤ 1 from ha.le (pt f))
  let W := {y : Berk A | Covered K y ∧ y d = 1}
  have hw : IsOpen W := isOpen_iff_mem_nhds.mpr (by
    rintro y ⟨hy,he⟩
    have hm : IsLocalMax (· d) y := Eventually.of_forall fun _ => (hd _).trans_eq he.symm
    filter_upwards [hy.eventually, hy.strong_max hm] with _ h h' using ⟨h,h'.trans he⟩)
  by_contra! hn
  obtain ⟨_,_,h,h'⟩ := hV W {y | y d < 1} hw
    (isOpen_lt (continuous_eval _) continuous_const)
    (fun y hy => (hd y).eq_or_lt.imp_left (fun he => ⟨hcov y hy,he⟩))
    ⟨x,hx,hcov _ hx,(hd x).antisymm hn⟩
    ⟨_,hf, by change ‖f d‖ < 1; simp [d]⟩
  exact ne_of_lt h' h.2

end OAI.AlgebraicGeometry.Langlands.Berk
