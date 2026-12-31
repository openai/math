module

public import OAI.AlgebraicGeometry.Langlands.Berk.BoxBuild
public import OAI.AlgebraicGeometry.Langlands.DimDefs
import OAI.AlgebraicGeometry.Langlands.Berk.IsCurve.Curve
import OAI.AlgebraicGeometry.Langlands.AffinoidPowerBoundedness
import OAI.AlgebraicGeometry.Langlands.FiniteSurj

/-! # Box models on normal curves -/

@[expose] public section

noncomputable section
open Set Topology Filter

namespace OAI.AlgebraicGeometry.Langlands.Berk

open NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]

variable {x : Berk A} {a : A} {r : K}

theorem residue_le (hx : x ∈ inner K A) (hr : r ≠ 0) (ha : ∀ y : Berk A, y a ≤ ‖r‖) :
    ∃ c : K, x (a - algebraMap K A c) < ‖r‖ := by
  have hp : PowerBounded (algebraMap K A r⁻¹ * a) := by
    refine (Affinoid.powerBounded_iff K _).mpr fun y => ?_
    rw [map_mul, y.apply_algebraMap K, norm_inv, ← div_eq_inv_mul]
    exact (div_le_one (norm_pos_iff.mpr hr)).mpr (ha y)
  obtain ⟨c,hc⟩ := hx _ hp
  refine ⟨r*c,?_⟩
  have h := mul_lt_mul_of_pos_left hc (norm_pos_iff.mpr hr)
  rw [← x.apply_algebraMap K, ← map_mul, mul_sub, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ hr, map_one, one_mul, ← map_mul, mul_one, x.apply_algebraMap K] at h
  exact h

theorem residue_ge (hx : x ∈ inner K A) (hr : r ≠ 0) (ha : ∀ y : Berk A, ‖r‖ ≤ y a)
    (hx' : x a = ‖r‖) : ∃ c : K, x (a - algebraMap K A c) < ‖r‖ := by
  have hp := norm_pos_iff.mpr hr
  obtain ⟨b,hb⟩ := (isUnit K fun y => (hp.trans_le (ha y)).ne').exists_right_inv
  have hb' (y : Berk A) : y b = (y a)⁻¹ := by
    exact eq_inv_of_mul_eq_one_right (by rw [← map_mul, hb, map_one])
  obtain ⟨c,hc⟩ := residue_le (a := b) hx (inv_ne_zero hr)
    (fun y => by rw [hb',norm_inv]; exact inv_anti₀ hp (ha y))
  rw [norm_inv] at hc
  have he : line K b x 0 = ‖r‖⁻¹ := by simp [line, hb', hx']
  have hn := BLine.dist_of_lt (a := c) (lt_of_lt_of_eq hc he.symm)
  rw [dist_zero_right, he] at hn
  have hn' : 0 < ‖c‖ := hn.symm ▸ inv_pos.mpr hp
  refine ⟨c⁻¹, (mul_lt_mul_iff_left₀ hn').mp ?_⟩
  have h := mul_lt_mul_of_pos_left hc hp
  rw [← x.apply_algebraMap K, ← map_mul, sub_mul, ← map_mul,
    inv_mul_cancel₀ (norm_pos_iff.mp hn'), map_one, x.apply_algebraMap K, hn]
  rw [← hx', ← map_mul, mul_sub, hb, ← neg_sub (a * algebraMap K A c),
    map_neg_eq_map, hx'] at h
  exact h

theorem line_mem_interior [IsAlgClosed K] {t : A} {b : BLine.Box K}
    (h : ∀ y, line K t y ∈ b.set) (hx : x ∈ inner K A) :
    line K t x ∈ interior b.set := by
  rw [b.interior_set]
  refine ⟨h _, fun hb => ?_⟩
  obtain ⟨d,hd,hg⟩ : ∃ d : BLine.Disk K, (d = b.outer ∨ d ∈ b.holes) ∧ line K t x = d.g := by
    rcases b.mem_bd.mp hb with h | ⟨d,hd,h⟩
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr hd,h.symm⟩
  obtain ⟨s,hs⟩ := d.strict
  have hn : s ≠ 0 := norm_pos_iff.mp (hs.symm ▸ d.pos)
  let a := t - algebraMap K A d.c
  obtain ⟨c,hc⟩ : ∃ c, x (a - algebraMap K A c) < ‖s‖ := by
    rcases hd with rfl | hd
    · exact residue_le hx hn fun y => hs.symm ▸ (h y).1
    · refine residue_ge hx hn (fun y => hs.symm ▸ (h y).2 d hd) ?_
      change line K t x d.c = _
      rw [hg, d.g_c, hs]
  unfold a at hc
  rw [← sub_add_eq_sub_sub, ← map_add, hs] at hc
  change line K t x (d.c + c) < _ at hc
  rw [hg, d.g_apply] at hc
  exact hc.not_ge (le_max_right ..)

variable [IsAlgClosed K] {t : A} {b : BLine.Box K}

theorem BoxModel.inner_iff (h : BoxModel K t b) :
    x ∈ inner K A ↔ line K t x ∈ interior b.set :=
  ⟨line_mem_interior h.mem, h.mem_inner⟩

theorem BoxModel.covered_inner (h : BoxModel K t b) :
    ∀ x ∈ inner K A, Covered K x :=
  fun _ hx => h.covered (h.inner_iff.mp hx)

theorem BoxModel.connected (h : BoxModel K t b) : ConnectedSpace (Berk A) := by
  have he : IsEmbedding (line K t) := ⟨h.inducing,h.injective⟩
  have hc : IsConnected (range (line K t)) := h.range_line.symm ▸ b.isConnected
  have := isConnected_iff_connectedSpace.mp hc
  let e := he.toHomeomorph
  exact e.symm.surjective.connectedSpace e.symm.continuous

theorem exists_box_curve (b : BLine.Box K) :
    ∃ (A : AffinoidAlg K) (t : A), BoxModel K t b ∧ IsCurve A := by
  obtain ⟨A,t,h,S,g,hg⟩ := exists_box_model b
  have := h.connected
  exact ⟨A,t,h,(IsCurve.disk K).dom hg (hg.range ▸ isConnected_range (continuous_map g))⟩

end OAI.AlgebraicGeometry.Langlands.Berk
