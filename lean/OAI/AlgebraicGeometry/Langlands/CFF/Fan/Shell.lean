module

public import OAI.AlgebraicGeometry.Langlands.CFF.Fan.Cap

/-! # Shrinking and widening a polar box -/

@[expose] public section

noncomputable section
open OAI.NumberTheory.Langlands.BLine Filter Set Topology

namespace OAI.AlgebraicGeometry.Langlands.CFF.Fan

open NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] {ι : Type}

def Cap.Uniform {D : Fan K ι} (c : Cap D) : Prop :=
  ∀ i ∈ c.S, c.r i = c.r D.pole

theorem buffer [IsAlgClosed K] (D : Fan K ι) (I : Set ι) (hI : D.pole ∈ I)
    (U : Set (BLine K)) (hc : IsCompact U) {b m : ℝ} (hb : 0 ≤ b) (hm : b < m)
    (hm1 : m ≤ 1) (hh : ∀ x ∈ U, ∃ i ∈ I, D.r i x < m) :
    ∃ c : D.Cap, c.Uniform ∧ b < c.r D.pole ∧ c.r D.pole < m ∧
      (∀ i ∈ c.S, i ∈ I) ∧ ∀ x ∈ U, x ∉ c.box.set := by
  classical
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover
    (fun p : I × Iio m => {x | D.r p.1 x < p.2}) (fun _ =>
      isOpen_lt (D.continuous_r _) continuous_const) (fun x hx => by
        obtain ⟨i,hi,hix⟩ := hh x hx
        obtain ⟨t,ht,ht'⟩ := exists_between hix
        exact mem_iUnion.mpr ⟨(⟨i,hi⟩, ⟨t,ht'⟩), ht⟩)
  let p : I × Iio m := (⟨_,hI⟩,⟨_,hm⟩)
  obtain ⟨q,_,hq⟩ := (insert p s).exists_max_image (fun j => j.2.val)
    (Finset.insert_nonempty ..)
  have h := hq p (Finset.mem_insert_self ..)
  obtain ⟨a,ha,ha'⟩ := exists_norm_between K (hb.trans h) q.2.2
  let c : D.Cap := {
    S := (insert p s).image (fun i => i.1.val)
    pole_mem := Finset.mem_image.mpr ⟨p, Finset.mem_insert_self ..,rfl⟩
    r := fun _ => ‖a‖
    pos := fun _ _ => (hb.trans h).trans_lt ha
    lt := fun _ _ => ha'.trans_le hm1
    strict := fun _ _ => ⟨a,rfl⟩ }
  refine ⟨c, fun _ _ => rfl,h.trans_lt ha,ha',?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact j.1.2
  · intro x hx hx'
    obtain ⟨j,hj,hjx⟩ := mem_iUnion₂.mp (hs hx)
    have hj' : j ∈ insert p s := Finset.mem_insert_of_mem hj
    have hjx : D.r j.1 x < ‖a‖ := lt_trans hjx ((hq j hj').trans_lt ha)
    exact hjx.not_ge (c.mem_box.mp hx' _ (Finset.mem_image.mpr ⟨j,hj',rfl⟩))

theorem Cap.mem_box_dir {D : Fan K ι} (c : D.Cap) {i x} (hx : D.r i x < 1) :
    x ∈ c.box.set ↔ (i ∈ c.S → c.r i ≤ D.r i x) := by
  rw [c.mem_box]
  refine ⟨fun h => h i, fun h j hj => ?_⟩
  by_cases he : j = i
  · exact he ▸ h (he ▸ hj)
  rw [D.r_other hx he]
  exact (c.lt j hj).le

theorem pull_cap [IsAlgClosed K] {τ : Type} (D : Fan K ι) {E : Fan K τ} (f : ι → τ)
    (fp : f D.pole = E.pole) (ff : ∀ j, (f ⁻¹' {j}).Finite)
    (e : ι → ℕ) (he : ∀ i, 0 < e i) (b : E.Cap) :
    ∃ c : D.Cap, (∀ i, f i ∈ b.S → i ∈ c.S ∧ b.r (f i) ≤ c.r i) ∧
      ∀ i x y, D.r i x < 1 → E.r (f i) y = D.r i x ^ e i →
        (x ∈ c.box.set ↔ y ∈ b.box.set) := by
  classical
  have : ∀ i, ∃ z : K, f i ∈ b.S → ‖z‖ ^ e i = b.r (f i) := by
    intro i; by_cases h : f i ∈ b.S
    · obtain ⟨a,ha⟩ := b.strict _ h
      obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (he i)
      exact ⟨z,fun _ => by rwa [← norm_pow]⟩
    · exact ⟨0, fun hh => (h hh).elim⟩
  choose z hz using this
  let s := (b.S.finite_toSet.preimage' (fun j _ => ff j)).toFinset
  have hs i : i ∈ s ↔ f i ∈ b.S := Finite.mem_toFinset _
  have hl i (h : f i ∈ b.S) : ‖z i‖ < 1 := lt_of_not_ge (fun hh =>
    (b.lt _ h).not_ge (by rw [← hz i h]; exact one_le_pow₀ hh))
  have hr i (h : f i ∈ b.S) : b.r (f i) ≤ ‖z i‖ := by
    rw [← hz i h]
    simpa using pow_le_pow_of_le_one (norm_nonneg _) (hl i h).le (he i)
  let c : D.Cap := {
    S := s
    pole_mem := (hs _).mpr (by rw [fp]; exact b.pole_mem)
    r i := ‖z i‖
    pos := fun i hi => let h := (hs i).mp hi; (b.pos _ h).trans_le (hr i h)
    lt := fun i hi => hl i ((hs i).mp hi)
    strict := fun i _ => ⟨_,rfl⟩ }
  refine ⟨c,fun i hi => ⟨(hs i).mpr hi,hr i hi⟩,fun i x y hx hy => ?_⟩
  have hy' : E.r (f i) y < 1 := by
    rw [hy]; exact pow_lt_one₀ (D.r_nonneg ..) hx (he i).ne'
  rw [c.mem_box_dir hx,b.mem_box_dir hy',hy]
  change (i ∈ s → ‖z i‖ ≤ D.r i x) ↔ _
  rw [hs]
  refine imp_congr_right fun h => ?_
  rw [← hz i h, pow_le_pow_iff_left₀ (norm_nonneg _) (D.r_nonneg ..) (he i).ne']

end OAI.AlgebraicGeometry.Langlands.CFF.Fan
