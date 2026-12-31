module

import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.IntegralChart
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Leaf
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LynPoints
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.PowerTrace

/-! Disk geometry and crude trace bounds for projective line cohomology. -/

public section
set_option autoImplicit false

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

open CategoryTheory NumberTheory.Langlands.AG Space Filter

namespace Disk
variable (s : Disk)

abbrev base := spec s.k

abbrev line := Lyn s.base

abbrev proj := Lyn.π s.base

@[expose] def x : spec s.Ω ⟶ s.base := sp s.k.subtype

@[expose] def z : s.Ω → (spec s.Ω ⟶ s.line) := zeta s.x

@[expose] def infy : spec s.Ω ⟶ s.line := s.x ≫ Lyn.top _

lemma x_fixed : GFFixed s.p s.d s.x := gfFixed_subfield _ _

lemma z_fixed {n : ℕ+} (u : s.E n) : GFFixed s.p (s.d*n) (s.z u) :=
  (gfFixed_zeta (s.x_fixed.mul n) _).mpr u.property

lemma infy_fixed : GFFixed s.p s.d s.infy := s.x_fixed.comp _

@[expose] def chart : Set s.line.Pt := Set.range (ptMap (Lyn.chart s.base 0))

@[expose] def values (U : Set s.line.Pt) : Set s.Ω := {a | spot (s.z a) ∈ U}

lemma z_mem (a) : spot (s.z a) ∈ s.chart := zeta_mem _ _

lemma chart_nonempty : s.chart.Nonempty := ⟨_,s.z_mem 0⟩

lemma z_injective : Function.Injective s.z := zeta_inj _

lemma z_proj (a) : s.z a ≫ s.proj = s.x := zeta_proj _ _

variable [LynFacts]

lemma chart_open : IsOpen s.chart := ((Lyn.facts _).chart_open _).pt.isOpen_range

lemma infy_not : spot s.infy ∉ s.chart := by
  unfold chart infy
  rw [(Lyn.facts _).chart_range, spot_comp]
  exact fun h => h ⟨_,rfl⟩

lemma line_irreducible : IrreducibleSpace s.line.Pt :=
  (Lyn.facts _).irreducible inferInstance inferInstance

lemma values_cofinite {U : Set s.line.Pt} (ho : IsOpen U) (hn : U.Nonempty) :
    s.values U ∈ cofinite :=
  zeta_cofinite_field ho hn s.x

lemma avoiding (S : Set s.Ω) (h : S ∈ cofinite) :
    ∃ U : Set s.line.Pt, IsOpen U ∧ U.Nonempty ∧
      ∀ n (u : s.E n), u.val ∈ s.values U → u.val ∈ S := by
  have : IsScheme s.line := (Lyn.facts _).smooth.representable.scheme
  let T : Set s.Ω := {a | a ∉ S ∧ ∃ n, a ∈ s.E n}
  have fin : T.Finite := (show Sᶜ.Finite from h).subset (fun _ h => h.1)
  refine ⟨(⋃ a ∈ T, {spot (s.z a)})ᶜ, (fin.isClosed_biUnion ?_).isOpen_compl,
    ⟨spot s.infy, ?_⟩, ?_⟩
  · rintro a ⟨-,n,ha⟩
    exact (s.z_fixed (n := n) ⟨a,ha⟩).closed (s.dpos n).ne' (Lyn.facts _).proper.separated

  · intro h
    obtain ⟨a,_,e⟩ := Set.mem_iUnion₂.mp h
    exact s.infy_not ((show spot s.infy = spot (s.z a) from e).symm ▸ s.z_mem a)
  · intro n u hu
    by_contra h
    exact hu (Set.mem_biUnion (show u.val ∈ T from ⟨h,n,u.property⟩) rfl)

end Disk

namespace Leaf

open NumberTheory.Langlands.Extensions

variable {s : Disk} {A : Leaf s} {B : ℝ}

lemma Regular.bounded (h : A.Regular) :
    ∃ r : ℕ, ∀ n (x : s.E n), (A.pt n x).card ≤ r := by
  obtain ⟨r,T,hT,h⟩ := h
  have aux (a : s.Ω) : ∃ b : ℕ, ∀ n (x : s.E n), x.val = a → (A.pt n x).card = b := by
    by_cases h : ∃ (m : ℕ+) (y : s.E m), y.val = a
    · obtain ⟨m,y,rfl⟩ := h
      refine ⟨(A.pt m y).card, fun n x e => ?_⟩
      have g : ∀ (i j : ℕ+) (u : s.E i) (v : s.E j), i = j → u.val = v.val → A.pt i u = A.pt j v := by
        rintro i j u v rfl e
        rw [Subtype.ext e]
      simpa [A.pow] using congrArg Multiset.card (g _ _ (s.raise n m x) (s.raise m n y)
        (mul_comm _ _) e)
    · exact ⟨0,fun n x e => (h ⟨n,x,e⟩).elim⟩

  choose b hb using aux
  obtain ⟨c,hc⟩ := ((show Tᶜ.Finite from hT).image b).bddAbove
  refine ⟨max r c, fun n x => ?_⟩
  by_cases hx : x.val ∈ T
  · rw [h n x hx]; exact le_max_left _ _
  · rw [hb _ n x rfl]
    exact le_max_of_le_right (hc ⟨_,hx,rfl⟩)

private lemma Regular.coeff (h : A.Regular) (hB : 0 ≤ B) (b : A.Bound Set.univ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (u : s.E n), ‖(A.pt n u).sum‖ ≤ C * B^n.val := by
  obtain ⟨c,hc⟩ := h.bounded
  refine ⟨c,by positivity,fun n u => ?_⟩
  apply le_trans (b := (A.pt n u).card * B ^ n.val)
  · simpa [Multiset.powerSum] using norm_powerSum (b n u trivial) 1
  · gcongr; exact hc n u

set_option backward.isDefEq.respectTransparency.types false in
lemma crude (g h : Multiset ℂ) (hB : 0 ≤ B) (b : A.Bound Set.univ B)
    (r : A.Regular) (bh : ∀ z ∈ h, ‖z‖ ≤ B * s.q)
    (t : ∀ n : ℕ+, h.powerSum n - g.powerSum n = ∑ u, (A.pt n u).sum) :
    ∀ z ∈ g, ‖z‖ ≤ B * s.q := by
  obtain ⟨C,_,hC⟩ := r.coeff hB b
  intro z hz
  refine norm_le_of_powerSum (C := h.card + C) (mul_nonneg hB s.qpos.le) ?_ hz

  filter_upwards [align_atTop (eventually_gt_atTop 0)] with n hn
  rw [show g.powerSum n = h.powerSum n - ∑ u, (A.pt ⟨n,hn⟩ u).sum by rw [← t]; simp, add_mul]
  apply (Complex.re_le_norm _).trans
  apply (norm_sub_le _ _).trans
  apply add_le_add (norm_powerSum bh n)
  apply (norm_sum_le_of_le _ (fun u _ => hC ⟨n,hn⟩ u)).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, s.cardEq, mul_pow]
  exact le_of_eq (by dsimp; ring)

lemma sparse (g i : Multiset ℂ) (hB : 0 ≤ B) (b : A.Bound Set.univ B)
    (r : A.Regular) (e : A.Rare) (bi : ∀ z ∈ i, ‖z‖ ≤ B)
    (t : ∀ n : ℕ+, g.powerSum n = i.powerSum n + ∑ u, (A.pt n u).sum) :
    ∀ z ∈ g, ‖z‖ ≤ B := by
  classical
  obtain ⟨C,c,hC⟩ := r.coeff hB b
  obtain ⟨T,hT,e⟩ := e
  have f : Tᶜ.Finite := hT
  let D : ℝ := f.toFinset.card
  intro z hz
  refine norm_le_of_powerSum (C := i.card + D*C) hB ?_ hz
  suffices ∀ n : ℕ+, (g.powerSum n).re ≤ (i.card + D*C) * B ^ n.val from
    Eventually.mono (align_atTop (eventually_gt_atTop 0)) fun n hn => this ⟨n,hn⟩
  intro n
  rw [t, add_mul]
  apply (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  apply add_le_add (norm_powerSum bi _)

  let S := Finset.univ.filter (fun u : s.E n => u.val ∉ T)
  have hc : S.card ≤ f.toFinset.card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro u hu
    exact f.mem_toFinset.mpr (Finset.mem_filter.mp hu).2
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun u _ hu => ?_)]
  · apply (norm_sum_le_of_le _ (fun u _ => hC n u)).trans
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    gcongr
    unfold D; exact_mod_cast hc
  · rw [e n u (by simpa [S] using hu)]
    rfl

end Leaf
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
