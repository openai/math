module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Color
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Stencil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Conjugate

/-!
# Breaking paintings into shades by a sticker
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model

open P2 P2.Primary P2.Count
open scoped Classical

variable {σ : Scale} {F : Level} {c : Coords σ} {ι : Type} {l : Loom ι c}

structure Chips (a : l.Pattern F) (t : Tariff) (r : ℝ) where
  ι : Type
  [finite : Finite ι]
  σ : ι → Shade F
  cheap (i) : ∃ H, Generators (σ i).K H ∧ t.C * ((σ i).deg : ℝ) ^ t.A * H ≤ r
  disj {i j} (hne : i ≠ j) : Disjoint (σ i).colors (σ j).colors
  cover {g} (hg : g ∈ a.tint) : ∃ i, g ∈ (σ i).colors
  sub (i) : (σ i).colors ⊆ a.tint
  label_eq {i g g'} (hg : g ∈ (σ i).colors) (hg' : g' ∈ (σ i).colors) :
    a.labels g = a.labels g'

attribute [instance] Chips.finite

/-- Exponent absorbing both absolute constants into the sticker price. -/
def Tariff.key (t : Tariff) : ℕ := (pow_unbounded_of_one_lt t.C one_lt_two).choose + t.A

namespace Chips

open IntermediateField

private lemma tariff_bound (t : Tariff) (s : Sticker) :
    t.C * (s.degree : ℝ) ^ t.A ≤ (2 + s.degree + (s.card : ℝ)) ^ t.key := by
  rw [Tariff.key, pow_add]
  have hc := (pow_unbounded_of_one_lt t.C one_lt_two).choose_spec.le
  refine mul_le_mul (hc.trans (pow_le_pow_left₀ (by norm_num) ?_ _)) ?_
    (by positivity) (by positivity)
  · exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  · exact pow_le_pow_left₀ (by positivity)
      (le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))) _

variable {s : Sticker} (hs : s.Valid F)

private abbrev K (s : Sticker) := adjoin ℚ (s : Set Qbar)

private def incl : K s →ₐ[ℚ] F := inclusion (adjoin_le_iff.mpr (fun x hx ↦ hs.1 x hx))

private def tag (g : F.G) (x : K s) : F := g (incl hs x)

private lemma matches_tag {a : l.Pattern F} (hd : l.Settles s a)
    {g g' : F.G} (h : tag hs g = tag hs g') : l.Match a a g g' := by
  obtain ⟨z, rfl⟩ := F.surjective_res g
  obtain ⟨z', rfl⟩ := F.surjective_res g'
  apply hd
  intro x hx
  let y : K s := ⟨x, subset_adjoin ℚ _ hx⟩
  change z (incl hs y) = z' (incl hs y)
  rw [← Level.coe_res, ← Level.coe_res]
  exact congrArg Subtype.val (congrFun h y)

private lemma exists_shade (t : Tariff) (g : F.G) :
    ∃ b : Shade F,
      (∀ g', g' ∈ b.colors ↔ tag hs g' = tag hs g) ∧
      ∃ H, Generators b.K H ∧ t.C * (b.deg : ℝ) ^ t.A * H ≤ s.price t.key := by
  obtain ⟨z, rfl⟩ := F.surjective_res g
  let L := (K s).map z.toAlgHom
  let e := (K s).equivMap z.toAlgHom
  have hL : L ≤ F.toIntermediateField := by
    rintro _ ⟨x,hx,rfl⟩
    let y := incl hs ⟨x,hx⟩
    change z y ∈ _
    rw [← Level.coe_res]
    exact Subtype.property _
  let b : Shade F := ⟨L, hL, (incl hs).comp e.symm.toAlgHom⟩
  refine ⟨b, fun g' ↦ ?_, ?_⟩
  · rw [Shade.mem_colors, funext_iff]
    -- Reindex by e
    change (∀ x : L, _ = incl hs (e.symm x)) ↔ _
    rw [e.surjective.forall]
    apply forall_congr'
    intro x
    rw [e.symm_apply_apply]
    have h : b.incl (e x) = (F.res z) (incl hs x) := Subtype.ext (F.coe_res z (incl hs x)).symm
    rw [h, eq_comm]
    exact g'.eq_symm_apply
  · have d : b.deg = s.degree := e.toLinearEquiv.finrank_eq.symm
    have n : 1 ≤ 1 + ∑ x ∈ s, hgt x :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun x _ ↦ hgt_nonneg x)
    refine ⟨_, Generators.of_adjoin n ?_ (adjoin_map ..).symm, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      change hgt (z x) ≤ _
      rw [hgt_conjugate]
      exact le_trans (Finset.single_le_sum (fun y _ ↦ hgt_nonneg y) hx)
        (le_add_of_nonneg_left zero_le_one)
    · rw [d]
      exact mul_le_mul_of_nonneg_right (tariff_bound t s) (zero_le_one.trans n)

end Chips

open Chips

theorem Tariff.chips (t : Tariff) {a : l.Pattern F} {s : Sticker}
    (hs : s.Valid F) (hd : l.Settles s a) :
    Nonempty (Chips a t (s.price t.key)) := by
  let f := tag hs
  let T := f '' (a.tint : Set F.G)
  have := (a.tint.finite_toSet.image f).to_subtype
  choose g mem val using fun x : T ↦ x.prop
  choose b hb hc using fun x : T ↦ exists_shade hs t (g x)
  refine ⟨{ ι := T, σ := b, cheap := hc, disj := ?_, cover := ?_, sub := ?_, label_eq := ?_ }⟩
  · intro i j hn
    rw [Finset.disjoint_left]
    intro z hi hj
    exact hn (Subtype.ext ((val i).symm.trans
      (((hb i z).mp hi).symm.trans (((hb j z).mp hj).trans (val j)))))
  · intro z hz
    let i : T := ⟨f z, z, hz, rfl⟩
    exact ⟨i, (hb i z).mpr (val i).symm⟩
  · intro i z hz
    exact (matches_tag hs hd ((hb i z).mp hz)).1.mpr (mem i)
  · intro i z z' hz hz'
    have e (x) (h : x ∈ (b i).colors) : a.labels (g i) = a.labels x :=
      (matches_tag hs hd ((hb i x).mp h).symm).2 (mem i)
    exact (e z hz).symm.trans (e z' hz')

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
