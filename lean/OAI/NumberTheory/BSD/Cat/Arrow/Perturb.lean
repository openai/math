module

public import OAI.NumberTheory.BSD.Cat.Arrow.Rank
public import OAI.NumberTheory.BSD.Cat.Compose

/-!
# A rank perturbation lemma

For `a d : X ⟶ₒ Y`, the induced arrow of the perturbation
`d : ker(a) → coker(a)` measures expected first-order increase in rank.
This file gives a condition under which `a + d` has rank exactly
`a.rk` plus the induced rank. It applies in particular to triangular
perturbations. We also give a rank lower bound without hypotheses.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom
open HeckeWeil.AR

variable {C : Stage} {X Y : C.Obj}
variable {a d : X ⟶ₒ Y}

/-- A general identity; think nullity change under perturbation.
`a.ker` and `(a+d).ker` intersect `d.ker` in the same subobject. -/
theorem rk_add_eq (a d : X ⟶ₒ Y) :
    (a + d).rk = a.rk + len (d.map a.ker) - len (d.map (a + d).ker) := by
  have e : (a + d).ker ⊓ d.ker = a.ker ⊓ d.ker := by
    ext x
    rw [Cut.mem_inf, Cut.mem_inf, mem_ker, mem_ker, mem_ker]
    apply and_congr_left
    intro h
    rw [add_apply, h, add_zero]
  rw [rk_eq_sub, rk_eq_sub, len_map, len_map, gap_eq, gap_eq, e]
  abel

private theorem range_mem_of_add {x : X} (h : x ∈ (a + d).ker) : d x ∈ a.range :=
  mem_range.mpr ⟨-x, by rw [map_neg, neg_eq_iff_add_eq_zero]; exact h⟩

/-- Exact first-order formula for clean perturbations.
Clean means `image(a) ∩ image(d) ≤ a(ker(d))`. -/
theorem rk_add_clean (h : a.range ⊓ d.range ≤ a.map d.ker) :
    (a + d).rk = a.rk + gap (d.map a.ker) a.range := by
  have e : d.map (a + d).ker = d.map a.ker ⊓ a.range := by
    apply le_antisymm
    · apply map_le.mpr
      intro x hx
      have hax := range_mem_of_add hx
      obtain ⟨y,hy,hay⟩ := mem_map.mp (h ⟨hax, d.range_mem x⟩)
      exact ⟨mem_map.mpr ⟨x + y, by rw [mem_ker, map_add, hay]; exact hx,
        by rw [map_add, mem_ker.mp hy, add_zero]⟩, hax⟩
    · rintro z ⟨hz, hza⟩
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
      obtain ⟨y,hy,hay⟩ := mem_map.mp (h ⟨hza, d.range_mem x⟩)
      have : d (x - y) = d x := by rw [map_sub, mem_ker.mp hy, sub_zero]
      refine mem_map.mpr ⟨_, ?_, this⟩
      rw [mem_ker, add_apply, this, map_sub, hay, sub_add_cancel]
      exact hx
  rw [rk_add_eq, e, gap_eq, add_sub_assoc]

/-- Lower bound for arbitrary perturbations in terms of induced rank. -/
theorem le_rk_add (a d : X ⟶ₒ Y) :
    a.rk + 2 * gap (d.map a.ker) a.range - d.rk ≤ (a + d).rk := by
  have h : d.map (a + d).ker ≤ d.range ⊓ a.range :=
    map_le.mpr fun x hx => ⟨d.range_mem x, range_mem_of_add hx⟩
  have m := gap_mono_left (d.map_le_range a.ker) a.range
  rw [rk_add_eq, rk_eq d, gap_eq]
  rw [gap_eq, gap_eq] at m
  linarith only [m, len_mono h, Cut.len_nonneg (d.map a.ker ⊓ a.range)]

theorem rk_add_of_le_gap (h : d.rk ≤ gap (d.map a.ker) a.range) :
    (a + d).rk = a.rk + d.rk :=
  le_antisymm (rk_add_le ..) (by linarith only [h, le_rk_add a d])

/-- A criterion for cleanliness: `p,q` play the role of upper-block projectors
and the perturbation is strictly upper triangular. -/
theorem rk_add_triangular (p : X ⟶ₒ X) (q : Y ⟶ₒ Y)
    (ha : a ∘ₒ p = q ∘ₒ a) (hp : d ∘ₒ p = 0) (hq : q ∘ₒ d = d) :
    (a + d).rk = a.rk + gap (d.map a.ker) a.range := by
  apply rk_add_clean
  rintro y ⟨hy, hyd⟩
  obtain ⟨u, rfl⟩ := mem_range.mp hyd
  obtain ⟨x, hx⟩ := mem_range.mp hy
  exact mem_map.mpr ⟨p x, DFunLike.congr_fun hp x,
    by rw [← comp_apply, ha, comp_apply, hx, ← comp_apply, hq]⟩

variable {K W Z : C.Obj}

theorem rk_sandwich_gap (f : W ⟶ₒ X) (t : X ⟶ₒ Y) (g : Y ⟶ₒ Z) :
    (g ∘ₒ t ∘ₒ f).rk = gap (t.map f.range) g.ker := by
  rw [rk_comp_gap, ← map_top, comp_map, map_top]

/-- Restrict to kernel of composite. -/
theorem rk_kernel_comp {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} {i : K ⟶ₒ X}
    (hi : i.range = (g ∘ₒ f).ker) :
    (f ∘ₒ i).rk = f.rk - (g ∘ₒ f).rk := by
  rw [rk_comp_gap g, gap_eq, ← rk_eq, sub_sub_cancel]
  rw [rk_comp, hi, ← comap_bot, comp_comap, map_comap, comap_bot]

/-- Quotient by image of composite. -/
theorem rk_cokernel_comp {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} {q : Z ⟶ₒ K}
    (hq : q.ker = (g ∘ₒ f).range) :
    (q ∘ₒ g).rk = g.rk - (g ∘ₒ f).rk := by
  have h : (g ∘ₒ f).range ≤ g.range :=
    (g.comp_map f ⊤).trans_le (g.map_le_range _)
  rw [rk_comp_gap q, hq, gap_eq, inf_eq_right.mpr h, rk_eq, rk_eq]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom
