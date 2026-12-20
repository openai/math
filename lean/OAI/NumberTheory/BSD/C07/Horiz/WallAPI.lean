module

public import OAI.NumberTheory.BSD.C07.Horiz.Action
public import OAI.NumberTheory.BSD.C07.Horiz.Wall
public import OAI.NumberTheory.BSD.C07.Horiz.WallRow
public import OAI.NumberTheory.BSD.C14.Dual.TensorDefs
import OAI.NumberTheory.BSD.C07.Horiz.Point.Generic
import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.BSD.Cat.Grid.NCut
import OAI.NumberTheory.BSD.C03.Faithful
import OAI.NumberTheory.BSD.AG.Widths.Scale

/-!
# Shortening operations and packet transport

Squares for shortening maps, and packet comparisons under splitting,
change of variables, unary, and diagonal comparisons.

All but triangle apply without positivity conditions on widths.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz

open RankCircuits.EC FMat
open scoped ComplexOrder

class WallAPI : Prop where
  shorten_injective {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo)
      {J U W} {c : Color} {v : MarkRow} (hv : WallRow J c v)
      (g : Dyad) {h : ℚ} (hn : 0 ≤ h) (hs : Step J U W (h • outer v)) :
    Function.Injective (shorten C E J U W c v g h)

  wall_triangle {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo)
      {J W} (hw : Valid J W) {c : Color} {v₁ v₂ v : MarkRow}
      (hv₁ : WallRow J c v₁) (hv₂ : WallRow J c v₂) (hv : WallRow J c v)
      (a b : ℤ) (he : v = a • v₁ + b • v₂)
      {g₁ g₂ g : Dyad} (hg : g = a • g₁ + b • g₂)
      {h₁ h₂ h : ℚ} (hn₁ : 0 ≤ h₁) (hn₂ : 0 ≤ h₂) (hle : h₁ + h₂ ≤ h)
      (hpd : (W - h₁ • outer v₁ - h₂ • outer v₂).PD J) :
    wall C E J W c v₁ g₁ h₁ ⊓ wall C E J W c v₂ g₂ h₂ ≤ wall C E J W c v g h

  wall_scaling {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo)
      {J W} (hw : Valid J W) {c : Color} {v : MarkRow} (hv : WallRow J c v)
      {a : ℤ} (ha : a ≠ 0) (g : Dyad) {h : ℚ} (hn : 0 ≤ h) :
    wall C E J W c v g h ≤ wall C E J W c (a • v) (a • g) h

  wall_turn {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo)
      {J W} (hw : Valid J W) {v : MarkRow} (hv : WallRow J .M v)
      (g : Dyad) {h : ℚ} (hn : 0 ≤ h) :
    wall C E J W .M (Complex.I • v) (turnDyad g) h = wall C E J W .M v g h

export WallAPI (shorten_injective wall_triangle wall_scaling wall_turn)

end OAI.NumberTheory.BSD.Horiz

namespace OAI.NumberTheory.BSD.Horiz

/-! ## Width and cost -/

open RankCircuits.EC ShaFiniteness ShaFiniteness.Stage Function Lit FMat

variable {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo)
  {I I' J : Scope} {U U' V W D M : Width}
  {c : Color} {v : MarkRow} {i : Axis} {a b h h' : ℚ}
  {ι : Type} {z : ι → Axis} {x : ι → ℚ}

theorem Valid.row (hw : Valid J W) (hv : WallRow J c v) (h : ℚ) :
    Valid J (h • outer v) := ⟨hw.unif, hv.smul hw.allDiv h⟩

theorem Valid.row_step (hw : Valid J W) (hv : WallRow J c v) (h : ℚ) :
    Step J (W - h • outer v) W (h • outer v) := hw.step_sub (hw.row hv h)

theorem Changed.row (hw : Changed I J U V M) (hv : WallRow I c v) (h : ℚ) :
    Changed I J (h • outer v) (h • outer (M.vecMul v)) M :=
  ⟨hw.src.row hv h, hw.tgt.row (hv.vecMul hw.change) h, hw.change,
   by rw [pullW_smul, pullW_outer]⟩

theorem WallRow.I_smul (hv : WallRow J .M v) : WallRow J .M (Complex.I • v) :=
  ⟨hv.row.I_smul, Finsupp.support_smul.trans hv.support, smul_ne_zero Complex.I_ne_zero hv.ne⟩

theorem OK.withWidth {E : Geo} {f d} (hf : OK E U f d) (he : V = U) :
    OK E V f d := he.symm ▸ hf

section
variable [TorsAPI]

theorem WallRow.ok_tors (hv : WallRow J c v) (g : Dyad) (hn : 0 ≤ h) :
    OK E (h • outer v) (tors E c v g h) ((h : ℝ) • logSlack (c.geo E)) :=
  Horiz.ok_tors E hv.row g.isOfFinAddOrder hn

theorem ok_tors_axis (i : Axis) (g : Dyad) (hn : 0 ≤ h) :
    OK E (h • i.sq) (tors E i.color i.row g h) ((h : ℝ) • logSlack (i.color.geo E)) :=
  (WallRow.axis (Finset.mem_singleton_self i)).ok_tors E g hn

theorem shorten_integral [PlainAPI] (hv : WallRow J c v) (g : Dyad) (hn : 0 ≤ h)
    (hs : Step J U V (h • outer v)) :
    (obj C E J U).Integral (C.tw ((h : ℝ) • logSlack (c.geo E)) (obj C E J V))
      (shorten C E J U V c v g h) :=
  (plainLaws C E).mul_integral hs (hv.ok_tors E g hn)

end

/-! ## Shortening -/

section
variable [PlainAPI]

theorem shorten_self (hw : Valid J W) (c : Color) (v : MarkRow) (g : Dyad) :
    shorten C E J W W c v g 0 = (obj C E J W).fiber.id := by
  rw [shorten, tors_zero, (plainLaws C E).mul_one hw]

theorem wall_zero (hw : Valid J W) (c : Color) (v : MarkRow) (g : Dyad) :
    wall C E J W c v g 0 = ⊥ := by
  rw [wall, zero_smul, sub_zero, shorten_self C E hw]
  exact Obj.Hom.id_dcomap _

variable [TorsAPI]

theorem shorten_neg (hv : WallRow J c v) (g : Dyad) (hn : 0 ≤ h)
    (hs : Step J U V (h • outer v)) :
    shorten C E J U V c (-v) (-g) h = shorten C E J U V c v g h :=
  ((plainLaws C E).mul_congr hs (hv.ok_tors E g hn)
    (tors_neg E hv.row.toRatRow g.isOfFinAddOrder hn).symm).symm

theorem wall_neg (hw : Valid J W) (hv : WallRow J c v) (g : Dyad) (hn : 0 ≤ h) :
    wall C E J W c (-v) (-g) h = wall C E J W c v g h := by
  rw [wall, outer_neg, shorten_neg C E hv g hn (hw.row_step hv h), wall]

theorem mul_shorten {E : Geo} (hs : Step J U V D) {f d} (hf : OK E D f d)
    (hv : WallRow J c v) (g : Dyad) (hn : 0 ≤ h) :
    mul C E J U V f ∘ₒ shorten C E J (U - h • outer v) U c v g h =
    shorten C E J (V - h • outer v) V c v g h ∘ₒ
      mul C E J (U - h • outer v) (V - h • outer v) f := by
  have hg := hv.ok_tors E g hn
  rw [shorten, shorten, (plainLaws C E).mul_comp (hs.src.row_step hv h) hs hg hf,
    (plainLaws C E).mul_comp (hs.shift_sub (hs.src.row hv h)) (hs.tgt.row_step hv h) hf hg,
    mul_comm f]

theorem shorten_comp (hv : WallRow J c v) (g : Dyad) (hn : 0 ≤ h) (hn' : 0 ≤ h')
    (hs : Step J U V (h • outer v)) (hs' : Step J V W (h' • outer v)) :
    shorten C E J V W c v g h' ∘ₒ shorten C E J U V c v g h =
    shorten C E J U W c v g (h + h') := by
  have hs'' := hs.trans hs'
  rw [← add_smul] at hs''
  rw [shorten, shorten, shorten,
    (plainLaws C E).mul_comp hs hs' (hv.ok_tors E g hn) (hv.ok_tors E g hn')]
  exact ((plainLaws C E).mul_congr hs'' (hv.ok_tors E g (add_nonneg hn hn'))
    (tors_add E c v g.isOfFinAddOrder hn hn')).symm

theorem dcomap_shorten_wall (hv : WallRow J c v) (g : Dyad) (hn : 0 ≤ h) (hn' : 0 ≤ h')
    (hs : Step J U V (h' • outer v)) :
    (shorten C E J U V c v g h').dcomap (wall C E J U c v g h) =
    wall C E J V c v g (h + h') := by
  have hs₁ := hs.src.row_step hv h
  have he : V - (h+h') • outer v = U - h • outer v := by
    rw [add_smul, ← (hs₁.trans hs).diff, sub_sub_cancel]
  rw [wall, wall_eq_dker C E he, Obj.Hom.dker, ← Obj.Hom.comp_dcomap,
    shorten_comp C E hv g hn hn' hs₁ hs, Obj.Hom.dcomap_bot]

theorem wall_mono (hw : Valid J W) (hv : WallRow J c v) (g : Dyad)
    (hn : 0 ≤ h) (hle : h ≤ h') :
    wall C E J W c v g h ≤ wall C E J W c v g h' := by
  rw [← sub_add_cancel h' h,
    ← dcomap_shorten_wall C E hv g (sub_nonneg.mpr hle) hn (hw.row_step hv h)]
  exact Obj.Hom.dker_le_dcomap ..

theorem shorten_sq {c' v'} (hv : WallRow J c v) (hv' : WallRow J c' v')
    (g g' : Dyad) (hn : 0 ≤ h) (hn' : 0 ≤ h') (hs : Step J U V (h' • outer v')) :
    shorten C E J U V c' v' g' h' ∘ₒ shorten C E J (U - h • outer v) U c v g h =
    shorten C E J (V - h • outer v) V c v g h ∘ₒ
      shorten C E J (U - h • outer v) (V - h • outer v) c' v' g' h' :=
  mul_shorten C hs (hv'.ok_tors E g' hn') hv g hn

variable [OKAPI]

theorem split₂_shorten_left (hs : Parts₂ I I' J U U' V) (hv : WallRow I c v)
    (g : Dyad) (hn : 0 ≤ h) :
    (split₂ C E I I' J U U' V).fiber ∘ₒ shorten C E J (V - h • outer v) V c v g h =
    shorten C E I (U - h • outer v) U c v g h ⊗ₕ (obj C E I' U').fiber.id ∘ₒ
      (split₂ C E I I' J (U - h • outer v) U' (V - h • outer v)).fiber := by
  have e := (plainLaws C E).split₂_mul (hs.sub_left (hs.left.row hv h)) hs
    ((hv.ok_tors E g hn).withWidth (sub_sub_cancel ..))
    ((ok_one E).withWidth (sub_self _))
  rw [mul_one, (plainLaws C E).mul_one hs.right] at e
  exact e

theorem split₂_shorten_right (hs : Parts₂ I I' J U U' V) (hv : WallRow I' c v)
    (g : Dyad) (hn : 0 ≤ h) :
    (split₂ C E I I' J U U' V).fiber ∘ₒ shorten C E J (V - h • outer v) V c v g h =
    (obj C E I U).fiber.id ⊗ₕ shorten C E I' (U' - h • outer v) U' c v g h ∘ₒ
      (split₂ C E I I' J U (U' - h • outer v) (V - h • outer v)).fiber := by
  have e := (plainLaws C E).split₂_mul (hs.swap.sub_left (hs.right.row hv h)).swap hs
    ((ok_one E).withWidth (sub_self _))
    ((hv.ok_tors E g hn).withWidth (sub_sub_cancel ..))
  rw [one_mul, (plainLaws C E).mul_one hs.left] at e
  exact e

omit [OKAPI] in
theorem change_shorten (hs : Changed I J U V M) (hv : WallRow I c v)
    (g : Dyad) (hn : 0 ≤ h) :
    (change C E I J U V M).fiber ∘ₒ shorten C E I (U - h • outer v) U c v g h =
    shorten C E J (V - h • outer (M.vecMul v)) V c (M.vecMul v) g h ∘ₒ
      (change C E I J (U - h • outer v) (V - h • outer (M.vecMul v)) M).fiber := by
  have he : (fun n => pullM M (tors E c v g h n)) = tors E c (M.vecMul v) g h :=
    funext (pullM_tors E g h hv.row.toRatRow hs.good.toRatBlock)
  rw [shorten, shorten,
    (plainLaws C E).change_mul (hs.sub (hs.row hv h)) hs
      ((hv.ok_tors E g hn).withWidth (sub_sub_cancel ..)),
    he]

end

/-! ## Unary -/

theorem unary_shorten [UnaryAPI] [TorsAPI] (hs : Unary i V b)
    (g : Dyad) (hn : 0 ≤ h) :
    (unary C E i V b).fiber ∘ₒ shorten C E {i} (V - h • i.sq) V i.color i.row g h =
    Zshorten C E i (b-h) b g ∘ₒ (unary C E i (V - h • i.sq) (b-h)).fiber := by
  rw [Zshorten, sub_sub_cancel]
  exact unary_mul C (hs.sub (unary_sq hs.div h)) hs
    ((ok_tors_axis E i g hn).withWidth (by rw [sub_sub_cancel]))

/-! ## Transport of packets -/

section
open ShaFiniteness.Stage.Obj OrderDual
variable {S : Stage} {X X' Y Y' : S.Obj} {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'}
  {a : X ⟶ₒ Y} {b : X' ⟶ₒ Y'}

theorem dmap_dker_le (h : b ∘ₒ f = g ∘ₒ a) : b.dmap g.dker ≤ f.dker := by
  rw [← f.dmap_eq_bot, ← Hom.comp_dmap, h, Hom.comp_dmap, (g.dmap_eq_bot _).mpr le_rfl,
    Hom.dmap_bot]

theorem dmap_dker_eq (h : b ∘ₒ f = g ∘ₒ a)
    (ha : Surjective a) (hb : Injective b) : b.dmap g.dker = f.dker := by
  apply ofDual.injective
  rw [Hom.ofDual_dmap, Hom.ofDual_dker, Hom.ofDual_dker,
    ← Hom.map_top g, ← Hom.range_eq_top.mpr ha, ← Hom.range_comp,
    ← h, Hom.range_comp, Hom.comap_map_of_injective hb]

end

section
variable [PlainAPI] [TorsAPI]

theorem dmap_mul_wall {E : Geo} (hs : Step J U V D)
    {f d} (hf : OK E D f d) (hv : WallRow J c v) (g : Dyad) (hn : 0 ≤ h) :
    (mul C E J U V f).dmap (wall C E J V c v g h) ≤ wall C E J U c v g h :=
  dmap_dker_le (mul_shorten C hs hf hv g hn)

theorem dmap_act_wall [OKAPI] {E : Geo} (hs : Step J U V D)
    {s} (hm : s ∈ marks E D) (hv : WallRow J c v) (g : Dyad) (hn : 0 ≤ h) :
    ((plain C E J).act U V s).fiber.dmap (wall C E J V c v g h) ≤ wall C E J U c v g h := by
  rw [act_fiber C hs hm]
  exact dmap_mul_wall C hs (hs.valid.ok_pluck hm) hv g hn

theorem change_wall
    (hs : Changed I J U V M) (hv : WallRow I c v) (g : Dyad) (hn : 0 ≤ h) :
    (change C E I J U V M).fiber.dmap (wall C E J V c (M.vecMul v) g h) =
    wall C E I U c v g h := by
  refine dmap_dker_eq (change_shorten C E hs hv g hn) ?_ ?_
  · exact ((change C E _ _ _ _ _).bijective_fiber
      ((plainLaws C E).change_bijective (hs.sub (hs.row hv h)))).2
  · exact ((change C E _ _ _ _ _).bijective_fiber ((plainLaws C E).change_bijective hs)).1

theorem split₂_wall_left [OKAPI] (hs : Parts₂ I I' J U U' V) (hv : WallRow I c v)
    (g : Dyad) (hn : 0 ≤ h) :
    (split₂ C E I I' J U U' V).fiber.dmap (wall C E I U c v g h ⊗ᵈ ⊤) =
    wall C E J V c v g h := by
  unfold wall
  rw [← Obj.Hom.dker_tens_id]
  refine dmap_dker_eq (split₂_shorten_left C E hs hv g hn) ?_ ?_
  · exact ((split₂ C E _ _ _ _ _ _).bijective_fiber
      ((plainLaws C E).split₂_bijective (hs.sub_left (hs.left.row hv h)))).2
  · exact ((split₂ C E _ _ _ _ _ _).bijective_fiber ((plainLaws C E).split₂_bijective hs)).1

theorem split₂_wall_right [OKAPI] (hs : Parts₂ I I' J U U' V) (hv : WallRow I' c v)
    (g : Dyad) (hn : 0 ≤ h) :
    (split₂ C E I I' J U U' V).fiber.dmap (⊤ ⊗ᵈ wall C E I' U' c v g h) =
    wall C E J V c v g h := by
  unfold wall
  rw [← Obj.Hom.dker_id_tens]
  refine dmap_dker_eq (split₂_shorten_right C E hs hv g hn) ?_ ?_
  · exact ((split₂ C E _ _ _ _ _ _).bijective_fiber
      ((plainLaws C E).split₂_bijective (hs.swap.sub_left (hs.right.row hv h)).swap)).2
  · exact ((split₂ C E _ _ _ _ _ _).bijective_fiber ((plainLaws C E).split₂_bijective hs)).1

end

theorem unary_wall [UnaryAPI] [ZshortAPI] [TorsAPI]
    (hs : Unary i V b) (g : Dyad) (hn : 0 ≤ h) :
    (unary C E i V b).fiber.dmap (pkt C (i.color.geo E) b g h) =
    wall C E {i} V i.color i.row g h := by
  have hker := dker_Zshorten C E hs.div (sub_le_self b hn) g
  rw [Rat.cast_sub, sub_sub_cancel] at hker
  rw [← hker]
  refine dmap_dker_eq (unary_shorten C E hs g hn) ?_ ?_
  · exact ((unary C E _ _ _).bijective_fiber
      (unary_bijective C E (hs.sub (unary_sq hs.div h)))).2
  · exact ((unary C E _ _ _).bijective_fiber (unary_bijective C E hs)).1

/-! ## Diagonal transport -/

theorem Diag.single (hs : Diag z J x V) [DecidableEq ι] (k : ι) (h : ℚ) :
    Diag z J (fun l => if l = k then h else 0) (h • (z k).sq) := by
  have := hs.finite
  let := Fintype.ofFinite ι
  refine ⟨hs.inj, hs.range, hs.unif, ?_⟩
  rw [finsum_eq_sum_of_fintype, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · rw [ite_eq_left rfl]
  · intro l _ hl
    rw [ite_eq_right hl, zero_smul]

section
open C07 OrderDual

variable [DiagAPI] [UnaryAPI] [PlainAPI] [ZshortAPI] [OKAPI] [TorsAPI]

theorem diag_wall [Finite ι] (hs : Diag z J x V) (k : ι) (g : Dyad) (hn : 0 ≤ h) :
    (diag C E z J x V).fiber.dmap (horizPkt C ((z k).color.geo E) x k g h) =
    wall C E J V (z k).color (z k).row g h := by
  classical
  let := Fintype.ofFinite ι
  let u (l) := x l - if l = k then h else 0
  have hu : Diag z J u (V - h • (z k).sq) := hs.sub (hs.single k h)
  have hw (l) : x l - u l = if l = k then h else 0 := sub_sub_cancel ..
  have hn' (l) : 0 ≤ x l - u l := by
    rw [hw]
    split
    · exact hn
    · exact le_rfl
  let f l := Zshorten C E (z l) (u l) (x l) g
  have hker : (Obj.Hom.tensor f).dker = horizPkt C ((z k).color.geo E) x k g h := by
    apply ofDual.injective
    rw [Obj.Hom.ofDual_dker, Obj.Hom.range_tensor, horizPkt, ofDual_toDual, Obj.cyl_def]
    refine congrArg Obj.Cut.tensor (funext fun l => ?_)
    by_cases hl : l = k
    · subst l
      rw [Function.update_self]
      have e := dker_Zshorten C E (hs.div k) (sub_nonneg.mp (hn' k)) g
      rw [← Rat.cast_sub, hw, ite_eq_left rfl] at e
      exact congrArg ofDual e
    · rw [Function.update_of_ne hl]
      unfold f
      have e : u l = x l := by simp [u, hl]
      rw [e, Zshorten_self C E (hs.div l)]
      exact Obj.Hom.range_eq_top.mpr surjective_id

  let s l := tors E (z l).color (z l).row g (x l - u l)
  have he : (∏ l, s l) = tors E (z k).color (z k).row g h := by
    rw [Finset.prod_eq_single_of_mem k (Finset.mem_univ _)]
    · unfold s
      rw [hw, ite_eq_left rfl]
    · intro l _ hl
      unfold s
      rw [hw, ite_eq_right hl, tors_zero]
  have comm := diag_mul C hu hs (f := s) (fun l => ok_tors_axis E (z l) g (hn' l))
  rw [he] at comm
  rw [← hker]
  exact dmap_dker_eq comm
    (((diag C E _ _ _ _).bijective_fiber (diag_bijective C E hu)).2)
    (((diag C E _ _ _ _).bijective_fiber (diag_bijective C E hs)).1)

end

end OAI.NumberTheory.BSD.Horiz
