module

public import OAI.NumberTheory.BSD.C07.Horiz.Launch
public import OAI.NumberTheory.BSD.C07.Horiz.WallAPI
import OAI.NumberTheory.BSD.AG.FMat.Spectral
import OAI.NumberTheory.BSD.AG.FMat.Det
import OAI.NumberTheory.BSD.C03.Coord.Global
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.AG.Unary.Rename
import OAI.NumberTheory.BSD.AG.Widths.Row
import OAI.NumberTheory.BSD.AG.FMat.Vec
import OAI.NumberTheory.BSD.C03.Lit.Cost
import OAI.NumberTheory.BSD.C07.OK.Nonzero
import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# Splitting, comparison and wall cuts

* Splitting and the plain horizontal system (`PlainAPI`).
* Comparison with unary literal bundles (`UnaryAPI`).
* Generic wall ranges (`WallAPI`).

## Splitting and the plain horizontal system

We prove the comparison and coherence laws for binary splitting, and
assemble the plain interface.

The "element notation" here is pages turned into categorical arrows
by `leaf`. It avoids choosing one particular order of factors. We
can prove the braiding law, for instance, just by testing on products:
splitting sends a page product to the tensor (with the fixed comparison
from `Coord`); switching sends this to the reverse tensor. Reindexing
columns in a product page expresses commutation.

Why is testing on products enough? At the truncated level we have
Künneth:
* if one side has nonpositive width (meaning non-PD), so does the
  whole, so the formula holds by truncation;
* otherwise use ordinary Künneth.

Thus a product of generating pages again generates, yielding a surjective
arrow. Join is therefore surjective generically; ranks agree and masses
are both zero, so we have an actual **bundle** isomorphism.
-/

noncomputable section
set_option autoImplicit false

-- Local: no need here for restriction of scalars along intermediate
-- fields as a fallback (can make failed typeclass searches expensive).
attribute [-instance]
  IntermediateField.instSMulSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem

namespace OAI.NumberTheory.BSD.Horiz
namespace PlainImpl

open Lit ShaFiniteness Stage Obj Filter Function RankCircuits.EC AC
open scoped ComplexOrder

variable {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo)
    {I I' J : Scope} {U U' V : Width}
    {X Y : Lit.Space} {v : ∀ n, X.idx n → MarkVal} {w : ∀ n, Y.idx n → MarkVal}
    {d e : Budget ⊤}

def pair (v : ∀ n, X.idx n → MarkVal) (w : ∀ n, Y.idx n → MarkVal)
    (n : ℕ+) (i : (X.tens Y).idx n) : MarkVal :=
  v n i.1 * w n i.2

/-! ### Künneth and generators -/

theorem pd_left (h : Parts₂ I I' J U U' V) (hv : V.PD J) : U.PD I := by
  have hd : V.slice I I = U.slice I I := by
    ext i j
    change V i j = U i j
    rw [← h.add, FMat.add_apply,
      h.right.good.2.1 (Finset.disjoint_left.mp h.parts.disj i.prop), add_zero]
  exact ⟨h.left.good.2, hd ▸ hv.slice_mono h.parts.left⟩

theorem posDet_split (h : Parts₂ I I' J U U' V) :
    posDet J V = posDet I U * posDet I' U' := by
  by_cases hp : U.PD I
  · by_cases hp' : U'.PD I'
    · rw [posDet_pd (h.pd hp hp'), posDet_pd hp, posDet_pd hp',
        ← h.add, ← h.parts.union, h.left.good.2.det_add_union h.right.good.2 h.parts.disj,
        Complex.mul_re, ← hp.det_pos.2, Complex.zero_im, zero_mul, sub_zero]
    · rw [posDet_not_pd (mt (pd_left h.swap) hp'), posDet_not_pd hp', mul_zero]
  · rw [posDet_not_pd (mt (pd_left h) hp), posDet_not_pd hp, zero_mul]

variable [MarkAPI]

theorem kun (h : Parts₂ I I' J U U' V) :
    ∀ᶠ n in dlarge, trunc E J V n = trunc E I U n * trunc E I' U' n := by
  filter_upwards [h.left.ag_scaled, h.right.ag_scaled] with n hu hu'
  by_cases hp : U.PD I
  · by_cases hp' : U'.PD I'
    · rw [trunc_pd (h.pd hp hp'), trunc_pd hp, trunc_pd hp', ← h.add, smul_add]
      exact sections_add_of_disjoint E hu.toRawWidth hu'.toRawWidth
        (h.left.good.2.smul _) (h.right.good.2.smul _) h.parts.disj
    · rw [trunc_not_pd (mt (pd_left h.swap) hp'), trunc_not_pd hp']
      exact (mul_zero _).symm
  · rw [trunc_not_pd (mt (pd_left h) hp), trunc_not_pd hp]
    exact (zero_mul _).symm

structure Gen (E : Geo) (I : Scope) (U : Width)
    {X : Lit.Space} (v : ∀ n, X.idx n → MarkVal) : Prop where
  page : Page E I U v 0
  spans : ∀ᶠ n in dlarge, Book.span (v n) = trunc E I U n

variable [PageAPI]

omit [MarkAPI] in
theorem gen (h : Valid I U) : Gen E I U (canon E I U).vec :=
  ⟨(canon_good E h).page, (canon_good E h).basis.mono (fun _ hb => hb.span_vec)⟩

theorem gen_unit : Gen E ∅ 0 (X := .unit) 1 := by
  refine ⟨Page.one E rfl rfl, ?_⟩
  apply Eventually.of_forall
  intro n
  rw [trunc_pd Pos.empty.pd, smul_zero, sections_zero]
  have : Nonempty (Lit.Space.unit.idx n) := ⟨()⟩
  exact Book.span_one

theorem Gen.pair {E : Geo} (hv : Gen E I U v) (hw : Gen E I' U' w)
    (h : Parts₂ I I' J U U' V) : Gen E J V (PlainImpl.pair v w) := by
  constructor
  · have e := hv.page.join hw.page h
    rw [add_zero] at e
    exact e
  · filter_upwards [hv.spans, hw.spans, kun E h] with n hv hw he
    rw [he, ← hv, ← hw]
    exact Book.span_mul (v n) (w n)

variable [Plant]

omit [MarkAPI] in
theorem Gen.cancel {C : A.Coord ⊤} {E : Geo} {Z : A.G.Obj} (hv : Gen E I U v)
    {f g : (obj C E I U).fiber ⟶ₒ Z} :
    f ∘ₒ leaf C E I U v = g ∘ₒ leaf C E I U v → f = g :=
  (Hom.cancel_right (leaf_surjective C hv.page hv.spans)).mp

/-! ### Join -/

omit [Plant] in
theorem join_fiber (h : Parts₂ I I' J U U' V) :
    (join₂ C E I I' J U U' V).fiber = joinCore C E I I' J U U' V := by
  rw [join₂_def]
  apply wrap_fiber
  have hv := ((gen E h.left).pair (gen E h.right) h).page
  exact (leaf_integral C hv).comp ((C.tensIso _ _).symm.hom.integral.comp
    ((receive C E I U).tens (receive C E I' U')).integral)

theorem join_leaf {E : Geo} (h : Parts₂ I I' J U U' V)
    (hv : Page E I U v d) (hw : Page E I' U' w e) :
    (join₂ C E I I' J U U' V).fiber ∘ₒ leaf C E I U v ⊗ₕ leaf C E I' U' w ∘ₒ
      (C.tensIso X Y).fiber.hom =
    leaf C E J V (pair v w) := by
  have hu := canon_good E h.left
  have hu' := canon_good E h.right
  have hg := (hu.page.join hu'.page h).good_mat (canon_good E h.valid)
  rw [join_fiber C E h, joinCore]
  rw [Hom.assoc, Hom.assoc, Hom.tens_comp_tens_assoc, receive_leaf C E h.left,
    receive_leaf C E h.right, leaf_def, leaf_def, Hom.assoc]
  exact congrArg (_ ∘ₒ ·) (Book.map_joinMat_comp C hu.basis hu'.basis hg
    (hv.good_mat hu) hv.mem (hw.good_mat hu') hw.mem)

/-! ### Isomorphisms -/

omit [Plant] in
theorem empty_fiber :
    (empty C E ∅ 0).fiber ∘ₒ C.unitIso.fiber.hom =
    leaf C E ∅ 0 (X := .unit) 1 := by
  rw [empty_def, Bundle.Hom.comp_fiber, wrap_fiber (leaf_integral C (gen_unit E).page),
    Hom.assoc]
  exact congrArg (_ ∘ₒ ·) C.unitIso.fiber.symm_hom_comp |>.trans (Hom.comp_id _)

omit [MarkAPI] [Plant] [PageAPI] [A.Tensor] in
theorem bijective_aux {B D : A.Bundle} {P : A.G.Obj} {f : B ⟶ᵦ D}
    {k : P ⟶ₒ D.fiber} {g : P ⟶ₒ B.fiber} (he : f.fiber ∘ₒ g = k) (hk : Surjective k)
    (hr : D.rank = B.rank) (hd : D.mass = B.mass) : Bijective f.obj := by
  rw [← he] at hk
  have hf : Surjective f.fiber := Surjective.of_comp hk
  exact f.bijective_obj ⟨Hom.rk_eq_src.mp ((Hom.rk_of_surjective hf).trans hr), hf⟩ hd.le

theorem empty_bijective : Bijective (empty C E ∅ 0).obj := by
  have h := Pos.empty
  have hv := gen_unit E
  refine bijective_aux (empty_fiber C E) (leaf_surjective C hv.page hv.spans) ?_ ?_
  · rw [obj_rank C E h.toValid, posDet_pd h.pd, FMat.det_empty, Bundle.rank_unit,
      Complex.one_re]
  · rw [obj_mass C E h.toValid, Bundle.mass_unit]

theorem join_bijective (h : Parts₂ I I' J U U' V) :
    Bijective (join₂ C E I I' J U U' V).obj := by
  have hl := gen E h.left
  have hr := gen E h.right
  have hv := hl.pair hr h
  refine bijective_aux (join_leaf C h hl.page hr.page) (leaf_surjective C hv.page hv.spans) ?_ ?_
  · rw [obj_rank C E h.valid, Bundle.rank_tens, obj_rank C E h.left, obj_rank C E h.right,
      posDet_split h]
  · rw [obj_mass C E h.valid, Bundle.mass_tens, obj_mass C E h.left, obj_mass C E h.right,
      zero_mul, mul_zero, add_zero]

theorem split_bijective (h : Parts₂ I I' J U U' V) :
    Bijective (split₂ C E I I' J U U' V).obj := by
  rw [split₂_def]
  exact bijective_reverse (join_bijective C E h)

theorem split_leaf {E : Geo} (h : Parts₂ I I' J U U' V)
    (hv : Page E I U v d) (hw : Page E I' U' w e) :
    (split₂ C E I I' J U U' V).fiber ∘ₒ leaf C E J V (pair v w) =
      leaf C E I U v ⊗ₕ leaf C E I' U' w ∘ₒ (C.tensIso X Y).fiber.hom := by
  rw [← join_leaf C h hv hw, ← Hom.assoc, ← Bundle.Hom.comp_fiber,
    split₂_def, reverse_comp (join_bijective C E h), Bundle.id_fiber, Hom.id_comp]

/-! ### Naturality -/

theorem split_mul [OKAPI] {E : Geo} {U₁ U₁' V₁ U₂ U₂' V₂ : Width}
    (h₁ : Parts₂ I I' J U₁ U₁' V₁) (h₂ : Parts₂ I I' J U₂ U₂' V₂) {f g}
    (hf : OK E (U₂ - U₁) f d) (hg : OK E (U₂' - U₁') g e) :
    (split₂ C E I I' J U₂ U₂' V₂).fiber ∘ₒ mul C E J V₁ V₂ (f * g) =
    mul C E I U₁ U₂ f ⊗ₕ mul C E I' U₁' U₂' g ∘ₒ (split₂ C E I I' J U₁ U₁' V₁).fiber := by
  have hl := gen E h₁.left
  have hr := gen E h₁.right
  have hv := hl.pair hr h₁
  have sl := h₁.left.step h₂.left
  have sr := h₁.right.step h₂.right
  have hfg := hf.mul hg
  rw [(h₂.sub h₁).add] at hfg
  apply hv.cancel
  rw [Hom.assoc, Hom.assoc, mul_leaf C (h₁.valid.step h₂.valid) hfg hv.page,
    split_leaf C h₁ hl.page hr.page, Hom.tens_comp_tens_assoc,
    mul_leaf C sl hf hl.page, mul_leaf C sr hg hr.page,
    ← split_leaf C h₂ (hl.page.mul sl hf) (hr.page.mul sr hg)]
  refine congrArg (fun z => _ ∘ₒ leaf C E J V₂ z)
    (funext fun n => funext fun i => ?_)
  exact mul_mul_mul_comm _ _ _ _

/-! ### Braiding -/

theorem split_braid (h : Parts₂ I I' J U U' V) :
    (Bundle.braid _ _).hom ∘ᵦ split₂ C E I I' J U U' V = split₂ C E I' I J U' U V := by
  have hl := gen E h.left
  have hr := gen E h.right
  apply Bundle.Hom.ext_fiber
  apply (hl.pair hr h).cancel
  rw [Bundle.Hom.comp_fiber, Hom.assoc, split_leaf C h hl.page hr.page, ← Hom.assoc]
  erw [braid_nat]
  rw [Hom.assoc, ← C.braid, ← Hom.assoc, ← split_leaf C h.swap hr.page hl.page, Hom.assoc,
    leaf_reindex C (hr.pair hl h.swap).page (add_comm _ _)]
  refine congrArg (fun z => _ ∘ₒ leaf C E J V z)
    (funext fun _ => funext fun _ => ?_)
  exact mul_comm _ _

/-! ### Unit -/

theorem split_empty (h : Valid I U) :
    split₂ C E ∅ I I 0 U U =
    empty C E ∅ 0 ⊗ₕᵦ (obj C E I U).id ∘ᵦ (Bundle.unitLeft _).symm.hom := by
  let X := (canon E I U).space
  let r : ∀ n, ((Lit.Space.unit).tens X).idx n ≃ X.idx n := fun _ => Equiv.punitProd _
  have hl := gen_unit E
  have hr := gen E h
  have hs : Parts₂ ∅ I I 0 U U := ⟨(FParts₂.empty_right _).swap, h.unif, .zero, h.good, zero_add _⟩
  have he : leaf C E I U (canon E I U).vec ∘ₒ C.map (.reindex r) =
      leaf C E I U (pair (X := .unit) 1 (canon E I U).vec) := by
    rw [leaf_reindex C hr.page (zero_add _) r]
    refine congrArg _ (funext fun _ => funext fun _ => ?_)
    exact (one_mul _).symm
  apply Bundle.Hom.ext_fiber
  apply (hl.pair hr hs).cancel
  rw [split_leaf C hs hl.page hr.page, ← he, C.unitLeft X,
    Bundle.Hom.comp_fiber, Bundle.Hom.tens_fiber, Bundle.id_fiber,
    ← Hom.assoc (leaf C E I U (canon E I U).vec), ← unitLeft_nat,
    Hom.assoc (unitLeft _).hom, Hom.assoc]
  -- Cancel inverse unit.
  change _ = _ ∘ₒ (unitLeft _).symm.hom ∘ₒ _
  rw [← Hom.assoc (unitLeft _).symm.hom, Iso.symm_hom_comp, Hom.id_comp,
    Hom.tens_comp_tens_assoc A.G.unit.id, Hom.id_comp, Hom.comp_id,
    Hom.tens_comp_tens_assoc, empty_fiber, Hom.id_comp]

/-! ### Reassociation -/

section

omit [MarkAPI] [Plant] [PageAPI]

variable {S : Stage} [S.Tensor] {P P' P'' Q Q' Q'' T : S.Obj}

theorem expand₁ (f : P' ⟶ₒ P'') (a : P ⟶ₒ P') (g : Q ⟶ₒ Q') (k : T ⟶ₒ P ⊗ₒ Q) :
    (f ∘ₒ a) ⊗ₕ g ∘ₒ k = f ⊗ₕ g ∘ₒ a ⊗ₕ Q.id ∘ₒ k := by
  rw [Hom.tens_comp_tens_assoc, Hom.comp_id]

theorem expand₂ (f : P ⟶ₒ P') (g : Q' ⟶ₒ Q'') (a : Q ⟶ₒ Q') (k : T ⟶ₒ P ⊗ₒ Q) :
    f ⊗ₕ (g ∘ₒ a) ∘ₒ k = f ⊗ₕ g ∘ₒ P.id ⊗ₕ a ∘ₒ k := by
  rw [Hom.tens_comp_tens_assoc, Hom.comp_id]

theorem assoc_nat_assoc (f : P ⟶ₒ P') (g : Q ⟶ₒ Q') (t : P'' ⟶ₒ Q'')
    (k : T ⟶ₒ (P ⊗ₒ Q) ⊗ₒ P'') :
    (assoc _ _ _).hom ∘ₒ (f ⊗ₕ g) ⊗ₕ t ∘ₒ k =
    f ⊗ₕ (g ⊗ₕ t) ∘ₒ (assoc _ _ _).hom ∘ₒ k := by
  rw [← Hom.assoc, assoc_nat, Hom.assoc]

end

theorem split_assoc {I₁ I₂ I₃ I₁₂ I₂₃ U₁ U₂ U₃ U₁₂ U₂₃}
    (h₁₂ : Parts₂ I₁ I₂ I₁₂ U₁ U₂ U₁₂) (hₗ : Parts₂ I₁₂ I₃ J U₁₂ U₃ V)
    (h₂₃ : Parts₂ I₂ I₃ I₂₃ U₂ U₃ U₂₃) (hᵣ : Parts₂ I₁ I₂₃ J U₁ U₂₃ V) :
    (Bundle.assoc _ _ _).hom ∘ᵦ
      split₂ C E I₁ I₂ I₁₂ U₁ U₂ U₁₂ ⊗ₕᵦ (obj C E I₃ U₃).id ∘ᵦ
      split₂ C E I₁₂ I₃ J U₁₂ U₃ V =
    (obj C E I₁ U₁).id ⊗ₕᵦ split₂ C E I₂ I₃ I₂₃ U₂ U₃ U₂₃ ∘ᵦ
      split₂ C E I₁ I₂₃ J U₁ U₂₃ V := by
  have h₁ := gen E h₁₂.left
  have h₂ := gen E h₁₂.right
  have h₃ := gen E h₂₃.right
  have hl := h₁.pair h₂ h₁₂
  have hr := h₂.pair h₃ h₂₃
  let x := (canon E I₁ U₁).vec
  let y := (canon E I₂ U₂).vec
  let z := (canon E I₃ U₃).vec
  have he : leaf C E J V (pair x (pair y z)) ∘ₒ C.map (.reindex (fun _ => Equiv.prodAssoc ..)) =
      leaf C E J V (pair (pair x y) z) := by
    rw [leaf_reindex C (h₁.pair hr hᵣ).page (add_assoc ..)]
    exact congrArg _ (funext fun _ => funext fun _ => (mul_assoc _ _ _).symm)
  apply Bundle.Hom.ext_fiber
  apply (hl.pair h₃ hₗ).cancel
  simp only [Bundle.Hom.comp_fiber, Bundle.Hom.tens_fiber, Bundle.id_fiber, Hom.assoc]
  -- Expand both trees.
  rw [split_leaf C hₗ hl.page h₃.page, Hom.tens_comp_tens_assoc, Hom.id_comp,
    split_leaf C h₁₂ h₁.page h₂.page, expand₁]
  rw [← he, ← Hom.assoc (split₂ C E I₁ I₂₃ J U₁ U₂₃ V).fiber,
    split_leaf C hᵣ h₁.page hr.page, Hom.assoc]
  rw [Hom.tens_comp_tens_assoc (obj C E I₁ U₁).fiber.id, Hom.id_comp,
    split_leaf C h₂₃ h₂.page h₃.page, expand₂]
  -- Exactly Coord associativity after naturality.
  erw [assoc_nat_assoc, C.assoc]

end PlainImpl

public theorem plainAPI [Plant] [PageAPI] [MarkAPI] [OKAPI] : PlainAPI where
  plainLaws C E := {
    neutral := obj_neutral C E
    rank := fun h => (obj_rank C E h.toValid).trans (posDet_pd h.pd)
    rank_zero := fun h hn => (obj_rank C E h).trans (posDet_not_pd hn)
    good := fun h => Plant.good C E h.unif _ h.good h.pd
    mul_zero := mul_zero_eq C E
    mul_one := mul_one_eq C E
    mul_add := mul_add_eq C
    mul_comp := mul_comp_eq C
    mul_congr := mul_congr_eq C
    mul_injective := injective_mul C
    mul_integral := integral_mul C
    mul_pluck := fun h hs => mul_pluck_eq C E h hs
    change_bijective := bijective_change C E
    change_proj := change_proj_eq C E
    change_comp := change_comp_eq C E
    change_mul := change_mul_eq C
    split₂_bijective := PlainImpl.split_bijective C E
    split₂_mul := fun h₁ h₂ hf hg => PlainImpl.split_mul C h₁ h₂ hf hg
    split₂_braid := PlainImpl.split_braid C E
    split₂_assoc := PlainImpl.split_assoc C E
    empty_bijective := PlainImpl.empty_bijective C E
    split₂_empty := PlainImpl.split_empty C E
  }

end OAI.NumberTheory.BSD.Horiz

/-!
## Comparison with unary literal bundles

Proof of `UnaryAPI`.

There are two literal models for unary widths. Here we match
the system of canonical books (for all widths in the scope)
with specific books on unary coordinates (columns corresponding
to the fixed unary basis of ordinary sections). We also check
axis relabeling compatibility of the action; we have this at
the level of literal matrices because the columns correspond
exactly.
-/

namespace OAI.NumberTheory.BSD.Horiz
namespace UnaryImpl

open Lit ShaFiniteness Stage Obj Filter Function RankCircuits.EC AC

variable {A : AC} [A.Tensor] (C : A.Coord ⊤) {E : Geo}
  {U V : Width} {i j : Axis} {a b : ℚ}
  {f : ℕ+ → MarkVal} {d : Budget ⊤}

variable [PageAPI]

/-! ### Unary basis comparison -/

theorem mat_cost (hi : i.div = true)
    (hf : OK E ((b - a) • i.sq) f d) :
    (Zmat E i a b f).Cost d := by
  rw [Zmat_def]
  exact (Zbook_good E (unary_sq hi a)).mulMat_cost (Zbook_good E (unary_sq hi b))
    (step_sq hi a b) hf

theorem op_fiber [OKAPI] {s} (hi : i.div = true) (hs : s ∈ marks E ((b-a) • i.sq)) :
    (Zop C E i a b s).fiber = Zmul C E i a b (pluck s) := by
  rw [Zop_def, Zmul_def]
  exact wrap_fiber (C.integral_map rfl (mat_cost hi ((valid_sq hi _).ok_pluck hs)))

theorem feed_fiber (E : Geo) (h : Unary i U a) :
    (feed C E i U a).fiber = leaf C E {i} U (Zbook E i a).vec :=
  wrap_fiber (leaf_integral C (Zbook_good E h).page)

theorem leaf_mat {J B} (h : Book.Good B E J U)
    {X : Lit.Space} {v : ∀ n, X.idx n → MarkVal} (hv : Page E J U v d) :
    leaf C E J U B.vec ∘ₒ C.map (B.mat v) = leaf C E J U v := by
  rw [leaf_def, Hom.assoc, leaf_def]
  exact congrArg (_ ∘ₒ ·) (Book.map_opMat_comp C h.basis (fun _ => LinearMap.id)
    (h.page.good_mat (canon_good E hv.valid)) (hv.good_mat h) hv.mem)

section
variable [Plant]

theorem feed_bijective (E : Geo) (h : Unary i U a) : Bijective (feed C E i U a).obj := by
  have hb := Zbook_good E h
  refine Bundle.Hom.bijective_obj _ ?_ ?_
  · have hr : (obj C E {i} U).rank = (Z C a).rank :=
      (obj_rank C E h.valid).trans ((C.rank_obj _).trans (hb.rank C.large)).symm
    rw [feed_fiber C E h]
    have hs := leaf_surjective C hb.page (hb.basis.mono fun n hn => hn.span_vec)
    exact ⟨Hom.rk_eq_src.mp ((Hom.rk_of_surjective hs).trans hr), hs⟩
  · exact ((obj_mass C E h.valid).trans (C.mass_obj _).symm).le

theorem mul_feed (h : Unary i U a) (h' : Unary i V b)
    (hf : OK E ((b-a) • i.sq) f d) :
    mul C E {i} U V f ∘ₒ (feed C E i U a).fiber =
      (feed C E i V b).fiber ∘ₒ Zmul C E i a b f := by
  have hb := Zbook_good E h
  rw [feed_fiber C E h, feed_fiber C E h', mul_leaf C (h.step h') hf hb.page,
    Zmul_def, Zmat_def]
  exact (leaf_mat C (Zbook_good E h') (mul_page hb (h.step h') hf)).symm

theorem unary_feed (E : Geo) (h : Unary i U a) :
    (unary C E i U a).fiber ∘ₒ (feed C E i U a).fiber = (Z C a).fiber.id := by
  rw [unary_def]
  exact congrArg Bundle.Hom.fiber (reverse_comp (feed_bijective C E h))

theorem unary_mul (h : Unary i U a) (h' : Unary i V b)
    (hf : OK E ((b-a) • i.sq) f d) :
    (unary C E i V b).fiber ∘ₒ mul C E {i} U V f =
      Zmul C E i a b f ∘ₒ (unary C E i U a).fiber := by
  apply (Hom.cancel_right ((feed C E i U a).bijective_fiber (feed_bijective C E h)).2).mp
  rw [Hom.assoc, Hom.assoc, unary_feed C E h, mul_feed C h h' hf, ← Hom.assoc,
    unary_feed C E h', Hom.id_comp, Hom.comp_id]

end

/-! ### Columns -/

open AG

theorem match_vec (E : Geo) (hi : i.div = true) (ha : 0 ≤ a) :
    ∀ᶠ n in dlarge, ∀ [NeZero (powerNat a n)] (k : Fin (powerNat a n)),
      MatchS E i (powerNat a n) ((Zbook E i a).vec n k)
        (unaryBasis (i.color.geo E) (powerNat a n) k).val := by
  filter_upwards [(Ztable_good E hi a).columns, (Zbook_good E (unary_sq hi a)).page.mem,
    power_width i.sq ha] with n he hm hp inst k
  refine ⟨?_, he k⟩
  rw [← hp]
  exact trunc_le (hm k)

variable [MarkAPI] [ToSAPI]

theorem expansion (hi : i.div = true) (ha : 0 < a) (hab : a ≤ b)
    (hf : OK E ((b-a) • i.sq) f d) :
    ∀ᶠ n in dlarge, ∀ [NeZero (powerNat a n)] [NeZero (powerNat b n)]
        (j : Fin (powerNat a n)),
      ∑ k : Fin (powerNat b n), Zmat E i a b f n k j •
        (unaryBasis (i.color.geo E) (powerNat b n) k).val =
      toS E i (powerNat ((b-a : ℚ) : ℝ) n) (f n) *
        (unaryBasis (i.color.geo E) (powerNat a n) j).val := by
  have h := mul_page (Zbook_good E (unary_sq hi a)) (step_sq hi a b) hf
  have hba := sub_nonneg.mpr hab
  filter_upwards [match_vec E hi ha.le, match_vec E hi (ha.le.trans hab),
      (Zbook_good E (unary_sq hi b)).basis, h.mem, hf.mem,
      power_width i.sq hba, eventually_powerNat_add hba ha.le] with n h₁ h₂ hb hm hf hw hadd ia ib j
  rw [sub_add_cancel] at hadd
  rw [hw] at hf
  have hm' := (match_toS hf).mul (h₁ j)
  rw [← hadd] at hm'
  rw [← hm'.eq, ← hb.write_read (hm j), Book.write_apply, map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_smul, (h₂ k).eq, Zmat_def]
  exact algebraMap_smul ℂ (R := Kalg) (M := RankCircuits.EC.Pt → ℂ) _ _

/-! ### Renaming -/

theorem vec_rename (E : Geo) (hi : i.div = true) (hj : j.div = true) (he : i.color = j.color)
    (a : ℚ) :
    ∀ᶠ n in dlarge, ∀ k : Fin (powerNat a n),
      pullM (FMat.single i j 1) ((Zbook E i a).vec n k) = (Zbook E j a).vec n k := by
  rcases le_total a 0 with ha | ha
  · exact Eventually.of_forall fun n k =>
      False.elim (((Nat.zero_le _).trans_lt k.isLt).ne'
        (powerNat_eq_zero (Rat.cast_nonpos.mpr ha) n))
  filter_upwards [match_vec E hi ha, match_vec E hj ha] with n h₁ h₂ k
  have : NeZero (powerNat a n) := ⟨((Nat.zero_le _).trans_lt k.isLt).ne'⟩
  rw [(match_rename he (h₁ k).mem).unique (h₂ k), (h₁ k).eq, he]

theorem mat_rename (hi : i.div = true) (hj : j.div = true) (he : i.color = j.color)
    (hf : OK E ((b-a) • i.sq) f d) :
    ∀ᶠ n in dlarge, Zmat E i a b f n =
      Zmat E j a b (fun n => pullM (FMat.single i j 1) (f n)) n := by
  have h := mul_page (Zbook_good E (unary_sq hi a)) (step_sq hi a b) hf
  filter_upwards [vec_rename E hi hj he a, vec_rename E hi hj he b,
      (Zbook_good E (unary_sq hi b)).basis,
      (Zbook_good E (unary_sq hj b)).basis,
      h.mem] with n ha hb h₁ h₂ hm
  rw [Zmat_def, Zmat_def, Book.mulMat, Book.mulMat, Book.opMat, Book.opMat]
  ext k l
  rw [Book.mat_entry, Book.mat_entry]
  let x := (Zbook E i b).read n (f n * (Zbook E i a).vec n l)
  have e := congrArg (pullM (FMat.single i j 1)) (h₁.write_read (hm l))
  simp only [Book.write_apply, map_sum, map_smul, hb, map_mul, ha] at e
  change (Zbook E j b).write n x = _ at e
  rw [← e, h₂.read_write]

theorem op_rename [OKAPI] {s} (hi : i.div = true) (hj : j.div = true) (he : i.color = j.color)
    (hs : s ∈ marks E ((b-a) • i.sq)) :
    Zop C E j a b (pullM (FMat.single i j 1) s) = Zop C E i a b s := by
  have hf := (valid_sq hi _).ok_pluck hs
  have hr : RatBlock (FMat.single i j 1) := by
    rw [← FMat.rowAt_single]
    exact (j.agRow (t := true)).toRatRow.rowAt he
  have e : pluck (pullM (FMat.single i j 1) s) = fun n => pullM (FMat.single i j 1) (pluck s n) :=
    funext (pluck_pullM hr s)
  rw [Zop_def, Zop_def, Zmul_def, Zmul_def, e,
    C.map_congr_dlarge ((mat_cost hi hf).good rfl) (mat_rename hi hj he hf)]

end UnaryImpl

public theorem unaryAPI [Plant] [PageAPI] [MarkAPI] [AG.ToSAPI] [OKAPI] : UnaryAPI where
  Zmat_cost := UnaryImpl.mat_cost
  Zmat_expansion := UnaryImpl.expansion
  Zop_fiber := fun C => fun hi hs => UnaryImpl.op_fiber C hi hs
  Zop_rename := fun C => fun hi hj he hs => UnaryImpl.op_rename C hi hj he hs
  unary_bijective := fun C E => fun h => by
    rw [unary_def]
    exact bijective_reverse (UnaryImpl.feed_bijective C E h)
  unary_mul := fun C => fun h h' hf => UnaryImpl.unary_mul C h h' hf

end OAI.NumberTheory.BSD.Horiz

namespace OAI.NumberTheory.BSD.Horiz.GenericWall

open Lit ShaFiniteness Stage Obj Filter RankCircuits.EC FMat
open scoped ComplexOrder

variable {A : AC} [A.Tensor] {C : A.Coord ⊤} (E : Geo)
  {J : Scope} {W : Width} {c : Color}
  {v v' v₁ v₂ : MarkRow} {h h₁ h₂ : ℚ}

/-! ### Literal ranges -/

def ranges (J : Scope) (W : Width) (c : Color) (v : MarkRow) (g : Dyad) (h : ℚ) (n : ℕ+) :
    Submodule Kalg MarkVal :=
  (trunc E J (W - h • outer v) n).map (LinearMap.mul _ _ (tors E c v g h n))

theorem ranges_mono [PageAPI]
    (hw : Valid J W) (hv : WallRow J c v) (hv' : WallRow J c v')
    {g g' : Dyad} (hn : 0 ≤ h)
    (hdvd : ∀ k, pmarkPeriod g ∣ k →
        ∃ r ∈ sections E false (k • outer v' - k • outer v),
          pmark E c v' g' k = pmark E c v g k * r) :
    ∀ᶠ n in dlarge, ranges E J W c v' g' h n ≤ ranges E J W c v g h n := by
  filter_upwards [power_width (outer v) hn, power_width (outer v') hn,
      eventually_pmarkPeriod_dvd g.isOfFinAddOrder hn] with n e e' hd
  obtain ⟨r, hr, he⟩ := hdvd _ hd
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨r * x, ?_, ?_⟩
  · refine mul_mem_trunc ((hw.row_step hv' h).src.step (hw.row_step hv h).src) ?_ hx
    rw [sub_sub_sub_cancel_left, smul_sub, e', e]
    exact hr
  · exact (mul_assoc _ _ _).symm.trans (congrArg (· * x) he.symm)

theorem pd_sub (hw : Valid J W) (hv₂ : WallRow J c v₂) (hn₂ : 0 ≤ h₂)
    (hpd : (W - h₁ • outer v₁ - h₂ • outer v₂).PD J) :
    (W - h₁ • outer v₁).PD J := by
  rw [← sub_add_cancel (W - h₁ • outer v₁) (h₂ • outer v₂)]
  refine hpd.add_psd (hw.row hv₂ h₂).good.2 ?_
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact (PSD.outer _).smul (Rat.cast_nonneg.mpr hn₂)

theorem ranges_triangle [PMarkTriangle]
    (hw : Valid J W) (hv₁ : WallRow J c v₁) (hv₂ : WallRow J c v₂)
    (a b : ℤ) (he : v = a • v₁ + b • v₂)
    {g₁ g₂ g : Dyad} (hg : g = a • g₁ + b • g₂)
    (hn₁ : 0 ≤ h₁) (hn₂ : 0 ≤ h₂) (hle : h₁ + h₂ ≤ h)
    (hpd : (W - h₁ • outer v₁ - h₂ • outer v₂).PD J) :
    ∀ᶠ n in dlarge, ranges E J W c v g h n ≤
      ranges E J W c v₁ g₁ h₁ n ⊔ ranges E J W c v₂ g₂ h₂ n := by
  have hn := (add_nonneg hn₁ hn₂).trans hle
  filter_upwards [power_width (outer v₁) hn₁, power_width (outer v₂) hn₂, power_width (outer v) hn,
      eventually_pmarkPeriod_dvd g₁.isOfFinAddOrder hn₁,
      eventually_pmarkPeriod_dvd g₂.isOfFinAddOrder hn₂,
      eventually_pmarkPeriod_dvd g.isOfFinAddOrder hn,
      eventually_powerNat_add hn₁ hn₂, hw.ag_scaled] with n e₁ e₂ e hd₁ hd₂ hd hadd ha
  have hpd' : (K n • W - powerNat h₁ n • outer v₁ - powerNat h₂ n • outer v₂).PD J := by
    rw [← e₁, ← e₂, ← smul_sub, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℝ]
    exact hpd.smul (Nat.cast_pos.mpr (K_pos n))

  rintro _ ⟨x, hx, rfl⟩
  have hx' := trunc_le hx
  rw [smul_sub, e] at hx'
  obtain ⟨x₁,hx₁,x₂,hx₂,eq⟩ := pmark_triangle E hv₁.row hv₂.row hv₁.support hv₂.support
    hd₁ hd₂ hd a b he (congrArg Subtype.val hg)
    (hadd.ge.trans (powerNat_mono (Rat.cast_le.mpr hle) n)) ha.toRawWidth hpd' hx'
  refine Submodule.mem_sup.mpr ⟨_, ⟨x₁, ?_, rfl⟩, _, ⟨x₂, ?_, rfl⟩, eq.symm⟩
  · rw [trunc_pd (pd_sub hw hv₂ hn₂ hpd), smul_sub, e₁]; exact hx₁
  · rw [sub_right_comm] at hpd
    rw [trunc_pd (pd_sub hw hv₁ hn₁ hpd), smul_sub, e₂]; exact hx₂

/-! ### Transfer -/

open OrderDual
variable {E}

/-- A sequence of literal subspaces realizing the annihilator of a packet. -/
def annihilates (s : ℕ+ → Submodule Kalg MarkVal)
    (U : OrderDual (obj C E J W).Cut) : Prop :=
  ∃ T, (canon E J W).Tracks C s T ∧ ofDual U = (launch C E J W).fiber.map T

variable {s t : ℕ+ → Submodule Kalg MarkVal}
    {U V : OrderDual (obj C E J W).Cut}

theorem annihilates.inf (h : annihilates s U) (g : annihilates t V) :
    annihilates (s ⊔ t) (U ⊓ V) := by
  obtain ⟨x,hx,e⟩ := h
  obtain ⟨y,hy,f⟩ := g
  exact ⟨_, hx.sup hy, by rw [Hom.map_sup, ← e, ← f]; rfl⟩

theorem annihilates.le (h : annihilates s U) (g : annihilates t V)
    (hs : ∀ᶠ n in dlarge, t n ≤ s n) : U ≤ V := by
  obtain ⟨x,hx,e⟩ := h
  obtain ⟨y,hy,f⟩ := g
  change ofDual V ≤ ofDual U
  rw [e, f]
  exact Hom.map_mono _ (hy.le hx hs)

variable (C E) [PageAPI] [Plant] [TorsAPI]

theorem ann_wall (hw : Valid J W) (hv : WallRow J c v) (g : Dyad) (hn : 0 ≤ h) :
    annihilates (ranges E J W c v g h) (wall C E J W c v g h) := by
  refine ⟨_, rawMul_tracks C (hw.row_step hv h) (hv.ok_tors E g hn), ?_⟩
  rw [wall, Hom.ofDual_dker, shorten, mul_def, Hom.range_comp, Hom.range_comp,
    Hom.range_eq_top.mpr (receive_bijective' C E (hw.row_step hv h).src).2, Hom.map_top]

variable [PMarkTriangle]

theorem le_wall_turn (hw : Valid J W) (hv : WallRow J .M v) (g : Dyad) (hn : 0 ≤ h) :
    wall C E J W .M v g h ≤ wall C E J W .M (Complex.I • v) (turnDyad g) h :=
  (ann_wall C E hw hv g hn).le (ann_wall C E hw hv.I_smul _ hn)
    (ranges_mono E hw hv hv.I_smul hn fun _ hd => pmark_turn E hv.row hd)

end OAI.NumberTheory.BSD.Horiz.GenericWall

namespace OAI.NumberTheory.BSD.Horiz
open GenericWall

public theorem wallAPI [PageAPI] [Plant] [PlainAPI] [TorsAPI] [MarkAPI] [PMarkAPI]
    [PMarkTriangle] : WallAPI where
  shorten_injective := fun C E => fun hv g => fun hn hs =>
    injective_mul C hs (hv.ok_tors E g hn) (eventually_tors_ne_zero E hv.row.toRatRow
      hv.ne g.isOfFinAddOrder hn)
  wall_triangle := fun C E => fun hw => fun hv₁ hv₂ hv a b he =>
      fun hg => fun hn₁ hn₂ hle hpd =>
    ((ann_wall C E hw hv₁ _ hn₁).inf (ann_wall C E hw hv₂ _ hn₂)).le
      (ann_wall C E hw hv _ ((add_nonneg hn₁ hn₂).trans hle))
      (ranges_triangle E hw hv₁ hv₂ a b he hg hn₁ hn₂ hle hpd)
  wall_scaling := fun C E => fun hw => fun hv => fun ha g => fun hn =>
    (ann_wall C E hw hv _ hn).le (ann_wall C E hw (hv.zsmul ha) _ hn)
      (ranges_mono E hw hv (hv.zsmul ha) hn fun _ hd => pmark_scaling E hv.row hd _)
  wall_turn := fun C E => fun hw => fun hv g => fun hn => by
    have h := le_wall_turn C E hw hv.I_smul (turnDyad g) hn
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, turnDyad_turnDyad, wall_neg C E hw hv g hn] at h
    exact le_antisymm h (le_wall_turn C E hw hv g hn)

end OAI.NumberTheory.BSD.Horiz
