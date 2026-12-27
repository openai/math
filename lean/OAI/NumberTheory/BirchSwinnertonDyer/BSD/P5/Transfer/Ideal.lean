module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.CostRank
public import Mathlib.CategoryTheory.Quotient.Preadditive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Asymptotic

/-!
# Precision quotient

The ideal killed by `Red` consists of the maps of weight ≤ −exp(horizon).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol CategoryTheory Panel

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {I J : Type} {T : Profile I}

def precision (t : ℝ) := -Real.exp t

namespace Panel

variable {X Y Z : Panel C T}

def Null (f : X ⟶ Y) : Prop :=
  ∃ l, PWt T l (fun i => precision (T.t i)) f.mat

namespace Null

variable {f g : X ⟶ Y}

theorem zero : Null (0 : X ⟶ Y) := ⟨_,DWt.zero X.format Y.format (.const _ Label.basic)⟩

theorem add (h : Null f) (k : Null g) : Null (f+g) :=
  let ⟨_,h⟩ := h; let ⟨_,k⟩ := k
  ⟨_,h.add_sup k⟩

theorem neg (h : Null f) : Null (-f) :=
  let ⟨_,h⟩ := h
  ⟨_,h.neg⟩

theorem pre (h : Null f) (g : Z ⟶ X) : Null (g ≫ f) :=
  let ⟨_,h⟩ := h; let ⟨_,k⟩ := g.bound
  ⟨_,(k.comp h).of_le (fun _ => by simp)⟩

theorem post (h : Null f) (g : Y ⟶ Z) : Null (f ≫ g) :=
  let ⟨_,h⟩ := h; let ⟨_,k⟩ := g.bound
  ⟨_,(h.comp k).of_le (fun _ => by simp)⟩

theorem reindex (h : Null f) (e : J → I) : Null ((pull e).map f) :=
  let ⟨_,h⟩ := h
  ⟨_,h.reindex e⟩

end Null

def rel (C : Type*) [Category* C] [Preadditive C] [CostCat C] (T : Profile I) :
    HomRel (Panel C T) :=
  fun _ _ f g => Null (f - g)

instance : Congruence (rel C T) where
  comp_left f _ _ h := by
    rw [rel, ← Preadditive.comp_sub]; exact Null.pre h f
  comp_right g h := by
    rw [rel, ← Preadditive.sub_comp]; exact Null.post h g
  equivalence := {
    refl := fun f => by rw [rel, sub_self]; exact Null.zero
    symm := fun h => by rw [rel, ← neg_sub]; exact Null.neg h
    trans := fun {f g j} h k => by
      rw [rel, show f-j = f-g + (g-j) by abel]
      exact Null.add h k
  }

abbrev Red (C : Type*) [Category* C] [Preadditive C] [CostCat C] (T : Profile I) :=
  CategoryTheory.Quotient (rel C T)

instance : Preadditive (Red C T) :=
  Quotient.preadditive _ (by
    intros _ _ _ _ _ _ h k
    rw [rel, add_sub_add_comm]
    exact Null.add h k)

abbrev red (X : Panel C T) : Red C T := ⟨X⟩
def Hom.red (f : X ⟶ Y) : X.red ⟶ Y.red := (Quotient.functor _).map f

@[instance_reducible] def reduce : Panel C T ⥤ Red C T :=
  { Quotient.functor (rel C T) with obj := red, map := Hom.red }

instance : (reduce (C := C) (T := T)).Additive where
  map_add := rfl


theorem red_eq_red {f g : X ⟶ Y} : f.red = g.red ↔ Null (f - g) :=
  Quotient.functor_map_eq_iff _ _ _

theorem red_eq_zero {f : X ⟶ Y} : f.red = 0 ↔ Null f := by
  have h := red_eq_red (f := f) (g := 0)
  rw [sub_zero] at h
  exact h

theorem red_id (X : Panel C T) : Hom.red (𝟙 X) = 𝟙 _ := rfl
theorem red_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).red = f.red ≫ g.red := rfl
theorem red_zero : (0 : X ⟶ Y).red = 0 := rfl
theorem red_add (f g : X ⟶ Y) : (f+g).red = f.red + g.red := rfl
theorem red_neg (f : X ⟶ Y) : (-f).red = -f.red := rfl
theorem red_sub (f g : X ⟶ Y) : (f-g).red = f.red - g.red := reduce.map_sub
theorem red_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ a ∈ s, f a).red = ∑ a ∈ s, (f a).red :=
  reduce.map_sum ..


theorem red_precision {f : X ⟶ Y} {l : I → Label}
    (h : PWt T l (fun i => precision (T.t i)) f.mat) :
    f.red = 0 := red_eq_zero.mpr ⟨_,h⟩

variable {A B D E : I → C}

open Filter Real

private theorem Null.test {f : dot T A ⟶ dot T B} (q : Null f) (ht : T.Trim) :
    SubQ T.t f.cell := by
  obtain ⟨l,h⟩ := q
  obtain ⟨P,h⟩ := weight_iff.mp ((f.cell_weight_aux h).mono ht.poly)
  refine Affordable.of_eventually (f.cell_weight.mild ht.poly) (fun M => ?_)
  let b i := |M| * pace (T.t i) + 1
  have hb : Poly T.t b := ((lin_pace T.t).const_mul _).poly.add (.const ..)
  refine ⟨_,.const _ _ 0, ?_⟩
  have bnd := (((Poly.refl T.t).abs.add hb).growth P).eventually_le_exp
    (show (0:ℝ) < 1/2 by norm_num)
  have big : ∀ᶠ i in large T.t, 2 ≤ pace (T.t i) :=
    (tendsto_comap (f := fun i => pace (T.t i))).eventually (eventually_ge_atTop _)
  filter_upwards [bnd, big] with i hi bi
  rw [price_iff_ocost]
  refine ⟨by positivity, le_trans (ocost_mono _ ?_)
    (le_trans (h i (b i) (le_add_of_nonneg_left (by positivity))) ?_)⟩
  · rw [precision, neg_add_nonpos_iff]
    refine ((le_abs_self _).trans hi).trans (exp_le_exp.mpr ?_)
    rw [pace, abs_of_nonneg (T.nonneg i)] at bi ⊢
    linarith
  · apply ENNReal.ofReal_le_ofReal
    rw [exp_le_exp, neg_mul, neg_le_neg_iff]
    exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self M) (pace_pos _).le)
      (le_add_of_nonneg_right zero_le_one)

theorem Null.good {f : dot T A ⟶ dot T B} (h : Null f) : Good f :=
  ⟨fun e ht => (h.reindex e).test ht⟩

theorem Good.red {f g : dot T A ⟶ dot T B} (h : Good f) (e : g.red = f.red) :
    Good g := by
  rw [← sub_add_cancel g f]
  exact (red_eq_red.mp e).good.add h

/-! A dot-to-dot map satisfies the stronger `Soot` test
when a bound on its effective rank is negligibly small. -/

private theorem shift {X Y : C} {f : X ⟶ Y} {r s b : ℝ}
    (h : CostShrink f r) (p : price f s b) (d : ℝ) :
    price f (s - d) (b + r * (|d|+1)) := by
  rw [price_iff_ocost] at *
  have := h.nonneg
  have := p.1
  rw [ENNReal.ofReal_add p.1 (by positivity)]
  exact ⟨by positivity,(h.shrink s d).trans (add_le_add_left p.2 _)⟩

private theorem sandwich {f : dot T A ⟶ dot T B} {r : I → ℝ}
    (ht : T.Trim) (hf : ∀ i, CostShrink (f.cell i) (r i)) (hr : Flat T.t r)
    (g : dot T D ⟶ dot T A) (h : dot T B ⟶ dot T E) :
    SubQ T.t (g ≫ f ≫ h).cell := by
  apply Affordable.of_eventually (Hom.cell_weight _ |>.mild ht.poly)
  intro M
  obtain ⟨L,hL⟩ := allocation (ExpLin.const T.t 4) M
  obtain ⟨a,ha,pa⟩ := g.cell_weight.mild ht.poly L
  obtain ⟨b,hb,pb⟩ := f.cell_weight.mild ht.poly L
  obtain ⟨c,hc,pc⟩ := h.cell_weight.mild ht.poly L
  let d i := a i + b i + c i
  have hd : Poly T.t d := (ha.poly.add hb.poly).add hc.poly
  refine ⟨_,.const _ _ 0, ?_⟩
  filter_upwards [(hr.mul_expLin (hd.abs.add (.const _ 1)).expLin).eventually L] with i hi
  rw [Hom.cell_comp, Hom.cell_comp]
  refine price_mono (price_comp (pa i)
    (price_comp (shift (hf i) (pb i) (d i)) (pc i))) (by unfold d; linarith) ?_
  exact le_trans (by linarith [(le_abs_self _).trans hi]) (hL i)


theorem soot_of_shrink {f : dot T A ⟶ dot T B}
    (q : ∀ {J : Type} (e : J → I), (T.reindex e).Trim →
      ∃ r, (∀ j, CostShrink (f.cell (e j)) (r j)) ∧ Flat (T.reindex e).t r) :
    Soot f := by
  constructor
  intro J e _ _ g h
  constructor
  intro _ d ht
  obtain ⟨_,hf,hr⟩ := q (e ∘ d) ht
  exact sandwich (f := (pull (e ∘ d)).map f) ht hf hr ((pull d).map g) ((pull d).map h)

end Panel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
