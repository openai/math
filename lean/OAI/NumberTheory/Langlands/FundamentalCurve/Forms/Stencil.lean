module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Global.Pinch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Realize

/-!
# Presentation syntax

A stencil for the orbit of a column of sections. Dimensions:
* ι the component indices,
* n the number of residual terms per piece,
* m the number of pieces.

Compatible with any decorated base change (and change of gauge).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory Sites Global Via

variable {k : Type} [Field k] {R S : CommAlgCat.{0} k}
variable {d : Deco R} {d' : Deco S} {f : R ⟶ S}
variable {ι : Type} {n m : ℕ}

/-- Coefficient pullback. -/
def glaze (f : R ⟶ S) : Complexes R →⋆ₐ[ℂ] Complexes S :=
  ContinuousMap.compStarAlgHom' ℂ ℂ (loc f)

lemma norm_glaze (f : R ⟶ S) (a) : ‖glaze f a‖ ≤ ‖a‖ :=
  ((glaze f a).norm_le (norm_nonneg _)).mpr fun _ => a.norm_coe_le_norm _

section Cuff

variable [Fintype ι] [DecidableEq ι]

abbrev Cuff (ι : Type) [Fintype ι] [DecidableEq ι] (R : CommAlgCat.{0} k) := Via.Gauge ι (Step R)

/-- Change of gauge. -/
def cuff (f : R ⟶ S) : Cuff ι R →⋆* Cuff ι S := gmap (Steps.map (loc f))

variable [Points k]

def paint (u : Cuff ι R) : Col ι d.O →ₗ[ℂ] Col ι d.O := mv₂ (stepAct d) u.val

lemma paint_one (x : Col ι d.O) : paint 1 x = x := mv₂_one _ _

lemma paint_mul (u v) (x : Col ι d.O) :
    paint (u*v) x = paint u (paint v x) := mv₂_mul ..

lemma paint_iff {u} {x y : Col ι d.O} :
    paint u x = y ↔ x = paint u⁻¹ y := by
  constructor <;> rintro rfl <;> simp [← paint_mul,paint_one]

lemma paint_map (h : d.Hom d' f) (u) (x : Col ι d.O) :
    cols h.omap (paint u x) = paint (cuff f u) (cols h.omap x) :=
  cols_mv₂ _ _ _ (Steps.map (loc f)) (fun _ _ => h.omap_act ..) ..

def Tints (x y : Col ι d.O) : Prop := ∃ u, x = paint u y

lemma Tints.refl (x : Col ι d.O) : Tints x x := ⟨1,(paint_one x).symm⟩

lemma Tints.symm {x y : Col ι d.O} (h : Tints x y) : Tints y x := by
  obtain ⟨u,h⟩ := h
  exact ⟨u⁻¹,paint_iff.mp h.symm⟩

lemma Tints.trans {x y z : Col ι d.O} (h : Tints x y) (h' : Tints y z) : Tints x z := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := h'
  exact ⟨_,(paint_mul u v z).symm⟩

lemma Tints.map (h : d.Hom d' f) {x y : Col ι d.O} (e : Tints x y) :
    Tints (cols h.omap x) (cols h.omap y) := by
  obtain ⟨u,rfl⟩ := e
  exact ⟨_,paint_map ..⟩

end Cuff

variable [Points k]

structure Ink (d : Deco R) (ι : Type) (n : ℕ) where
  sym : ι → Option (Fin n) → Symbol d
  ink : ι → Fin n → Complexes R
  bound (i j) : ‖ink i j‖ ≤ 1

namespace Ink

def map (h : d.Hom d' f) (p : Ink d ι n) : Ink d' ι n where
  sym i j := Symbol.map h (p.sym i j)
  ink i j := glaze f (p.ink i j)
  bound _ _ := (norm_glaze ..).trans (p.bound ..)

def val (p : Ink d ι n) : Col ι d.O :=
  WithLp.toLp 2 (fun i => Symbol.realize (p.sym i none) +
    ∑ j, d.act (p.ink i j) (Symbol.realize (p.sym i (some j))))

lemma val_map [HaveOmega k] (h : d.Hom d' f) (p : Ink d ι n) :
    (p.map h).val = cols h.omap p.val := by
  apply PiLp.ext
  intro i
  simp only [cols_apply,val,map_add,map_sum,h.omap_symbol,h.omap_act]
  rfl

end Ink

structure Stencil (d : Deco R) (ι : Type) (n m : ℕ) where
  x : Fin m → R
  span : Ideal.span (Set.range x) = ⊤
  page (t) : Ink (Patch d (x t)) ι n

namespace Stencil

def map (h : d.Hom d' f) (p : Stencil d ι n m) : Stencil d' ι n m where
  x t := f (p.x t)
  span := by
    rw [show (fun t => f (p.x t)) = f.hom.toRingHom ∘ p.x from rfl, Set.range_comp,
      ← Ideal.map_span, p.span, Ideal.map_top]
  page t := (p.page t).map (h.away (p.x t))

variable [Fintype ι] [DecidableEq ι]

/-- Presents up to one gauge, the same on all pieces. -/
def Show (p : Stencil d ι n m) (z : Col ι d.O) : Prop :=
  ∃ u : Cuff ι R, ∀ t, cols (d.ores (p.x t)) (paint u z) = (p.page t).val

variable {p : Stencil d ι n m} {z : Col ι d.O}

lemma Show.change (s : p.Show z) {w} (e : Tints z w) : p.Show w := by
  obtain ⟨u,h⟩ := s
  obtain ⟨v,rfl⟩ := e
  exact ⟨u*v, fun t => by rw [paint_mul,h]⟩

lemma Show.map [HaveOmega k] (s : p.Show z) (h : d.Hom d' f) :
    (p.map h).Show (cols h.omap z) := by
  obtain ⟨u,hu⟩ := s
  refine ⟨cuff f u, fun t => ?_⟩
  rw [← paint_map]
  simp only [Stencil.map,Ink.val_map]
  rw [← hu t]
  exact PiLp.ext fun _ => h.ores_omap ..

end Stencil
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
