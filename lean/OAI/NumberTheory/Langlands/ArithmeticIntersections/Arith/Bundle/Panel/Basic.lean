module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
public import OAI.NumberTheory.Langlands.RankedBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg

/-!
# Panels

Integral modifications of a bundle: just full-generic subobjects,
as a ranked lattice (using raw degree). E.g., a modification within a
scalar window is a panel above the panel of the window denominator.

Used for P8 §72.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith}

@[ext] structure Panel (A : R.Bundle) where
  sb : Sb A.obj
  full : A.fiber sb = ⊤

namespace Panel

variable {A : R.Bundle}

attribute [simp] full

instance : PartialOrder A.Panel := PartialOrder.lift sb (fun _ _ => Panel.ext)

@[simp] theorem sb_le_sb {x y : A.Panel} : x.sb ≤ y.sb ↔ x ≤ y := Iff.rfl

@[simp] theorem sb_inj {x y : A.Panel} : x.sb = y.sb ↔ x = y := ⟨Panel.ext, congrArg _⟩

instance : OrderTop A.Panel where
  top := ⟨⊤, by simp⟩
  le_top x := show x.sb ≤ ⊤ from le_top

instance : Inhabited A.Panel := ⟨⊤⟩

instance : Lattice A.Panel where
  sup x y := ⟨x.sb ⊔ y.sb, by simp⟩
  inf x y := ⟨x.sb ⊓ y.sb, by simp⟩
  le_sup_left x y := le_sup_left (a := x.sb)
  le_sup_right x y := le_sup_right (a := x.sb)
  inf_le_left x y := inf_le_left (a := x.sb)
  inf_le_right x y := inf_le_right (a := x.sb)
  sup_le x y z h k := sup_le (a := x.sb) h k
  le_inf x y z h k := le_inf (a := y.sb) h k

@[simp] theorem sb_top : (⊤ : A.Panel).sb = ⊤ := rfl

@[simp] theorem sb_sup (x y : A.Panel) : (x ⊔ y).sb = x.sb ⊔ y.sb := rfl

@[simp] theorem sb_inf (x y : A.Panel) : (x ⊓ y).sb = x.sb ⊓ y.sb := rfl

variable (x y : A.Panel)

/-- Subbundle corresponding to a panel. -/
@[implicit_reducible]
def bundle : R.Bundle :=
  A.sub x.sb (aid A.gen) (IsoA.refl _).hom_monic (by simp)

@[simp] theorem map_incl : x.bundle.map A x.sb.incl = aid _ := A.sub_map ..

def form : Form A.gen := x.bundle.form

private theorem hf : x.form ≤ A.form ∧ A.shadow x.form = x.sb := by
  have h := A.shadow_reframe x.bundle (IsoA.refl _) x.sb.incl (map_incl x)
  rw [Form.reframe_refl, Sb.range_incl] at h
  exact h

theorem form_le : x.form ≤ A.form := hf x |>.1

@[simp] theorem shadow_form : A.shadow x.form = x.sb := hf x |>.2

@[simp] theorem form_le_form : x.form ≤ y.form ↔ x ≤ y := by
  rw [← A.shadow_le_shadow x.form_le y.form_le, shadow_form, shadow_form, sb_le_sb]

def ofForm (L : Form A.gen) (h : L ≤ A.form) : A.Panel :=
  ⟨A.shadow L, A.fiber_shadow h⟩

@[simp] theorem sb_ofForm (L : Form A.gen) (h : L ≤ A.form) :
    (ofForm L h).sb = A.shadow L := rfl

@[simp] theorem form_ofForm (L : Form A.gen) (h : L ≤ A.form) :
    (ofForm L h).form = L :=
  le_antisymm ((A.shadow_le_shadow (form_le _) h).mp (by simp))
    ((A.shadow_le_shadow h (form_le _)).mp (by simp))

instance : Ranked A.Panel where
  rk x := R.deg x.sb.obj
  rk_strictMono := by
    intro x y h
    have h' : x.form < y.form := by
      rw [lt_iff_le_not_ge, form_le_form, form_le_form]
      exact ⟨h.le,h.not_ge⟩
    have h'' := Form.deg_strictMono h'
    unfold form at h''
    rw [deg_form, deg_form] at h''
    exact h''
  rk_sup_add_rk_inf x y := R.deg_sup_add_deg_inf x.sb y.sb

instance : MetricSpace A.Panel := Ranked.metricSpace _

instance : RankMetric A.Panel := inferInstanceAs (@RankMetric _ _ _ (Ranked.metricSpace _))

theorem rk_eq : rk x = R.deg x.sb.obj := rfl

@[simp] theorem deg_form : x.form.deg = rk x := by rw [form, Bundle.deg_form]; rfl

theorem rk_top : rk (⊤ : A.Panel) = A.deg := R.deg_top _

@[simp] theorem form_top : (⊤ : A.Panel).form = A.form := by
  have h := form_ofForm A.form le_rfl
  have e : ofForm A.form le_rfl = (⊤ : A.Panel) := sb_inj.mp (by simp)
  rwa [e] at h

/-- Throw in any subobject. -/
def adjoin (U : Sb A.obj) : A.Panel :=
  ⟨x.sb ⊔ U, by simp⟩

@[simp] theorem sb_adjoin (U : Sb A.obj) : (x.adjoin U).sb = x.sb ⊔ U := rfl

theorem le_adjoin (U : Sb A.obj) : x ≤ x.adjoin U := sb_le_sb.mp le_sup_left

@[simp] theorem adjoin_sb : x.adjoin y.sb = x ⊔ y := rfl

/-- Pull a panel back along any morphism. -/
def pre {B : R.Bundle} (f : Mor B.obj A.obj) : B.Panel :=
  ⟨f.pull x.sb, by rw [B.fiber_pull A, full, Mor.pull_top]⟩

@[simp] theorem sb_pre {B : R.Bundle} (f : Mor B.obj A.obj) :
    (x.pre f).sb = f.pull x.sb := rfl

end Panel
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
