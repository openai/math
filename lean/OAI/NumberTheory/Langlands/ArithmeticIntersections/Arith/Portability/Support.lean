module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Component.FormLattice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Patch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.OrdinaryLub
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormLip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMoveDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
public import OAI.NumberTheory.Langlands.RankedLimit

/-! # Closed support of a local modification -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability

open Filter Set
open scoped Ac

open scoped RankMetric

variable {R : Arith} {Q : R.Bundle} {v : R.Place}

theorem finite_near {P : R.G} {X Y : Form P} (h : v.Near X Y) : edist Y X < ⊤ := by
  obtain ⟨a,_,ha,_⟩ := h
  exact Form.edist_lt_of_common_lower
    ((Form.shift_mono v le_rfl (min_le_left a 0)).trans ha)
    (by simpa using Form.shift_mono v (le_refl X) (min_le_right a 0))

def inChart (z : v.Lat Q) : Q.Chart := ⟨z.form, finite_near z.near⟩

theorem inChart_zero : inChart (0 : v.Lat Q) = Q.form.base := rfl

theorem inChart_inf (z w : v.Lat Q) : inChart (z ⊓ w) = inChart z ⊓ inChart w :=
  Form.Component.ext ((z.isGLB_form w).unique ((inChart z).isGLB_val_inf (inChart w)))

theorem inChart_sup (z w : v.Lat Q) : inChart (z ⊔ w) = inChart z ⊔ inChart w :=
  Form.Component.ext ((z.isLUB_form w).unique ((inChart z).isLUB_val_sup (inChart w)))

def Supported (v : R.Place) (x : Q.Chart) : Prop :=
  x ∈ closure (range (inChart (v := v)))

theorem supported_base (Q : R.Bundle) (v : R.Place) :
    Supported v Q.form.base :=
  subset_closure (mem_range_self (f := inChart) (0 : v.Lat Q))

variable {x y : Q.Chart}

/-- Extend from actual local lattices. -/
theorem Supported.ind₂ {p : Q.Chart → Q.Chart → Prop}
    (h : IsClosed {z : Q.Chart × Q.Chart | p z.1 z.2})
    (lat : ∀ a b : v.Lat Q, p (inChart a) (inChart b))
    (hx : Supported v x) (hy : Supported v y) : p x y := by
  let s := range (inChart (Q := Q) (v := v))
  have hxy : (x,y) ∈ closure (s ×ˢ s) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  refine closure_minimal ?_ h hxy
  rintro ⟨_,_⟩ ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
  exact lat a b

theorem Supported.inf (hx : Supported v x) (hy : Supported v y) :
    Supported v (x ⊓ y) :=
  Supported.ind₂ (p := fun a b ↦ Supported v (a ⊓ b))
    (isClosed_closure.preimage (continuous_fst.inf continuous_snd))
    (fun a b ↦ subset_closure ⟨a ⊓ b, inChart_inf a b⟩) hx hy

theorem Supported.sup (hx : Supported v x) (hy : Supported v y) :
    Supported v (x ⊔ y) :=
  Supported.ind₂ (p := fun a b ↦ Supported v (a ⊔ b))
    (isClosed_closure.preimage (continuous_fst.sup continuous_snd))
    (fun a b ↦ subset_closure ⟨a ⊔ b, inChart_sup a b⟩) hx hy


def move (w : R.Place) (t : ℝ) (x : Q.Chart) : Q.Chart :=
  ⟨x.val.shift w t, (edist_triangle _ x.val _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨finite_near (.shiftRight ..), x.finite⟩)⟩

theorem continuous_move (w : R.Place) (t : ℝ) : Continuous (move (Q := Q) w t) := by
  have hl := Form.lipschitz_of_mono (fun X : Form Q.gen ↦ X.shift w t) 1
    (fun _ _ h ↦ Form.shift_mono w h le_rfl) (by simp)
  exact (@LipschitzWith.continuous _ _ _ _ _ _ fun x y ↦ hl x.val y.val)

variable {w : R.Place}

/-- Lattice CRT, even for limits of local modifications. -/
theorem move_lub (hx : Supported v x) (hy : Supported v y)
    (hc : v.Coprime w) (h : x ≤ y) {a b : ℝ} (hab : a ≤ b) :
    IsLUB {x.val.shift w b, y.val.shift w a} (y.val.shift w b) := by
  have crt : move w b y ≤ move w b x ⊔ move w a y := by
    refine Supported.ind₂ (p := fun x y ↦ move w b y ≤ move w b x ⊔ move w a y)
      (isClosed_le ((continuous_move w b).comp continuous_snd)
        (((continuous_move w b).comp continuous_fst).sup
          ((continuous_move w a).comp continuous_snd)))
      (fun X Y ↦ hc.le_of_shift ?_ ?_) hx hy
    · obtain ⟨t,_,ht,_⟩ := Y.near_pair X
      refine ⟨t, ?_⟩
      change ((Y.form.shift w b).shift v t) ≤ _
      rw [Form.shift_comm]
      exact (Form.shift_mono w ht le_rfl).trans (show move w b (inChart X) ≤ _ ⊔ move w a (inChart Y) from le_sup_left)
    · refine ⟨a-b, ?_⟩
      change ((Y.form.shift w b).shift w _) ≤ _
      rw [Form.shift_shift, add_sub_cancel]
      exact (show move w a (inChart Y) ≤ move w b (inChart X) ⊔ _ from le_sup_right)
  have e : move w b y = move w b x ⊔ move w a y :=
    crt.antisymm (sup_le (Form.shift_mono w h le_rfl) (Form.shift_mono w le_rfl hab))
  change IsLUB _ (move w b y).val
  rw [e]
  exact Form.Component.isLUB_val_sup (move w b x) (move w a y)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability
