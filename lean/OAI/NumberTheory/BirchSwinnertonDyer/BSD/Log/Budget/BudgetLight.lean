module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.LogDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic

/-!
# Light budgets

A budget is light when its scale is polynomial in the relative parameter.
For such budgets the change and tameness conditions simplify: there is no
scale efficiency requirement, so this is equivalent to using a basic budget
at scale 1 and the same (up to a bounded additive change) size parameter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget

open BSD.Bound

variable {ι κ ν : Type}

/-- Budget comparison respecting linear bounds at the size parameter. -/
structure LinLe (b c : Budget ι) : Prop where
  le : b.Le c
  lin : Lin c.u b.u

/-- Scale itself polynomial in relative parameter. -/
def Light (b : Budget ι) : Prop :=
  Poly b.v (fun i => scale (b.T i))

variable {b c d : Budget ι} {f : ι → ℝ}

theorem LinLe.refl (b : Budget ι) : b.LinLe b :=
  ⟨.refl _, .refl _⟩

theorem LinLe.rfl : b.LinLe b := .refl _

theorem LinLe.trans (h : b.LinLe c) (h' : c.LinLe d) : b.LinLe d :=
  ⟨h.le.trans h'.le, h'.lin.trans h.lin⟩

theorem LinLe.comp (h : b.LinLe c) (r : κ → ι) : (b.comp r).LinLe (c.comp r) :=
  ⟨h.le.comp r, h.lin.comp r⟩

theorem LinLe.then {c : Budget κ} {d : Budget ν} {r : κ → ι} {s : ν → κ}
    (h : (b.comp r).LinLe c) (h' : (c.comp s).LinLe d) :
    (b.comp (fun k => r (s k))).LinLe d :=
  (h.comp s).trans h'

private theorem lin_fin [Finite ι] (u v : ι → ℝ) : Lin u v := by
  obtain ⟨C, h⟩ := (Set.finite_range (fun i => |v i|)).bddAbove
  exact (Lin.const u C).of_le' fun i => h (Set.mem_range_self i)

theorem linLe_finite [Finite ι] (b c : Budget ι) : b.LinLe c :=
  ⟨⟨(lin_fin _ _).poly, (lin_fin _ _).poly, (lin_fin _ _).poly⟩, lin_fin _ _⟩

theorem light_finite [Finite ι] (b : Budget ι) : b.Light :=
  (lin_fin _ _).poly

theorem Light.scale_poly (h : b.Light) : Poly b.v (fun i => scale (b.T i)) := h

theorem Light.u_poly (h : b.Light) : Poly b.v b.u :=
  h.scale_poly.mul ((Poly.const _ 1).add (Poly.refl _).abs)

theorem light_iff : b.Light ↔ Poly b.v b.u :=
  ⟨Light.u_poly, fun h => h.trans b.scale_lin.poly⟩

theorem Light.poly_iff (h : b.Light) : Poly b.v f ↔ Poly b.u f :=
  ⟨b.v_lin.poly.trans, h.u_poly.trans⟩

theorem Light.scaledModerate_iff (h : b.Light) :
    ScaledModerate b.v b.T f ↔ Moderate b.u f := by
  refine ⟨b.moderate, fun hf => Moderate.scaled ?_ _⟩
  exact h.u_poly.trans hf

theorem Light.comp (h : b.Light) (r : κ → ι) : (b.comp r).Light :=
  h.scale_poly.comp r

theorem Light.mono (h : b.Light) (h' : b.Le c) : c.Light := by
  refine (h'.scaleRatio'.mul (h'.rel.trans h.scale_poly)).congr fun i => ?_
  rw [div_mul_cancel₀ _ (scale_pos _).ne']

theorem Light.reindex (h : b.Light) {r : κ → ι} {c : Budget κ}
    (h' : (b.comp r).Le c) : c.Light :=
  (h.comp r).mono h'

private theorem le_of_light (h : c.Light) (hf : Poly c.v b.u) : b.Le c := by
  refine ⟨hf.trans b.v_lin.poly, (hf.trans b.scale_lin.poly).of_le' ?_, h.scale_poly.of_le' ?_⟩
  all_goals
    intro i
    rw [abs_of_pos (div_pos (scale_pos _) (scale_pos _))]
    exact div_le_self (scale_pos _).le (one_le_scale _)

theorem Light.le_iff (h : c.Light) : b.Le c ↔ Poly c.u b.u :=
  ⟨Le.size, fun hu => le_of_light h (h.poly_iff.mpr hu)⟩

theorem Light.linLe_iff (h : c.Light) : b.LinLe c ↔ Lin c.u b.u :=
  ⟨LinLe.lin, fun hu => ⟨h.le_iff.mpr hu.poly, hu⟩⟩

@[simp] theorem light_basic (w : ι → ℝ) : (basic w).Light :=
  Poly.const w (scale 0)

theorem linLe_basic_u (b : Budget ι) : b.LinLe (basic b.u) :=
  (light_basic _).linLe_iff.mpr (basic b.u).v_lin

theorem Light.basic_linLe (h : b.Light) : (basic b.u).LinLe b := by
  apply h.linLe_iff.mpr
  exact ((Lin.const _ 1).add (Lin.refl b.u).abs).congr fun _ => (basic_u _ _).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget
