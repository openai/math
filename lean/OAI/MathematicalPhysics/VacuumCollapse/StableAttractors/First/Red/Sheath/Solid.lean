module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymIter -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# Isotropic symbols on punctured space

For fields (especially packed gas in GasPack) with natural derivative
cost the reciprocal radius; both regularity and estimates given by a
uniform-local Sobolev norm (DSS).

Over an arbitrary gauge the symbol condition `Solid` is sandwiched
between two DSS estimates (with Sobolev embedding range). The middle
link is an equivalence with uniform jet bounds:

* `solid_of_jet`, `Solid.jetDom`, `solid_of_ub`, `Solid.ubDom`:
  given size s, allow an unspecified factor bounded for the gauge.
* `Solid.jet`, `Solid.ub` for ordinary estimates: just a
  standard multiplicative constant.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Sheath

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance

variable {d : ℕ} {s : ℋ ℝ}

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {f : ℋ (X d → F)} {g : Gauge}

/-- Joint symbol bound on punctured space at the natural cost. -/
@[expose] def Solid (g : Gauge) (n : ℕ∞) (f : ℋ (X d → F)) (s : ℋ ℝ) : Prop :=
  ∀ x : ℋ (X d), Ev (x ≠ 0) → g.Sym n f x (fun _ => (len x)⁻¹) s

variable {n : ℕ}

theorem solid_of_jet (h : Ev (DSS.JetBd n f s)) :
    Solid g n f s := /-impl-/ by
  intro x hx
  refine .of_iter_iso ?_ ?_
  · intro m hm
    evt [h, hx]
    exact (h.reg x hx).lower hm
  intro m le
  refine .of_le ?_
  evt [h, hx]
  apply le_trans _ (le_abs_self _)
  rw [inv_pow, ← div_eq_mul_inv]
  exact (le_div_iff₀' (pow_pos (len_pos.mpr hx) _)).mpr
    (h.bound _ x (by exact_mod_cast le) hx)

theorem Solid.jetDom (h : Solid g n f s) :
    ∃ K : ℋ ℝ, g.Dom K s ∧ Ev (DSS.JetBd n f K) := /-impl-/ by
  have reg : Ev (COn n f {0}ᶜ) := Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx =>
    (h x hx).uc n le_rfl
  obtain ⟨b, hb, e⟩ := Gauge.Dom.uniform (G := g)
    (x := fun z : ℕ × X d => len z.2 ^ z.1 * ‖iteratedFDeriv ℝ z.1 f z.2‖)
    (a := fun _ => s)
    (p := fun z => z.1 ≤ n ∧ z.2 ≠ 0) (fun z hz => by
      obtain ⟨m, hm, he⟩ := Ev.exists_mem_const (Set.finite_Iic n) (hz.mono And.left)
      refine Gauge.Dom.congr (x := len z.2 ^ m * ‖iteratedFDeriv ℝ m f z.2‖) ?_
        (he.mono fun e' => by rw [e'])
      dominance only [(h z.2 (hz.mono And.right)).iter_iso m (Nat.cast_le.mpr hm)])
  refine ⟨b * |s|, by dominance only [hb], ?_⟩
  evt [reg, e]
  exact ⟨mul_nonneg (zero_le_one.trans e.1) (abs_nonneg _), reg, fun m x hm hx =>
    (le_abs_self _).trans (e.2 (m, x) ⟨hm, hx⟩)⟩

theorem Solid.jet (h : Solid ordinary n f s) (hs : Ev (0 ≤ s)) :
    ∃ C : ℝ, 0 < C ∧ Ev (DSS.JetBd n f (C*s)) := /-impl-/ by
  obtain ⟨K, ⟨b, hb⟩, hK⟩ := h.jetDom
  refine ⟨max b 1, by positivity, ?_⟩
  evt [hK, hb, hs]
  rw [abs_of_nonneg hs] at hb
  have ge := ((le_abs_self _).trans hb).trans (mul_le_mul_of_nonneg_right (le_max_left _ 1) hs)
  exact ⟨hK.nonneg.trans ge, hK.reg, fun m x hm hx => (hK.bound m x hm hx).trans ge⟩

variable [FiniteDimensional ℝ F]

theorem solid_of_ub {a : ℝ} (ha : (d : ℝ)/2 + n < a) (h : Ev (DSS.Ub a f s)) :
    Solid g n f s := /-impl-/ by
  obtain ⟨C, _, l⟩ := DSS.ub_embed d F a n ha
  intro x hx
  exact (solid_of_jet (h.mono fun u => l u) x hx).mono (by dominance only)

theorem Solid.ubDom (h : Solid g n f s) :
    ∃ K : ℋ ℝ, g.Dom K s ∧ Ev (DSS.Ub n f K) := /-impl-/ by
  obtain ⟨A, _, l⟩ := DSS.ub_of_jetBd d F n
  obtain ⟨K, bd, hK⟩ := h.jetDom
  exact ⟨A*K, by dominance only [bd], hK.mono fun u => l u⟩

theorem Solid.ub (h : Solid ordinary n f s) (hs : Ev (0 ≤ s)) :
    ∃ C : ℝ, 0 < C ∧ Ev (DSS.Ub n f (C*s)) := /-impl-/ by
  obtain ⟨A, ha, l⟩ := DSS.ub_of_jetBd d F n
  obtain ⟨C, hc, hC⟩ := h.jet hs
  refine ⟨_, mul_pos ha hc, ?_⟩
  evt [hC]
  rw [mul_assoc]
  exact l hC

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Sheath
