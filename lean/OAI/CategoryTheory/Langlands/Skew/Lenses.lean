module

public import OAI.CategoryTheory.Langlands.Skew.Glance.Images
public import OAI.CategoryTheory.Langlands.Skew.Window
import OAI.NumberTheory.Langlands.Transverse.Average

/-!
# Transverse theorem for formal bundles in the general model

See also Localize.lean for existence. Follows `OAI.NumberTheory.Langlands.Transverse.Formal`
(central case); as there, one must correct the ordinary-rank claim
for cuts of nonconstant evaluated rank. Here `Lenses` gives conclusions
on generic cuts for any choice of localization (and on all window cuts).
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open NumberTheory.Langlands

open MeasureTheory Depths
open scoped Ac NNReal

set_option autoImplicit false

open Transverse

variable {M : Model} {X : Bundle M} {r : ℝ} {m : ℕ}

namespace Glance
variable (G : Glance M)

theorem sizes_of_generic_ribbons
    (J : {a : ℝ // 0 < a} → G.cat) (h : ∀ a, len G.cat (J a) = a)
    (tensor : ∀ a b, Nonempty (IsoA (J a ⊗ₒ J b) (J ⟨a * b, mul_pos a.2 b.2⟩))) :
    Sizes M := by
  intro a ha
  let i := J ⟨a, ha⟩
  have w : len G.cat i = a := h _
  obtain ⟨f⟩ := tensor ⟨a, ha⟩ ⟨a, ha⟩
  have v : len G.cat (i ⊗ₒ i) = a*a := ((len G.cat).iso f).trans (h _)
  exact ⟨G.rep i, size_constant ((G.behavior.bulk_eq _).symm.trans w)
    ((G.behavior.bulk_eq _).symm.trans v)⟩

theorem constant {Y : G.cat} {u : ℝ} (h : ∀ e, G.ev e Y = u) :
    len G.cat Y = u := by
  rw [← G.mean, funext h, integral_const, probReal_univ, one_smul]

end Glance

structure Lenses (p : Splinter X m) (r : ℝ) : Prop extends Clear p r where
  size_X (e : M.w.Ω) : size e X = r
  pos : 0 < r
  slices : 0 < m
  generic (G : Glance M) (e : M.w.Ω) (I : Finset (Fin m)) (U : Sb (G.F X)) :
    Sharp I r ((G.ev e).sb U) ((G.ev e).sb (p.image G.tensorFunctor I U))

theorem transverse [QLinear M.C] (sizes : Sizes M)
    (hr : 0 < r) (hx : ∀ e, size e X = r) (hm : 0 < m) :
    ∃ p : Splinter X m, Lenses p r := by
  obtain ⟨N, hn⟩ := sizes _ (charge_pos hr hm)
  refine ⟨plan X N m, clear_plan hr hx hm hn, hx, hr, hm, fun G e I U => ?_⟩
  rw [← hx e]
  exact (plan_generic G.tensorFunctor ⟨G.ev_unit e, G.ev_tensor e⟩ hm
    (show 0 < size e X by rw [hx]; exact hr)
    (show size e N = charge m (size e X) by rw [hx, hn])).2.2 I U

namespace Lenses
variable {p : Splinter X m} (h : Lenses p r) (G : Glance M)
include h

theorem ordinary_sizes :
    len G.cat (G.F X) = r ∧ len G.cat (G.F p.C) = 1 ∧ len G.cat (G.F p.S) = r / m :=
  ⟨G.constant h.size_X, G.constant h.aux, G.constant h.slice⟩

theorem ordinary (I : Finset (Fin m)) (U : Sb (G.F X)) :
    let k := fun e => min ((G.ev e).sb U / r) (I.card / m)
    let α := (len G.cat).sb U / r
    Integrable k M.w.μ ∧
    (∫ e, k e ∂M.w.μ) ≤ min α (I.card/m) ∧
    (∫ e, k e ∂M.w.μ) - (len G.cat).sb (p.image G.tensorFunctor I U) / r ∈
      Set.Icc 0 (Real.sqrt (α * (1 - α) / m) / 2) := by
  unfold Length.sb
  rw [← G.mean, ← G.mean]
  refine Sharp.average _ h.slices (G.continuous _) (G.continuous _) (fun e => ?_)
    (fun e => h.generic G e I U)
  exact ⟨div_nonneg ((G.ev e).sb_nonneg _) h.pos.le,
    (div_le_one h.pos).mpr (((G.ev e).sb_le U).trans_eq (h.size_X e))⟩

theorem original (I : Finset (Fin m)) (U : Sb (G.F X)) {a : ℝ}
    (hu : ∀ e, (G.ev e).sb U = a) :
    Sharp I r ((len G.cat).sb U) ((len G.cat).sb (p.image G.tensorFunctor I U)) := by
  have e : (len G.cat).sb U = a := G.constant hu
  rw [e]
  simpa only [Sharp, hu, e, integral_const, probReal_univ, one_smul] using (h.ordinary G I U).2.2

end Lenses
end OAI.CategoryTheory.Langlands.Skew
