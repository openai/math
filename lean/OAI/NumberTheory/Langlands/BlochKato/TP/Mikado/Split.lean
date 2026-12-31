module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Optic

/-!
# Curling two rays together

Compatibility of tower homomorphisms under scan.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open Tower Function
open scoped ENNReal

variable {P : Point} {Ω : Type} {U : Ultrafilter Ω} {α : Ω → ℝ≥0∞} {μ : Ω → Cardinal.{0}}
  (T : Point.Transfer (fun _ => P) U α μ) (k : Ω → ℕ)
  {p : ℕ} {X Y Z : Tower P.R}

lemma scan_id : scanned T k (Hom.id X) = LinearMap.id := lin_id T

lemma scan_comp (g : Y ⟶t Z) (f : X ⟶t Y) :
    scanned T k (g.comp f) = scanned T k g ∘ₗ scanned T k f :=
  lin_comp T _ _

lemma scan_add (f g : X ⟶t Y) :
    scanned T k (f + g) = scanned T k f + scanned T k g :=
  lin_add T _ _

private lemma scan_sub (f g : X ⟶t Y) :
    scanned T k (f - g) = scanned T k f - scanned T k g := by
  rw [eq_sub_iff_add_eq, ← scan_add, sub_add_cancel]

lemma scan_pair (x : scan T k X) (y : scan T k Y) :
    ∃ z, scanned T k (fst X Y) z = x ∧ scanned T k (snd X Y) z = y := by
  obtain ⟨z, h⟩ := T.splitLinear.surjective (x, y)
  exact ⟨z, congrArg Prod.fst h, congrArg Prod.snd h⟩

lemma scan_incl (A : X.Sub) : Injective (scanned T k A.incl) := by
  unfold scanned
  rw [← LinearMap.ker_eq_bot, ← T.submodule_ker, ← T.submodule_bot]
  exact congrArg T.submodule (funext fun i => LinearMap.ker_eq_bot.mpr (A.incl_injective (k i)))

lemma scan_ker (f : X ⟶t Y) :
    (scanned T k f).ker = (scanned T k f.ker.incl).range := by
  unfold scanned
  rw [← T.submodule_ker, ← T.submodule_range]
  refine congrArg T.submodule (funext fun i => ?_)
  exact SetLike.ext fun x => f.ker_exact _ x

namespace Optic

open Thermal

variable {T k} [Fact p.Prime] (d : Optic p T k)
include d

private lemma scan_core (hx : X.Thin p) : Surjective (scanned T k (core X).incl) := by
  unfold scanned
  rw [← LinearMap.range_eq_top, ← LinearMap.range_eq_top.mpr (d.surjective hx),
      ← T.submodule_range, ← T.submodule_range]
  exact congrArg T.submodule (funext fun i => Submodule.range_subtype _)

/-- Any solution of a homogeneous equation after scan comes from a
tower map (out of some thin source) whose rationalization takes values in
the kernel. -/
private lemma hook (hx : X.Thin p) (hy : Y.Thin p)
    (f : X ⟶t Y) (x : scan T k X) (e : scanned T k f x = 0) :
    ∃ (W : Tower P.R) (i : W ⟶t X), W.Thin p ∧ x ∈ (scanned T k i).range ∧
      ∀ a, f.L p (i.L p a) = 0 := by
  let i := (core X).incl
  let g := f.comp i
  obtain ⟨x, rfl⟩ := d.scan_core hx x
  have ez : x ∈ (scanned T k g).ker := by
    rw [show g = f.comp i from rfl, scan_comp]
    exact e
  rw [scan_ker] at ez
  obtain ⟨x, rfl⟩ := ez
  refine ⟨g.ker.obj, i.comp g.ker.incl, ?_, ⟨x, ?_⟩, fun a => ?_⟩
  · exact (thin hx).ker hy.stone g (g.ker_budget (flat hx) hy.budget)
  · rw [scan_comp]; rfl
  · rw [Hom.comp_L, LinearMap.comp_apply, ← LinearMap.comp_apply (f.L p), ← Hom.comp_L]
    exact (g.L_ker_exact p).apply_apply_eq_zero a

/-- Pull a scan match back to a match from a thin tower. -/
lemma clasp (hx : X.Thin p) (hy : Y.Thin p) (hz : Z.Thin p)
    (f : X ⟶t Z) (g : Y ⟶t Z) (x : scan T k X) (y : scan T k Y)
    (e : scanned T k f x = scanned T k g y) :
    ∃ (W : Tower P.R) (i : W ⟶t X) (j : W ⟶t Y) (w : scan T k W),
      W.Thin p ∧ scanned T k i w = x ∧ scanned T k j w = y ∧
      ∀ a, f.L p (i.L p a) = g.L p (j.L p a) := by
  obtain ⟨z, rfl, rfl⟩ := scan_pair T k x y
  have h : scanned T k (f.comp (fst X Y) - g.comp (snd X Y)) z = 0 := by
    rw [scan_sub, scan_comp, scan_comp, LinearMap.sub_apply, sub_eq_zero]
    exact e
  obtain ⟨W, i, hw, ⟨w, rfl⟩, he⟩ := d.hook (hx.prod hy) hz _ _ h
  refine ⟨W, (fst X Y).comp i, (snd X Y).comp i, w, hw,
    by rw [scan_comp]; rfl,
    by rw [scan_comp]; rfl, fun a => ?_⟩
  specialize he a
  rw [Hom.sub_L, Hom.comp_L, Hom.comp_L, LinearMap.sub_apply, sub_eq_zero] at he
  rw [Hom.comp_L, Hom.comp_L]
  exact he

end Optic
end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
