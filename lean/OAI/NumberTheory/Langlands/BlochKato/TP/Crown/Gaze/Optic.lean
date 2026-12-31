module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Gaze
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.UltraAdd
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Kernel of observation and measured module

After completion:
* define the observed module by killing the classes invisible at **all
  standard depths**.
* its length is exactly the total observed length by compactness.
* reading to depth varying cofinally gives the same measured module, in
  the regime of finite observed length.
* wire maps of matching weight become isos.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Gaze

open Filter
open scoped ENNReal NNReal Topology

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  (g : Gaze E X) {I : Type} {u : Ultrafilter I} {κ}
  (T : Point.Transfer (fun _ ↦ E) u (fun _ ↦ 1) κ)

/-- The invisible submodule at all standard depths together. -/
def blur : Submodule T.target.R (T.Obj fun _ ↦ X) :=
  ⨅ d, T.submodule fun _ ↦ g.ker d

/-- Completion seen through all readings together. -/
abbrev Sight := (T.Obj fun _ ↦ X) ⧸ g.blur T

/-- Measurement. -/
def see : T.Obj (fun _ ↦ X) →ₗ[T.target.R] g.Sight T :=
  Submodule.mkQ _

private theorem cost_limit (D : I → ℝ≥0) :
    Tendsto (fun i ↦ g.cost (D i)) u
      (𝓝 (T.target.h Set.univ ((T.submodule fun i ↦ g.ker (D i)) :
        Set (T.Obj fun _ ↦ X)))) := by
  simpa only [one_mul, T.set_univ, cost, T.coe_submodule] using T.tendsto_h (X := fun _ ↦ X)
    (A := fun _ ↦ Set.univ) (B := fun i ↦ (g.ker (D i) : Set X))
    (.of_forall fun _ ↦ Point.stable_univ)
    (.of_forall fun _ ↦ E.stable_submodule _)

variable (h : ∀ᶠ i in u, Cardinal.mk X ≤ κ i)
include h

private theorem compact_sub (K : I → Submodule E.R X) :
    T.target.Compact (T.submodule K : Set (T.Obj fun _ ↦ X)) := by
  have H := T.submodule_ker (fun i ↦ (K i).mkQ)
  simp_rw [Submodule.ker_mkQ] at H
  rw [H]
  exact (T.stone _ h).ker (T.stone _
    (h.mono fun i hi ↦
      (Cardinal.mk_le_of_surjective (K i).mkQ_surjective).trans hi)) _

theorem compact_blur : T.target.Compact (g.blur T : Set (T.Obj fun _ ↦ X)) :=
  (T.stone _ h).iInf fun _ ↦ compact_sub T h _

theorem stone : T.target.Stone (g.Sight T) :=
  (T.stone _ h).module_quotient (g.compact_blur T h)

theorem length : T.target.length (g.Sight T) = g.mass := by
  unfold Sight
  rw [T.target.length_quotient, blur, Submodule.coe_iInf, mass]
  rw [(T.stone _ h).h_iInter ?_ (fun _ ↦ compact_sub T h _)]
  · exact iSup_congr fun d ↦ tendsto_nhds_unique (g.cost_limit T (fun _ ↦ d)) tendsto_const_nhds
  · intro d e
    refine ⟨max d e, ?_, ?_⟩
    · exact T.submodule_mono (.of_forall fun _ ↦ g.anti (le_max_left d e))
    · exact T.submodule_mono (.of_forall fun _ ↦ g.anti (le_max_right d e))

omit h

private theorem iso {Y : Type} [AddCommGroup Y] [Module E.R Y]
    (x : E.Stone X) (y : E.Stone Y) {w : ℝ≥0∞} (hw : w ≠ ⊤)
    (hx : E.length X = w) (hy : E.length Y = w)
    (f : X →ₗ[E.R] Y) (hr : E.length f.range = w) :
    Function.Bijective f := by
  constructor
  · rw [← LinearMap.ker_eq_bot]
    symm
    refine x.eq_of_length_le E.compact_zero (by rw [E.length_bot]; simp) bot_le ?_
    rw [E.length_bot, ← ENNReal.add_le_add_iff_left (hr ▸ hw : E.length f.range ≠ ⊤),
      add_zero, E.length_range_add_length_ker, hx, hr]
  · rw [← LinearMap.range_eq_top]
    refine y.eq_of_length_le (x.linear_range f) (hr ▸ hw) le_top ?_
    rw [E.length_top, hy, hr]

include h

theorem diag {D : I → ℝ≥0} (hD : Tendsto D u atTop) (hm : g.mass ≠ ⊤) :
    (T.submodule fun i ↦ g.ker (D i)) = g.blur T := by
  let K := T.submodule fun i ↦ g.ker (D i)
  have le : K ≤ g.blur T :=
    le_iInf fun d ↦ T.submodule_mono
      ((hD.eventually (eventually_ge_atTop d)).mono fun _ hd ↦ g.anti hd)
  let f := K.mapQ (g.blur T) LinearMap.id le
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨a, rfl⟩ := (g.blur T).mkQ_surjective x
    exact ⟨K.mkQ a, rfl⟩
  have eq : T.target.length ((T.Obj fun _ ↦ X) ⧸ K) = g.mass :=
    (T.target.length_quotient K).trans
      (tendsto_nhds_unique (g.cost_limit T D) (g.tendsto.comp hD))
  have bij := iso ((T.stone _ h).module_quotient (compact_sub T h _))
    (g.stone T h) hm eq (g.length T h) f (by
      rw [LinearMap.range_eq_top.mpr surj, T.target.length_top]
      exact g.length T h)
  refine le_antisymm le fun a ha ↦ (Submodule.Quotient.mk_eq_zero K).mp (bij.1 ?_)
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ha

theorem diag_iso {D : I → ℝ≥0} (hD : Tendsto D u atTop) (hm : g.mass ≠ ⊤)
    {Y : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module E.R (Y i)]
    (f : ∀ i, X →ₗ[E.R] Y i) (hf : ∀ i, (f i).ker = g.ker (D i))
    (onto : ∀ i, Function.Surjective (f i)) :
    ∃ e : g.Sight T ≃ₗ[T.target.R] T.Obj Y,
      ∀ x, e (g.see T x) = T.lin f x := by
  have heq : (T.lin f).ker = g.blur T := by
    rw [← T.submodule_ker]
    simp_rw [hf]
    exact g.diag T h hD hm
  have surj : Function.Surjective (T.lin f) := by
    rw [← LinearMap.range_eq_top, ← T.submodule_range]
    simp_rw [LinearMap.range_eq_top.mpr (onto _)]
    exact T.submodule_top
  exact ⟨(Submodule.quotEquivOfEq _ _ heq.symm).trans
    ((T.lin f).quotKerEquivOfSurjective surj), fun _ ↦ rfl⟩

omit h

variable {L : Type} [AddCommGroup L] [Module E.R L]

theorem pull_blur (f : L →ₗ[E.R] X) :
    (g.pull f).blur T = (g.blur T).comap (T.lin fun _ ↦ f) := by
  rw [blur, blur, Submodule.comap_iInf]
  exact iInf_congr fun d ↦ T.submodule_comap ..

include h

theorem wire_iso (hm : g.mass ≠ ⊤) {f : L →ₗ[E.R] X} (hf : g.Wire f)
    (spent : g.mass ≤ E.length L) (hl : ∀ᶠ i in u, Cardinal.mk L ≤ κ i) :
    Function.Bijective (g.see T ∘ₗ T.lin fun _ ↦ f) := by
  let r := g.see T ∘ₗ T.lin fun _ ↦ f
  have mid := le_antisymm hf.le spent
  have amt : (g.pull f).mass = g.mass :=
    le_antisymm (g.pull_mass_le f) (spent.trans hf)
  have k : r.ker = (g.pull f).blur T := by
    unfold r
    rw [LinearMap.ker_comp, see, Submodule.ker_mkQ]
    exact (g.pull_blur T _).symm
  have full : T.target.length r.range = g.mass := by
    rw [T.target.length_range, k, ← T.target.length_quotient]
    exact ((g.pull f).length T hl).trans amt
  have src : T.target.length (T.Obj fun _ ↦ L) = g.mass :=
    Eq.trans (tendsto_nhds_unique (T.tendsto_length _) (by simp)) mid
  exact iso (T.stone _ hl) (g.stone T h) hm src (g.length T h) r full

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Gaze
