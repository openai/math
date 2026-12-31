module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CartanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CartanOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic

/-!
# Differentiation rules

Partial derivatives through linear and bilinear operations in
finite dimensions. Applications to Weyl curvature and Killing
connection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

open scoped Extensions.Matrix

set_option autoImplicit false

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix

noncomputable section

open SmoothBranching.CEFE Lin

open Filter Topology

public section
open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.PolyFamily

section
variable {n : ℕ} {E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {f : V n → E} {g : V n → F} {z : V n}

lemma pd_lin {A : E → G} (ha : IsLinearMap ℝ A)
    (hf : DifferentiableAt ℝ f z) {i : Fin n} :
    pd i (fun y => A (f y)) z = A (pd i f z) :=
  pd_clm_comp ((ha.mk' _).toContinuousLinearMap) hf

lemma pd_bilin (B : E → F → G) (hb : IsBilinearMap ℝ B)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    {i : Fin n} :
    pd i (fun y => B (f y) (g y)) z =
      B (pd i f z) (g z) + B (f z) (pd i g z) :=
  pd_bilinear (LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp hb.toLinearMap)) hf hg

end

section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : V n}

lemma pd_diag (B : V n × V n → E) (hb : DifferentiableAt ℝ B (z, z))
    {i : Fin n} :
    pd i (fun y => B (y, y)) z =
      pd i (fun y => B (y, z)) z + pd i (fun y => B (z, y)) z := by
  have hd : DifferentiableAt ℝ (fun y => y) z := differentiableAt_id
  have hc : DifferentiableAt ℝ (fun _ => z) z := differentiableAt_const _
  rw [pd_fun_comp (g := B) (by exact hb) (hd.prodMk hd),
    pd_fun_comp (g := B) (by exact hb) (hd.prodMk hc),
    pd_fun_comp (g := B) (by exact hb) (hc.prodMk hd),
    pd_prodMk hd hd, pd_prodMk hd hc, pd_prodMk hc hd,
    pd_const, ← map_add, Prod.mk_add_mk, zero_add, add_zero]

lemma pd_on₂ [FiniteDimensional ℝ E] {w : V n → Two E} {a b : V n → V 4}
    (hw : DifferentiableAt ℝ w z) (ha : DifferentiableAt ℝ a z)
    (hb : DifferentiableAt ℝ b z) {i : Fin n} :
    pd i (fun y => on₂ (w y) (a y) (b y)) z =
      on₂ (pd i w z) (a z) (b z) +
      on₂ (w z) (pd i a z) (b z) +
      on₂ (w z) (a z) (pd i b z) := by
  calc
    _ = pd i (fun y => on₂ (w y) (a z) (b z)) z + pd i (fun y => on₂ (w z) (a y) (b y)) z := by
      apply pd_diag (fun y => on₂ (w y.1) (a y.2) (b y.2))
      poly_fam
      · exact hw.comp (f := Prod.fst) _ differentiableAt_fst
      · exact ha.comp (f := Prod.snd) _ differentiableAt_snd
      · exact hb.comp (f := Prod.snd) _ differentiableAt_snd
    _ = _ := by
      rw [pd_bilin (on₂ (w z)) (by poly_fam) ha hb, ← add_assoc,
        pd_lin (on₂₁ _ _) hw]

end

variable {u : V 4 → Raw} {z : V 4} {i : Fin 4}

namespace RawVac

variable (h : RawVac u z)
include h

lemma dI : DifferentiableAt ℝ (fun y => (u y).I) z := by
  poly_fam; exact h.diff

lemma dA : DifferentiableAt ℝ (fun y => (u y).A) z := by
  poly_fam; exact h.diff

lemma dAi (i : Fin 4) : DifferentiableAt ℝ (fun y => (u y).A i) z := by
  poly_fam; exact h.diff

lemma dr : DifferentiableAt ℝ (fun y => (u y).r) z := by
  poly_fam; exact h.diff

lemma dw : DifferentiableAt ℝ (weyl ∘ u) z := by
  poly_fam
  · exact h.diff
  · exact h.det

lemma dpw : DifferentiableAt ℝ (pweyl ∘ u) z := by
  poly_fam
  · exact h.diff
  · exact h.det

lemma eventual_det : ∀ᶠ y in 𝓝 z, (u y).cof.det ≠ 0 := by
  have : ContinuousAt (fun y => (u y).cof.det) z := by
    poly_fam
    exact h.diff.continuousAt
  exact this.eventually_ne h.det

lemma eventual_Ω (hx : (u z).I.Ω ≠ 0) : ∀ᶠ y in 𝓝 z, (u y).I.Ω ≠ 0 := by
  have : ContinuousAt (fun y => (u y).I.Ω) z := by
    poly_fam
    exact h.diff.continuousAt
  exact this.eventually_ne hx

end RawVac

lemma isWeyl_pd {w : V 4 → Two LorAlg} (dw : DifferentiableAt ℝ w z)
    (h : ∀ᶠ y in 𝓝 z, IsWeyl (w y)) :
    IsWeyl (pd i w z) := by
  change (fun y => hWedge e4 (w y)) =ᶠ[𝓝 z] 0 at h
  unfold IsWeyl
  rw [← pd_lin (plin% (hWedge e4)) dw, h.pd_eq, pd_zero]

namespace CartanAPI

variable [CartanAPI]

lemma isWeyl_bw (h : ∀ᶠ y in 𝓝 z, RawVac u y) : IsWeyl (bw u z i) := by
  have ew := h.mono (fun _ => isWeyl)
  exact (isWeyl_pd h.self_of_nhds.dw ew).add (ew.self_of_nhds.twist _)

lemma isWeyl_pweyl (h : RawVac u z) : IsWeyl (pweyl (u z)) :=
  (isWeyl h).smul _

lemma isWeyl_pbw (h : ∀ᶠ y in 𝓝 z, RawVac u y) : IsWeyl (pbw u z i) := by
  have ew := h.mono (fun _ => isWeyl_pweyl)
  exact (isWeyl_pd h.self_of_nhds.dpw ew).add (ew.self_of_nhds.infrot _)

lemma connPd_stab (h : RawVac u z) {v : V 4 → TAlg} (dv : DifferentiableAt ℝ v z)
    (stab : ∀ᶠ y in 𝓝 z, (v y).act (u y).I = 0) :
    (connPd (kconn ∘ u) i v z).act (u z).I = 0 := by
  rw [connPd, tAct₁_add, Function.comp_apply, kconn_act h, stab.self_of_nhds, tAct₂_zero, zero_add,
    ← pd_bilin TAlg.act (by poly_fam) dv h.dI]
  change (fun y => (v y).act (u y).I) =ᶠ[𝓝 z] 0 at stab
  rw [stab.pd_eq, pd_zero]

lemma pproj_curl (h : RawVac u z) (hx : (u z).I.Ω ≠ 0)
    {α : V 4 → Frm TAlg} (dα : DifferentiableAt ℝ α z)
    (stab : ∀ k, (α z k).act (u z).I = 0) (i j : Fin 4) :
    pproj (u z).I (connCurl (kconn ∘ u) i j α z) =
      connCurl (pkconn ∘ u) i j (fun y k => pproj (u y).I (α y k)) z := by
  have hd (k) : DifferentiableAt ℝ (fun y => α y k) z := by poly_fam; exact dα
  rw [connCurl, pproj₂_sub, pproj_conn h hx (hd j) (stab j), pproj_conn h hx (hd i) (stab i)]
  rfl

end CartanAPI
end -- public

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
