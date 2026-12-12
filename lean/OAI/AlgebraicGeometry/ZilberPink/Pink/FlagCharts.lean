module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.HolomorphicLie
public import OAI.AlgebraicGeometry.ZilberPink.Pink.FlagStabilizer

/-!
# Complex flag chart around a Hodge filtration
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology Analytic QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant

open scoped RealApproximation Matrix.Norms.Operator Satin Plot

namespace Hodge

variable {G : QGrp}

structure FlagChart (h : Hodge G) where
  eye : G → h.night
  hol : HolAt eye 1
  left : ∀ᶠ p in 𝓝 0, eye (G.ex p.val) = p
  right : ∀ᶠ g in 𝓝 1, Align ((G.ex (eye g).val)⁻¹ * g) h h
  unique : ∀ᶠ z : G × G in 𝓝 (1,1), Align (z.1⁻¹ * z.2) h h → eye z.1 = eye z.2

lemma FlagChart.eye_one {h : Hodge G} (w : FlagChart h) : w.eye 1 = 0 := by
  rw [← G.ex_zero]
  exact w.left.self_of_nhds

lemma window (h : Hodge G) : Nonempty (FlagChart h) := by
  obtain ⟨s,i,ai,e⟩ := ProductInversion.complex h.horizon
  let j (g) : h.night := ⟨(s.cut g).1,(s.parts g).1⟩
  let f (g : G) := G.ex (j g).val
  have r : ∀ᶠ g in 𝓝 1, Align ((f g)⁻¹ * g) h h := by
    filter_upwards [s.right] with g hg
    specialize hg trivial
    rw [stitch_one] at hg
    rw [← mem_dawn, inv_mul_eq_iff_eq_mul.mpr hg.symm]
    exact h.ex_dawn (s.parts g).2
  refine ⟨j,?_,?_,r,?_⟩
  · have : HolAt s.cut 1 := by
      have := FiniteDimensional.complete ℂ G.LiePair
      rw [e]
      have hi := holAt_of_analyticAt ai
      exact (show HolAt i (G.mat 1) from hi).comp
        (QGrp.regAt_mat.mp (regAt_id (x := (1 : G))))
    exact regAt_subtype.mpr this.fst
  · have t : Tendsto (fun p : h.night => (p.val,(0 : G.lie))) (𝓝 0) (𝓝 0) :=
      (continuous_subtype_val.prodMk continuous_const).tendsto _
    filter_upwards [t.eventually s.left] with p hp
    specialize hp ⟨p.property,zero_mem _⟩
    rw [stitch_one] at hp
    simp only [ex_zero,mul_one] at hp
    exact Subtype.ext (congrArg Prod.fst hp)
  · -- Write z₂ = f(z₁)·d, d ∈ dawn.
    let F := 𝓝 ((1 : G),(1 : G))
    have t : Tendsto Prod.fst F (𝓝 1) := continuous_fst.tendsto _
    have u : Tendsto (fun z => (j z.1).val) F (𝓝 0) :=
      (continuous_fst.tendsto 0).comp (s.tendsto.comp t)
    let d (z : G × G) := (f z.1)⁻¹ * z.2
    have td : Tendsto d F (𝓝 1) := by
      have b := (G.tendsto_ex.comp u).inv.mul (show Tendsto Prod.snd F (𝓝 1) from continuous_snd.tendsto _)
      rw [inv_one,one_mul] at b
      exact b
    let pair (z : G × G) := ((j z.1).val, G.ln (d z))
    have tp : Tendsto pair F (𝓝 0) := u.prodMk_nhds (G.tendsto_ln.comp td)
    filter_upwards [tp.eventually s.left, t.eventually r, td.eventually G.ex_ln,
      td.eventually h.steam_dawn.ln] with z hp hr ed md hz
    have k := hr.mul hz
    rw [mul_assoc,mul_inv_cancel_left] at k
    specialize hp ⟨(j _).property,md.mp ((h.mem_dawn _).mpr k)⟩
    have v : stitch 1 (pair z) = z.2 := by
      rw [stitch_one]
      change f z.1 * G.ex (G.ln (d z)) = _
      rw [ed]
      exact mul_inv_cancel_left _ _
    rw [v] at hp
    exact Subtype.ext (congrArg Prod.fst hp).symm
