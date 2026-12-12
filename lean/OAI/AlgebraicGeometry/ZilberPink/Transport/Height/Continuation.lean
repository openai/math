module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Height.Descent
public import OAI.NumberTheory.Transcendence.Shared.QbarEmbedding

/-!
Single endpoint height/arch continuation interface.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Port

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped TensorProduct

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
  {p : Port P} {d : ℕ+} {G : Type} [Group G] {F : Torsor P.A G}

open HodgeBounds.PuiseuxBounds HahnSeries HodgeBounds.CompositeHeights VolumeComparison
open scoped unitInterval

variable (E) [FiniteDimensional ℚ E]

abbrev inclusion := qbarEmbeddingEquiv E (algebraMap E ℂ)

variable {E}

omit [FiniteDimensional ℚ E] in
lemma map_hub {R S : Type} [CommRing R] [CommRing S] (ι : E →+* R) (j : R →+* S) :
    j.comp (p.hub d ι) = p.hub d (j.comp ι) := by
  apply ext_B
  · simp [hub,pt_k]
  · simp [hub,pt_s]
  · simp [hub,pt_u]

variable (c : p.Cap d F)

abbrev Home := Sol (p.hub d (algebraMap E ℂ)) c.J

private lemma overQ (x : Home c) (z : c.J) : x z ∈ qbar := by
  have integral := Algebra.IsIntegral.isIntegral (R := p.B d) z
  let := (p.hub d (algebraMap E ℂ)).toAlgebra
  let := (p.hub d (inclusion E)).toAlgebra
  have : IsScalarTower (p.B d) qbar ℂ :=
    .of_algebraMap_eq' (map_hub (inclusion E) (algebraMap qbar ℂ)).symm
  let f : c.J →ₐ[p.B d] ℂ := {x.toRingHom with commutes' := x.commutes}
  exact mem_algebraicClosure_iff.mpr
    (isIntegral_trans (A := qbar) _ (integral.map f).tower_top).isAlgebraic

abbrev restrictQ (j : ℂ →+* ℂ) := j.comp (algebraMap qbar ℂ)

variable (w : Ink) (e : ℕ+)

structure HeightCertificate (x : Home c) (f : F →+* Puiseux Bool qbar) : Prop where
  wick : p.TaylorLift (inclusion E) e f
  meter : LocalHeightBound w e f
  wake (j : ℂ →+* ℂ) (s z : I → ℂ) (sx : Continuous s) (zx : Continuous z)
    (s0 : s 0 = 0) (z0 : z 0 = 0)
    (inlet : ∀ t, t ≠ 0 → DomainPoint w e (restrictQ j) (s t) (z t)) :
    Wake c (j.comp (algebraMap E ℂ)) (j.comp x.toRingHom) s z
      (meter.voiced (inlet 1 one_ne_zero)).hear

lemma voucher [Finite G] (x : Home c) {a}
    (h : p.LocalRadiusBounds d F (inclusion E) a) (fuel : AdelicReserve e w a)
    (eq : d = if p.cusp then e else 1) :
    ∃ f, HeightCertificate c w e x f := by
  let g := x.toRingHom.codRestrict qbar (overQ c x)
  let y : Sol (p.hub d (inclusion E)) c.J :=
    ⟨g,fun z => Subtype.ext ((x.commutes z).trans
      (RingHom.congr_fun (map_hub (inclusion E) (algebraMap qbar ℂ)).symm z))⟩
  obtain ⟨φ,t,o⟩ := c.pipe _ y
  have wf := t.wick (e := e) (fun k => eq.trans (ite_eq_left k))
  have m := wf.meter c h fuel eq
  refine ⟨_,wf,m,fun j s z sx zx s0 z0 l => ?_⟩
  let x' : Sol (p.hub d ((restrictQ j).comp (inclusion E))) c.J :=
    ⟨j.comp x.toRingHom, fun a => (congrArg j (x.commutes a)).trans
      (RingHom.congr_fun (map_hub _ j) _)⟩
  exact t.wake m x' (fun a => by rw [o]; rfl) s z sx zx s0 z0 l

end OAI.AlgebraicGeometry.ZilberPink.Transport.Port
