module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Integral.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Integral.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ArchVolume.ArchVolume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpAnalytic
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Period integral via the exponential
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Integral

open BSD.Common WithLp MeasureTheory Filter
open scoped Analytic ENNReal

variable {F : Type} [RCLike F] {d : ℕ}

/-! ## Reading differentials at the identity -/

section

variable {G : GS F}

private lemma regular_iff (φ : Coord F d → G.pt (.id F)) (x : Coord F d) :
    RegularAt F G.spec φ x ↔ G.AnalyticPtAt φ x := by
  constructor
  · rintro ⟨S, _, _, y, a, h, he⟩
    exact (Sch.analyticPtAt_family (X := G.space) (g := algebraMap F S) (f := .id F) y
      (fun z => (a z).toRingHom) (fun z => (a z).comp_algebraMap) h).congr he
  · rintro ⟨y, h⟩
    exact ⟨Sch.analyticRing F x, inferInstance, inferInstance, y,
      fun z => ⟨Sch.analyticEval x z, fun _ => rfl⟩,
      fun s => s.2, h⟩

private lemma reader [G.IsSmooth] (e : G.Lie ≃ₗ[F] (Fin d → F)) :
    ∃ r : G.pt (.id F) → Coord F d,
      ∀ (x : Coord F d) (v : Coord F d → G.pt (.id F)) (D : Coord F d →L[F] Coord F d),
        v x = 0 → G.AnalyticPtAt v x →
        (∀ u : Coord F d, G.HasVelocity (fun t => v (x + t • u)) (e.symm (D u))) →
        HasFDerivAt (r ∘ v) D x := by
  obtain ⟨c, hc⟩ := G.space.exists_affChart_contains (0 : G.pt (.id F))
  choose s _ ds using fun i : Fin d =>
    c.exists_dlie hc ((LinearMap.proj i).comp e.toLinearMap)
  use fun y => toLp 2 fun i => c.coord (s i) y
  intro x v D hv ha hd
  have h (i) : HasFDerivAt (fun z => c.coord (s i) (v z)) ((PiLp.proj 2 _ i).comp D) x := by
    obtain ⟨L, hL⟩ := (Sch.AnalyticPtAt.coord ha c (by rw [hv]; exact hc) (s i)).differentiableAt
    suffices L = ((PiLp.proj 2 _ i).comp D) by exact this ▸ hL
    ext u
    have h₁ : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)
    apply ((hL.restrictScalars ℝ).comp_hasDerivAt_of_eq _ h₁ (by simp)).unique
    have h₂ := c.hasDeriv_coord' hc (hd u) (s i)
    rw [ds, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h₂
    exact h₂
  let L := (WithLp.linearEquiv 2 F (Fin d → F)).symm.toContinuousLinearEquiv
  exact L.hasFDerivAt.comp x (hasFDerivAt_pi.mpr h)

end

/-! ## Charts and velocities -/

variable {K : Type} [Field K] {A : Points K} [Algebra K F] {b : A.LieBasis d}

private structure Reading (e : InfData F b) [TopologicalSpace (A.over F).rational] where
  positive : 0 < e.exp.range.index
  regular (y : (A.over F).rational) (x : Coord F d) :
    RegularAt F (A.over F) (fun z => y + e.exp z) x
  cont {v : Coord F d → (A.over F).rational} {x : Coord F d} :
    RegularAt F (A.over F) v x → ContinuousAt v x
  r : (A.over F).rational → Coord F d
  read (v : Coord F d → (A.over F).rational) (x : Coord F d)
      (D : Coord F d →L[F] Coord F d) :
    RegularAt F (A.over F) v x →
    (∀ u : Coord F d,
      Velocity F (A.over F) (fun t => v (x + t • u) - v x)
        (A.lincomb b.b (algebraMap K F) (D u))) →
    HasFDerivAt (fun z => r (v z - v x)) D x

private lemma reading (B : AV K) (β : B.spec.LieBasis d) (e : InfData F β) :
    ∃ _ : TopologicalSpace (B.spec.over F).rational,
      T2Space (B.spec.over F).rational ∧ Nonempty (Reading e) := by
  let G := B.toGS.bc (algebraMap K F)
  let c : G.Lie ≃ₗ[F] (Fin d → F) := Lie.chart B.toGS β
  obtain ⟨r, hr⟩ := reader c
  let : TopologicalSpace (B.spec.over F).rational :=
    inferInstanceAs (TopologicalSpace (G.pt (.id F)))
  refine ⟨inferInstance, inferInstanceAs (T2Space (G.pt (.id F))), ⟨⟨?_, ?_, ?_, r, ?_⟩⟩⟩
  · rw [ArchVolume.range B]
    exact G.numComponents_pos_of_compact
  · intro y x
    refine (regular_iff (G := G) _ x).mpr ?_
    apply GS.AnalyticPtAt.add GS.analyticPtAt_const
    let L := ((WithLp.linearEquiv 2 F (Fin d → F)).trans c.symm).toContinuousLinearEquiv
    refine ((G.analyticPtAt_exp (L x)).comp (L.analyticAt _)).congr (.of_forall fun z => ?_)
    refine (ArchVolume.exp_eq B β F e (L z)).symm.trans (congrArg e.exp ?_)
    exact c.apply_symm_apply _
  · intro v x hv
    exact ((regular_iff (G := G) v x).mp hv).continuousAt
  · intro v x D hv hd
    refine hr x _ D (sub_self _) (((regular_iff (G := G) v x).mp hv).sub GS.analyticPtAt_const) ?_
    intro u
    refine (ArchVolume.velocity B β F _ ((ArchVolume.chart B β F).symm _)).mp ?_
    rw [LinearEquiv.apply_symm_apply]
    exact hd u

/-! ## Exponential atlas -/

variable (e : InfData F b)

open Module

private def euclid (F : Type) [RCLike F] (d : ℕ) :
    Coord F d ≃ₗ[ℝ] (Fin d → F) :=
  WithLp.linearEquiv 2 ℝ _

private def boxBasis := e.P.map (euclid F d).symm

private def shoot : Coord F d →+ (A.over F).rational :=
  e.exp.comp (euclid F d).toLinearMap.toAddMonoidHom

private lemma shoot_range : (shoot e).range = e.exp.range := by
  ext y
  change (∃ x, shoot e x = y) ↔ ∃ z, e.exp z = y
  rw [(euclid F d).surjective.exists]
  rfl

private lemma shoot_ker (x) : shoot e x = 0 ↔ x ∈ Submodule.span ℤ (Set.range (boxBasis e)) := by
  change e.exp _ = _ ↔ _
  rw [e.lattice, boxBasis, BSD.Common.Neron.span_basis_map, Submodule.mem_map_equiv]
  rfl

private lemma shoot_differential (y : (A.over F).rational) (x u : Coord F d) :
    Velocity F (A.over F)
      (fun t => (y + shoot e (x + t • u)) - (y + shoot e x))
      (A.lincomb b.b (algebraMap K F) u.ofLp) := by
  simp_rw [map_add, ← add_assoc, add_sub_cancel_left]
  exact e.velocity _

private lemma gram :
    archFactor F e = Volume.vol (traceForm F d) (boxBasis e) * (shoot e).range.index := by
  rw [shoot_range, archFactor, Volume.vol]
  congr 4
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, traceForm_apply, Matrix.of_apply, boxBasis,
    Basis.map_apply, Basis.map_apply]
  rfl

variable [MeasurableSpace F]

private def derivF (p : Patch F b) (x : Coord F d) : Coord F d →L[F] Coord F d :=
  (p.D x).toLinearMap.toContinuousLinearMap

private lemma transition [TopologicalSpace (A.over F).rational] (h : Reading e)
    (y : (A.over F).rational) (p : Patch F b) (t : Set (Coord F d)) (ht : t ⊆ p.domain)
    (f : Coord F d → Coord F d) (hf : ContinuousOn f t)
    (he : t.EqOn (fun z => y + shoot e (f z)) p.φ) (x) (hx : x ∈ t) :
    HasFDerivWithinAt f (derivF p x) t x := by
  let v (z : Coord F d) := y + shoot e z
  have h₁ := h.read v (f x) (.id F _) (h.regular y _) (shoot_differential e y (f x))
  have h₂ := h.read p.φ x (derivF p x) (p.regular x (ht hx)) (p.differential x (ht hx))
  refine HasFDerivWithinAt.of_comp_of_isEmbedding (t := Set.univ)
    (by rw [nhdsWithin_univ]; exact hf x hx)
    h₁.hasFDerivWithinAt Topology.IsEmbedding.id h₂.hasFDerivWithinAt ?_ hx
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact congrArg h.r (congrArg₂ (· - ·) (he hz) (he hx))

variable [BorelSpace F]

private lemma compare
    [TopologicalSpace (A.over F).rational] [T2Space (A.over F).rational] (h : Reading e) :
    Nonempty (Atlas F b) ∧ ∀ p : Atlas F b,
      0 < archFactor F e ∧ mass F p = ENNReal.ofReal (archFactor F e) := by
  let J := (A.over F).rational ⧸ (shoot e).range
  have hp : 0 < (shoot e).range.index := by rw [shoot_range]; exact h.positive
  have : Finite J := Nat.finite_of_card_ne_zero hp.ne'
  let := Fintype.ofFinite J
  let k := ZSpan.fundamentalDomain (boxBasis e)
  let g (j : J) (z : Coord F d) := j.out + shoot e z
  have bg := partition (shoot e) (boxBasis e) (shoot_ker e)
  constructor
  · let a (j : J) : Patch F b :=
      { domain := k
        measurableSet := ZSpan.fundamentalDomain_measurableSet _
        φ := g j
        D := fun _ => .refl F _
        regular := fun x _ => h.regular _ x
        differential := fun x _ u => shoot_differential e _ x u
        continuous_det := continuousOn_const }
    exact ⟨⟨J, a, bg.comp (Equiv.sigmaEquivProd J k).bijective⟩⟩
  intro p
  obtain ⟨hv, hvol⟩ := traceVol (boxBasis e)
  rw [gram, ENNReal.ofReal_mul hv.le, hvol, mul_assoc, ENNReal.ofReal_natCast]
  refine ⟨mul_pos hv (by positivity), ?_⟩
  let D (i) (x) := (derivF (p.patch i) x).restrictScalars ℝ
  have hn (i x) : ‖((p.patch i).D x).toLinearMap.det‖ₑ ^ finrank ℝ F =
      ENNReal.ofReal |(D i x).det| := (det_real _).symm
  rw [show (shoot e).range.index = Fintype.card J from Nat.card_eq_fintype_card]
  simp_rw [mass, hn]
  borelize (A.over F).rational
  refine congrArg (_ * ·) (chart volume p.partition (φ := fun i => (p.patch i).φ)
    (fun i => (p.patch i).measurableSet)
    (fun i x hx => (h.cont ((p.patch i).regular x hx)).continuousWithinAt)
    (domainSigma _) (g := g)
    (fun j => continuous_iff_continuousAt.mpr fun x => h.cont (h.regular _ _)) bg ?_)
  intro j i t ht f hf he x hx
  exact (transition e h _ _ t ht f hf he x hx).restrictScalars ℝ

public theorem comparison : Comparison := by
  intro K _ A h d b F _ _ _ _
  have main (e : InfData F b) : Nonempty (Atlas F b) ∧ ∀ p : Atlas F b,
      0 < archFactor F e ∧ mass F p = ENNReal.ofReal (archFactor F e) := by
    obtain ⟨top, t2, ⟨r⟩⟩ := reading h.av b e
    exact compare e r
  obtain ⟨e₀⟩ := ArchVolume.ex h.av b F
  exact ⟨⟨e₀⟩, (main e₀).1, fun e => (main e).2⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Integral
