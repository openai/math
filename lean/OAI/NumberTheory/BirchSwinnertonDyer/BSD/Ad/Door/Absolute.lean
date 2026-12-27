module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Tangent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cycl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Trail.TrailInduction

/-!
# Absolute Galois element of an arithmetic trail

The absolute element, hence in particular cyclotomic character, is
defined by restriction to ℚ. The track group there is the absolute
Galois group. We deduce the latter identification by trail induction.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.Door.Trail

open Plate Filter _root_.Topology Topology

private theorem trail_t2 {R : Type} [CommRing R] {a b : R →+* ℂ} :
    T2Space (Trail a b) := by
  rw [t2Space_iff_disjoint_nhds]
  intro p q h
  obtain ⟨E,e,hpq⟩ : ∃ E e, p.act E e ≠ q.act E e := by
    by_contra! hk
    exact h (ext hk)
  refine Filter.disjoint_of_disjoint_of_mem ?_ (p.eventually_act e) (q.eventually_act e)
  exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hpq ((Eq.symm h₁).trans h₂)

private abbrev complexPoint : ℚ →+* ℂ := algebraMap ℚ ℂ
private abbrev algPoint : ℚ →+* AlgebraicClosure ℚ := algebraMap ℚ _

private def pin : GalAbs ℚ →* Track complexPoint where
  toFun g := point algPoint g (Subsingleton.elim ..) g.commutes
  map_one' := point_one ..
  map_mul' _ _ := point_mul _ _ _ _ _ _

private lemma pin_continuous : Continuous pin := by
  let i : GalAbs ℚ → (⊤ : Subgroup (GalAbs ℚ)) := fun g ↦ ⟨g,trivial⟩
  have h := continuous_pointHom (a := complexPoint) algPoint (Subsingleton.elim ..) ⊤
    (fun g ↦ g.val.commutes)
  exact without_expected_type h.comp (continuous_id.subtype_mk _ : Continuous i)

private lemma pin_injective : Function.Injective pin := by
  intro g h e
  ext x
  let k := IntermediateField.adjoin ℚ {x}
  let f := algebraMap ℚ k
  let y := k.val.toRingHom
  let z : k := ⟨x, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton x)⟩
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instIsAlgClosure ℚ
  have : FiniteDimensional ℚ k :=
    IntermediateField.adjoin.finiteDimensional ((Algebra.IsAlgebraic.isAlgebraic _).isIntegral)
  have hf : f.IsEtCover := by
    constructor
    · rw [RingHom.finite_algebraMap]; infer_instance
    · rw [RingHom.etale_algebraMap]
      have := Algebra.FormallyEtale.of_isSeparable ℚ k
      exact { finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }
  let b : hf.web.F complexPoint := ⟨qb.comp y, Subsingleton.elim ..⟩
  have he (g) : ((pin g).act _ hf.representable b).val z = qb (g x) :=
    without_expected_type point_cover algPoint (Subsingleton.elim ..) g g.commutes hf b y
      (Subsingleton.elim ..) rfl z
  exact qb.injective (by rw [←he,←he,e])

private def pinched {a b : ℚ →+* ℂ} (p : Trail a b) : Track complexPoint :=
  (ofEq (Subsingleton.elim ..)).trans (p.trans (ofEq (Subsingleton.elim ..)))

private theorem pinched_self (p : Track complexPoint) : pinched p = p := rfl

private theorem pinched_trans {a b c : ℚ →+* ℂ} (p : Trail a b) (q : Trail b c) :
    pinched (p.trans q) = pinched q * pinched p := by
  obtain rfl : a = complexPoint := Subsingleton.elim ..
  obtain rfl : b = complexPoint := Subsingleton.elim ..
  obtain rfl : c = complexPoint := Subsingleton.elim ..
  rfl

private theorem continuous_pinched {a b : ℚ →+* ℂ} :
    Continuous (pinched (a := a) (b := b)) := by
  obtain rfl : a = complexPoint := Subsingleton.elim ..
  obtain rfl : b = complexPoint := Subsingleton.elim ..
  exact continuous_id

private theorem pinched_path {a b : ℚ →+* ℂ} (p : Path a b) :
    pinched (path p) = 1 := by
  obtain rfl : a = complexPoint := Subsingleton.elim ..
  obtain rfl : b = complexPoint := Subsingleton.elim ..
  have : p = Path.refl _ := by ext : 1; exact Subsingleton.elim ..
  rw [this,path_refl]; rfl

private theorem pinched_gal {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (r : ℚ →+* Ω) (σ τ : Ω →+* ℂ) :
    pinched (gal r σ τ) = pin (swapGal σ τ) := by
  obtain rfl : r = (liftQbar σ).comp algPoint := Subsingleton.elim ..
  have e := congrArg pinched (gal_extend algPoint (liftQbar σ) σ τ)
  refine e.symm.trans ?_
  rw [show σ.comp (liftQbar σ) = qb from RingHom.ext (apply_liftQbar σ)]
  rw [show τ.comp (liftQbar σ) = qb.comp (swapGal σ τ).toRingEquiv.toRingHom from
    RingHom.ext fun x ↦ (swapGal_spec _ _ x).symm]
  rfl

private theorem pin_surjective : Function.Surjective pin := by
  have hr : Ardy ℚ := Ardy.mk (RingHom.id ℚ) (RingHom.Smooth.id _)
  let : T2Space (Track complexPoint) := trail_t2
  intro p
  rw [←pinched_self p]
  exact induction hr (fun q ↦ pinched q ∈ Set.range pin)
    (fun _ ↦ by rw [pinched_path]; exact ⟨1,map_one _⟩)
    (fun _ _ _ ↦ ⟨_,(pinched_gal ..).symm⟩)
    (fun _ _ hx hy ↦ by
      obtain ⟨g,hg⟩ := hx
      obtain ⟨h,hh⟩ := hy
      exact ⟨h*g, by rw [map_mul,hg,hh,pinched_trans]⟩)
    (fun _ _ ↦ (isCompact_range pin_continuous).isClosed.preimage continuous_pinched) p

private def unpin : Track complexPoint ≃* GalAbs ℚ :=
  (MulEquiv.ofBijective pin ⟨pin_injective,pin_surjective⟩).symm

variable {R S : Type} [CommRing R] [CommRing S] {a b c : R →+* ℂ}

/-- Absolute Galois element by restriction to ℚ. -/
def absGal (p : Trail a b) (i : ℚ →+* R) : GalAbs ℚ :=
  unpin (pinched (p.map i))

variable (i : ℚ →+* R)

theorem continuous_absGal :
    Continuous (fun p : Trail a b ↦ p.absGal i) := by
  let : T2Space (Track complexPoint) := trail_t2
  have hu : Continuous unpin :=
    (pin_continuous.homeoOfEquivCompactToT2
      (f := unpin.symm.toEquiv)).symm.continuous
  exact hu.comp (continuous_pinched.comp (continuous_map i))

theorem absGal_path (p : Path a b) : (path p).absGal i = 1 := by
  change unpin (pinched (path (p.map (webMap i).continuous))) = _
  rw [pinched_path,map_one]

theorem absGal_refl : (refl a).absGal i = 1 := by
  rw [← path_refl,absGal_path]

theorem absGal_ofEq (h : a = b) : (ofEq h).absGal i = 1 := by
  subst b
  exact absGal_refl _

theorem absGal_gal {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (r : R →+* Ω) (σ τ : Ω →+* ℂ) :
    (gal r σ τ).absGal i = swapGal σ τ := by
  change unpin (pinched (gal (r.comp i) σ τ)) = _
  rw [pinched_gal]
  exact unpin.apply_symm_apply _

theorem absGal_trans (p : Trail a b) (q : Trail b c) :
    (p.trans q).absGal i = q.absGal i * p.absGal i := by
  change unpin (pinched ((p.map i).trans (q.map i))) = _
  rw [pinched_trans,map_mul]
  rfl

theorem absGal_symm (p : Trail a b) :
    p.symm.absGal i = (p.absGal i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← absGal_trans,trans_symm,absGal_refl]

theorem absGal_map (j : ℚ →+* S) (p : Trail a b) (f : S →+* R) :
    (p.map f).absGal j = p.absGal i := by
  obtain rfl : i = f.comp j := Subsingleton.elim ..
  rfl

theorem absGal_point (r : R →+* AlgebraicClosure ℚ) (ha : qb.comp r = a)
    (g : GalAbs ℚ) (h : ∀ x, g (r x) = r x) :
    (point r g ha h).absGal i = g := by
  rw [point,absGal_trans,absGal_trans,absGal_ofEq,absGal_ofEq,
    absGal_gal,mul_one,one_mul]
  exact swapGal_qbar g

theorem absGal_pull (p : Trail a b) (h : p.absGal i = 1) (q : Track b) :
    (p.pull q).absGal i = q.absGal i := by
  rw [pull_def,absGal_trans,absGal_trans,absGal_symm,h,mul_one,inv_one,one_mul]

open Common.TruncPath

theorem absGal_arc (p : Arc a b) : (arc p).absGal i = 1 := by
  induction p using Path.Homotopic.Quotient.ind
  exact absGal_path ..

end BSD.Ad.Door.Trail

namespace BSD.Ad.Door.Latch
open Common.TruncPath
variable (B : Latch) (t : Tip B.U) (i : ℚ →+* B.R)

theorem absGal_spin (g : Loop t.base) : (B.spin t g).absGal i = 1 := by
  change ((Trail.arc _).symm).absGal i = _
  rw [Trail.absGal_symm,Trail.absGal_arc,inv_one]

theorem absGal_atAux (a : Arc t.base B.one) (g : B.G) :
    (B.atAux t a g).absGal i = g.val := by
  rw [atAux,MonoidHom.comp_apply,Trail.absGal_pull i (B.minus.trail a) (Trail.absGal_arc ..)]
  exact Trail.absGal_point i B.auxiliaryAlg B.auxiliary_eq _ (B.auxiliary_fix g)

theorem absGal_tangent (g : B.G) :
    (B.tangent t g).absGal i = g.val := by
  let j := (algebraMap B.K B.A).comp (algebraMap ℚ B.K)
  have h : (B.cross t).absGal j = 1 := by
    rw [cross,Trail.absGal_trans,Trail.absGal_ofEq,one_mul]
    exact Trail.absGal_arc ..
  rw [←Trail.absGal_map i j _ B.delete,←Trail.absGal_pull j _ h,B.tangent_delete]
  exact Trail.absGal_point j B.centralAlg B.central_eq _ (B.central_fix g)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Latch
