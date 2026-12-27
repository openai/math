module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.StatementsBMCMain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Multiplicity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.AVBlochPull

/-!
# Galois action on extension classes

We compare `DualAction` (in the specification) with the Galois
action on points of the internal dual. For a dual point presented
by an extension, transport along a field map is carried out by
base change (`extBC`). A chart identifying the extension with
a Bloch extension base-changes too (`chartBC`). In the relative
setting over another field K, the resulting dual point is simply
the image of the original point under functoriality.
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.P8.Refined

open CategoryTheory BSD.Common
open BSDSpec.Abelian BSDSpec.Abelian.Extension

variable {K F L : Type} [Field K] [Field F] [Field L]

section
variable (B : AV F) (E : Extension B.spec Unit) (σ : F →+* L)

@[instance_reducible]
private def extBC : Extension (B.bc σ).spec Unit where
  G := (E.group.bc σ).spec
  model := ⟨(Points.modelEquiv _).symm (E.group.bc σ).model⟩
  i := (Points.homEquiv _ _).symm ((incl B E).bc σ)
  p := (Points.homEquiv _ _).symm ((proj B E).bc σ)
  injective f := E.injective (f.comp σ)
  exact f := E.exact (f.comp σ)
  surjective f := E.surjective (f.comp σ)

private def chartBC (c : Chart B E) : Chart (B.bc σ) (extBC B E σ) where
  q := B.blochTupleBC c.q σ
  iso := (GS.baseChange σ).mapIso c.iso ≪≫ B.blochBC c.q σ
  left := by
    change (GS.baseChange σ).map (incl B E) ≫
      (GS.baseChange σ).map c.iso.hom ≫ (B.blochBC c.q σ).hom = _
    rw [← Category.assoc, ← Functor.map_comp, c.left]
    exact B.blochBC_incl c.q σ
  right := by
    change ((GS.baseChange σ).map c.iso.hom ≫ (B.blochBC c.q σ).hom) ≫ _ =
      (GS.baseChange σ).map (proj B E)
    rw [Category.assoc, B.blochBC_proj, ← c.right, Functor.map_comp]
    rfl

end

private lemma same_iff₀ (C : Points L) (e e' : Extension C Unit) :
    e.Same e' ↔ ∃ u : e.G.Hom e'.G, ∀ {S : Type} [CommRing S] (j : L →+* S),
      (∀ x, u.app j (e.i.app j x) = e'.i.app j x) ∧
      ∀ x, e'.p.app j (u.app j x) = e.p.app j x := by
  unfold Same Push
  have m {S : Type} [CommRing S] (x : Unit → Additive Sˣ) :
      (fun _ : Unit => ∑ i, (1 : ℤ) • x i) = x := by
    funext ⟨⟩
    simp
  simp only [m]
  exact exists_congr fun _ =>
    ⟨fun ⟨h, h'⟩ {_} _ j => ⟨h' j, h j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩

variable (A : AV K)

/-- Regard a point of the dual of A_F as a point of the dual of A. -/
private def lower (f : K →+* F) : (A.bc f).dual.pts F ≃+ A.dual.pt f :=
  GS.isoPt (A.dualBC f).symm (algebraMap F F)

private lemma lower_bc {f : K →+* F} (σ : F →+* L)
    (q : Unit → (A.bc f).dual.pts F) (i : Unit) :
    lower A (σ.comp f) ((A.bc f).blochTupleBC q σ i) =
      A.dual.map σ rfl (lower A f (q i)) := by
  change (A.dualBC (σ.comp f)).inv.app (algebraMap L L) _ = _
  rw [← A.dualBC_inv_comp f σ, GS.comp_app]
  refine (congrArg (((A.dualBC f).inv.bc σ).app (algebraMap L L))
    ((A.bc f).blochTupleBC_eq q σ i)).trans ?_
  exact (A.dualBC f).inv.naturality σ rfl (q i)

private lemma transport_iff_chart {f : K →+* F} {g : K →+* L}
    (σ : F →+* L) (h : σ.comp f = g)
    {E : Extension (A.bc f).spec Unit} {E' : Extension (A.bc g).spec Unit}
    (c : Chart (A.bc f) E) (d : Chart (A.bc g) E') :
    Transport A.spec σ h E E' ↔
      lower A g (d.q ()) = A.dual.map σ h (lower A f (c.q ())) := by
  subst g
  rw [← lower_bc, AddEquiv.apply_eq_iff_eq]
  refine Iff.trans ?_ (same_iff (chartBC _ _ σ c) d)
  rw [same_iff₀]
  refine exists_congr fun _ => forall_congr' fun S => forall_congr' fun _ =>
    forall_congr' fun j => and_congr_right fun _ => forall_congr' fun x => ?_
  exact eq_iff_eq_cancel_left.mpr (A.map_id _)

variable [Algebra K F]

def dualPoint (D : Dual (A.spec.over F)) : D.D ≃+ A.dual.pts F :=
  (Dual.equiv (A.bc (algebraMap K F)) D).trans (lower A (algebraMap K F))

lemma dualPoint_transport (D : Dual (A.spec.over F)) (σ : Gal(F/K)) (x y : D.D) :
    Transport A.spec σ.toAlgHom.toRingHom (RingHom.ext σ.commutes) (D.ext x) (D.ext y) ↔
    A.dual.map σ.toAlgHom.toRingHom (RingHom.ext σ.commutes) (dualPoint A D x) =
      dualPoint A D y := by
  simp only [dualPoint, AddEquiv.trans_apply, Dual.equiv_apply]
  exact (transport_iff_chart A σ.toAlgHom.toRingHom (RingHom.ext σ.commutes)
    (chart _ (D.ext x)) (chart _ (D.ext y))).trans eq_comm

end BSDSpec.P8.Refined

/-!
## Point multiplicities

The integral action on dual points is characterized via extension
classes. We compare with points by a polarization, after tensoring.
-/

namespace BSDSpec.P8.Refined
open BSDSpec.Abelian BSD.Common
open scoped TensorProduct RepNotation

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable (A : AV K) (D : Dual (A.spec.over F))

lemma action : Nonempty (DualAction A.spec D) := by
  let e := dualPoint A D
  let ρ := Representation.ofDistribMulAction ℤ Gal(F/K) (A.dual.pts F)
  let τ := (e.toIntLinearEquiv.symm.conjAlgEquiv ℤ).toMonoidHom.comp ρ
  refine ⟨τ, Representation.baseChange ℂ τ, ?_, fun _ _ _ => rfl⟩
  intro σ x y
  rw [dualPoint_transport]
  change e.symm _ = _ ↔ _
  exact e.symm_apply_eq

variable {D}

private def dualPtsEquiv (g : DualAction A.spec D) :
    g.action ≃ᵣ A.dual.ptsRep ℂ F := by
  refine Representation.Equiv.mk ((dualPoint A D).toIntLinearEquiv.baseChange _ _ _ _) fun σ => ?_
  ext x
  refine (congrArg ((dualPoint A D).toIntLinearEquiv.baseChange _ _ _ _)
    (g.complexify σ 1 x)).trans ?_
  refine congrArg (fun y => (1 : ℂ) ⊗ₜ[ℤ] y) ?_
  exact ((dualPoint_transport A D σ x _).mp ((g.compat ..).mp rfl)).symm

lemma pointEquiv (g : DualAction A.spec D) :
    Nonempty (A.ptsRep ℂ F ≃ᵣ g.action) := by
  obtain ⟨φ, hφ⟩ := A.isogenous_dual
  refine ⟨Representation.Equiv.trans ?_ (dualPtsEquiv A g).symm⟩
  refine Representation.Equiv.mk (LinearEquiv.ofBijective _
    (hφ.bijective_baseChange_app (algebraMap K F) ℂ)) fun σ => ?_
  ext x
  exact congrArg (fun y => (1 : ℂ) ⊗ₜ[ℤ] y)
    (φ.naturality σ.toAlgHom.toRingHom (RingHom.ext σ.commutes) x)

open _root_.Representation.IntertwiningMap Representation.IntertwiningMap in
lemma order (g : DualAction A.spec D)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ψ : Representation ℂ Gal(F/K) V) :
    A.twistMultiplicity 1 ψ = dualMultiplicity g ψ := by
  rw [AV.twistMultiplicity_one, dualMultiplicity]
  obtain ⟨e⟩ := pointEquiv A g
  -- As in OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/Multiplicity.lean
  refine LinearEquiv.finrank_eq (_root_.LinearEquiv.ofLinearMap
    (llcomp _ _ _ e.toIntertwiningMap)
    (llcomp _ _ _ e.symm.toIntertwiningMap) ?_ ?_)
  · ext f x
    exact e.apply_symm_apply (f x)
  · ext f x
    exact e.symm_apply_apply (f x)

end BSDSpec.P8.Refined

end OAI.NumberTheory.BirchSwinnertonDyer
