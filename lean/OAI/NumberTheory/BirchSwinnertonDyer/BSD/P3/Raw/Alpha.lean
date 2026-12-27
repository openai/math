module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.StationEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.TransferMore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.SES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Prism

/-!
# Ordinary station comparison map

The address in a station may be an arbitrary embedding ι rather than
identity. Restricting ambient homogeneous cochains along ι and passing to
inhomogeneous is a quasi-isomorphism (continuous slice and prism,
see [Prism](../../Common/Prism.lean)). Transfer evaluation along it gives alpha.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat Common _root_.HomologicalComplex HomologicalComplex

section

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  (W : C ⥤ D) [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
  {X X₀ : CochainComplex C ℤ} {Y Y' : CochainComplex D ℤ}
  (e : (W.mapHomologicalComplex _).obj X ⟶ Y)
  (r : X ⟶ X₀) [QuasiIso r] (i : ℤ)

@[reassoc] lemma transfer_post
    (e' : (W.mapHomologicalComplex _).obj X ⟶ Y') (y : Y ⟶ Y') (h : e ≫ y = e') :
    transfer W e r i ≫ homologyMap y i = transfer W e' r i := by
  rw [transfer, Category.assoc, ← homologyMap_comp, h]
  rfl

lemma mono_transfer_iff :
    Mono (transfer W e r i) ↔ Mono (homologyMap e i) :=
  mono_comp_iff_of_isIso _ _

lemma epi_transfer_iff :
    Epi (transfer W e r i) ↔ Epi (homologyMap e i) :=
  epi_comp_iff_of_epi _ _

lemma isIso_transfer_iff :
    IsIso (transfer W e r i) ↔ IsIso (homologyMap e i) :=
  isIso_comp_left_iff _ _

end

section

variable {T : Type} [Group T] [TopologicalSpace T] {L M N : FRep T}
  {f : L ⟶ M} {g : M ⟶ N}

lemma FRep.SES.strict (h : FRep.SES f g) : CRep.StrictSES f.hom g.hom :=
  .of_discrete h.inj h.ex h.surj

lemma FRep.ses_iff_strict : FRep.SES f g ↔ CRep.StrictSES f.hom g.hom :=
  ⟨FRep.SES.strict, fun h => .of_module h.injective h.exact h.surjective⟩

end

variable {n m : Node}
  {C : P4.Context}

section

variable (X : Station n) (Y : Station m)
  [IsTopologicalGroup X.H] [IsTopologicalGroup Y.H]

abbrev Station.res : X.ambient ⟶ X.M.obj.cochains :=
  X.M.obj.ambientRes X.ι

variable {X Y}

abbrev Route.mapH (r : Route X Y) (i : ℤ) :
    X.M.obj.H i ⟶ Y.M.obj.H i :=
  CRep.mapH r.change.φ r.u i

/- If change isn't pointed, the restriction square needn't commute,
but a prism gives what we need on cohomology. -/
@[reassoc] lemma Route.ambient_res [IsTopologicalGroup X.Q]
    (r : Route X Y) (i : ℤ) :
    homologyMap r.ambient i ≫ homologyMap Y.res i =
      homologyMap X.res i ≫ r.mapH i := by
  let u : C(Y.Q, X.Q) :=
    ⟨fun y => (r.change.ψ 1)⁻¹ * r.change.ψ y, continuous_const.mul r.change.ψ.continuous⟩
  have e y h : u (y * Y.ι h) = u y * X.ι (r.change.φ h) := by
    change _ * r.change.ψ _ = _
    rw [r.change.comm, ← mul_assoc]; rfl
  have a h : u (Y.ι h) = X.ι (r.change.φ h) := by
    rw [← one_mul (Y.ι h), e]
    change ((r.change.ψ 1)⁻¹ * _) * _ = _
    rw [inv_mul_cancel, one_mul]
  rw [show homologyMap r.ambient i = _ from
    (CRep.prismHomotopy _ r.u u _ e r.change.comm).homologyMap_eq i]
  exact homologyMap_square (CRep.ambientMap_ambientRes _ r.u u e a) i

end

open TopologicalSpace

section

variable (X : Station n)
  [IsTopologicalGroup X.H] [CompactSpace X.H]
  [IsTopologicalGroup X.Q] [CompactSpace X.Q] [T2Space X.Q]
  [TotallyDisconnectedSpace X.Q] [SecondCountableTopology X.Q]
  (hx : Function.Injective X.ι)
  (Y : Station m)
  [IsTopologicalGroup Y.H] [CompactSpace Y.H]
  [IsTopologicalGroup Y.Q] [CompactSpace Y.Q] [T2Space Y.Q]
  [TotallyDisconnectedSpace Y.Q] [SecondCountableTopology Y.Q]
  (hy : Function.Injective Y.ι)
  (D : Sheet C) (J : Finset ℝ) (i : ℤ)

namespace Station

include hx

lemma quasiIso_res : QuasiIso X.res :=
  CRep.ambientRes_quasiIso _ _ hx

/-- Evaluation on ordinary cohomology (for a station with ambient embedding). -/
def alpha :
    D.PW.obj (X.M.obj.H i) ⟶ (X.complex D J).homology i :=
  have := X.quasiIso_res hx
  transfer D.PW (X.eval D J) X.res i

@[reassoc]
lemma alpha_fac :
    D.PW.map (homologyMap X.res i) ≫ X.alpha hx D J i =
      (X.ambient.mapHomologyIso D.PW i).inv ≫ homologyMap (X.eval D J) i :=
  have := X.quasiIso_res hx
  transfer_fac D.PW (X.eval D J) X.res i

lemma mono_alpha_iff :
    Mono (X.alpha hx D J i) ↔ Mono (homologyMap (X.eval D J) i) :=
  have := X.quasiIso_res hx
  mono_transfer_iff D.PW (X.eval D J) X.res i

lemma epi_alpha_iff :
    Epi (X.alpha hx D J i) ↔ Epi (homologyMap (X.eval D J) i) :=
  have := X.quasiIso_res hx
  epi_transfer_iff D.PW (X.eval D J) X.res i

lemma isIso_alpha_iff :
    IsIso (X.alpha hx D J i) ↔ IsIso (homologyMap (X.eval D J) i) :=
  have := X.quasiIso_res hx
  isIso_transfer_iff D.PW (X.eval D J) X.res i

@[reassoc]
lemma alpha_omit {I J : Finset ℝ} (h : I ⊆ J) (i : ℤ) :
    X.alpha hx D J i ≫ homologyMap (X.omit D h) i = X.alpha hx D I i :=
  have := X.quasiIso_res hx
  transfer_post D.PW _ X.res _ _ _ (X.eval_omit D h)

variable {D}

@[reassoc]
lemma alpha_inc {E} (d : D ≤ E) (J i) :
    X.alpha hx D J i ≫ homologyMap (X.complexInc d J) i =
      (Sheet.pinc d).app _ ≫ X.alpha hx E J i :=
  have := X.quasiIso_res hx
  (transfer_natTrans D.PW _ X.res E.PW _ (Sheet.pinc d) _
    (X.eval_inc d J).symm i).symm

end Station

variable {X Y}

@[reassoc]
lemma Route.alpha_natural (r : Route X Y) :
    X.alpha hx D J i ≫ homologyMap (r.complexMap D J) i =
      D.PW.map (r.mapH i) ≫ Y.alpha hy D J i :=
  have := X.quasiIso_res hx
  have := Y.quasiIso_res hy
  (transfer_op D.PW _ X.res _ Y.res i i _ _ _ _
    (homologyMap_square (r.eval_natural D J).symm i)
    (mapHomologyIso_inv_naturality ..)
    (r.ambient_res i)).symm

end

namespace Seat

variable {H Q T : Type} [Group H] [TopologicalSpace H]
  [Group Q] [TopologicalSpace Q] [Group T] [TopologicalSpace T] {ι : H →ₜ* Q}
  (s : Seat n ι) (hi : Function.Injective ι) (D : Sheet C) (r : Dial ι T) (J : Finset ℝ)
  {L M N : FRep T}

lemma coeffComplexMap_isSES {f : L ⟶ M} {g : M ⟶ N} (h : FRep.SES f g) :
    IsSES ((s.coeff r f).complexMap D J) ((s.coeff r g).complexMap D J) :=
  s.complex_isSES D r J h

variable
  [IsTopologicalGroup H] [CompactSpace H]
  [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [TotallyDisconnectedSpace Q] [SecondCountableTopology Q]

abbrev alpha (N : FRep T) (i : ℤ) :
    D.PW.obj ((N.obj.res r.hom).H i) ⟶ ((s.station r N).complex D J).homology i :=
  (s.station r N).alpha hi D J i

@[reassoc]
lemma alpha_naturality (f : M ⟶ N) (i : ℤ) :
    s.alpha hi D r J M i ≫ homologyMap ((s.coeff r f).complexMap D J) i =
      D.PW.map ((f.hom.res r.hom).H i) ≫ s.alpha hi D r J N i :=
  (s.coeff r f).alpha_natural hi hi D J i

@[reassoc]
lemma alpha_δ {f : L ⟶ M} {g : M ⟶ N} (h : FRep.SES f g) (i : ℤ) :
    s.alpha hi D r J N i ≫ (s.coeffComplexMap_isSES D r J h).δ i =
      D.PW.map ((h.strict.res r.hom).δ i) ≫ s.alpha hi D r J L (i+1) :=
  have _q (N : FRep T) : QuasiIso ((N.obj.res r.hom).ambientRes ι) :=
    (s.station r N).quasiIso_res hi
  have e := h.strict.res r.hom
  (transfer_δ' D.PW (e.ambient _ hi) e.cochains (s.coeffComplexMap_isSES D r J h)
    ((s.station r L).eval D J) ((s.station r M).eval D J) ((s.station r N).eval D J)
    (CRep.ambientRes _ ι) (CRep.ambientRes _ ι) (CRep.ambientRes _ ι)
    ((s.coeff r f).eval_natural D J).symm ((s.coeff r g).eval_natural D J).symm
    (CRep.ambientRes_naturality _) (CRep.ambientRes_naturality _) i _ rfl).symm

end Seat

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
