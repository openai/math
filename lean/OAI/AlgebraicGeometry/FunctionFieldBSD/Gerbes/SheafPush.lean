module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Push
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafOpen
public import OAI.NumberTheory.Transcendence.Geo.ModSh.PushTop

/-!
# A finite push, on neutral TBs, gives the sheaf direct image
-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open Matrix

namespace TB

variable {X Y Z : Scheme.{0}}
  {i j k l D : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
  [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] [Fintype D]
  {f : X ⟶ Y} {A : X.TB i} {B : Y.TB j} {F : Matrix i j X.R0}
  {b : D → X.R0}

lemma Coord.HasMapMatrix.isPush [IsFinite f] [EtIntegralBC.{0}] [EtIntegralBC.{1}]
    {M : X.Mod} {N : Y.Mod} {u : ModSh.Map f.map𝒪 N M}
    {c : Coord i M} {d : Coord j N}
    (k : d.HasMapMatrix c u F) (ha : A.Rep c) (hb : B.Rep d) (h : B.IsPush f A F) :
    u.IsPush := by
  rw [ModSh.Map.isPush_iff_app]
  intro U
  have h' := h.pull (isPullback_morphismRestrict f U).flip
  constructor
  · intro s t e
    exact hb.bc.openVec_injective U (h'.bijective.1
      ((k.openVec U s).symm.trans ((congrArg _ e).trans (k.openVec U t))))
  · intro t
    obtain ⟨v,hv⟩ := h'.bijective.2 (c.openVec (f ⁻¹ᵁ U) t)
    have z := h'.reg_iff.mpr (hv.symm ▸ ha.reg_openVec _ t)
    obtain ⟨s,rfl⟩ := hb.lift_openVec U z
    exact ⟨s,ha.bc.openVec_injective _ ((k.openVec U s).trans hv)⟩

namespace IsPush

/-- The counit on associated sheaves. -/
def sheaf (h : B.IsPush f A F) : ModSh.Map f.map𝒪 B.sheaf A.sheaf :=
  (B.pullSheafMap f).postcomp h.hom.sheaf

variable [IsFinite f] [EtIntegralBC.{1}]

lemma hasMatrix (h : B.IsPush f A F) (ha : A.Neutral) :
    B.coords.HasMapMatrix A.coords h.sheaf F := by
  have hb := h.neutral_iff.mpr ha
  intro s
  rw [sheaf, ModSh.Map.postcomp_rawMap_apply, h.hom.coord_sheaf (hb.pull f) ha,
    hb.coord_pull f]

lemma coord_sheaf (h : B.IsPush f A F) (ha : A.Neutral) (s) :
    A.coord (h.sheaf.rawMap s) = F *ᵥ (f.r0 ∘ B.coord s) :=
  h.hasMatrix ha s

lemma vec_sheaf (h : B.IsPush f A F) (ha : A.Neutral) (s) :
    A.vec (h.sheaf.sections s) = F *ᵥ (f.r0 ∘ B.vec s) :=
  h.coord_sheaf ha (fun y ↦ s y ())

variable [EtIntegralBC.{0}]

lemma isPush_sheaf (h : B.IsPush f A F) (ha : A.Neutral) : h.sheaf.IsPush :=
  (h.hasMatrix ha).isPush ha.rep (h.neutral_iff.mpr ha).rep h

def fwdEquiv (h : B.IsPush f A F) (ha : A.Neutral) :
    B.sheaf.Equiv (A.sheaf.fwd f) :=
  (h.isPush_sheaf ha).fwdEquiv

lemma counit_fwdEquiv (h : B.IsPush f A F) (ha : A.Neutral) (x : X) (s) :
    A.sheaf.counit f x (h.fwdEquiv ha (f x) s) = h.sheaf x s :=
  (h.isPush_sheaf ha).counit_fwdEquiv x s

end IsPush

variable [IsFinite f] [EtIntegralBC.{0}] [EtIntegralBC.{1}] [DecidableEq D]

def Neutral.pushSheaf (ha : A.Neutral) (hb : f.r0.Based b) :
    (A.push f b).sheaf.Equiv (A.sheaf.fwd f) :=
  (A.isPush hb).fwdEquiv ha

lemma reg_twist_push (hb : f.r0.Based b) (L : Y.Line) {v} :
    ((A.push f b).twist L).Reg v ↔
      (A.twist (f.lineMap L)).Reg (fun a ↦ ∑ d, b d * f.r0 (v (d,a))) := by
  rw [twist_push A hb,reg_push hb]

end TB
end AlgebraicGeometry.Scheme
