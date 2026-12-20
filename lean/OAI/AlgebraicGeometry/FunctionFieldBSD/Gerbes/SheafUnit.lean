module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafTwist

/-!
# TB and ModSh: units and lines

Characterize ordinary lines in TL.
-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
variable {X : Scheme.{0}}

namespace TB

lemma bc_unit (p : X.GeomPt) :
    IsBC p.ofOs (fun a (_ : Unit) ↦ p.ofOs a) :=
  (IsBC.of_linearEquiv (LinearEquiv.funUnique Unit p.O p.O).symm).comp (IsBC.ringHom p.ofOs)

def coordUnit (X : Scheme.{0}) : Coord Unit X.𝒪.self :=
  ⟨fun p ↦ (bc_unit p).linearMap⟩

lemma raw_coordUnit (s : X.Raw) :
    (coordUnit X).raw s = fun _ ↦ X.rawR0 s :=
  funext fun _ ↦ R0.ext fun _ ↦ by rw [Coord.eval_raw_apply,eval_rawR0]; rfl

lemma rep_unit (X : Scheme.{0}) : (1 : X.TB Unit).Rep (coordUnit X) := by
  refine .mk' X.𝒪.vbOfRank_self.vb (fun p ↦ bc_unit p) (fun x s hs ↦ ?_)
  rw [raw_coordUnit]
  exact (regAt_one_raw (fun _ : Unit ↦ s)).mpr fun _ ↦ X.regAt_𝒪.mp hs

def coordLine (L : X.Line) : Coord Unit L.toMod :=
  ⟨fun p ↦ (bc_unit p).linearMap⟩

lemma raw_coordLine (L : X.Line) (s : X.Raw) :
    (coordLine L).raw s = fun _ ↦ X.rawR0 s :=
  funext fun _ ↦ R0.ext fun _ ↦ by rw [Coord.eval_raw_apply,eval_rawR0]; rfl

lemma rep_line (L : X.Line) : (X.tl L).bundle.Rep (coordLine L) := by
  refine ⟨L.vbOfRank.vb,fun p ↦ bc_unit p,?_⟩
  intro U s hs
  rw [TL.pull_bundle, Hom.tlMap_tl, TL.reg_bundle,
    raw_coordLine, Function.comp_apply, Hom.r0_rawR0, reg_tl_raw]
  exact LineBundle.RegOn.pull_ι hs

end TB

namespace TL

lemma neutral_bundle_iff {T : X.TL} :
    T.bundle.Neutral ↔ T.curv = 1 :=
  ⟨T.charge_bundle.unique,fun h ↦ show T.bundle.Charge 1 from h ▸ T.charge_bundle⟩

lemma curv_eq_one_iff {T : X.TL} :
    T.curv = 1 ↔ ∃ L, T.Isomorphic (X.tl L) := by
  constructor
  · intro h
    have ha := neutral_bundle_iff.mpr h
    obtain ⟨L,⟨e⟩⟩ := ModSh.exists_lineBundle_iff.mpr
      (fun x ↦ (ha.rank x).reindex (Fintype.equivFin Unit).symm)
    exact ⟨L,isomorphic_bundle.mp
      ((ha.rep.isomorphic_iff (TB.rep_line L)).mpr ⟨e.symm⟩)⟩
  · rintro ⟨L,h⟩
    rw [h.curv_eq,curv_tl]

lemma curv_eq_curv_iff {T S : X.TL} :
    T.curv = S.curv ↔ ∃ L, T.Isomorphic (S * X.tl L) := by
  constructor
  · intro h
    have : (S⁻¹ * T).curv = 1 := by rw [map_mul,h,map_inv,inv_mul_cancel]
    obtain ⟨L,h⟩ := curv_eq_one_iff.mp this
    exact ⟨L, by simpa using (Isomorphic.refl S).mul h⟩
  · rintro ⟨L,h⟩
    rw [h.curv_eq,map_mul,curv_tl,mul_one]

end TL
end AlgebraicGeometry.Scheme
