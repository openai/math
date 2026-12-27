module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Contact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Case
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Telescope.Basis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Eleven.Eleven
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Core
import OAI.NumberTheory.BirchSwinnertonDyer.Window


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.Contact.Eleven

open BSD.Common P6.Three89 Cubic _root_.CategoryTheory CategoryTheory
open BSDSpec BSDSpec.Abelian
open BSDSpec.Quintic (Entry Obstruction obstructionCost obstructionValue eleven two Coord)
open BSD.P8.Quintic.Opening

private def mark : Mark V := ⟨y,aff⟩

variable (B : Book V F1 PF)
variable {K : Type} [Field K] [CharZero K]

private lemma pt (r : B.iso = up) : B.pt mark = R :=
  (congrArg (fun i => i.hom.onPts ℚ (mark.pt ℚ)) r).trans generic

private lemma decoded (r : B.iso = up) {p : F1.pts K} {x y : K}
    (h : Coord actual.M p x y) :
    XY (B.decode K p) x y := by
  classical
  let k := algebraMap ℚ K
  let W := model (-4) ℚ
  have cast {U W : WeierstrassCurve ℚ} (e : U = W) {p : (sm W).pts K} (h : XY p x y) :
      XY ((eqToIso (congrArg sm e)).inv.onPts K p) x y := by subst W; exact h
  unfold Book.decode
  rw [r]
  apply cast (map_model (-4) (algebraMap ℤ ℚ)) (p := (upgrade W).inv.app k p)
  obtain ⟨ns,h⟩ := h
  have e : p = ofPt W k (.some x y ns) := (AddEquiv.symm_apply_eq _).mp h
  exact ⟨ns.1,(upgrade_inv_val _ _ _).trans e⟩

open Telescope (Fix Tuple)

private lemma elliptic : (V.map (via K)).IsElliptic := by rw [map_model]; infer_instance

private def fixed : Fix (V.map (via K)) where
  one := by simp [V, model]
  three := by simp [V, model]
  r := 13
  s := 33
  q := mark.over (via K)
  xy := by
    have h := xy.map (via K) (show _ = via K from rfl)
    rw [map_ofNat,map_ofNat] at h
    exact h

private lemma entry (r : B.iso = up) : Entry actual (B.h mark mark) := by
  intro K _ _ _ f z
  have ez : z = F1.extend ℚ K (B.pt mark) := by rw [pt B r]; rfl
  rw [ez]
  refine ⟨fun u => B.frame u mark, fun u => Prod.ext (B.frame_fst _ _) (B.frame_snd _ _),
    fun g u => B.map_frame _ _ _, ?_⟩
  intro U inj e x y h k
  have := elliptic (K := K)
  let T : Tuple (fixed (K := K)) :=
    ⟨fun i => B.decode K (U i), fun _ _ v => inj ((B.decode K).injective v),
      x,y, fun i => decoded B r (h i), k⟩
  obtain ⟨a,s,u,ha⟩ := T.interpolate (B.entry_ratio e mark)
  refine ⟨a,s,u,B.entry U mark mark,ha,?_⟩
  change (PF.obj f).h.spec.sum _ _ = _
  rw [FrameGrid.Side.spec_sum]
  exact B.entry_sum e mark

attribute [local instance] prime

private lemma value (a : (ZMod eleven.val)ˣ) (e : a.val = 9) :
    -QModZ.ofZMod 5 (χ a) = obstructionValue := by
  have h : χ a = χ two := by
    rw [show a = -1 * two from Units.ext (by rw [e]; decide)]
    change (χ.hom _).toAdd = (χ.hom _).toAdd
    rw [map_mul,χ.even,one_mul]
  rw [h,orient,QModZ.ofZMod_val,show (1 : ZMod 5).val = 1 by decide]
  simp [obstructionValue,neg_div]

private lemma exact_cost (C : Completions ℚ) {f} (s : Single eleven obstructionValue f) :
    obstructionCost C = fun v => f (placeEquivIndex.symm v) := by
  funext v
  obtain ⟨v,rfl⟩ := placeEquivIndex.surjective v
  rw [Equiv.symm_apply_apply]
  cases v with
  | infinite i => exact (s.away _ (by simp [finite])).symm
  | finite p =>
    change (if (C.finite p.toPrime).p.val = 11 then obstructionValue else 0) = _
    rw [FiniteLocal.p_eq]
    split
    next h =>
      obtain rfl : p = ratPlace eleven := Subtype.ext h
      exact s.here.symm
    next h =>
      exact (s.away _ (fun e => h (by rw [Place.finite.inj e]; rfl))).symm

public theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.actual_obstruction : Obstruction actual := by
  obtain ⟨B,r⟩ := exists_book PF_seal up
  refine ⟨_,entry B r, fun C => ?_⟩
  let W := Wheel.res F1.toAV χ.κ start
  have c : W.Cyclo χ := fun σ => χ.κ_eq_abs start σ _ (GalAbs.quotient_apply start σ)
  have : (reduced V eleven).IsElliptic := inferInstanceAs V11.IsElliptic
  let a : (ZMod eleven.val)ˣ := Units.mk0 9 (by decide)
  obtain ⟨hy,single,v⟩ := B.formula_self W c (by decide)
    (u := Y) (y := mark) five_fixed a ratio
  rw [value a rfl] at single v
  have pt : actual.y = B.pt mark := (pt B r).symm
  rw [pt,exact_cost C single,← v]
  exact (B.window W mark mark).spec C hy hy (B.fst ..) (B.snd ..)

end BSD.P8.Contact.Eleven

open BSD.P8.Quintic.Opening in
public theorem BSDSpec.Quintic.caseObstruction : CaseObstruction :=
  ⟨actual, actual_obstruction⟩

end OAI.NumberTheory.BirchSwinnertonDyer
