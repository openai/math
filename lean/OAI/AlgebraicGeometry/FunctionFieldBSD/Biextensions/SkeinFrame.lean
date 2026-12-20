module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Skein
public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Coordinates
public import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory _root_.AlgebraicGeometry

variable {k : Type} [CommRing k]
  {X Y X' Y' : AGp (Sp k)}
variable {R S : Type} [CommRing R] [CommRing S]
  [IsLocalRing R] [IsLocalRing S]
  {s : (Sp k).pt R} {t : (Sp k).pt S}

namespace Depot.Skein

variable {B : Biext X Y} {x : X.ratPt} (D : Skein B x)

open FrameEval

/-- Tautological frame. -/
def frame : D.G.alg.X.Rawˣ := D.rep.t.unit

lemma frame_sec :
    D.rep.t.d = lineCode D.G.alg (D.p.alg.hom.lineMap (cut B.L x)) := by
  rw [D.rep.sec, lineCode_pull]

lemma reg [IsLocallyNoetherian (Sp k)] : (D.p.alg.hom.lineMap (cut B.L x)).Reg D.frame.val :=
  section_unit D.frame_sec

lemma shade_frame (a : D.G.pt s) : shade a.val D.frame = D.ink a :=
  Ink.un.injective ((locality_line D.frame_sec).unit_eval (D.G.rawEquiv _ a))

variable {T : Scheme.{0}}

lemma exists_lift_frame [IsLocallyNoetherian T]
    (y : T ⟶ Y.alg.X) (u : T.Rawˣ) (hu : (y.lineMap (cut B.L x)).Reg u.val) :
    ∃ z : T ⟶ D.G.alg.X, z ≫ D.p.alg.hom = y ∧ z.rawUnitMap D.frame = u := by
  let b := y ≫ Y.alg.π
  let yy {R : Type} [CommRing R] (t : T.pt R) : Y.pt (b.pt t) := ⟨y.pt t, (t.pt_comp ..).symm⟩
  let zz {R : Type} [CommRing R] [IsLocalRing R] (t : T.pt R) : D.G.pt (b.pt t) :=
    D.pt (yy t) (shade t u)
  obtain ⟨z,hz⟩ := Scheme.exists_hom_of_localPt (fun t => (zz t).val) (by
      intro R S _ _ _ _ t φ
      have h : (b.pt t).map φ = b.pt (t.map φ) := (t.pt_map ..).symm
      rw [← val_map φ h]
      congr 1
      apply D.ext_pt
      · simp only [zz,p_pt,D.p.naturality]
        exact AGp.pt.ext (by rw [val_map]; exact t.pt_map ..)
      · simp only [zz,ink_map,ink_pt,p_pt]
        rw [FrameEval.move φ (hu _), tr_pull, ← tr_cut]
        rfl) b D.G.alg.π (fun t => (zz t).property)
  refine ⟨z,Scheme.Hom.ext_local_pt _ _ (fun t => ?_),?_⟩
  · rw [Scheme.pt.pt_comp,hz,AGp.alg_val,p_pt]
    rfl
  · refine Units.ext (funext (fun t => ?_))
    have e : shade (T.ptOs t) (z.rawUnitMap D.frame) = shade (T.ptOs t) u := by
      rw [← shade_pt,hz,D.shade_frame,ink_pt]
    simpa [shade] using congrArg Ink.val e

lemma lift_iff [IsLocallyNoetherian T] [IsLocallyNoetherian (Sp k)]
    (y : T ⟶ Y.alg.X) :
    (∃ z, z ≫ D.p.alg.hom = y) ↔ (y.lineMap (cut B.L x)).Isomorphic 1 := by
  constructor
  · rintro ⟨z,rfl⟩
    apply LineBundle.Isomorphic.symm
    simp only [Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]
    refine ⟨z.rawUnitMap D.frame,?_⟩
    rw [mul_one]
    exact LineBundle.Reg.eq_principalLine (u := z.rawUnitMap D.frame) (D.reg.pull z) |>.symm
  · intro h
    obtain ⟨u,h⟩ := h.symm
    rw [mul_one] at h
    exact (D.exists_lift_frame y u (h ▸ LineBundle.reg_principal _ u)).imp (fun _ => And.left)

omit [IsLocalRing R] in
lemma lift_point_iff [IsLocallyNoetherian (Sp R)] [IsLocallyNoetherian (Sp k)]
    (y : Y.pt s) :
    (∃ z, D.p.pt s z = y) ↔ (y.val.hom.lineMap (cut B.L x)).Isomorphic 1 := by
  rw [← D.lift_iff]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z.val.hom, congrArg Scheme.pt.hom (AGp.alg_val ..)⟩
  · rintro ⟨z,h⟩
    refine ⟨⟨⟨z⟩, Scheme.pt.ext ?_⟩, AGp.pt.ext ?_⟩
    · change z ≫ _ = _
      rw [← D.p.alg.over, ← Category.assoc,h]
      exact congrArg Scheme.pt.hom y.property
    · exact (AGp.alg_val D.p _).symm.trans (Scheme.pt.ext h)

end Depot.Skein
end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
