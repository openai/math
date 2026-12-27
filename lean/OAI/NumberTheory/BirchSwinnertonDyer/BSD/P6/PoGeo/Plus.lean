module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Garden
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.U

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common CategoryTheory AlgebraicGeometry Plate Ad.Door

variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}

namespace Specimen

open MvPolynomial

variable {p : Specimen d R} {a : R →+* S} {z : p.Y.pt a}

def sheet (p : Specimen d R) (b : BaseLeaf d R) : p.Y.OpenSub :=
  p.patch 0 ⊓ (p.wSection + p.gSection b).basicOpen

theorem sum_spans {x : Fin (d+1) → S} {w : S} (h : z.Coords x w) (b : BaseLeaf d R) :
    (p.wSection + p.gSection b).basicOpen.contains z ↔ IsUnit (w + eval x (b.bc a).G) := by
  obtain ⟨e,he,rfl⟩ := h
  let v : (p.roof.fiber z).Frame := e.pow (d+1)
  have c : v.coord ((p.gSection b).app z) = eval x (b.bc a).G := by
    rw [← funext he]
    exact PolyLaw.read_strict (fun f => (b.bc f).G)
      (fun _ => BaseLeaf.homog _) (fun f => b.bc_G f) (f := a) ⟨z.base,e⟩
  change LineMod.Generates (p.wSection.app z + (p.gSection b).app z) ↔ _
  rw [LineMod.Generates.iff_coord v,map_add,c]
  rfl

theorem sheet_iff (b : BaseLeaf d R) :
    (p.sheet b).contains z ↔ ∃ h : z.InChart 0, IsUnit (h.W + (b.bc a).g.eval h.X) := by
  rw [sheet,Sch.OpenSub.contains_inf]
  change z.InChart 0 ∧ _ ↔ _
  rw [← exists_prop]
  refine exists_congr fun h => ?_
  rw [sum_spans h.coords, Fin.insertNth_zero]
  change IsUnit (_ + eval (Fin.cons 1 h.X) _) ↔ _
  rw [BaseLeaf.eval_G_cons]
  rfl

end Specimen

namespace Flower

variable {B : Latch} (F : Flower B d) (b : BaseLeaf d B.K)

/-- Smooth model open: all over punctured base, plus positive sheet at zero. -/
def plusOpen : F.whole.Y.OpenSub :=
  F.whole.sheet (b.bc B.plus.C) ⊔ (LineBundle.Section.const B.plus.z).basicOpen

variable {a : B.A →+* S} {z : F.whole.Y.pt a}

theorem plus_unit (ha : IsUnit (a B.plus.z)) : (F.plusOpen b).contains z :=
  Sch.OpenSub.contains_mono le_sup_right
    ((LineBundle.Section.mem_basicOpen_one _ z).mpr ha)

theorem plus_minus {a : B.R →+* S} (z : F.whole.Y.pt (a.comp B.delete)) :
    (F.plusOpen b).contains z :=
  F.plus_unit b (by rw [RingHom.comp_apply,Latch.delete_z]; exact B.unit_z.map _)

theorem center_sheet :
    (F.plusOpen b).bc B.center = (F.whole.sheet (b.bc B.plus.C)).bc B.center := by
  apply le_antisymm
  · apply Sch.OpenSub.le_of_field
    intro k _ a z h
    change (F.plusOpen b).contains (a := a.comp B.center) z at h
    rw [plusOpen,Sch.OpenSub.contains_sup,LineBundle.Section.mem_basicOpen_one] at h
    exact h.resolve_right (by
      change ¬IsUnit (a (B.center B.plus.z)); simp)
  · exact Sch.OpenSub.le_of_field fun h => Sch.OpenSub.contains_mono le_sup_left h

theorem plus_center_raw {a : B.K →+* S} {z : F.whole.Y.pt (a.comp B.center)} :
    (F.plusOpen b).contains z ↔ ∃ h : z.InChart 0, IsUnit (h.W + (b.bc a).g.eval h.X) := by
  have e : (a.comp B.center).comp B.plus.C = a := by ext; simp
  change ((F.plusOpen b).bc B.center).contains (a := a) z ↔ _
  rw [center_sheet]
  change (F.whole.sheet (b.bc B.plus.C)).contains z ↔ _
  rw [Specimen.sheet_iff,BaseLeaf.bc_bc,e]

namespace Splits

variable {F b} (h : F.Splits b)

include h

theorem center_chart (a : B.K →+* S) (x : Fin d → S) :
    ((b.bc a).g.eval x)^2 = MvPolynomial.eval x ((F.whole.bc (a.comp B.center)).chart 0) := by
  rw [← Specimen.bc_bc,whole_center,h,BaseLeaf.bc_square,Specimen.chart_zero,BaseLeaf.square_q,map_pow]
  rfl

theorem plus_center {a : B.K →+* S} {z : F.whole.Y.pt (a.comp B.center)} :
    (F.plusOpen b).contains z ↔
      ∃ c : z.InChart 0, c.W = (b.bc a).g.eval c.X ∧ IsUnit c.W := by
  have h2 : IsUnit (2 : S) := by
    rw [← map_ofNat a 2]
    exact (isUnit_iff_ne_zero.mpr two_ne_zero).map a
  rw [F.plus_center_raw b]
  refine exists_congr fun c => ?_
  constructor
  · intro u
    have e : c.W = (b.bc a).g.eval c.X := by
      rw [← sub_eq_zero]
      apply u.mul_left_cancel
      rw [mul_zero,← sq_sub_sq,c.sq, h.center_chart,sub_self]
    refine ⟨e,?_⟩
    rw [←e, ← two_mul, IsUnit.mul_iff] at u
    exact u.2
  · rintro ⟨e,hw⟩
    rw [←e,← two_mul]
    exact h2.mul hw

theorem plus_smooth :
    SmoothOfRelativeDimension d (F.plusOpen b).obj.scheme.hom := by
  apply smooth_of_fresh
  intro k _ a x
  apply Fresh.pull (F.plusOpen b).ι
  change Fresh d x.1
  by_cases e : a B.plus.z = 0
  · obtain ⟨t,rfl⟩ : ∃ t : B.K →+* k, a = t.comp B.center := by
      refine ⟨a.comp B.plus.C,B.plus.ext ?_ ?_⟩
      · intro; rw [RingHom.comp_apply,Latch.center_C]; rfl
      · simp [e]
    have : CharZero k := ⟨fun _ _ eq => Nat.cast_injective (R := B.K)
      (t.injective (by rw [map_natCast,map_natCast]; exact eq))⟩
    obtain ⟨c,_,w⟩ := h.plus_center.mp x.2
    exact Specimen.fresh_away c w.ne_zero
  · obtain ⟨t,rfl⟩ : ∃ t : B.R →+* k, a = t.comp B.delete := by
      refine ⟨B.minus.eval (a.comp B.plus.C) (a B.plus.z)
        ((B.unit_iff ..).mpr ⟨Ne.isUnit e,B.plus.unit_hom a⟩),B.plus.ext ?_ ?_⟩
      · intro; rw [RingHom.comp_apply,Latch.delete_C,Strip.eval_C]; rfl
      · simp
    exact Specimen.fresh_good (p := F.whole) (a := t.comp B.delete) (F.good.bc t) x.1

omit h in
theorem qc : QuasiCompact (F.plusOpen b).obj.scheme.hom := by
  have : IsNoetherianRing B.A :=
    IsLocalization.isNoetherianRing (Submonoid.powers B.plus.p) _ inferInstance
  have := F.whole.Y_proper
  have : CompactSpace F.whole.Y.scheme.left :=
    (quasiCompact_iff_compactSpace F.whole.Y.scheme.hom).mp inferInstance
  have : AlgebraicGeometry.IsNoetherian F.whole.Y.scheme.left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian F.whole.Y.scheme.hom }
  rw [quasiCompact_iff_compactSpace, ← isCompact_univ_iff,
    (F.plusOpen b).ι.scheme.left.isOpenEmbedding.isInducing.isCompact_iff]
  exact TopologicalSpace.NoetherianSpace.isCompact _

/-- Smooth model. -/
@[instance_reducible]
def green (h : F.Splits b) : QP B.A where
  space := (F.plusOpen b).obj
  smooth := by have := h.plus_smooth; exact SmoothOfRelativeDimension.smooth d _
  qc := qc
  qp := F.whole.Y_qproj.of_immersion (F.plusOpen b).ι

theorem green_dim : h.green.Dim d := h.plus_smooth

def greenMinus : h.green.bc B.delete ≅ F.Y where
  hom := ⟨(F.plusOpen b).ι.bc B.delete⟩
  inv := ⟨{ app := fun _ z => ⟨z,F.plus_minus b z⟩
            naturality := fun _ _ _ => rfl }⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {a : B.K →+* S}

theorem central (z : (h.green.bc B.center).space.pt a) : z.1.InChart 0 :=
  (h.plus_center.mp z.2).choose

theorem central_W (z : (h.green.bc B.center).space.pt a) :
    (h.central z).W = (b.bc a).g.eval (h.central z).X :=
  (h.plus_center.mp z.2).choose_spec.1

def land : h.green.bc B.center ⟶ U b.g where
  hom :=
   { app := fun a z =>
        ⟨(h.central z).X,show IsUnit ((b.bc a).g.eval _) from by
          rw [← h.central_W z]; exact (h.plus_center.mp z.2).choose_spec.2⟩
     naturality := by
       intro S T _ _ a c i hi z
       apply Subtype.ext
       have e : (F.whole.bc (a.comp B.center)).bc i = F.whole.bc (c.comp B.center) := by
         rw [Specimen.bc_bc, ← RingHom.comp_assoc, hi]
       exact (h.central z).map_X i e }

instance : IsIso h.land := by
  rw [QP.isIso_iff,Sch.isIso_iff_app]
  intro S _ a
  constructor
  · intro z t e
    have c : (h.central z).X = (h.central t).X := congrArg Subtype.val e
    exact Subtype.ext ((h.central z).ext (h.central t) c (by rw [h.central_W,h.central_W,c]))
  · rintro ⟨x,hx⟩
    let p := F.whole.bc (a.comp B.center)
    have hs := h.center_chart a x
    refine ⟨⟨p.place _ _ _ hs,h.plus_center.mpr ⟨p.inChart_place _ _ _ hs,
      by rw [Specimen.place_W,Specimen.place_X],
      by rw [Specimen.place_W]; exact hx⟩⟩,Subtype.ext (p.place_X _ _ _ hs)⟩

def greenCenter : U b.g ≅ h.green.bc B.center := (asIso h.land).symm

theorem greenCenter_X (x : (U b.g).space.pt a) :
    (h.central (h.greenCenter.hom.hom.app a x)).X = x.val :=
  congr($(h.greenCenter.hom_inv_id).hom.app a x |>.val)

end Splits
end Flower
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
