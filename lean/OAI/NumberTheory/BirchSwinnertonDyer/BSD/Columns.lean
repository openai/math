module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Marking
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Spark

/-!
# Integral column for the unit and Betti marking

The projective wire of the scalar system activates also
* a global column `Sheet.white` in the unit primary system,
* an archimedean local column `Marking.ink` in the Betti template,
  corresponding to `Marking.inkAt` in each primary cutoff.
All these are integral, have bound or depth zero, and are natural
for enlargement of sheet or star (and change of root), under the
usual cutoff switch assumption for the primary systems.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory P4

namespace P4.Ribbon

variable {C : Context} {X : Ribbon}

lemma unitIn_unary (q : ℝ) :
    Wrd.Unary 1 (.ins (.plus .unit) () q) (align _ _) :=
  .kIn (B := .unit) (Coeff.kTrivial_triv _) q .one _

lemma unitOut_unary (q : ℝ) :
    Wrd.Unary (.ins (.plus .unit) () q) 1 (align _ _) :=
  .kOut (A := .unit) (Coeff.kTrivial_triv _) q .one _

lemma unit_eqv (f : Matrix Shape.one Shape.one ℤ) : Coeff.unit.IsEquivariant Coeff.unit f :=
  fun _ _ => (Matrix.one_mul _).trans (Matrix.mul_one _).symm

lemma unitIn_link (hx : X.Valid C) (q : ℝ) : Link C (X.tag 1) (X.prim .unit q) :=
  unary_link hx rfl (unitIn_unary q) (unit_eqv _)

lemma unitOut_link (hx : X.Valid C) (q : ℝ) : Link C (X.prim .unit q) (X.tag 1) :=
  unary_link hx rfl (unitOut_unary q) (unit_eqv _)

lemma unitIn_fits (hx : X.Valid C) (q : ℝ) :
    (res C (X.tag 1) (X.prim .unit q)).Fits 1 :=
  unary_fits hx (unitIn_unary q) (unit_eqv _)

lemma unitOut_fits (hx : X.Valid C) (q : ℝ) :
    (res C (X.prim .unit q) (X.tag 1)).Fits 1 :=
  unary_fits hx (unitOut_unary q) (unit_eqv _)

/-- Unit restrictions/switches even without the cutoff condition. -/
lemma unit_link {Y : Ribbon} (hx : X.Valid C) (hy : Y.Valid C)
    (s : X.star ≤ Y.star) (d : X.base ≤ Y.base) (q q' : ℝ) :
    Link C (X.prim .unit q) (Y.prim .unit q') :=
  (unitOut_link hx q).trans ((scalar_link hx hy s d).trans (unitIn_link hy q'))

end P4.Ribbon

open P4.Ribbon P4.Wide

namespace P3.Raw.Sheet
variable {C : Context} {X X' : Ribbon}

/-- Unit global column via the scalar spark. -/
def white (D : Sheet C) (X : Ribbon) (q : ℝ) :
    ((X.prim .unit q).wide C).Global D.lamp :=
  (D.spark (X.tag 1)).map (res C _ _)

lemma white_bound (D : Sheet C) (hx : X.Valid C) (q : ℝ) :
    (D.white X q).Bound 0 :=
  (D.spark_bound _).map ((unitIn_fits hx q).refl _)

lemma white_depth (D : Sheet C) (hx : X.Valid C) (q : ℝ) (v) :
    ((D.white X q).view v).Depth 0 := by
  simpa using D.white_bound hx q v

lemma white_out (D : Sheet C) (hx : X.Valid C) (q : ℝ) :
    (D.white X q).map (res C (X.prim .unit q) (X.tag 1)) = D.spark (X.tag 1) := by
  rw [white, Global.map_map, (unitIn_link hx q).cancel (unitOut_link hx q), Global.map_id]

lemma white_res {D D' : Sheet C} (d : D ≤ D')
    (hx : X.Valid C) (hx' : X'.Valid C)
    (e : X.base = D) (e' : X'.base = D')
    (s : X.star ≤ X'.star) (q q' : ℝ) :
    (D.white X q).map (res C _ (X'.prim .unit q')) =
      (D'.white X' q').pre (spread d) := by
  have t : X.base ≤ X'.base := by rw [e,e']; exact d
  unfold white
  rw [Global.map_map, (unitIn_link hx q).comm (unit_link hx hx' s t q q')
    (scalar_link hx hx' s t) (unitIn_link hx' q'),
    ← Global.map_map, spark_res d (grants_tag hx e) (grants_tag hx' e') s, Global.pre_map]

lemma white_same (D : Sheet C)
    (hx : X.Valid C) (hx' : X'.Valid C)
    (e : X.base = D) (e' : X'.base = D)
    (s : X.star ≤ X'.star) (q q' : ℝ) :
    (D.white X q).map (res C _ (X'.prim .unit q')) = D.white X' q' := by
  rw [white_res le_rfl hx hx' e e' s, spread_refl, Global.pre_id]

end P3.Raw.Sheet

namespace P4.Marking

open P3.Raw

variable {C : Context} {X X' : Ribbon}
variable {Y : Primary} (B : Marking Y)

lemma equivariant_s : Coeff.unit.IsEquivariant B.E.obj.template B.s :=
  (Coeff.kTrivial_triv _).isEquivariant B.E.obj.kTrivial_template
    (B.conj_s.trans (Matrix.mul_one _).symm)

lemma has_s (hx : X.Valid C) : Has C (X.tag 1) (X.betti B.E.obj) B.s :=
  (paints_of_scalar hx B.E.obj B.s).has rfl B.equivariant_s

lemma fits_s (hx : X.Valid C) : (arrow C (X.tag 1) (X.betti B.E.obj) B.s).Fits 1 :=
  (paints_of_scalar hx B.E.obj B.s).arrow_fits rfl B.equivariant_s

lemma arrow_eq_paint_s :
    arrow C (X.tag 1) (X.betti B.E.obj) B.s = paint C _ _ B.s :=
  (paint_eq_arrow (X := X.tag 1) (Y := X.betti B.E.obj) rfl B.equivariant_s).symm

/-- Global column in the Betti template via invariant matrix splitting. -/
def globalInk (D : Sheet C) (X : Ribbon) :
    ((X.betti B.E.obj).wide C).Global D.lamp :=
  (D.spark (X.tag 1)).map (arrow C (X.tag 1) (X.betti B.E.obj) B.s)

lemma globalInk_bound (D : Sheet C) (hx : X.Valid C) :
    (B.globalInk D X).Bound 0 :=
  (D.spark_bound _).map ((B.fits_s hx).refl _)

lemma globalInk_res {D D' : Sheet C} (d : D ≤ D')
    (hx : X.Valid C) (hx' : X'.Valid C)
    (e : X.base = D) (e' : X'.base = D')
    (s : X.star ≤ X'.star) :
    (B.globalInk D X).map (res C _ (X'.betti B.E.obj)) =
      (B.globalInk D' X').pre (Sheet.spread d) := by
  have t : X.base ≤ X'.base := by rw [e,e']; exact d
  unfold globalInk
  rw [Global.map_map, ← (scalar_link hx hx' s t).naturality
      (betti_link hx hx' s t _) (B.has_s hx) (B.has_s hx') HEq.rfl,
    ← Global.map_map,
    Sheet.spark_res d (Sheet.grants_tag hx e) (Sheet.grants_tag hx' e') s, Global.pre_map]

local notation "infV" => Place.infinite ratInf

/-- Integral archimedean local column in the Betti template. -/
def ink (D : Sheet C) (X : Ribbon) : ((X.betti B.E.obj).arch C).Local D.lamp :=
  (B.globalInk D X).view infV

lemma ink_depth (D : Sheet C) (hx : X.Valid C) : (B.ink D X).Depth 0 := by
  simpa using! B.globalInk_bound D hx infV

lemma ink_res {D D' : Sheet C} (d : D ≤ D')
    (hx : X.Valid C) (hx' : X'.Valid C)
    (e : X.base = D) (e' : X'.base = D')
    (s : X.star ≤ X'.star) :
    (B.ink D X).map ((res C (X.betti B.E.obj) (X'.betti B.E.obj)).localMap infV) =
      (B.ink D' X').pre (Sheet.spread d) :=
  congrArg (fun x => x.view infV) (B.globalInk_res d hx hx' e e' s)

lemma ink_same (D : Sheet C)
    (hx : X.Valid C) (hx' : X'.Valid C)
    (e : X.base = D) (e' : X'.base = D)
    (s : X.star ≤ X'.star) :
    (B.ink D X).map ((res C (X.betti B.E.obj) (X'.betti B.E.obj)).localMap infV) =
      B.ink D X' := by
  rw [B.ink_res le_rfl hx hx' e e' s, Sheet.spread_refl, Band.Local.pre_id]

/-- Integral archimedean local column in the marked primary system. -/
def inkAt (D : Sheet C) (X : Ribbon) (q : ℝ) :
    ((X.prim B.E q).arch C).Local D.lamp :=
  (B.ink D X).map (bres C _ _)

lemma inkAt_depth (D : Sheet C) (hx : X.Valid C) (q : ℝ) :
    (B.inkAt D X q).Depth 0 :=
  (B.ink_depth D hx).map ((bettiIn_fits hx B.E q).allows (by simp))

lemma inkAt_betti (D : Sheet C) (hx : X.Valid C) (q : ℝ) :
    (B.inkAt D X q).map (bres C _ (X.betti B.E.obj)) = B.ink D X := by
  rw [inkAt, Band.Local.map_map, (bettiIn_link hx B.E q).cancel (bettiOut_link hx B.E q),
    Band.Local.map_id]

lemma inkAt_res {D D' : Sheet C} (d : D ≤ D')
    (hx : X.Valid C) (hx' : X'.Valid C)
    (e : X.base = D) (e' : X'.base = D')
    (s : X.star ≤ X'.star) {q q' : ℝ} (w : X.star.CanSwitch X'.star q q') :
    (B.inkAt D X q).map ((res C (X.prim B.E q) (X'.prim B.E q')).localMap infV) =
      (B.inkAt D' X' q').pre (Sheet.spread d) := by
  have t : X.base ≤ X'.base := by rw [e,e']; exact d
  unfold inkAt
  rw [Band.Local.map_map,
    bettiIn_naturality (primary_link hx hx' s t w B.E) (betti_link hx hx' s t _),
    ← Band.Local.map_map, B.ink_res d hx hx' e e' s, Band.Local.pre_map]

lemma inkAt_same (D : Sheet C)
    (hx : X.Valid C) (hx' : X'.Valid C)
    (e : X.base = D) (e' : X'.base = D)
    (s : X.star ≤ X'.star) {q q' : ℝ} (w : X.star.CanSwitch X'.star q q') :
    (B.inkAt D X q).map ((res C (X.prim B.E q) (X'.prim B.E q')).localMap infV) =
      B.inkAt D X' q' := by
  rw [B.inkAt_res le_rfl hx hx' e e' s w, Sheet.spread_refl, Band.Local.pre_id]

lemma inkAt_pi (D : Sheet C) (hx : X.Valid C) (q : ℝ) :
    (B.inkAt D X q).map
        ((arrow C (X.prim B.E q) (X.prim .unit q) B.π.hom.matrix).localMap infV) =
      (D.white X q).view infV := by
  rw [inkAt, ink, globalInk, Sheet.white, Global.map_view, Global.map_view,
    Band.Local.map_map, Band.Local.map_map]
  refine congrArg _ ?_
  have hs := B.has_s hx
  have hp := primary_has hx B.π.hom q
  have hk := (bettiIn_link hx B.E q).has
  rw [hs.band_arrow, hp.band_arrow, (unitIn_link hx q).band_res]
  unfold bres
  rw [hk.comp hp.band, hs.band.comp (hk.trans hp.band)]
  refine congrArg _ ?_
  change B.π.hom.matrix * align B.E.obj.ι B.E.obj.ι * B.s = align .one .one
  rw [align_self, align_self, Matrix.mul_one]
  exact B.splitting.ps

lemma s_bettiRow (hx : X.Valid C) (i : B.E.obj.ι) :
    arrow C (X.tag 1) (X.betti B.E.obj) B.s ≫ bettiRow C X B.E.obj i =
      (B.lift i) • 𝟙 _ := by
  rw [B.arrow_eq_paint_s, bettiRow, (paints_of_scalar hx B.E.obj _).comp
    (paints_to_scalar hx B.E.obj _)]
  let f : Matrix Unit Unit ℤ →+ ((X.tag 1).wide C ⟶ (X.tag 1).wide C) := {
    toFun := paint C (X.tag 1) (X.tag 1)
    map_zero' := paint_zero ..
    map_add' := fun _ _ =>
      (paints_base hx (a := .one) (b := .one) _).paint_add (paints_base hx _)
  }
  change f _ = _
  have h : Matrix.single () i (1:ℤ) * B.s = (B.lift i) • (1 : Matrix Unit Unit ℤ) := by
    ext ⟨⟩ ⟨⟩
    simp [lift, Matrix.mul_apply, Matrix.single]
  have hid : f 1 = 𝟙 _ := paint_one (hx.tag _)
  rw [h, map_zsmul, hid]

lemma globalInk_bettiRow (D : Sheet C) (hx : X.Valid C) (i : B.E.obj.ι) :
    (B.globalInk D X).map (bettiRow C X B.E.obj i) = B.lift i • D.spark (X.tag 1) := by
  rw [globalInk, Global.map_map, B.s_bettiRow hx]
  let f : ((X.tag 1).wide C ⟶ (X.tag 1).wide C) →+
      ((X.tag 1).wide C).Global D.lamp :=
    ⟨⟨(D.spark _).map, Global.map_zero _⟩, fun x y => Global.map_add _ x y⟩
  change f _ = _
  rw [map_zsmul, show f (𝟙 _) = _ from Global.map_id _]

lemma ink_bettiRow (D : Sheet C) (hx : X.Valid C) (i : B.E.obj.ι) :
    (B.ink D X).map ((bettiRow C X B.E.obj i).localMap infV) =
      B.lift i • (D.spark (X.tag 1)).view infV := by
  rw [ink, ← Global.map_view, B.globalInk_bettiRow D hx]
  let f : ((X.tag 1).wide C).Global D.lamp →+
      ((X.tag 1).arch C).Local D.lamp :=
    ⟨⟨fun x => x.view infV, rfl⟩, fun _ _ => rfl⟩
  exact map_zsmul f _ _

lemma inkAt_betaRow (D : Sheet C) (hx : X.Valid C) (q : ℝ) (i : B.E.obj.ι) :
    (B.inkAt D X q).map (betaRow C X B.E q i) =
      B.lift i • (D.spark (X.tag 1)).view infV := by
  rw [betaRow, ← Band.Local.map_map, B.inkAt_betti D hx, B.ink_bettiRow D hx]

end P4.Marking
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
