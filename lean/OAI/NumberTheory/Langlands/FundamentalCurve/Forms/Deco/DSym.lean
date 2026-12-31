module

public import OAI.NumberTheory.Langlands.DSmul
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Associate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Display

/-! # D: valuation symbol sheaf (Paper 3 §10) -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

open CategoryTheory Sites HeckeLFunctions.Lift

variable {k : Type} [Field k] {R S T : CommAlgCat.{0} k}
variable {d : Deco R} {d' : Deco S} {d'' : Deco T} {f : R ⟶ S} {g : S ⟶ T}

/-- D presheaf. -/
def dPre (k : Type) [Field k] : VP (display k) where
  obj X := ModuleCat.of ℝ (ULift (obj X.unop).DRaw)
  map f := ModuleCat.ofHom {
    toFun := fun x => ⟨(arrow_hom f.unop).dMap x.down⟩
    map_add' := fun _ _ => ULift.ext _ _ (map_add ..)
    map_smul' := fun _ _ => ULift.ext _ _ (map_smul ..) }
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun x =>
    ULift.ext _ _ (DFunLike.congr_fun (dMap_id _) x.down)
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun x =>
    ULift.ext _ _ (DFunLike.congr_fun
      ((arrow_hom f.unop).dMap_comp (arrow_hom g.unop)) x.down)


/-- Valuation symbol sheaf. -/
def dSheaf (k : Type) [Field k] : VP (display k) := (associate (dPre k)).dst

theorem isSheaf_d (k : Type) [Field k] : Presheaf.IsSheaf (display k).J (dSheaf k) :=
  (associate (dPre k)).sheaf

/-- The symbols over a test. -/
abbrev DSym (d : Deco R) := VAt (dSheaf k) d.test

/-- Restrict D symbols. -/
def Hom.dmap (h : d.Hom d' f) : d.DSym →ₗ[ℝ] d'.DSym := resm _ h.arrow

/-- Raw to sheaf. -/
def drep (d : Deco R) : d.DRaw →ₗ[ℝ] d.DSym :=
  ((associate (dPre k)).rep d.test).comp ({
    toFun := ULift.up
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl } : d.DRaw →ₗ[ℝ] _)

/-- Sequence to sheaf, zero if inadmissible. -/
def dsym (d : Deco R) (x : d.DSeq) : d.DSym := d.drep (d.draw x)


@[simp] lemma dmap_id (d : Deco R) : d.hom_id.dmap = LinearMap.id :=
  resm_id _ _

lemma Hom.dmap_comp (h : d.Hom d' f) (h' : d'.Hom d'' g) (x) :
    (h.comp h').dmap x = h'.dmap (h.dmap x) :=
  resm_comp_apply _ h'.arrow h.arrow x

lemma Hom.dmap_drep (h : d.Hom d' f) (x) :
    h.dmap (d.drep x) = d'.drep (h.dMap x) :=
  (associate (dPre k)).res h.arrow ⟨x⟩

variable {x y : d.DSeq}

lemma Hom.dmap_dsym (h : d.Hom d' f) (hx : d.DOk x) :
    h.dmap (d.dsym x) = d'.dsym (h.dSeq x) := by
  rw [dsym, dmap_drep, dMap_draw h hx]; rfl

@[simp] lemma dsym_zero (d : Deco R) : d.dsym 0 = 0 := by rw [dsym, draw_zero, map_zero]

lemma dsym_add (hx : d.DOk x) (hy : d.DOk y) :
    d.dsym (x+y) = d.dsym x + d.dsym y := by
  rw [dsym, draw_add hx hy, map_add]; rfl

lemma dsym_neg (hx : d.DOk x) : d.dsym (-x) = - d.dsym x := by
  rw [dsym, draw_neg hx, map_neg]; rfl

lemma dsym_sub (hx : d.DOk x) (hy : d.DOk y) :
    d.dsym (x-y) = d.dsym x - d.dsym y := by
  rw [dsym, draw_sub hx hy, map_sub]; rfl


lemma dsym_fast {e a q} (hx : d.DPays x e) (hq : _root_.OAI.NumberTheory.Langlands.HeckeLFunctions.Fast a q e) :
    d.dsym (fun i => q i • x i) = a • d.dsym x := by
  rw [dsym, draw_fast hx hq, map_smul]; rfl

lemma dsym_rat (hx : d.DOk x) (r : ℚ) :
    d.dsym (fun i => r • x i) = (r : ℝ) • d.dsym x := by
  rw [dsym, draw_rat hx, map_smul]; rfl

open Filter

lemma dsym_of_tail (hx : d.DOk x) (hy : d.DOk y) (h : x =ᶠ[atTop] y) :
    d.dsym x = d.dsym y :=
  congrArg d.drep (draw_of_tail hx hy h)

lemma DNull.dsym (hx : d.DNull x) : d.dsym x = 0 := by
  rw [Deco.dsym, (draw_zero_iff hx.ok).mpr hx, map_zero]

lemma dsym_eq (hx : d.DOk x) (hy : d.DOk y) (h : d.DNull (x - y)) :
    d.dsym x = d.dsym y :=
  congrArg d.drep ((draw_eq hx hy).mpr h)

lemma dsym_zero_locally (hx : d.DOk x) (h : d.dsym x = 0) :
    Locally d.test fun _ f => (obj _).DNull ((arrow_hom f).dSeq x) := by
  have hh : (associate (dPre k)).rep d.test ⟨d.draw x⟩ = 0 := h
  rw [← map_zero ((associate (dPre k)).rep d.test)] at hh
  refine ((associate _).eq_iff.mp hh).mono fun Y f hf => ?_
  rw [map_zero] at hf
  have h' : (arrow_hom f).dMap (d.draw x) = 0 := congrArg ULift.down hf
  rwa [Hom.dMap_draw _ hx, draw_zero_iff (hx.map _)] at h'


lemma locally_dsym (z : d.DSym) : Locally d.test fun Y f =>
    ∃ x, (obj Y).DOk x ∧ (obj Y).dsym x = (arrow_hom f).dmap z := by
  refine ((associate (dPre k)).loc z).mono ?_
  rintro Y f ⟨⟨w⟩, h⟩
  obtain ⟨x,hx,rfl⟩ := exists_draw w
  exact ⟨x,hx,h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco
