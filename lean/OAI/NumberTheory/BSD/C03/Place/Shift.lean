module
public import OAI.NumberTheory.BSD.C03.Place.Extension
public import OAI.NumberTheory.BSD.C03.Place.Local

/-!
# Shift isomorphisms

Shifts on the category realize the coherent shifts of forms. All coherence
can be checked on bundles. We construct the addition isomorphism on all
objects and deduce equivalence. We use an explicit witness `e : t = r + s`
so users needn't cast along real identities.
-/

noncomputable section
public section
open OAI.NumberTheory.ShaFiniteness Stage Obj Function
namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} (v : A.BarePlace) {r s t : ℝ}

@[expose] def enterNat (ht : t ≤ 0) : (v.SH t).NatTrans (.id A.C) where
  app := v.enter ht
  naturality := v.enter_natural ht

@[expose] def shZero : (v.SH 0).NatIso (.id A.C) where
  app X := ⟨v.enter le_rfl X, v.enter_zero_bijective X⟩
  naturality := v.enter_natural le_rfl

@[expose] def twZero (B : A.Bundle) : v.tw 0 B ≅ᵦ B :=
  ⟨v.shZero.app _, .refl _, v.gen_enter le_rfl B⟩

@[simp] theorem shZero_hom (X) : (v.shZero.app X).hom = v.enter le_rfl X := rfl

@[simp] theorem twZero_obj (B) : (v.twZero B).obj = v.shZero.app B.obj := rfl

@[simp] theorem twZero_fiber (B) : (v.twZero B).fiber = .refl B.fiber := rfl

private def addB (e : t = r + s) (B : A.Bundle) :
    v.tw t B ≅ᵦ v.tw r (v.tw s B) :=
  have he : (v.tw t B).form = (v.tw r (v.tw s B)).form := by
    rw [form_tw, form_tw, form_tw, e, v.shift_add]
  Bundle.ofIntegralIso _ _ (.refl B.fiber)
    ((Bundle.form_integral ..).mp (Form.le_def.mp he.le))
    (by erw [Iso.symm_refl B.fiber]; exact (Bundle.form_integral ..).mp (Form.le_def.mp he.ge))

private theorem addB_nat (e : t = r + s) {B D} (f : B ⟶ᵦ D) :
    (addB v e D).obj.hom ∘ₒ (v.SH t).map f.obj =
      ((v.SH r).comp (v.SH s)).map f.obj ∘ₒ (addB v e B).obj.hom := by
  have : (addB v e D).hom ∘ᵦ v.twHom t f =
      (v.twHom r (v.twHom s f)) ∘ᵦ (addB v e B).hom :=
    Bundle.Hom.ext_fiber rfl
  exact congrArg Bundle.Hom.obj this

def shAdd (e : t = r + s) :
    (v.SH t).NatIso ((v.SH r).comp (v.SH s)) :=
  extendIso (fun B => (addB v e B).obj) (addB_nat v e)

@[expose] def twAdd (e : t = r + s) (B : A.Bundle) :
    v.tw t B ≅ᵦ v.tw r (v.tw s B) :=
  ⟨(v.shAdd e).app B.obj, .refl B.fiber, by
    rw [shAdd, extendIso_app
      (F := v.SH t) (G := (v.SH r).comp (v.SH s))
      (fun B => (addB v e B).obj) (addB_nat v e) B]
    exact (addB v e B).comm⟩

@[simp] theorem twAdd_obj (e : t = r + s) (B : A.Bundle) :
    (v.twAdd e B).obj = (v.shAdd e).app B.obj := rfl

@[simp] theorem twAdd_fiber (e : t = r + s) (B : A.Bundle) :
    (v.twAdd e B).fiber = .refl B.fiber := rfl

theorem shAdd_natural (e : t = r + s) {X Y : A.C.Obj} (f : X ⟶ₒ Y) :
    ((v.shAdd e).app Y).hom ∘ₒ (v.SH t).map f =
      (v.SH r).map ((v.SH s).map f) ∘ₒ ((v.shAdd e).app X).hom :=
  (v.shAdd e).naturality _

theorem enter_add (hr : r ≤ 0) (hs : s ≤ 0) (e : t = r + s) (X) :
    v.enter hs X ∘ₒ v.enter hr ((v.SH s).obj X) ∘ₒ ((v.shAdd e).app X).hom =
      v.enter (e.trans_le (add_nonpos hr hs)) X := by
  let α : (v.SH t).NatTrans (v.SH s) :=
    ((v.enterNat hr).whiskerRight (v.SH s)).comp (v.shAdd e).hom
  have h : (v.enterNat hs).comp α = v.enterNat (e.trans_le (add_nonpos hr hs)) := by
    apply nat_ext
    intro B
    have : (v.enterHom hs B) ∘ᵦ v.enterHom hr (v.tw s B) ∘ᵦ (v.twAdd e B).hom =
        v.enterHom (e.trans_le (add_nonpos hr hs)) B := Bundle.Hom.ext_fiber rfl
    exact congrArg Bundle.Hom.obj this
  exact congrArg (fun β => β.app X) h

/-- Transition between arbitrary shifts. -/
@[expose] def transNat (h : s ≤ t) : (v.SH s).NatTrans (v.SH t) :=
  ((v.enterNat (sub_nonpos.mpr h)).whiskerRight (v.SH t)).comp
    (v.shAdd (sub_add_cancel s t).symm).hom

@[expose] def transition (h : s ≤ t) (X : A.C.Obj) :
    (v.SH s).obj X ⟶ₒ (v.SH t).obj X := (v.transNat h).app X

@[expose] def transHom (h : s ≤ t) (B : A.Bundle) : v.tw s B ⟶ᵦ v.tw t B :=
  v.enterHom (sub_nonpos.mpr h) (v.tw t B) ∘ᵦ (v.twAdd (sub_add_cancel s t).symm B).hom

@[simp] theorem transHom_obj (h : s ≤ t) (B) :
    (v.transHom h B).obj = v.transition h B.obj := rfl

@[simp] theorem transHom_fiber (h : s ≤ t) (B) :
    (v.transHom h B).fiber = B.fiber.id := rfl

theorem transition_injective (h : s ≤ t) {X : A.C.Obj} (hX : TF X) :
    Injective (v.transition h X) :=
  (v.transHom h (.mkObj A X hX)).injective_iff.mp injective_id

theorem transition_natural (h : s ≤ t) {X Y : A.C.Obj} (f : X ⟶ₒ Y) :
    v.transition h Y ∘ₒ (v.SH s).map f = (v.SH t).map f ∘ₒ v.transition h X :=
  (v.transNat h).naturality _

@[simp] theorem transition_refl (t : ℝ) (X) :
    v.transition (le_refl t) X = ((v.SH t).obj X).id := by
  have : v.transNat (le_refl t) = .id _ := by
    apply nat_ext
    intro B
    have : v.transHom (le_refl t) B = (v.tw t B).id := Bundle.Hom.ext_fiber rfl
    exact congrArg Bundle.Hom.obj this
  exact congrArg (fun β => β.app X) this

theorem transition_comp (hr : r ≤ s) (hs : s ≤ t) (X) :
    v.transition hs X ∘ₒ v.transition hr X = v.transition (hr.trans hs) X := by
  have : (v.transNat hs).comp (v.transNat hr) = v.transNat (hr.trans hs) := by
    apply nat_ext
    intro B
    have : v.transHom hs B ∘ᵦ v.transHom hr B = v.transHom (hr.trans hs) B :=
      Bundle.Hom.ext_fiber rfl
    exact congrArg Bundle.Hom.obj this
  exact congrArg (fun β => β.app X) this

theorem enter_transition (hs : s ≤ t) (ht : t ≤ 0) (X) :
    v.enter ht X ∘ₒ v.transition hs X = v.enter (hs.trans ht) X := by
  unfold transition transNat
  exact v.enter_add (sub_nonpos.mpr hs) ht (sub_add_cancel s t).symm X

theorem transition_eq (hr : r ≤ 0) (e : t = r + s) (X) :
    v.transition (e.trans_le (add_le_of_nonpos_left hr)) X =
      v.enter hr ((v.SH s).obj X) ∘ₒ ((v.shAdd e).app X).hom := by
  have he : r = t - s := (eq_sub_of_add_eq e.symm)
  subst r
  rfl

@[simp] theorem range_transition (h : s ≤ t) (X) :
    (v.transition h X).range = v.ideal (t-s) ((v.SH t).obj X) := by
  have e : s = -(t-s) + t := by rw [neg_sub, sub_add_cancel]
  rw [v.transition_eq (neg_nonpos.mpr (sub_nonneg.mpr h)) e, Hom.range_comp,
    Iso.range_hom, Hom.map_top, v.ideal_eq (sub_nonneg.mpr h)]

theorem transition_via_map (hs : s ≤ 0) (e : t = r + s) (X) :
    v.transition (e.trans_le (add_le_of_nonpos_right hs)) X =
      (v.SH r).map (v.enter hs X) ∘ₒ ((v.shAdd e).app X).hom := by
  let h := e.trans_le (add_le_of_nonpos_right hs)
  have : v.transNat h = ((v.enterNat hs).whiskerLeft (v.SH r)).comp (v.shAdd e).hom := by
    apply nat_ext
    intro B
    have : v.transHom h B = v.twHom r (v.enterHom hs B) ∘ᵦ (v.twAdd e B).hom :=
      Bundle.Hom.ext_fiber rfl
    exact congrArg Bundle.Hom.obj this
  exact congrArg (fun β => β.app X) this

theorem transition_short (h : s ≤ t) {X : A.C.Obj} (hX : TF X) :
    (v.transition h X).Short (v.proj (t-s) ((v.SH t).obj X)) :=
  ⟨v.transition_injective h hX, by rw [Hom.Exact, range_transition, ker_proj],
    v.proj_surjective _ _⟩

theorem map_enter_range (r : ℝ) (hs : s ≤ 0) (X) :
    ((v.SH r).map (v.enter hs X)).range = (v.enter hs ((v.SH r).obj X)).range := by
  have h := (v.transition_via_map hs (Eq.refl (r+s)) X).symm.trans
    (v.transition_eq hs (add_comm r s) X)
  simpa [Hom.range_comp] using congrArg Hom.range h

/-! ## Equivalence -/

@[expose] def shUndo (t : ℝ) : ((v.SH (-t)).comp (v.SH t)).NatIso (.id A.C) :=
  (v.shAdd (neg_add_cancel t).symm).symm.trans v.shZero

@[expose] def unSh (t : ℝ) {X Y : A.C.Obj}
    (f : (v.SH t).obj X ⟶ₒ (v.SH t).obj Y) : X ⟶ₒ Y :=
  ((v.shUndo t).app Y).hom ∘ₒ (v.SH (-t)).map f ∘ₒ ((v.shUndo t).app X).symm.hom

theorem mapSH_eq_iff (t : ℝ) {X Y : A.C.Obj} (f : X ⟶ₒ Y)
    (g : (v.SH t).obj X ⟶ₒ (v.SH t).obj Y) :
    (v.SH (-t)).map ((v.SH t).map f) = (v.SH (-t)).map g ↔ f = v.unSh t g := by
  have h := (v.shUndo t).naturality f
  rw [unSh, ← Hom.assoc, ← Hom.cancel_right ((v.shUndo t).app X).bijective.2,
    Hom.assoc, Iso.symm_hom_comp, Hom.comp_id]
  change _ ↔ ((AddFun.id A.C).map f) ∘ₒ _ = _
  rw [← h, Hom.cancel_left ((v.shUndo t).app Y).bijective.1]
  rfl

@[simp] theorem unSh_map (t : ℝ) {X Y : A.C.Obj} (f : X ⟶ₒ Y) :
    v.unSh t ((v.SH t).map f) = f :=
  ((v.mapSH_eq_iff t f _).mp rfl).symm

instance (t : ℝ) : (v.SH t).Faithful where
  injective_map h := (show LeftInverse _ _ from (v.unSh_map t)).injective h

@[simp] theorem map_unSh (t : ℝ) {X Y : A.C.Obj}
    (f : (v.SH t).obj X ⟶ₒ (v.SH t).obj Y) :
    (v.SH t).map (v.unSh t f) = f :=
  (v.SH (-t)).injective_map ((v.mapSH_eq_iff t _ _).mpr rfl)

instance (t : ℝ) : (v.SH t).Full where
  surjective_map f := ⟨_, v.map_unSh t f⟩

instance (t : ℝ) : (v.SH t).EssSurj where
  essSurj X := ⟨(v.SH (-t)).obj X,
    ⟨((v.shAdd (add_neg_cancel t).symm).symm.trans v.shZero).app X⟩⟩

end OAI.NumberTheory.BSD.AC.BarePlace
