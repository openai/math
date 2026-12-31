module

public import OAI.NumberTheory.Langlands.Calibration.Region
public import OAI.NumberTheory.Langlands.Calibration.ProbeOps

/-!
# Tools for gains on regions

(In `Automatic`: `Region.ofThick`.)
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open _root_.CategoryTheory Limits
open scoped ZeroObject

variable {C : TriCat.{0}} {A : Ac.{0}} [Tensor A] {S : ActionA C.ac A}

namespace Region

public section

variable (r : Region S)

lemma ext {X Y Z : r.cat} : r.cat.ext X Y Z ↔ C.ext X.obj Y.obj Z.obj := r.stable.full_ext

lemma susp {X Y : r.cat} : r.cat.susp X Y ↔ C.susp X.obj Y.obj := by
  refine ⟨fun h ↦ h.map r.exact_ι, fun h ↦ ?_⟩
  apply TriCat.ext.susp _ (isZero_zero r.cat)
  exact r.ext.mpr (h.ext.of_iso (.refl _)
    (r.exact_ι.isZero (isZero_zero r.cat)).isoZero.symm (.refl _))

lemma shift {X : C} (x : r X) (n : ℤ) : r (C.shift X n) := by
  refine TriCat.shift_ind ?_ (fun n ↦ (r.stable.susp (C.susp_shift X n)).symm) n
  simpa

def up {X Y : r.cat} (e : X.obj ≅ Y.obj) : X ≅ Y :=
  ⟨⟨e.hom⟩, ⟨e.inv⟩, r.ext_mor (X := r.cat.pack X) e.hom_inv_id,
    r.ext_mor (X := r.cat.pack Y) e.inv_hom_id⟩

def extend (v : r.cat → ℝ) (X : C) : ℝ := by
  classical
  exact if h : r X then v ⟨X, h⟩ else 0

@[simp] lemma extend_obj (v : r.cat → ℝ) (X : r.cat) : r.extend v X.obj = v X := by
  rw [extend, dite_eq_left (show r X.obj from X.property)]
  rfl

lemma extend_not (v : r.cat → ℝ) {X : C} (h : ¬r X) : r.extend v X = 0 := by
  simp [extend, h]

end

variable (r : Region S) (e : ActionShift S)

private def suspF : AF r.cat.ac r.cat.ac where
  obj X := ⟨e.shift (r.incl X), (r.stable.susp (e.susp _)).mpr X.property⟩
  map f := ⟨e.shift.map (r.incl.map f)⟩
  map_aid X := r.ext_mor (e.shift.map_aid (r.incl X))
  map_seq f g := r.ext_mor (e.shift.map_seq (r.incl.map f) (r.incl.map g))
  map_add f g := r.ext_mor (e.shift.map_add (r.incl.map f) (r.incl.map g))

private def suspData : ActionShift r.action where
  shift := r.suspF e
  equiv := by
    have := e.equiv
    refine ⟨⟨fun h ↦ ?_⟩, ⟨fun g ↦ ?_⟩, ⟨fun Y ↦ ?_⟩⟩
    · exact ObjectProperty.hom_ext _ <| e.shift.untri.map_injective congr(($h).hom)
    · exact ⟨⟨e.shift.untri.preimage g.hom⟩,
        ObjectProperty.hom_ext _ (e.shift.untri.map_preimage g.hom)⟩
    · obtain ⟨X, h⟩ := r.cat.exists_loop Y
      exact ⟨X, (r.susp.mpr (e.susp _)).iso h⟩
  susp X := r.susp.mpr (e.susp _)
  full f g h := e.full (r.incl.map f) (r.incl.map g) (r.incl.map h)
  tri t := e.tri t
  rot t := e.rot t
  extend f g t := by
    obtain ⟨h, w⟩ := e.extend (r.incl.map f) (r.incl.map g) t
    exact ⟨⟨h⟩, w⟩
  complete a b t u p := by
    obtain ⟨c, s, v⟩ := e.complete (r.incl.map a) (r.incl.map b) t u (congrArg r.incl.map p)
    exact ⟨⟨c⟩, r.ext_mor s, r.ext_mor v⟩
  move := ⟨fun X a ↦ r.upIso (e.move.app (r.incl X) a),
    fun f g ↦ r.ext_mor (e.move.natural (r.incl.map f) g)⟩
  map_full a t := e.map_full a t

public lemma regular [Abel A] [Measured A] (h : Regular S) : Regular r.action :=
  ⟨⟨r.suspData h.shift.some⟩, fun X a b p ↦ ⟨r.upIso (h.uniform (r.incl X) a b p).some⟩⟩

end Region

public section

variable [Abel A] [Measured A] {r s : Region S} {w : C → ℝ}

lemma Region.Gains.congr (h : r.Gains w) {v : C → ℝ} (p : ∀ X, r X → w X = v X) :
    r.Gains v := by
  unfold Gains
  rw [← show (fun X : r.cat ↦ w X.obj) = (fun X ↦ v X.obj) from
    funext fun X ↦ p _ X.property]
  exact h

lemma Probe.extend {v : r.cat → ℝ} (h : Probe r.action v) : r.Gains (r.extend v) := by
  unfold Region.Gains
  simpa only [Region.extend_obj]

variable [TensorMeasured A] [Law.Calc]

lemma Probe.gains (h : Probe S w) (r : Region S) : r.Gains w :=
  h.pull r.exact_ι (BiAF.Like.refl (S.pre r.incl (AF.id A)))

lemma Region.Gains.toProbe (h : r.Gains w) (p : ∀ X, r X) : Probe S w := by
  let F := r.stable.lift (𝟭 C.Obj) p
  have t : TriCat.Exact (D := r.cat) F := fun _ _ _ _ _ ↦ id
  exact h.pull t (BiAF.Like.refl (S.post t.af))

lemma Region.Gains.mono (h : s.Gains w) (p : r ≤ s) : r.Gains w := by
  let F : r.cat ⥤ s.cat := s.stable.lift r.ι (fun X ↦ p _ X.property)
  have t : TriCat.Exact F := fun _ _ _ _ _ ↦ id
  exact h.pull t (BiAF.Like.refl (r.action.post t.af))

namespace Region.Gains

lemma iso_mem (h : r.Gains w) {X Y : C} (i : X ≅ Y) (x : r X) : w X = w Y :=
  h.iso (r.up (X := ⟨_, x⟩) (Y := ⟨_, r.stable.of_iso x i⟩) i)

lemma chi_eq (h : r.Gains w) (X : r.cat) :
    chi (fun Y : r.cat ↦ w Y.obj) X = chi w X.obj := by
  apply finsum_congr
  intro n
  exact congrArg (_ * ·) (h.iso_mem (r.exact_ι.shift X n).some (r.cat.shift X n).property)

set_option backward.isDefEq.respectTransparency.types false in
lemma charge_mem (h : r.Gains w) {X Y Z} (e : C.ext X Y Z) (x : r X) (z : r Z) :
    chi w Y = chi w X + chi w Z := by
  have eq := h.charge ((r.ext (X := ⟨_, x⟩) (Y := ⟨_, r.stable.mid e x z⟩)
    (Z := ⟨_, z⟩)).mpr e)
  rwa [h.chi_eq, h.chi_eq, h.chi_eq] at eq

lemma nonneg_mem (h : r.Gains w) {X} (x : r X) : 0 ≤ w X := h.nonneg ⟨X, x⟩

lemma triangle_mem (h : r.Gains w) {X Y Z} (e : C.ext X Y Z) (x : r X) (z : r Z) :
    w Y ≤ w X + w Z :=
  h.triangle ((r.ext (X := ⟨_, x⟩) (Y := ⟨_, r.stable.mid e x z⟩)
    (Z := ⟨_, z⟩)).mpr e)

end Region.Gains

end

end OAI.NumberTheory.Langlands.Calibration
