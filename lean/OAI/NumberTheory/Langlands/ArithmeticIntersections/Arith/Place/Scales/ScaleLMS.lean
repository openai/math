module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleRow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleLat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateSystem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem
public import OAI.NumberTheory.Langlands.LMS.ResizeAPI
public import OAI.NumberTheory.Langlands.LMSPull
import OAI.NumberTheory.Langlands.LMS.ResizeRel
import OAI.NumberTheory.Langlands.LMS.Embedding

/-!
# LMS transport under scaling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales

variable {R : Arith} {c d : {x : ℝ // 0 < x}}
  {v : R.Place} {w : (R.scale c).Place} (h : v.Scales w d)

variable {A B : Row R.B}

def rowLat (h : v.Scales w d) (A : Row R.B) :
    v.Lat A.bdl ≃o w.Lat ((R.scaleRow c).row A).bdl := h.lat

lemma act (i : A.Iso B) (x : v.Lat A.bdl) :
    h.rowLat B (Lat.act i.toIsoA x) =
    Lat.act ((R.scaleRow c).rowIso i).toIsoA (h.rowLat A x) :=
  Lat.ext (Form.scale_reframe c x.form (R.gen.iso i.toIsoA))

private lemma pull_sum (T : LMS (R.scale c).B) (k : A.Same B) (x y) :
    (T.pull (R.scaleRow c)).sum k x y = T.sum ((R.scaleRow c).same k) x y := by
  rw [LMS.pull_sum, scaleRow_sumIso]
  exact T.act_refl _

private lemma pull_mul (T : LMS (R.scale c).B)
    (x : T ((R.scaleRow c).row A)) (y : T ((R.scaleRow c).row B)) :
    (T.pull (R.scaleRow c)).mul x y = T.mul x y :=
  T.act_refl (T.mul x y)

private lemma exists_resize {f g} (hf : v.IsState f) (hg : w.IsState g)
    (eq : ∀ X, g X = d * f X) (s : v.StateModel f) (t : w.StateModel g) :
    ∃ r : LMS.Resize (0 : s.system.Section) d (t.system.pull (R.scaleRow c)),
      ∀ {A : Row R.B} (x : v.Lat A.bdl), r (s.hom x.inRaw) =
        t.hom (h.rowLat A x).inRaw := by
  let P : LMS.ResizeRel s.system (t.system.pull (R.scaleRow c)) d := {
    has := fun {A} a b => ∃ x : v.Lat A.bdl, s.hom x.inRaw = a ∧
      t.hom (h.rowLat A x).inRaw = b
    pos := d.prop
    rk_rel := by
      rintro A _ _ ⟨x, rfl, rfl⟩
      have hs : stateValue g (h.rowLat A x) = d * stateValue f x := h.state x hf hg eq
      exact (t.value _).trans (by rw [hs, RowFun.row_dim, s.value, mul_div_assoc])
    left := by
      intro A
      apply (s.dense A).mono
      rintro _ ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := Lat.bijective_inRaw.2 x
      exact ⟨_, x, rfl, rfl⟩
    right := by
      intro A
      apply (t.dense ((R.scaleRow c).row A)).mono
      rintro _ ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := Lat.bijective_inRaw.2 x
      obtain ⟨x, rfl⟩ := (h.rowLat A).surjective x
      exact ⟨_, x, rfl, rfl⟩
    zero A := ⟨0, s.hom.map_zero A, t.hom.map_zero _⟩
    inf := by
      rintro A _ _ _ _ ⟨x, rfl, rfl⟩ ⟨y, rfl, rfl⟩
      refine ⟨x ⊓ y, s.hom.map_inf x.inRaw y.inRaw, ?_⟩
      rw [map_inf, Lat.inRaw_inf, t.hom.map_inf]
    shift := by
      rintro A _ _ ⟨x, rfl, rfl⟩ b
      refine ⟨BT.shift x b, s.hom.map_shift x.inRaw b, ?_⟩
      rw [show h.rowLat A _ = BT.shift (h.rowLat A x) (d*b) from h.lat_shift x b,
        Lat.inRaw_shift, t.hom.map_shift]
    act := by
      rintro A B _ _ ⟨x, rfl, rfl⟩ e
      refine ⟨Lat.act e.toIsoA x, s.hom.map_act e x.inRaw, ?_⟩
      rw [h.act]
      exact t.hom.map_act ((R.scaleRow c).rowIso e) _
    sum := by
      rintro A B _ _ _ _ ⟨x, rfl, rfl⟩ ⟨y, rfl, rfl⟩ k
      refine ⟨x.bip y, s.hom.map_sum k x.inRaw y.inRaw, ?_⟩
      rw [pull_sum, show h.rowLat k.sum (x.bip y) = (h.rowLat A x).bip (h.rowLat B y) from
        h.lat_bip x y]
      exact t.hom.map_sum _ _ _
    mul := by
      rintro A B _ _ _ _ ⟨x, rfl, rfl⟩ ⟨y, rfl, rfl⟩
      refine ⟨x.tensor y, s.hom.map_mul x.inRaw y.inRaw, ?_⟩
      rw [pull_mul, show h.rowLat (A * B) (x.tensor y) =
          (h.rowLat A x).tensor (h.rowLat B y) from h.lat_tensor x y]
      exact t.hom.map_mul _ _
  }
  obtain ⟨r, rr⟩ := P.exists_resize
  exact ⟨r, fun x => rr ⟨x, rfl, rfl⟩⟩

section Eval
variable [LMS.RevalueAPI.{0}] (e : v.Eval) (e' : w.Eval)
    (len : ∀ X, e'.len X = d * e.len X)

include h len in
private lemma exists_resizeEval :
    ∃ r : LMS.Resize (0 : e.system.Section) d (e'.system.pull (R.scaleRow c)),
      ∀ {A : Row R.B} (x : v.Lat A.bdl), r (e.pt x) = e'.pt (h.rowLat A x) :=
  exists_resize h e.isState e'.isState len e.isState.model e'.isState.model

/-- Evaluated LMS resize carrying scaled raw points. -/
@[no_expose] def resizeEval :
    LMS.Resize (0 : e.system.Section) d (e'.system.pull (R.scaleRow c)) :=
  (exists_resizeEval h e e' len).choose

lemma resizeEval_pt (x : v.Lat A.bdl) :
    resizeEval h e e' len (e.pt x) = e'.pt (h.rowLat A x) :=
  (exists_resizeEval h e e' len).choose_spec x

end Eval

variable [LMS.CompletionTheory.{0}]

private def model (v : R.Place) : v.StateModel v.normState where
  system := v.system
  hom := v.rawEmb.toHom
  value x := by rw [stateValue_norm]; exact x.rank_pt
  dense := v.denseRange_rawEmb

private lemma exists_resizeNorm :
    ∃ r : LMS.Resize (0 : v.system.Section) d (w.system.pull (R.scaleRow c)),
      ∀ {A : Row R.B} (x : v.Lat A.bdl), r x.pt = (h.rowLat A x).pt := by
  refine exists_resize h v.normState_isState w.normState_isState ?_ (model v) (model w)
  intro X
  by_cases hx : w.IsLocal X
  · rw [w.normState_local hx, v.normState_local ((h.isLocal_iff X).mp hx)]
    exact h.len X
  erw [normState, normState, ite_eq_right hx, ite_eq_right (mt (h.isLocal_iff X).mpr hx), mul_zero]

/-- Local LMS resize carrying scaled raw points. -/
@[no_expose] def resize :
    LMS.Resize (0 : v.system.Section) d (w.system.pull (R.scaleRow c)) :=
  (exists_resizeNorm h).choose

lemma resize_pt (x : v.Lat A.bdl) :
    resize h x.pt = (h.rowLat A x).pt :=
  (exists_resizeNorm h).choose_spec x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales
