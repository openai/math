module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.LocalLMS
public import OAI.NumberTheory.Langlands.BsRows
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Modify
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenPP
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PathUnit

/-!
# Uniqueness of local realization over an arithmetic map

A local embedding respecting old rows is determined: it must take
a positive local modification to the image form. In particular this
recovers the entire place. We use this to skip local tracking in an
arithmetic ultrapower construction.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
open Place

variable {R S : Arith}

private theorem ext_path_nonneg {v w : R.Place} (hw : v.weight = w.weight)
    (he : ∀ t : ℝ, 0 ≤ t → v.path t = w.path t) : v = w := by
  have eq : v.path = w.path := by
    funext t
    rcases le_total 0 t with h|h
    · exact he t h
    have e : v.pathAdd (-t) = w.pathAdd (-t) := he _ (neg_nonneg.mpr h)
    have a : v.pathAdd t + v.pathAdd (-t) = 0 := by rw [← map_add, add_neg_cancel, map_zero]
    have b : w.pathAdd (-t) + w.pathAdd t = 0 := by rw [← map_add, neg_add_cancel, map_zero]
    rw [e] at a
    exact left_neg_eq_right_neg a b
  cases v; cases w; cases eq; cases hw; rfl

variable [LMS.CompletionTheory.{0}] [BsClosed R]
  (m : Map R S) {v : R.Place} {w : S.Place}
  (e : (v.system.pull R.bs.inclR).Embedding
    (w.system.pull (R.bs.inclR.seq m.bundleR)))
  (hw : w.weight = v.weight)

include hw

private theorem image_form {A : Row R.Bs} {x : v.Lat A.asB.bdl} (hx : 0 ≤ x)
    {y : w.Lat (m.bundle A.asB.bdl)} (he : e x.pt = y.pt) :
    m.form x.form = y.form := by
  obtain ⟨B, f, i, hi, hz⟩ := positive_modification A x hx
  have hm := congrArg m.form hz
  rw [m.form_reframe, m.form_bundle] at hm
  have hj := m.gen_bundleAF_map (R.bs.inclR.map f)
  rw [hi] at hj
  have h := local_form e (A := A) (B := B) (by trivial) f hw (fun _ => m.deg_eq _) he
    i hi (m.g.iso i) hj hz
  have hh := congrArg (·.reframe (m.g.iso i).symm) (hm.trans h.symm)
  simpa [← Form.reframe_trans, Form.reframe_refl] using hh

include e

theorem place_of_embedding : m.place v = w := by
  apply ext_path_nonneg (m.weight_place v |>.trans hw.symm)
  intro t ht
  have h := m.image_form e hw (A := 1) (le_shift 0 ht)
    (y := shift 0 t) (by rw [Lat.pt_shift, Lat.pt_shift, Lat.pt_zero, Lat.pt_zero, e.map_shift,
      e.map_zero])
  rw [Lat.form_shift, Lat.form_shift, Lat.form_zero, Lat.form_zero, ← m.form_bundle] at h
  have tz := m.path_place v 0
  rw [Place.path_zero, Place.path_zero] at tz
  have he : R.unit.form.shift v t = v.path t := add_zero (v.path t : R.UnitForm)
  have hf : S.unit.form.shift w t = w.path t := add_zero (w.path t : S.UnitForm)
  rw [m.path_place, ← he]
  erw [h, Form.shift_reframe, ← tz]
  exact hf

omit hw

private theorem image_pt [Complete S] (h : m.place v = w) (A : Row R.Bs)
    (x : v.Lat A.asB.bdl) :
    e x.pt = (m.lat h x).pt := by
  have hw : w.weight = v.weight := h ▸ m.weight_place v
  obtain ⟨a,ha,_⟩ := x.isScalarBound_pt
  obtain ⟨y,hy⟩ := local_has_lat e (shift x a)
  have hx : 0 ≤ shift x a := by
    rw [← Lat.pt_le, Lat.pt_shift, Lat.pt_zero]
    simpa using shift_mono ha (le_refl a)
  have ey : m.lat h (shift x a) = y :=
    Lat.ext (m.image_form e hw hx hy)
  rw [← ey, m.lat_shift, Lat.pt_shift, Lat.pt_shift, e.map_shift] at hy
  simpa using congrArg (fun z => shift z (-a)) hy

theorem eq_loc [Complete S] (h : m.place v = w) (A : Row R.Bs)
    (x : v.system.pull R.bs.inclR A) : e x = m.loc h x := by
  induction x using (v.denseRange_pt A.asB).induction_on with
  | hp => exact isClosed_eq (e.continuous _) ((m.loc h).continuous _)
  | ih y => exact (m.image_pt e h A y).trans (m.loc_pt h y).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
