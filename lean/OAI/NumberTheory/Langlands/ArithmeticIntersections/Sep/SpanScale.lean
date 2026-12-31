module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Catalog.Spans
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleLMS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Quiz.QuizTransport
import OAI.NumberTheory.Langlands.Row.GateVia
import OAI.NumberTheory.Langlands.LMS.Basic

/-! Spanning places persist under degree scaling and local scaling. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
noncomputable section

open scoped Ac
open Filter

section

variable {C D : Ac.{0}}
  [Tensor C] [Rows C] [Tensor D] [Rows D]
  (F : RowFun C D) (A : Row C) (I : Type) [Finite I] [Nonempty I]

private def twist : (F.row (A.reps I)).Iso ((F.row A).reps I) where
  toIsoA := (F.iso (A.repsIso I)).trans ((F.row A).repsVia F.toAF (.refl _) I)
  same := .rfl

variable [QLinear C] [QLinear D]

private theorem twist_gate (g : MatIso I I) :
    (F.rowIso (A.gate g)).trans (twist F A I) =
      (twist F A I).trans ((F.row A).gate g) := by
  apply Row.Iso.ext
  let v := (F.row A).repsVia F.toAF (W := A.obj) (.refl _) I
  change F.map ((A.repsIso I).hom ≫ₐ bipro.scalar A.obj g.mat ≫ₐ (A.repsIso I).inv) ≫ₐ
      F.map (A.repsIso I).hom ≫ₐ v.hom =
      (F.map (A.repsIso I).hom ≫ₐ v.hom) ≫ₐ ((F.row A).gate g).hom
  rw [← Mor.seq_assoc, ← AF.map_seq, Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom,
    Mor.seq_aid, AF.map_seq, Mor.seq_assoc, Mor.seq_assoc, Row.repsVia_gate]

variable {S : LMS C} {T : LMS D} {d : ℝ} (m : LMS.Resize (0 : S.Section) d (T.pull F))

private theorem scaleTransport : Quiz.Transport (pure ()) d
    (S := fun _ => S) (A := fun _ => A)
    (fun x y => T.act (twist F A I) (m (x ())) = y) where
  pos := m.pos
  zero := by
    change T.act _ (m ((0 : S.Section) _)) = _
    rw [m.map_center]
    exact T.act_zero _
  shifts := by
    rintro x _ rfl s
    rw [m.map_shift]
    exact T.act_shift ..
  joins := by
    rintro x x' _ _ rfl rfl
    rw [m.map_sup]
    exact T.act_sup ..
  gates := by
    rintro x _ rfl g
    rw [LMS.gate, LMS.gate, m.map_act, LMS.pull_act,
      ← T.act_trans, ← T.act_trans, twist_gate]
  ranks := by
    rintro x _ rfl
    apply tendsto_const_nhds.congr
    rintro ⟨⟩
    rw [T.rk_act]
    convert m.rk_eq (x ()) using 1
    simp
  dists := by
    rintro x x' _ _ rfl rfl
    apply tendsto_const_nhds.congr
    rintro ⟨⟩
    rw [T.dist_act]
    exact m.dist_eq _ _
  double := by
    rintro x _ rfl
    apply tendsto_const_nhds.congr
    rintro ⟨⟩
    rw [← T.act_mul]
    have h := m.dist_zero (S.mul (x ()) (x ()))
    rw [m.map_mul, LMS.pull_mul] at h
    have h0 {X Y} (e : Row.Iso X Y) (x : T X) : dist (T.act e x) 0 = dist x 0 := by
      rw [← T.act_zero e, T.dist_act]
    rw [h0]
    exact (h0 (F.mulIso ..) _).symm.trans h

include m in
theorem Parcel.resize {t} {p : Parcel} (h : p.Won S A t) :
    p.Won T (F.row A) (d*t) := by
  obtain ⟨x,h⟩ := h
  exact ⟨_, (scaleTransport F A p.I m).wins (x := fun _ => x)
      (y := fun i => T.act _ (m (x i))) (fun _ => rfl) (fun _ => h)⟩

end

namespace Catalog

open Arith
variable [LMS.CompletionTheory.{0}] {R : Arith} {v : R.Place}
  {c d : {x : ℝ // 0 < x}} {w : (R.scale c).Place}
  {k : Catalog}

theorem Spans.scale (h : k.Spans v) (s : v.Scales w d) : k.Spans w := by
  intro i t ht
  obtain ⟨A,ha,hr,h⟩ := h i (t/d) (div_pos ht d.2)
  refine ⟨(R.scaleRow c).row A, (A.bdl.scale_neutral c).mpr ha, hr, ?_⟩
  exact mul_div_cancel₀ t d.2.ne' ▸ Parcel.resize (R.scaleRow c) A s.resize h

theorem Open.scale (h : k.Open R) (c) : k.Open (R.scale c) := by
  obtain ⟨v,h⟩ := h
  exact ⟨_,h.scale (v.scales_scale c)⟩

omit [LMS.CompletionTheory] in
private theorem scale_inv (R : Arith) (c : {x : ℝ // 0 < x}) :
    (R.scale c).scale c⁻¹ = R := by
  unfold Arith.scale
  cases R
  congr
  funext X
  exact inv_mul_cancel_left₀ c.2.ne' _

theorem Open.unit (h : k.Open R) : ∃ v : R.Place, k.Spans v ∧ v.weight = 1 := by
  obtain ⟨v,h⟩ := h
  let c : {x : ℝ // 0 < x} := ⟨v.weight, v.weight_pos⟩
  have h' := h.scale (v.scales_scale c)
  have h'' := h'.scale ((v.scale c).scales_scaleRaw c⁻¹)
  rw [← scale_inv R c]
  exact ⟨_, h'', inv_mul_cancel₀ v.weight_pos.ne'⟩

end Catalog
end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
