module
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Reading
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Cone
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.GeometryBasic

/-!
# First diagram

Choose for bare and column cuts the corresponding horizontal queries.
The readout lemma specializes to these and gives base and color properties.
One more type of query gives pair incidence.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open Filter OAI.NumberTheory.HeckeWeil.AR Jet FA First

variable {v : QRow ℕ} {k : ℕ}

namespace Query
variable {g : ℕ} {E : Curve} {P Q : E.Point KB}

lemma inks_empty : (axis (.empty : Mask g (E.Point KB))).Inks k :=
  ⟨trivial, fun _ => (fieldLabels E k).zero_mem⟩

lemma attached_empty {r : Frame g} :
    (axis (.empty : Mask g (E.Point KB))).Attached r .empty :=
  .inl ⟨rfl, .inl rfl⟩

lemma inks_column (hv : Probe (Finset.range g) v) (hp : P ∈ fieldLabels E k) :
    (column (g := g) v P).Inks k :=
  ⟨valid_column hv _, all_column hp _⟩

lemma inks_pair (hp : P ∈ fieldLabels E k) (hq : Q ∈ fieldLabels E k)
    (i j : Fin g) : (axis (.pair i j P Q)).Inks k :=
  ⟨trivial, Mask.all_pair (fieldLabels E k).zero_mem hp hq i j⟩

end Query

namespace Study
variable (s : Study)

/-- First diagram. -/
@[expose] def D : Diagram s.E s.L where
  stem := s.stem
  root x := {
    bare := s.swatch x (.axis .empty) 1
    bareC _ c := s.swatchC x c (.axis .empty) 1
  }
  shoot x v := {
    cone P := s.swatch x (.column v P)
    coneC _ c P := s.swatchC x c (.column v P)
  }

abbrev arena := s.D.arena s.p s.X.cost s.X.delta

lemma flip (hv : Probe s.p.axes v) (P : s.Pt) (x : TI) :
    (s.D.shoot x (-v)).cone (-P) = (s.D.shoot x v).cone P :=
  congrArg (s.swatch x) (Query.column_flip hv.toPrimitive P)

end Study

variable {A B : Box} {x : TI} {β : ℝ}

namespace Hatch
variable {s : Study} {j : s.Ax} {P : s.Pt} (h : Hatch s x)

/-- Axis ready for unary readout. -/
structure Focus (j : s.Ax) (v : QRow ℕ) : Prop where
  probe : Probe s.p.axes v
  row : h.r.row j = v

/-- Residual packets. -/
abbrev packet (B : Box) : h.Batch :=
  fun i => (h.page i).packet (s.p.w x) B Set.univ

/-- Residual cones. -/
abbrev cone (j : s.Ax) (P : s.Pt) (β : ℝ) (B : Box) : h.Batch :=
  fun i => (h.page i).cone (s.p.w x) j Set.univ P β B

section
variable [GeometryAPI]

private lemma dye_empty (hw : B.mass ≤ s.p.w x) (c : Find.Color s.E) :
    h.dye c .empty 1 B B.h =
      h.take (fun i => (h.page i).packet (s.p.w x) B (colorsOf _ c)) := by
  apply h.take_congr
  refine .of_forall fun i => ?_
  rw [Mask.coef_empty]
  exact (h.valid i).geo.level_zero_self hw _ (named_horiz (fun _ => (s.E.rational _).zero_mem))

variable [ProjectionAPI]

lemma digit_read (q : Nat.Primes) {t : ℝ} (ht : 0 ≤ t) :
    (s.arena x).digit q t =
      h.take (fun i => (s.tape i).pcut (h.page i).dim q t (s.p.w x)) :=
  h.stem_digit q ht

lemma bare (hw : B.mass ≤ s.p.w x) :
    (s.D.root x).bare B = h.take (h.packet B) :=
  (h.swatch hw Query.test_empty Query.attached_empty one_pos).trans (h.dye_empty hw .all)

lemma bareC (hw : B.mass ≤ s.p.w x) (c : FA.Color s.E k) :
    (s.D.root x).bareC k c B =
      h.take (fun i => (h.page i).packet (s.p.w x) B (colorsOver _ c)) :=
  (h.swatchC hw Query.inks_empty Query.attached_empty one_pos c).trans (h.dye_empty hw _)

include h

lemma bare_rank (hw : B.mass ≤ s.p.w x) :
    (s.arena x).r ((s.D.root x).bare B) = s.p.ρ x * B.mass := by
  rw [Arena.r, h.bare hw, sub_eq_iff_eq_add']
  apply h.len_take_eq
  refine .of_forall fun i => ?_
  rw [packet, (h.valid i).geo.len_packet hw, Page.scale_univ, h.rho]

lemma bare_join (hw : B.mass ≤ s.p.w x) (k : ℕ) :
    (s.D.root x).bare B = ⨆ c, (s.D.root x).bareC k c B :=
  h.swatch_join hw Query.inks_empty Query.attached_empty one_pos

lemma bare_mono (hw : B.mass ≤ s.p.w x) (hle : A ≤ B) :
    (s.D.root x).bare A ≤ (s.D.root x).bare B :=
  h.swatch_mono hw hle Query.test_empty Query.attached_empty one_pos

lemma profile_bare (hw : B.mass ≤ s.p.w x) :
    Profile s.Z (s.stem x) (s.D.root x).bare B :=
  h.profile hw Query.test_empty Query.attached_empty one_pos

end

lemma dye_single (j : s.Ax) (P : s.Pt) (β : ℝ) (B : Box) (c : Find.Color s.E) :
    h.dye c (.single j P) β B B.h =
      h.take (fun i => (h.page i).cone (s.p.w x) j (colorsOf _ c) P β B) := by
  have he : (Mask.single j P).label = Pi.single j P :=
    funext fun _ => by rw [Mask.label_single, Pi.single_apply]
  simp only [dye, Mask.coef_single, he, Page.cone]

namespace Focus
variable {h} (hf : h.Focus j v)
include hf

lemma span : s.p.span x v = h.r.a j := by rw [← hf.row, h.span_row]

lemma span_page (i) : (h.page i).span j = s.p.span x v := by rw [h.span, hf.span]

variable [GeometryAPI] [ProjectionAPI]

lemma shoot (hw : B.mass ≤ s.p.w x) (hp : P ∈ s.E.labels) (hb : 0 < β) :
    (s.D.shoot x v).cone P β B = h.take (h.cone j P β B) :=
  (h.swatch hw (Query.test_column hf.probe hp) (Query.attached_column hf.row P) hb).trans
    (h.dye_single ..)

lemma shootC (hw : B.mass ≤ s.p.w x) (hp : P ∈ fieldLabels s.E k) (hb : 0 < β)
    (c : FA.Color s.E k) :
    (s.D.shoot x v).coneC k c P β B =
      h.take (fun i => (h.page i).cone (s.p.w x) j (colorsOver _ c) P β B) :=
  (h.swatchC hw (Query.inks_column hf.probe hp) (Query.attached_column hf.row P) hb c).trans
    (h.dye_single ..)

lemma cone_join (hw : B.mass ≤ s.p.w x) (hp : P ∈ fieldLabels s.E k) (hb : 0 < β) :
    (s.D.shoot x v).cone P β B = ⨆ c, (s.D.shoot x v).coneC k c P β B :=
  h.swatch_join hw (Query.inks_column hf.probe hp) (Query.attached_column hf.row P) hb

lemma cone_mono (hw : B.mass ≤ s.p.w x) (hle : A ≤ B) (hp : P ∈ s.E.labels) (hb : 0 < β) :
    (s.D.shoot x v).cone P β A ≤ (s.D.shoot x v).cone P β B :=
  h.swatch_mono hw hle (Query.test_column hf.probe hp) (Query.attached_column hf.row P) hb

lemma profile_cone (hw : B.mass ≤ s.p.w x) (hp : P ∈ s.E.labels) (hb : 0 < β) :
    Profile s.Z (s.stem x) ((s.D.shoot x v).cone P β) B :=
  h.profile hw (Query.test_column hf.probe hp) (Query.attached_column hf.row P) hb

end Focus
end Hatch

namespace Study
variable (s : Study)

lemma focus (hx : s.p.Live s.E x) (hv : Probe s.p.axes v) :
    ∃ (h : Hatch s x) (j : s.Ax), h.Focus j v := by
  obtain ⟨h, j, hj⟩ := s.hatch_probe hx hv
  exact ⟨h, j, hv, hj⟩

open QMat

variable [GeometryAPI] [ProjectionAPI] {P Q : s.Pt}

lemma pair_swatch (hx : s.p.Live s.E x) (hw : B.mass ≤ s.p.w x) (c : FA.Color s.E k)
    {i j : s.Ax} (hij : i ≠ j) (hp : P ∈ fieldLabels s.E k) (hq : Q ∈ fieldLabels s.E k)
    {n : ℤ} (hn : n = 1 ∨ n = -1) (hb : 0 < β) :
    s.swatchC x c (.axis (.pair i j P Q)) β B ≤
      (s.D.shoot x (unitRow i.val + n • unitRow j.val)).cone (P + n • Q) β B := by
  have hv := probe_pair (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt)
    (fun e => hij (Fin.ext e)) hn
  obtain ⟨h, _, hf⟩ := s.focus hx hv
  rw [hf.cone_join hw
    ((fieldLabels s.E k).add_mem hp ((fieldLabels s.E k).zsmul_mem hq n)) hb]
  refine le_iSup_of_le c (sup_le_sup le_rfl ?_)
  rw [tint, tint, Query.map_axis, Mask.map_pair (map_zero _),
    Query.map_column (map_neg _), map_add, map_zsmul]
  exact s.pair (hw.trans h.width_le) _ hij (vert_label _ ⟨k, hp⟩) (vert_label _ ⟨k, hq⟩) hn hb le_rfl

end Study

end OAI.NumberTheory.BSD.RADCOM.C04.Raster
