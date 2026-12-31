module

public import OAI.CategoryTheory.Langlands.FormalSections
public import OAI.NumberTheory.Langlands.LMS.PullMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.FormalEval

/-!
Transporting ordinary generators along local extensions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open CategoryTheory.Langlands


open MeasureTheory
open Arith

/-- Local tensor extension preserving length, with restriction of evaluations. -/
structure Play
    (C : Ac.{0}) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C]
    (D : Ac.{0}) [Abel D] [TauDepth D] [Measured D] [LocalCore D]
    [SemTensor D] [TailTensor D] where
  F : STFun C D
  good : F.LocalTensor
  len_eq (X) : len D (F X) = len C X
  restrict : Eval D → Eval C
  ev_eq (e X) : evlen e (F X) = evlen (restrict e) X

variable
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C]
    {D : Ac.{0}} [Abel D] [TauDepth D] [Measured D] [LocalCore D]
    [SemTensor D] [TailTensor D]

namespace Play

open FB

variable (p : Play C D)

@[implicit_reducible] def rows : RowFun (FB C) (FB D) where
  toTFun := p.good.fbT
  grade := 1
  active A := ⟨_, A.dim_pos, fun e => (p.ev_eq e (win 1 A.obj)).trans (A.eval_dim _)⟩
  dim A := p.len_eq (win 1 A.obj)

def wire : (raw C).Hom ((raw D).pull p.rows) where
  toFun x := ⟨p.good.bl x.val⟩
  map_zero _ := Weight.ext (p.good.bl_base _)
  map_shift _ _ := Weight.ext (p.good.bl_move _ _)
  map_act i _ := Weight.ext (p.good.bl_act_bd i.toIsoA _)
  map_sum _ _ _ := Weight.ext (p.good.bl_sum_bd _ _)
  map_mul _ _ := Weight.ext (p.good.bl_tensor _ _)
  map_sup _ _ := Weight.ext (p.good.bl_sup _ _)
  map_inf _ _ := Weight.ext (p.good.bl_inf _ _)

lemma bGap_wire (e) {A} (x y : raw C A) :
    (evlen e).bGap (p.wire x).val (p.wire y).val =
      (evlen (p.restrict e)).bGap x.val y.val := by
  have he : (evlen e).precomp p.good.exact = evlen (p.restrict e) := by ext; exact p.ev_eq e _
  rw [← he]
  exact p.good.toLocalExact.bGap_bl ..

variable [LMS.CompletionTheory.{0}]

lemma exists_emb :
    ∃ i : (system C).Embedding ((system D).pull p.rows),
      ∀ {A : Row (FB C)} (x : BL A.obj), i (A.point x) = (p.rows.row A).point (p.good.bl x) := by
  let f := p.wire.trans (((rawEmb D).pull _).toHom)
  have he : (len D).precomp p.good.exact = len C := by ext; exact p.len_eq _
  have eq (A) (x y : raw C A) :
      gap (rawEmb C x) (rawEmb C y) = gap (f x) (f y) := by
    change gap (A.point x.val) (A.point y.val) =
      gap ((p.rows.row A).point (p.good.bl x.val)) ((p.rows.row A).point (p.good.bl y.val))
    rw [Row.gap_point, Row.gap_point, RowFun.row_dim, BL.gap_eq_bGap, BL.gap_eq_bGap,
      p.good.toLocalExact.bGap_bl, he]
  obtain ⟨i, hi⟩ := LMS.Hom.exists_embedding_of_dense (rawEmb C).toHom f (completion C).dense (eq _)
  exact ⟨i, fun x => hi ⟨x⟩⟩

def emb : (system C).Embedding ((system D).pull p.rows) := p.exists_emb.choose

lemma emb_pt {A : Row (FB C)} (x : BL A.obj) :
    p.emb (A.point x) = (p.rows.row A).point (p.good.bl x) :=
  p.exists_emb.choose_spec x

end Play

variable [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}]
    {R : Arith}

/-- Embedding on FB rows with raw and evaluation gap data.
This accumulates over a succession of local extensions. -/
structure Mic (v : R.Place)
    (C : Ac.{0}) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] where
  rows : RowFun R.B (FB C)
  wire : v.raw.Hom ((FB.raw C).pull rows)
  emb : v.system.Embedding ((FB.system C).pull rows)
  emb_pt {A} (x : v.raw A) : emb x.val.pt = (rows.row A).point (wire x).val
  π : Eval C → v.Eval
  lengths (X : R.C) : v.IsLocal X →
    ∃ Y : C, len C Y = v.len X ∧ ∀ e, evlen e Y = (π e).len X
  prices (e) {A} (x y : v.raw A) :
    gap ((π e).pt x.val) ((π e).pt y.val) =
      A.dim⁻¹ * (evlen e).bGap (wire x).val (wire y).val

namespace Mic

def first (v : R.Place) [v.Central] [SlopeTensor R] : Mic v v.Tors where
  rows := v.formalRows
  wire := v.formalRaw
  emb := v.formalEmbedding
  emb_pt x := v.formalEmbedding_pt x.val
  π e := e
  lengths X h := ⟨⟨X, h⟩, rfl, fun _ => rfl⟩
  prices e A x y := by
    let d : v.Eval := e
    change gap (d.pt x.val) (d.pt y.val) =
      A.dim⁻¹ * d.length.bGap (v.formalLat _ x.val) (v.formalLat _ y.val)
    rw [d.bGap_formalLat, gap, ← d.pt_inf, d.rank_pt, d.rank_pt]
    ring

variable {v : R.Place} (m : Mic v C)

def play (p : Play C D) : Mic v D where
  rows := m.rows.seq p.rows
  wire := m.wire.transPull p.wire
  emb := m.emb.transPull p.emb
  emb_pt x := by rw [LMS.Embedding.transPull_apply, m.emb_pt, p.emb_pt]; rfl
  π := m.π ∘ p.restrict
  lengths X h := by
    obtain ⟨Y, k, e⟩ := m.lengths X h
    exact ⟨p.F Y, (p.len_eq Y).trans k, fun _ => (p.ev_eq ..).trans (e _)⟩
  prices e _ x y := by
    rw [Function.comp_apply, m.prices _ x y, LMS.Hom.transPull_apply, LMS.Hom.transPull_apply,
      p.bGap_wire]

theorem play_emb (p : Play C D) {A} (x : v.system A) :
    (m.play p).emb x = p.emb (m.emb x) :=
  m.emb.transPull_apply p.emb x

variable (s : SampleArray C)

lemma exists_probe (e) :
    ∃ i : (m.π e).system.Embedding ((FB.system (s e).D).pull (m.rows.seq (s.rows e))),
      ∀ {A} (x : v.raw A), i ((m.π e).pt x.val) = s.hom e (m.wire x) := by
  let f := m.wire.transPull (s.hom e)
  have eq (A) (x y : v.raw A) :
      gap ((m.π e).hom x) ((m.π e).hom y) = gap (f x) (f y) := by
    dsimp only [f]
    rw [LMS.Hom.transPull_apply, LMS.Hom.transPull_apply]
    apply (m.prices e x y).trans
    have h := (s e).good.gap_sampleHom e (s e).len_eq (m.wire x) (m.wire y)
    rw [RowFun.row_dim] at h
    exact h.symm
  obtain ⟨i, hi⟩ := LMS.Hom.exists_embedding_of_dense
    (m.π e).hom f (m.π e).denseRange_hom (eq _)
  exact ⟨i, fun x => (hi x).trans (LMS.Hom.transPull_apply ..)⟩

def probe (e) : (m.π e).system.Embedding ((FB.system (s e).D).pull (m.rows.seq (s.rows e))) :=
  (m.exists_probe s e).choose

theorem probe_pt (e) {A} (x : v.raw A) :
    m.probe s e ((m.π e).pt x.val) = s.hom e (m.wire x) :=
  (m.exists_probe s e).choose_spec x

end Mic
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
