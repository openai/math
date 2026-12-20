module

public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnShift
import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnLemmas
import OAI.NumberTheory.BSD.RADCOM.C11.Score.Exact
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnMaps
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeEmbed
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Basic

/-!
# Persistence of poles etc. under degree shift
-/

noncomputable section
open MeasureTheory OAI.NumberTheory.BSD.RADCOM.Sheet

namespace OAI.NumberTheory.BSD.RADCOM.Label

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete]
variable {α : Type} [MeasurableSpace α] [Nonempty α] {X Y : C.Ob}
variable {L : Label X.End α} {M : Label Y.End α} {g : α → ℝ} {f : C.Arr}

namespace ColumnShift

variable {c d : Chart X.columnShell ℝ}
variable (h : L.ColumnShift c d g)
include h

lemma sameReg : c.Reg = d.Reg :=
  funext fun A => funext fun U => propext ((h.shifted A).iff U)

lemma sameOK :
    (X.columnShell.free c.Reg).Ok = (X.columnShell.free d.Reg).Ok := by
  rw [h.sameReg]

lemma sameReg' : c.free.Reg = d.free.Reg := by
  funext A U
  rw [c.free_reg, d.free_reg, h.sameReg]

omit h [C.Ab] in
lemma free_emb (L : Label X.End α) (A : X.Col) :
    L.free (X.columnShell.embed A) = L.column A := by
  change ((L.column A).pull A.total A.total.id).push A.total A.total.id = _
  rw [pull_id, push_id]

abbrev middle (L : Label X.End α) (A : X.columnShell.Free) :=
  (L.column A.base).pull A.slice.i.src A.slice.i

variable [Chart.FreeTheory] {A B : X.columnShell.Free}

section
variable (a : (X.columnShell.free c.Reg).Ok A)
include a

lemma slice : c.SliceOK A.base A.slice :=
  (Chart.FreeTheory.ok_iff h.law A).mp a

lemma wi : (middle L A).Intertwines (L.column A.base) A.slice.i := by
  have u := h.slice a
  exact ((h.shifted _).stable u.hi).pull ⟨rfl, u.valid.i.tgt.trans u.host⟩ u.valid.mono

lemma wp : (middle L A).Intertwines (L.free A) A.slice.p := by
  have u := h.slice a
  have s := (h.wi a).comap_stable ((h.shifted _).stable u.lo)
  rw [u.valid.comap_lo] at s
  exact s.push ⟨u.valid.p_src, u.valid.p.tgt⟩ u.valid.epi

lemma plus (b : (X.columnShell.free c.Reg).Ok B) :
    L.free (A.plus B) = (L.free A).plus (L.free B) := by
  have u := (h.slice a).valid
  have v := (h.slice b).valid
  change ((L.column (A.base.plus B.base)).pull
    (A.slice.i ⊞ B.slice.i).src (A.slice.i ⊞ B.slice.i)).push
    (A.obj ⊞ B.obj) (A.slice.p ⊞ B.slice.p) = _
  erw [Arr.src_plus, column_plus,
    ((h.wi a).plus (h.wi b)).pull_eq (u.mono.plus v.mono),
    ((h.wp a).plus (h.wp b)).push_eq (u.epi.plus v.epi)]

lemma stable {U} (hu : c.free.Reg A U) : (L.free A).Stable U := by
  have q := (h.shifted _).stable hu.2.2
  rw [← (h.slice a).valid.push_pull hu.2.1]
  exact (h.wp a).map_stable ((h.wi a).comap_stable q)

lemma sublaw {U} (hu : c.free.Reg A U) :
    ((L.column A.base).sub (A.slice.pull U)).law =
      ((L.column A.base).sub A.slice.lo).law + ((L.free A).sub U).law := by
  have v := (h.slice a).valid
  have s := (h.wp a).comap_stable (h.stable a hu)
  have e := (h.wp a).sublaw_add s
  rw [inf_eq_right.mpr (Arr.ker_le_comap ..),
    v.epi.map_comap (by rw [v.p.tgt]; exact hu.2.1)] at e
  rw [Slice.pull, (h.wi a).sublaw_map v.mono s,
    Slice.lo_eq, (h.wi a).sublaw_map v.mono (h.wp a).stable_ker, e]

lemma integrable : Integrable g (L.free A).law :=
  (h.shifted A.base).integrable.mono_measure (((h.wp a).law_ge (h.slice a).valid.epi).trans
    ((h.wi a).law_le (h.slice a).valid.mono))

lemma shift : (L.free A).Shifted (c.free.D A) (d.free.D A) g where
  measurable := (h.shifted A.base).measurable
  integrable := h.integrable a
  iff U := by change c.free.Reg A U ↔ d.free.Reg A U; rw [h.sameReg']
  stable := h.stable a
  eq {U} hu := by
    have k := h.shifted A.base
    change d.free.deg A U = c.free.deg A U + _
    rw [Chart.free_deg, Chart.free_deg]
    unfold Chart.deg
    rw [k.eq hu.2.2, k.eq (h.slice a).lo, h.sublaw a hu,
      integral_add_measure
        (k.integrable.mono_measure (law_sub_le (k.stable (h.slice a).lo)))
        ((h.integrable a).mono_measure (law_sub_le (h.stable a hu)))]
    abel

lemma integral' : (L.free A).Integral c.free A := by
  intro E
  have hc := Chart.FreeTheory.law h.law
  obtain ⟨v, B, i, p⟩ := Chart.FreeTheory.sliced h.law a
  have m : c.free.Integral B B ((middle L A).proj E) := by
    rw [← i.integral_post hc v.mono ((tgt_proj ..).trans i.on.src), (h.wi a).comm]
    refine Chart.Integral.comp ?_ hc i.toIntegral
    rw [h.law.embed_integral, proj_column]
    exact (h.columns.stable _).integral_diag h.law (h.columns.stable _) fun _ => h.integral E
  rw [← p.integral_pre hc v.epi (src_proj ..), ← (h.wp a).comm]
  exact p.toIntegral.comp hc m

end

omit h [Chart.FreeTheory] in
lemma graph_sublaw (w : L.Intertwines M f) :
    ((L.plus M).sub f.graph).law = L.law := by
  have sx := w.on.src
  have ty := w.on.tgt
  subst X Y
  suffices p : L.Intertwines (L.plus M) (f.src.id.pair f) from
    p.sublaw_im (f.src.mono_id.pair_left f)
  refine ⟨Arr.On.pair ⟨rfl, rfl⟩ w.on, fun E => ?_⟩
  rw [Arr.pair_comp (f := f.src.id) (g := f) rfl, proj_plus,
    Arr.plus_pair (a := f.src.id) (L.src_proj E).symm (M.src_proj E).symm,
    w.comm, Arr.id_comp (L.tgt_proj E), Arr.comp_id (L.src_proj E)]

lemma intertwines (p : c.free.Rational A B f) :
    (L.free A).Intertwines (L.free B) f := by
  have on : f :ₒ A.obj ⟶ B.obj := p.on
  have s := h.stable (.plus p.ok_src p.ok_tgt) p.reg
  rw [h.plus p.ok_src p.ok_tgt] at s
  refine ⟨on, fun E => ?_⟩
  symm
  rw [← Arr.map_graph_le_iff, ← proj_plus]
  · exact s.map_le E
  · rw [on.src]; exact on_proj ..
  · rw [on.tgt]; exact on_proj ..

omit [Chart.FreeTheory] in
lemma rational :
    c.free.Rational A B f ↔ d.free.Rational A B f := by
  constructor
  · rintro ⟨a, b, on, p⟩
    rw [h.sameReg'] at p
    rw [h.sameOK] at a b
    exact ⟨a, b, on, p⟩
  · rintro ⟨a, b, on, p⟩
    rw [← h.sameReg'] at p
    rw [← h.sameOK] at a b
    exact ⟨a, b, on, p⟩

lemma total (a : (X.columnShell.free c.Reg).Ok A) :
    d.free.d A = c.free.d A + ∫ x, g x ∂(L.free A).law := by
  have u := (h.shift a).eq ((Chart.FreeTheory.law h.law).full a)
  rw [Shell.free_eta, sublaw_full] at u
  exact u

lemma pole (p : c.free.Rational A B f) :
    c.free.pole A B f = d.free.pole A B f := by
  rw [Chart.pole, Chart.pole, Shell.free_plus, h.total p.ok_src]
  unfold Chart.deg
  erw [(h.shift (.plus p.ok_src p.ok_tgt)).eq p.reg,
    h.plus p.ok_src p.ok_tgt, graph_sublaw (h.intertwines p)]
  abel

lemma int_iff :
    c.free.Integral A B f ↔ d.free.Integral A B f :=
  ⟨fun ⟨p, e⟩ => ⟨h.rational.mp p, (h.pole p).symm.trans e⟩,
   fun ⟨p, e⟩ => ⟨h.rational.mpr p, (h.pole (h.rational.mpr p)).trans e⟩⟩

lemma tight_iff :
    c.free.Tight A B f ↔ d.free.Tight A B f := by
  suffices e : ∀ _ : c.free.Rational A B f,
      (c.free.deg A f.ker + c.free.deg B f.im = c.free.d A ↔
       d.free.deg A f.ker + d.free.deg B f.im = d.free.d A) from
    ⟨fun ⟨i, x⟩ => ⟨h.int_iff.mp i, (e i.toRational).mp x⟩,
     fun ⟨i, x⟩ => ⟨h.int_iff.mpr i, (e (h.rational.mpr i.toRational)).mpr x⟩⟩
  intro p
  have hc := Chart.FreeTheory.law h.law
  have w := h.intertwines p
  have a := h.shift p.ok_src
  have b := h.shift p.ok_tgt
  unfold Chart.deg
  rw [a.eq (p.ker hc), b.eq (p.im hc), h.total p.ok_src, ← w.sublaw_ker_im,
    integral_add_measure (a.integrable.mono_measure (law_sub_le w.stable_ker))
      (b.integrable.mono_measure (law_sub_le w.stable_im)),
    add_add_add_comm _ (∫ x, g x ∂((L.free A).sub f.ker).law),
    add_left_inj]

lemma column_w {A B : X.Col} (p : c.Rational A B f) :
    (L.column A).Intertwines (L.column B) f := by
  have w := h.intertwines (h.law.embed_rational.mpr p)
  rw [free_emb, free_emb] at w
  exact w

omit h [Chart.FreeTheory] in
lemma transfer {s t} (w : L.Intertwines M X.id) (k : M.Shifted s t g) :
    L.Shifted s t g := by
  have eq : X = Y := w.on.tgt
  subst Y
  have lm := w.pull_eq X.mono_id
  rwa [← lm, pull_id]

lemma transfer_rational {B : X.Col}
    (p : c.free.Rational (X.columnShell.embed B) A B.total.id) :
    (L.column B).Shifted (c.free.D A) (d.free.D A) g := by
  have w := h.intertwines p
  rw [free_emb] at w
  exact transfer w (h.shift p.ok_tgt)

lemma flip : L.ColumnShift d c (fun x => -g x) where
  law := h.law'
  law' := h.law
  columns := h.columns'
  columns' := h.columns
  integral E :=
    h.law'.embed_integral.mp (h.int_iff.mp (h.law.embed_integral.mpr (h.integral E)))
  shifted A := by
    have k := h.shifted A
    refine ⟨k.measurable.neg, k.integrable.neg, fun U => (k.iff U).symm,
      fun {U} hu => k.stable ((k.iff U).mpr hu), fun {U} hu => ?_⟩
    rw [integral_neg, k.eq ((k.iff U).mpr hu)]
    abel

omit [Chart.FreeTheory] in
lemma row_shift : L.Shifted c.row d.row g := by
  have k := h.shifted X.oneCol
  rw [column_oneCol] at k
  exact k

omit h

public theorem proof : API where
  symm h := h.flip
  row h := h.row_shift
  inter h := h.column_w
  reg_eq h := h.sameReg
  free_ok h := h.sameOK
  free_reg h := h.sameReg'
  free_rat h := h.rational
  free_pole h := h.pole
  free_int h := h.int_iff
  free_tight h := h.tight_iff
  free_isom h :=
    ⟨fun ⟨t, i⟩ => ⟨h.tight_iff.mp t, i⟩, fun ⟨t, i⟩ => ⟨h.tight_iff.mpr t, i⟩⟩
  embed _ := free_emb _
  free_integral h := h.integral'
  free_shifted h := h.shift
  free_inter h := h.intertwines
  shifted_of_rational h := h.transfer_rational

end ColumnShift
end OAI.NumberTheory.BSD.RADCOM.Label
