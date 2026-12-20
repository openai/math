module

public import OAI.NumberTheory.BSD.C10.Seat.Spec
public import OAI.NumberTheory.BSD.C10.Reactor.CubeAPI
import OAI.NumberTheory.BSD.C10.Seat.Transfer
import OAI.NumberTheory.BSD.C10.Seat.Sync
import OAI.NumberTheory.BSD.C09.Chart.Shift
import OAI.NumberTheory.BSD.C09.Chart.Copying
import OAI.NumberTheory.BSD.C10.Seat.Rect

noncomputable section

namespace OAI.NumberTheory.BSD.C10.Carrier.Seat
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {L M : Stage} [L.Tensor] [M.Tensor]
  {P : Carrier L M} {I : Idx} {X : M.Obj}

private lemma pullSheetBot (S : P.Seat I X) (s : Sheet X) :
    (S.sheet s).sub.pull ⊥ =
      P.cup I (fun _ : s.idx => S.coeff) (fun _ => S.sub.pull ⊥) := by
  rw [Carrier.cup, ← Subquot.pi_pull_bot (fun _ : s.idx => S.sub),
    ← map_bot s.repr.cut, ← (S.sqIso_sheet s).cut_pull, Iso.symm_cut_cut]

private lemma pullSheetTop (S : P.Seat I X) (s : Sheet X) :
    (S.sheet s).sub.pull ⊤ =
      P.cup I (fun _ : s.idx => S.coeff) (fun _ => S.sub.pull ⊤) := by
  rw [Carrier.cup, ← Subquot.pi_pull_top (fun _ : s.idx => S.sub),
    ← map_top s.repr.cut, ← (S.sqIso_sheet s).cut_pull, Iso.symm_cut_cut]

variable [L.Full] [M.Full] [M.TensorFlat] [M.TensorVol]
  [P.Good] [Nonempty I] {S : P.Seat I X} {π : P.Profile}

private lemma Ready.sheet (h : S.Ready π) (pg : π.Good)
    (s : Sheet X) : (S.sheet s).Ready π where
  bot := by
    rw [S.pullSheetBot s]
    exact (pg.reg_pi I _ _).mpr (fun _ => h.bot)
  top := by
    rw [S.pullSheetTop s]
    exact (pg.reg_pi I _ _).mpr (fun _ => h.top)
  centered := by
    let := Fintype.ofFinite s.idx
    have hv : s.obj.vol = ∑ _ : s.idx, X.vol := s.repr.vol_eq.trans (vol_pi _)
    rw [S.pullSheetTop s, S.pullSheetBot s, hv, Finset.sum_smul, S.sheet_q s]
    change (π.D I (L.pi _)).d _ - (π.D I (L.pi _)).d _ = _
    rw [pg.d_pi _ _ _ (fun _ => h.top), pg.d_pi _ _ _ (fun _ => h.bot),
        ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => h.centered)

namespace Ready

variable (h : S.Ready π) (pg : π.Good) (x : QCol I)

-- At a probe, each seat yields a regular subquotient (window) in the palette.
private abbrev window (h : S.Ready π) (pg : π.Good) (x : QCol I) :
    (pg.chart I x).Win X where
  x := S.coeff
  q := S.sub
  bot := h.bot
  top := h.top

private lemma integralWindow {Y} {T : P.Seat I Y} (k : T.Ready π) (t : ℝ)
    {f : S.coeff ⟶ₒ T.coeff} {g : X ⟶ₒ Y} (sq : S.sub.Sq T.sub (P.map I f) g) :
    ((pg.chart I x).win.shift t).Integral (h.window pg x).expr (k.window pg x).expr g := by
  rw [Chart.shift_integral_iff]
  exact (pg.chart_integral I x f).window le_rfl (h.window pg x) (k.window pg x) sq

private lemma dWindow :
    ((pg.chart I x).win.shift (-S.q.eval x)).d (h.window pg x).expr = (S.D π).probe x := by
  have c := h.agrees.crops_probe x
  refine Degree.ext _ _ (fun _ => c.reg_iff) (fun u hu => ?_)
  rw [c.d_eq (c.reg_iff.mp hu), Chart.shift_d, Chart.windows_d]
  change ((pg.chart I x).wd (h.window pg x)).reg u at hu
  rw [Degree.d_shift _ hu,
    (pg.chart I x).d_window le_rfl (h.window pg x) hu]
  rfl

-- Sheets present products in the shifted window palette.
private lemma copying : ((pg.chart I x).win.shift (-S.q.eval x)).Copying
    (h.window pg x) (fun s => (h.sheet pg s).window pg x) :=
  fun s => {
    eval i := (h.sheet pg s).integralWindow pg x h _ (S.sq_coord s i)
    single i := h.integralWindow pg x (h.sheet pg s) _ (S.sq_single s i) }

private lemma column_d (s) : (h.copying pg x).column.d s = ((S.sheet s).D π).probe x :=
  (h.sheet pg s).dWindow pg x

private def column (h : S.Ready π) (pg : π.Good) : QColumn I X where
  d s := (S.sheet s).D π
  valid z := by
    simp_rw [← h.column_d pg z]
    exact (h.copying pg z).column.valid

include h pg in
private lemma integral {C : QColumn I X}
    {V : (s : Sheet X) → QCol I → ℝ → Penalty s.obj.Cut → ℝ}
    (k : ∀ s, (S.sheet s).Agrees π (C.d s) (V s))
    {f : S.coeff ⟶ₒ S.coeff} {g : X ⟶ₒ X} (sq : S.sub.Sq S.sub (P.map I f) g) :
    C.Integral g := by
  intro x
  have hc : C.probe x = (h.copying pg x).column :=
    ColumnChart.ext _ _ fun s => by rw [h.column_d, QColumn.d_probe, (k s).eq_D]
  rw [hc, (h.copying pg x).integral_iff]
  exact h.integralWindow pg x h _ sq

end Ready

/-! ## Words and matches -/

open C11

-- Simple description obtained directly from columns on word seats.
-- To get the laws we use synchronization/diamonds etc in the previous files.
private structure Read (S : P.Seat I X) (π : P.Profile) (A : Atlas X I) : Prop where
  pg : π.Good
  op : P.Ops
  sheet (w s) : ((S.word w).sheet s).Agrees π ((A.col w).d s) (A.W w s)
  exact (w) : A.bLaw w = (S.word w).law π

private lemma Ready.word (h : S.Ready π) (pg : π.Good) (op : P.Ops) (w : Word X I) :
    (S.word w).Ready π := by
  induction w using Word.induction with
  | one => exact (S.same_word_one op).ready pg h
  | add u v hu hv => exact (S.same_add u v op).ready pg (hu.tens hv pg.toVertical)
  | perm u v e hu => exact (S.sync_word_perm u v op e).ready pg hu

private lemma Ready.read (h : S.Ready π) (pg : π.Good) (op : P.Ops) :
    ∃ A, Read S π A := by
  let A : Atlas X I := {
    col := fun w => (h.word pg op w).column pg
    W := fun w s => ((S.word w).sheet s).W π
    bLaw := fun w => (S.word w).law π }
  exact ⟨A, pg, op, fun w s => ((h.word pg op w).sheet pg s).agrees, fun _ => rfl⟩

namespace Read
variable {A : Atlas X I} (r : Read S π A)
include r

private lemma word (w) : (S.word w).Agrees π (A.col w).base (A.W w (.one _)) :=
  ((S.word w).same_sheet_one r.op).agrees r.pg (r.sheet w (.one _))

private lemma one_sheet (s) :
    (S.sheet s).Agrees π ((A.col (.one ..)).d s) (A.W (.one ..) s) :=
  ((S.same_word_one r.op).sheet r.op s).agrees r.pg (r.sheet (.one ..) s)

private lemma one :
    S.Agrees π (A.col (.one ..)).base (A.W (.one ..) (.one _)) :=
  (S.same_word_one r.op).agrees r.pg (r.word (.one ..))

private lemma add_sheet (w v s) :
    (((S.word w).tens (S.word v)).sheet s).Agrees π
      ((A.col (w.add v)).d s) (A.W (w.add v) s) :=
  ((S.same_add w v r.op).sheet r.op s).agrees r.pg (r.sheet (w.add v) s)

private lemma add (w v) :
    ((S.word w).tens (S.word v)).Agrees π
      (A.col (w.add v)).base (A.W (w.add v) (.one _)) :=
  (S.same_add w v r.op).agrees r.pg (r.word (w.add v))

private lemma tens (w v s t) :
    (((S.word w).sheet s).tens ((S.word v).sheet t)).Agrees π
      ((A.col (w.add v)).d (s.tens t (.refl _))) (A.W (w.add v) (s.tens t (.refl _))) :=
  ((S.word w).same_interchange (S.word v) s t r.op).agrees r.pg
    (r.add_sheet w v (s.tens t (.refl _)))

private lemma law (w : Word X I) {T : P.Seat (.of w.axis) w.obj}
    (k : T.Agrees π (A.col w).base (A.W w (.one _)))
    (x : QCol w.axis) {a b} (ha : (A.col w).base.reg a) (hab : a ≤ b)
    (hb : (A.col w).base.reg b) :
    A.bLaw w x a b = T.law π x a b := by
  rw [r.exact, (r.word w).law_eq_spectrum (r.pg.box ..) x ha hab hb,
      k.law_eq_spectrum (r.pg.box ..) x ha hab hb]

private lemma matches_atlas : S.Matches π A where
  sheet := r.sheet
  word := r.word
  one_sheet := r.one_sheet
  one := r.one
  add_sheet := r.add_sheet
  add := r.add
  tens := r.tens
  law w _ _ _ _ _ _ := by rw [r.exact]
  law_one x _ _ ha hb hab := r.law (.one ..) r.one x ha hab hb
  integral w _ _ := (r.word w).toReady.integral r.pg (r.sheet w)
  integral_one _ _ := r.one.toReady.integral r.pg r.one_sheet

private lemma horizontal : A.Horizontal where
  box w s := (r.sheet w s).boxBase (r.pg.box ..)
  model w x := by
    rw [r.exact]
    obtain ⟨_, _, _, _, h, m⟩ := (r.word w).exists_model (r.pg.box ..) x
    exact ⟨_, _, _, _, h, fun _ _ ha hb hab => (m ha hab hb).symm⟩
  perm w v e x _ _ ha hb hab := by
    rw [r.exact, r.exact]
    exact ((S.sync_word_perm w v r.op e).law r.pg (r.word w) x ha hab hb).symm
  tensor w v x y _ _ _ _ ha hb hab hc hd hcd := by
    rw [r.exact w, r.exact v]
    have t := (r.word w).grid (r.word v) (r.add w v) r.pg x y
    refine (r.law (w.add v) (r.add w v) (Matrix.fromRows x y) (t.reg_corner ha hb hc hd)
      ((w.obj.rect v.obj).corner_le_box hab hcd) (t.reg_box hb hd)).trans ?_
    exact (r.word w).law_tens (r.word v) (r.add w v) r.pg x y ha hab hb hc hcd hd
  spectW w v s x y t p hp := by
    rw [r.law v (r.sheet v (.one _)) y (A.col v).base.reg_bot bot_le (A.col v).base.reg_top]
    exact (r.sheet w s).pressure_tens (r.sheet v _) (r.tens w v s _) r.pg x y t p hp

private lemma warps : A.toScript.Warps where
  perm w v e x s :=
    ((S.sync_word_perm w v r.op e).sheet r.op s).probe_eq r.pg
      (r.sheet w s) (r.sheet v _) x
  warp w v x y s t :=
    (r.sheet w s).grid (r.sheet v t) (r.tens w v s t) r.pg x y

end Read

private lemma assemble [CubeAPI] [L.TensorFlat] [L.TensorVol]
    (h : S.Ready π) (pg : π.Good) :
    ∃ A, S.Matches π A ∧ A.Horizontal ∧ A.toScript.Warps := by
  obtain ⟨A, r⟩ := h.read pg P.ops
  exact ⟨A, r.matches_atlas, r.horizontal, r.warps⟩

end OAI.NumberTheory.BSD.C10.Carrier.Seat

namespace OAI.NumberTheory.BSD.C10

public theorem seatAPI [CubeAPI] : SeatAPI where
  exists_atlas := fun _ _ h pg => Carrier.Seat.assemble h pg

end OAI.NumberTheory.BSD.C10
