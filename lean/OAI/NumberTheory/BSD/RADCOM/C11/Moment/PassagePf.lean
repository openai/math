module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Passage
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Sheared
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Stacks
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Linear

/-!
# Assemble the incidence passage
-/

set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet C11EC

theorem match_mtrx [UPTheory] {u : Ultrafilter ℕ} {C D : Sheet}
    [C.Ab] [C.Length] [C.Complete] [C.Linear KB]
    [D.Length] [D.Linear KB] [D.Complete]
    {F : (UP u (fun _ => C)).Map D} [F.PP] [F.Linear KB]
    {B : Energy.Blocks} {v : Energy.Dims B}
    {r : Corridor F v} (h : r.Valid)
    {ι κ : Type} [Finite ι] [Finite κ] (M : Matrix κ ι KB)
    {a : ℕ → C.Arr} {b : D.Arr}
    (ha : ∀ k, a k = (r.s k).W.mtrx M)
    (hb : b = r.W.mtrx M) :
    ∃ g : ℕ → C.Arr,
      (∀ k, ((r.s k).fil.cols ι).Over ((r.s k).fil.cols κ) (a k) (g k)) ∧
      (r.l.cols ι).Arr (r.l.cols κ) g b := by
  refine ⟨fun k => (r.s k).W'.mtrx M, fun k => ?_, ?_⟩
  · beta_reduce; rw [ha, ← (h.stage k).grade.base, ← (h.stage k).grade.gr]
    exact (h.stage k).grade.filters.valid.over_mtrx M
  · rw [hb, ← h.tgt]
    exact (Map.UPLink.Arr.mtrx _ _).congr (h.src.mono fun k hk => by rw [hk])

public theorem passageTheorem
    [Chart.FreeTheory] [Label.Scored.API] [Label.Scored.ChartAPI]
    [Label.ColumnShift.API] [IncidenceFacts] [Evaluator] : PassageTheorem where
  passage := by
    intro _ u C D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      F _ _ _ _ _ _ β S _ s w L hu hs hw hl A P Q hq I _ _ _ J ht hc hshear hr ε he pos
    classical
    have hsymm := (hq.assign.setup I).symm
    filter_upwards [Chamber.system hsymm he pos] with n hn
    let c := Chamber.mk pos n
    obtain ⟨sys⟩ : Nonempty (c.System S ε) := hn
    intro T hT hcount
    choose R hR using fun k => (Evaluator.evaluate sys.stage rfl
      ((P k).point I) ((s k).plane.chart I).Reg).1
    obtain ⟨m⟩ : Nonempty (Mosaic sys w.unc L Q) :=
      Mosaic.exists_mosaic hw.cen.law hw.unc.toLaw hl.coupled hq.unc hsymm
    have hpos (i) := woven_spec hq hw.unc.toLaw ε he (c.coprime_pos i)
      (sys.inc.pos i) (sys.stage.valid_pos i) (fun t => (sys.lim t).valid_pos i)
    have hneg (j) := woven_spec hq hw.unc.toLaw ε he (c.coprime_neg j)
      (sys.inc.neg j) (sys.stage.valid_neg j) (fun t => (sys.lim t).valid_neg j)
    obtain ⟨rank, large⟩ := m.large ht hl.coupled.grade hshear hr.law hT
    have dec : m.ribbon.Decoration (probe I w.unc).free T := by
      refine ⟨m.exact, rank, large,
        ⟨_, c.pos_sum β, fun i => ⟨Chamber.half_nonneg _ _, ?_⟩⟩,
        ⟨_, c.neg_sum β, fun i => ⟨Chamber.half_nonneg _ _, ?_⟩⟩⟩
      · rw [m.P_eq, m.cutP]; exact (hpos i).1
      · rw [m.N_eq, m.cutN]; exact (hneg i).1
    let p : Passage (corridor I s w) := {
      Ip i := (sys.inc.pos i).ambient
      In j := (sys.inc.neg j).ambient
      stage := R
      lim := m.ribbon }
    refine ⟨p, fun k => (hR k).P_eq, fun k => (hR k).N_eq,
      fun k => (hR k).probe_exact (hw.seq.plane.stage k).toLaw (hq.valid k) (hq.integral k),
      fun k => ?_, m.P_eq, m.N_eq, dec, fun i => ?_, fun j => ?_,
      fun i j => match_mtrx hr (sys.inc.coeff i j) (fun k => (hR k).coeff i j) (m.coeff i j)⟩
    · change (Nat.card (R k).Y.I : ℝ) = _
      rw [(hR k).Y_eq, hcount]
      exact c.count
    · dsimp only [p]
      simp_rw [fun k => (hR k).cutP i, m.cutP]
      exact (hpos i).2
    · dsimp only [p]
      simp_rw [fun k => (hR k).cutN j, m.cutN]
      exact (hneg j).2

end OAI.NumberTheory.BSD.RADCOM.C11.Moment
