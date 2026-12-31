module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Setup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Compile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Show.Spectator
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue.Extraction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Center

/-!
Applying Jensen via the compilation and spectator lemmas.
The Page theorem adds unscored records; they're absorbed in presence
of the desired (possibly scored) records. We use this so as to read
off the compiled price with records, then ask the spectator lemmas
to realize that price together with background spectator.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

open Catalogue

variable {H T : Type} [Finite L] {c : LocalScene p N}
variable [Process] [Helpers]

private lemma covered {M : Osc p L} {S : Stamp c.s p N L}
    (hm : M.Valid) (hs : S.Legal M) (rs : List (Memo N L T)) (s) :
    records c s rs * c.frame.quote c.reader M (icons (rs.map Memo.info) S) =
      records c s rs * c.frame.quote c.reader M S := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    let q := c.D.score r.x r.v (r.score s)
    let T := icons (rs.map Memo.info) S
    have e :
        c.frame.quote c.reader M (r.info.stamp.pair T) =
          (c.D.record r.x r.v).val * c.frame.quote c.reader M T :=
      (Frame.damp_record c.readerLaw _ hm (legal_icons hs _) _ _).trans
        (congrArg (· * _) (c.reader_record ..))
    rw [List.map_cons, icons, e]
    change q * records c s rs * _ = q * records c s rs * _
    rw [mul_assoc, mul_left_comm (records ..), ih, mul_left_comm q, ← mul_assoc,
      c.D.record_mul_score, mul_assoc]

namespace Album

variable (a : Album c L H T)

omit [Process] [Helpers] in
private lemma legal_fill (u s) {point} (m : Menus point (a.wants u s)) :
    (a.fill u s m).Legal a.osc :=
  legal_requests _ (a.page_good u s).legit m (a.compile.stamp_legal s)

private lemma page_credit (point : Bool) (u s) :
    records c s a.recs * a.compile.credit u s =
      (records c s a.recs * (⨆ m : Menus point (a.wants u s),
        c.frame.quote c.reader a.osc (a.fill u s m))).shift a.offset := by
  have h : (a.compile.stamp s).Legal (a.page u s).osc := a.compile.stamp_legal s
  rw [Show.credit, meets, total, Page.extraction point (a.page_good u s) h,
    show a.compile.cash = (1 : Probe c.D.data L).shift a.offset from rfl,
    Probe.shift_mul, one_mul, Probe.mul_shift, Probe.mul_iSup, Probe.mul_iSup]
  refine congrArg (Probe.shift · _) (iSup_congr fun m => ?_)
  exact covered a.valid.toValid (a.legal_fill u s m) a.recs s

private lemma represent (point : Bool) :
    ∃ sh : Show c (L × a.extra.I) H T, a.price point = sh.pay := by
  obtain ⟨w, h⟩ := a.compile.recording a.recs
  obtain ⟨sh, k⟩ := w.spectating a.extra
  refine ⟨sh, ?_⟩
  funext u s
  rw [k, h, page_credit a point, Probe.mul_shift, Probe.price_shift, ← mul_assoc]
  simp only [Frame.quote, Frame.damp, Probe.mul_iSup, Probe.price_iSup]
  rfl

end Album

theorem toAlbum (j : JensenClaim) : AlbumClaim := by
  intro _ _ _ _ _ _ _ c _ bridge compat _ _ _ a point
  constructor
  · exact fun u s m w => Process.valid _ _ _ a.valid.toValid (a.legal_fill u s m)
  · obtain ⟨sh, e⟩ := a.represent point
    rw [e]
    exact (j c bridge compat sh).2

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
