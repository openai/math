module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.DialDate
import OAI.NumberTheory.Langlands.SectorAPI

/-! Sector alignment, one rational place at a time -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections FundamentalCurve Tower Level _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Ac _root_.Topology

variable {p : Pin} {i : Option Nat.Primes}
variable [HaveSpectrum] [HaveStabCompat]
  {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
  {L : T.Level} {F : GField} (h : artin T F ≤ L)

omit [HaveSpectrum] [HaveStabCompat] in
lemma hue_smul (σ : F.G) (v : Place F) : hue F (σ • v) = hue F v := by
  rw [hue,Place.restrict_smul]
  rfl

structure Track (T : Tower B) [T.Valid] (i : Option Nat.Primes) : Prop where
  eq : B.compact i = B.rat (compactRat i)
  picks {L : T.Level} {F : GField} (h : artin T F ≤ L) (e : (B.compact i).Eval) :
    e.Picks (B.place F ((L.compactPt i e).sector h))

lemma tracks (am : T.ArchMatch) (i : Option Nat.Primes) : Track T i :=
  ⟨am.equal i,fun le => am.picks le i⟩

lemma Track.offshoot (t : Track T i) {E : LField} {v : Place E} (k : hue E v = i) :
    (B.place E v).SectorOf (B.compact i) := by
  rw [t.eq]; exact B.subsector_rat (hue_iff.mp k)

omit [HaveSpectrum] [HaveStabCompat] [B.Valid] [B.R.NeutralTensor] in
private lemma transfer {a b c : B.R.Place} (eq : a = b) (e : a.Eval) (k : e.Picks c) :
    (eq ▸ e : b.Eval).Picks c := by subst b; exact k

variable [B.R.Grouping] [B.R.GroupingEval]

lemma track_some (p : Nat.Primes) : Track T (.some p) where
  eq := by simp [compactRat,Base.compact_some,Base.rat_finite]
  picks le e := by erw [sector_compactPt_some]; exact B.picks_sector ..


lemma track_finite (v : FinPlace F) : Track T (hue F v.toPlace) := by
  change Track T (hue F (.finite v))
  rw [hue,Place.restrict_finite,Place.ratEquiv_finite]
  exact track_some _

lemma Track.expand (t : Track T i) {v : Place F} (k : hue F v = i)
    (e : (B.place F v).Eval) :
    (L.compactPt i (e.expand _)).sector h = v := by
  have u := (t.offshoot k).eval.picks_expand e
  exact (B.ratSector_eq_iff.mpr (transfer t.eq _ (t.picks h _))).symm.trans
    (B.ratSector_eq_iff.mpr (transfer t.eq _ u))

lemma Track.expand_eval (t : Track T i) {E : LField} {v : Place E} (k : hue E v = i)
    (e : (B.place E v).Eval) (hf : p.Through E) :
    p.asEval (e.expand (B.compact i)) = p.down E v := by
  have u := (t.offshoot k).eval.picks_expand e
  rw [p.asEval_eq t.eq _ hf,B.ratSector_eq_iff.mpr (transfer t.eq _ u)]

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
