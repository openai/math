module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ArchMatch
public import OAI.NumberTheory.Langlands.BlochKato.TP.SectorAPI
import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Sector reading after arch alignment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open FundamentalCurve Tower

structure Pin.Read [HaveSpectrum] [HaveStabCompat] {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
    Prop where
  archMatch : T.ArchMatch
  eval {L : T.Level} {F : GField} (h : Level.artin T F ≤ L) {p : Pin} (hp : p.Through F)
      (i : Option Nat.Primes) (e : (B.compact i).Eval) :
    p.asEval e = p.down F ((L.compactPt i e).sector h)
  date {L : T.Level} {F : GField} (h : Level.artin T F ≤ L) {p : Pin} (hp : p.Through F)
      (x : L.CompactPt) :
    p.asDate x = p.down F (x.sector h)

class PinReadAPI : Prop extends HaveSpectrum, HaveStabCompat where
  read {B : Base} [B.Valid] (T : Tower B) [T.Valid] [SecondCountableTopology T.K] :
    Pin.Read T

variable {B : Base} [B.Valid] [B.R.Grouping] [B.R.GroupingEval]

private lemma downAgree (v : Place ℚ) (e : (B.rat v).Eval) {p : Pin} {F G : LField}
    (h : p.Through F) (k : p.Through G) :
    p.down F (B.ratSector v e F) = p.down G (B.ratSector v e G) := by
  let K := F ⊔ G
  let x := Pin.over K (B.ratSector v e K)
  have a : x.place K = B.ratSector v e K := Pin.place_over ..
  have b (M : LField) (le : M ≤ K) : B.ratSector v e M = x.place M := by
    rw [←x.restrict_place le,a,B.restrict_ratSector]
  rw [b F le_sup_left,b G le_sup_right,h.down,k.down]

lemma Pin.asEval_eq {i : Option Nat.Primes} (eq : B.compact i = B.rat (compactRat i))
    (e : (B.compact i).Eval) {p : Pin} {F : LField} (h : p.Through F) :
    p.asEval e = p.down F (B.ratSector (compactRat i) (eq ▸ e) F) := by
  rw [asEval,dite_eq_left eq]
  exact downAgree _ _ p.eventually_through.exists.choose_spec h

omit [B.Valid] [B.R.Grouping] [B.R.GroupingEval] in
private lemma picks {v w u : B.R.Place} (h : v = w) (e : v.Eval) (s : e.Picks u) :
    (show w.Eval from h ▸ e).Picks u := by
  subst w
  exact s

variable [HaveSpectrum] [HaveStabCompat] {T : Tower B} [T.Valid]

lemma read_of (ok : T.ArchMatch) : Pin.Read T := by
  have ev {L : T.Level} {F : GField} (h : Level.artin T F ≤ L) {p : Pin} (hp : p.Through F)
      (i : Option Nat.Primes) (e : (B.compact i).Eval) :
      p.asEval e = p.down F ((L.compactPt i e).sector h) := by
    have hit := B.ratSector_eq_iff.mpr (picks (ok.equal i) e (ok.picks h i e))
    rw [Pin.asEval_eq (ok.equal i) e hp,hit]
  refine ⟨ok,@ev,?_⟩
  intro L F h p hp x
  rw [Pin.asDate,ev h hp,x.compactPt_eval]

end OAI.NumberTheory.Langlands.BlochKato.TP
