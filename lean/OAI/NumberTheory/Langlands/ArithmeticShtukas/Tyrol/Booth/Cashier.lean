module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Office
import OAI.NumberTheory.Langlands.LatticeModifications.Till.Signed
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Checkout

/-!
# Fee movement: single gate

At one booth with desk look F: charge paid scene by looking
and charging the till wage. The bare scene pays fees by
tender for this charged paid scene.

Then use marks. Charging the paid scenes instead via the
companion arrow lands in the same signatures; thus same charges.
Thus by cashier condition, bare arrow collects bare fees.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications Lab Venue Teller Wall PIT Collapse Chord
open _root_.CategoryTheory _root_.Filter DG

-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {Q : Counter S σ} {I : Type}

namespace Booth

abbrev salary (X : Booth Q) (F : X.look) (s : Q.dir.desk.Script) :=
  F.collect 1 (X.till.register.pay s)

variable {X Y : Booth Q} {n m} {F : X.look} {G : Y.look} {s : Q.dir.desk.Script}

namespace Office

variable (u : X.Office n F)
include u

lemma license :
    X.paid.License (orthant σ) Q.dir.old :=
  (staffed u.paidBench).license Q.safe_footing

lemma showcase : X.till.Showcase X.paid F := by
  refine ⟨staffed u.paidBench,u.cover,fun _ h => u.passport.quotes h, ?_⟩
  intro e
  obtain ⟨a,h⟩ := u.strong e
  exact ⟨_,u.backs _ a h⟩

variable (w : Q.dir.Eligible s)
include w

lemma drawer : X.home.Through (Q.dir.old (orthant σ).base) (X.till.register.pay s) :=
  u.valid.valid.register.through_old w

lemma through : X.paid.Through (Q.dir.old (orthant σ).base) (X.salary F s) :=
  (u.showcase.leg.restrict Q.safe_footing).through (u.drawer w)

lemma sign {e l} (h : (e,l) ∈ s) {k : ℕ} (hk : 0 < k)
    {a} (ha : X.Strong (k • e) a) :
    X.paid.Sign a (symbol l) (X.salary F s) := by
  apply u.showcase.leg.sign u.showcase.staffed (u.showcase.license u.valid.valid.toReady)
    (u.backs _ _ ha)
  rw [promote_id]
  exact (u.valid.valid.ink w.sound h hk).sign

variable [Price.InitialAPI]

lemma recall {W : Venue Q.footing.cone} {g}
    (v : W.Staffed) (p : X.paid.Passport W (.id _) 1 g)
    {q} (c : IsCharge (C := W.C.triCat) q)
    (k : ∀ e l, (e,l) ∈ s → ∀ j : ℕ, 0 < j → ∀ a, X.Strong (j • e) a →
      ∃ b, a.BacksMap b g ∧ W.Sign b (symbol l) q) :
    g.collect 1 q = X.salary F s := by
  refine Till.Signed.eq ?_ u.valid.valid u.showcase w.sound (c.collect _ _)
  intro e l h j hj
  obtain ⟨a,ha⟩ := u.strong (j • e)
  obtain ⟨b,hb,hs⟩ := k e l h j hj _ ha
  have t : X.paid.Leg W Q.footing.cone (.id _) (.id _) g 1 :=
    fun _ h => p.quotes h
  exact ⟨a,u.backs _ _ ha,t.sign u.showcase.staffed v.here hb (by rwa [promote_id])⟩

variable [BookLaw] [SealLaw]

lemma tender :
    X.scene.Tender .direct X.paid Q.dir.old X.seed (X.salary F s) (X.fee s) :=
  (u.bareReady.tender_leg u.license u.valid.license
    (u.showcase.leg.restrict Q.safe_footing) (u.drawer w)).mpr
      ((u.valid.tender s).of_iso u.code.some.symm)

lemma gate (v : Y.Office m G) {f} (e : X.Gate Y f) :
    f.collect 1 (Y.fee s) = X.fee s := by
  obtain ⟨pf,g,pg,c,r⟩ := e
  have cost : g.collect 1 (Y.salary G s) = X.salary F s := by
    refine u.recall w v.showcase.staffed pg (v.through w).isCharge ?_
    intro d l h j hj a ha
    obtain ⟨b,hb⟩ := v.strong (j • d)
    exact ⟨b,r _ _ _ ha hb,v.sign w h hj hb⟩
  refine c.collect (s := 1) u.bareReady u.license v.license ?_ ?_ (v.through w) ?_ (v.tender w)
  · exact fun _ hz => pf.shows u.bareBench v.bareBench hz (.self hz)
  · exact fun _ hz => pg.quotes (Q.safe_footing.maps_closed hz)
  · rw [cost]
    exact u.tender w

end Office

lemma Gate.collect [OfficeLaw] [BookLaw] [Price.InitialAPI] [SealLaw]
    {f} (e : X.Gate Y f) (u : X.Valid n) (v : Y.Valid m)
    (w : Q.dir.Eligible s) :
    f.collect 1 (Y.fee s) = X.fee s := by
  obtain ⟨_,u⟩ := u.office
  obtain ⟨_,v⟩ := v.office
  exact u.gate w v e

end Booth
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
