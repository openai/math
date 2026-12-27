module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WireBadge


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P6

set_option maxHeartbeats 30000

open P2 P3.Vol P4 P4.Snake _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Cable
open Log (Budget)

namespace Epoch

variable {I J : Type} {u : I → ℝ} {v : J → ℝ} {r : J → I}
variable {e : Epoch} {T : Theme} {hs : e.Zone T.A}

namespace Vesper

variable (X : e.Vesper T hs u)
variable {d d' : Rise u}

abbrev slot := X.tray.slot

lemma conc (h : X.Gate d) : Concentrated X.slot (X.hat d) :=
  X.valid.high _ h.high

abbrev film := (hs.ink u).slot X.tray.w []

lemma conc_film (h : X.Gate d) : Concentrated X.film (X.hat d) :=
  ((hs.ink u).txn X.tray.w []).conc (X.conc h)

abbrev crown (h : X.Gate d) := X.good.upper h.deep

abbrev E (h : X.Gate d) : e.exactCat T.A u :=
  X.good.E (X.crown h)

def emblem (h : X.Gate d) :
    RepAt X.film (X.hat d) (X.E h) :=
  X.strict.badge h.high

abbrev target (d : Rise u) : e.exactCat T.A u := X.ports.cut d

def ticket (h : X.Gate d) : X.E h ≅ X.target d :=
  asIso (X.good.castUp h.deep)

/-- The negative cut represents concentrated sections in the exact slot. -/
def badge (h : X.Gate d) :
    RepAt X.film (X.hat d) (X.target d) :=
  (X.emblem h).post (X.ticket h)

abbrev txn (hr : Lin v (u ∘ r)) :
    Txn (Obj.change (e.exactPull T.A hr)) (hs.step r hr).tm X.film (X.pull r hr).film :=
  (hs.inkAlong hr).txn X.blank (X.pull r hr).blank (X.matchTray hr)

lemma crown_le (h : X.Gate d) (k : X.Gate d') (m : d ≤ d') :
    ∀ i, (X.crown h).atPole i ≤ (X.crown k).atPole i :=
  fun i => e.station.high_mono (m i)

lemma emblem_inc (h : X.Gate d) (k : X.Gate d') (m : d ≤ d') :
    (X.emblem h).send (X.emblem k) ((Γ X.film).map (homOfLE (X.hat_mono m))) =
      X.good.inc (X.crown h) (X.crown k) (X.crown_le h k m) :=
  Cable.finite_ext (b := e.base T.A (Bgt.basic u)) (fun i =>
    (X.strict.badge_inc h.high k.high (X.cap_mono m) i).trans
     (X.good.eval_inc (X.crown h) (X.crown k) (X.crown_le h k m) i).symm)

lemma emblem_pull (hr : Lin v (u ∘ r)) (h : X.Gate d) :
    (X.txn hr).repMap (X.emblem h) ((X.pull r hr).emblem (h.pull hr))
      (X.hat_pull hr d).le = 𝟙 _ :=
  X.strict.badge_step h.high _ (X.matchDusk hr) (X.pull r hr).strict

lemma badge_inc (h : X.Gate d) (k : X.Gate d') (m : d ≤ d') :
    (X.badge h).send (X.badge k) ((Γ X.film).map (homOfLE (X.hat_mono m))) =
      X.ports.cutπ d d' := by
  rw [← cancel_epi (X.ticket h).hom,badge,badge,RepBy.send_post_sq,
    X.emblem_inc h k m]
  exact (X.good.castUp_cutπ h.deep m).symm

lemma badge_pull (hr : Lin v (u ∘ r)) (h : X.Gate d) :
    (X.txn hr).repMap (X.badge h) ((X.pull r hr).badge (h.pull hr))
      (X.hat_pull hr d).le = 𝟙 _ := by
  rw [← cancel_epi ((e.exactPull T.A hr).map (X.ticket h).hom),
    badge,badge,Txn.repMap_post,X.emblem_pull hr h]
  erw [Category.id_comp, Category.comp_id]
  rfl

variable (P : Rail u)

abbrev scrim := (P.paint hs).slot X.tray.w []

lemma conc_soft (h : X.Gate d) : Concentrated (X.scrim P) (X.hat d) :=
  ((P.paint hs).txn X.tray.w []).conc (X.conc h)

abbrev softTarget (d : Rise u) :=
  (P.soft e.toContext T.A).obj (X.target d)

/-- Soft negative badge. -/
abbrev softBadge (h : X.Gate d) :
    RepAt (X.scrim P) (X.hat d) (X.softTarget P d) :=
  P.lighten hs (X.badge h)

lemma softBadge_inc (h : X.Gate d) (k : X.Gate d') (m : d ≤ d') :
    (X.softBadge P h).send (X.softBadge P k)
      ((Γ (X.scrim P)).map (homOfLE (X.hat_mono m))) =
      (P.soft e.toContext T.A).map (X.ports.cutπ d d') :=
  (P.lighten_inc (X.badge h) (X.badge k) (X.hat_mono m)).trans
    (congrArg _ (X.badge_inc h k m))

variable {P} {Q : Rail v}

abbrev softTxn (p : P.Pass Q r) :
    Txn (Obj.change (p.pull e.toContext T.A)) (hs.step r p.param).tm
      (X.scrim P) ((X.pull r p.param).scrim Q) :=
  (p.along hs).txn X.blank (X.pull r p.param).blank (X.matchTray p.param)

lemma softBadge_pull (p : P.Pass Q r) (h : X.Gate d) :
    (X.softTxn p).repMap (X.softBadge P h)
      ((X.pull r p.param).softBadge Q (h.pull p.param))
      (X.hat_pull p.param d).le = 𝟙 _ :=
  (p.lighten_pull X.blank (X.pull r p.param).blank (X.matchTray p.param) (X.badge h)
    ((X.pull r p.param).badge (h.pull p.param)) (X.hat_pull p.param d).le).trans
    ((congrArg _ (X.badge_pull p.param h)).trans ((Q.soft e.toContext T.A).map_id _))

/-! ### At the pitch

More flexible twist (via `Perf.pitch_vesper`).
-/

variable {z : (hs.wx u).T} {w : (hs.wx v).T} {ℓ : Rise v}

def atBadge (h : X.Gate d) (eq : z = X.hat d) :
    RepAt X.film z (X.target d) := by
  subst z
  exact X.badge h

lemma atBadge_step
    (hr : Lin v (u ∘ r)) (h : X.Gate d) (k : (X.pull r hr).Gate ℓ)
    (eq : z = X.hat d) (er : w = (X.pull r hr).hat ℓ)
    (a : (hs.step r hr).tm z ≤ w)
    (m : d.pull r hr ≤ ℓ) :
    (X.txn hr).repMap (X.atBadge h eq) ((X.pull r hr).atBadge k er) a =
      (X.pull r hr).ports.cutπ (d.pull r hr) ℓ := by
  subst z w
  have b := (X.txn hr).repMap_inc (X.badge h) ((X.pull r hr).badge (h.pull hr))
    ((X.pull r hr).badge k) (X.hat_pull hr d).le ((X.pull r hr).hat_mono m)
  rw [X.badge_pull, (X.pull r hr).badge_inc _ _ m] at b
  erw [Category.id_comp] at b
  exact b.symm

abbrev softAt (P : Rail u) (h : X.Gate d) (eq : z = X.hat d) :
    RepAt (X.scrim P) z (X.softTarget P d) :=
  P.lighten hs (X.atBadge h eq)

lemma softAt_step
    (p : P.Pass Q r) (h : X.Gate d) (k : (X.pull r p.param).Gate ℓ)
    (eq : z = X.hat d) (er : w = (X.pull r p.param).hat ℓ)
    (a : (hs.step r p.param).tm z ≤ w)
    (m : d.pull r p.param ≤ ℓ) :
    (X.softTxn p).repMap (X.softAt P h eq) ((X.pull r p.param).softAt Q k er) a =
      (Q.soft e.toContext T.A).map ((X.pull r p.param).ports.cutπ (d.pull r p.param) ℓ) :=
  (p.lighten_pull X.blank (X.pull r p.param).blank (X.matchTray p.param) (X.atBadge h eq)
    ((X.pull r p.param).atBadge k er) a).trans
    (congrArg _ (X.atBadge_step p.param h k eq er a m))

end Vesper
end Epoch
end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
