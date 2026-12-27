module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Hat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WireBadge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Polish

/-!
# Gate badges of stellar rosters

Identification of exact and soft slot sections with projectives at each
high corner of a square of overrides. In particular with the objects
mapping to the Laurent prefixes (the latter always in their nominal
coordinate system).
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6.Epoch
open P3.Stars Cable

variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
variable {b : Bgt I} {c : Bgt J} {r : J → I}
variable {k : I → Docking}

namespace Roster

variable (X : e.Roster hs b k)
variable {d t d' t' : Rise b.u} {m m' : Finset Bool}

lemma blank : X.tray.Blank :=
  X.lay.records.valid.blank

lemma strict : X.lay.records.Strict :=
  X.lay.strict (Budget.light_basic _)

abbrev slot := X.tray.slot

/-- Exact slot in Arch ink. -/
abbrev film := (hs.ink b.u).slot X.w X.ps

/-- Soft (positive or bilateral) slot. -/
abbrev scrim (P : Rail b.u) := (P.paint hs).slot X.w X.ps

/-- Exact high projective at corner. -/
abbrev E (g : X.Gate d t) (hm : m.Nonempty) : e.exactCat s b.u :=
  X.ready.E (g.pole hm)

/-- Identify sections on the physical corner with the nominal cable projective.
This is an actual identification of representatives of `Γ` in the Freyd category. -/
def badge (g : X.Gate d t) (hm : m.Nonempty) :
    RepAt X.film (X.hat d t m) (X.E g hm) :=
  X.strict.badge (X.high g hm)


lemma conc (g : X.Gate d t) (hm : m.Nonempty) :
    Concentrated X.slot (X.hat d t m) :=
  X.lay.records.valid.high _ (X.high g hm)

lemma zero (g : X.Gate d t) : IsZero ((Γ X.slot).obj (X.hat d t ∅)) :=
  X.lay.records.valid.low _ (X.low g)

lemma conc_film (g : X.Gate d t) (hm : m.Nonempty) :
    Concentrated X.film (X.hat d t m) :=
  ((hs.ink b.u).txn X.w X.ps).conc (X.conc g hm)

lemma zero_film (g : X.Gate d t) : IsZero ((Γ X.film).obj (X.hat d t ∅)) :=
  (Functor.map_isZero _ (X.zero g)).of_iso (((hs.ink b.u).txn X.w X.ps).app _).symm

lemma hat_le :
    X.hat d t m ≤ X.hat d' t' m' ↔ e.square d t m ≤ e.square d' t' m' := by
  rw [hat,hat, add_le_add_iff_left, WX.pole_le]
  refine ⟨fun h i v => (mul_le_mul_iff_right₀ (X.scale_pos i)).mp ?_, fun h i v => ?_⟩
  · rw [← cap_apply, ← cap_apply]
    exact h i v
  · rw [cap_apply,cap_apply]
    exact mul_le_mul_of_nonneg_left (h i v) (X.scale_pos i).le


lemma badge_inc (g : X.Gate d t) (g' : X.Gate d' t')
    (hm : m.Nonempty) (hm' : m'.Nonempty)
    (p : X.hat d t m ≤ X.hat d' t' m') :
    (X.badge g hm).send (X.badge g' hm') ((Γ X.film).map (homOfLE p)) =
      X.ready.inc (g.pole hm) (g'.pole hm') (X.hat_le.mp p) := by
  have h : X.cap d t m ≤ X.cap d' t' m' := (X.wire.boxE_le ..).mp p
  exact Cable.finite_ext (b := e.base s b) (fun i =>
    (X.strict.badge_inc (X.high g hm) (X.high g' hm') h i).trans
      (X.ready.eval_inc (g.pole hm) (g'.pole hm') (X.hat_le.mp p) i).symm)


abbrev txn (h : b.Change c r) :
    Txn (Obj.change (e.exactPull s h.param)) (hs.step r h.param).tm X.film (X.pull h).film :=
  (hs.inkAlong h.param).txn X.blank (X.pull h).blank (X.matchTray h)

lemma badge_pull (h : b.Change c r) (g : X.Gate d t) (hm : m.Nonempty) :
    (X.txn h).repMap (X.badge g hm) ((X.pull h).badge (g.pull h) hm)
      (X.hat_pull h d t m).le = 𝟙 _ :=
  X.strict.badge_step (X.high g hm) _ (X.matchWire h) (X.pull h).strict

variable (P : Rail b.u)

lemma conc_soft (g : X.Gate d t) (hm : m.Nonempty) :
    Concentrated (X.scrim P) (X.hat d t m) :=
  ((P.paint hs).txn X.w X.ps).conc (X.conc g hm)

lemma zero_soft (g : X.Gate d t) : IsZero ((Γ (X.scrim P)).obj (X.hat d t ∅)) :=
  (Functor.map_isZero _ (X.zero g)).of_iso (((P.paint hs).txn X.w X.ps).app _).symm

abbrev softE (g : X.Gate d t) (hm : m.Nonempty) : P.Cat e.toContext s :=
  (P.soft e.toContext s).obj (X.E g hm)

abbrev softBadge (g : X.Gate d t) (hm : m.Nonempty) :
    RepAt (X.scrim P) (X.hat d t m) (X.softE P g hm) :=
  P.lighten hs (X.badge g hm)


lemma softBadge_inc (g : X.Gate d t) (g' : X.Gate d' t')
    (hm : m.Nonempty) (hm' : m'.Nonempty)
    (p : X.hat d t m ≤ X.hat d' t' m') :
    (X.softBadge P g hm).send (X.softBadge P g' hm') ((Γ (X.scrim P)).map (homOfLE p)) =
      (P.soft e.toContext s).map (X.ready.inc (g.pole hm) (g'.pole hm') (X.hat_le.mp p)) :=
  (P.lighten_inc (X.badge g hm) (X.badge g' hm') p).trans
    (congrArg _ (X.badge_inc g g' hm hm' p))

variable {P} {Q : Rail c.u}

abbrev softTxn (h : b.Change c r) (p : P.Pass Q r) :
    Txn (Obj.change (p.pull e.toContext s)) (hs.step r h.param).tm
      (X.scrim P) ((X.pull h).scrim Q) :=
  (p.along hs).txn X.blank (X.pull h).blank (X.matchTray h)

lemma softBadge_pull (h : b.Change c r) (p : P.Pass Q r)
    (g : X.Gate d t) (hm : m.Nonempty) :
    (X.softTxn h p).repMap (X.softBadge P g hm) ((X.pull h).softBadge Q (g.pull h) hm)
      (X.hat_pull h d t m).le = 𝟙 _ :=
  (p.lighten_pull X.blank (X.pull h).blank (X.matchTray h) (X.badge g hm)
    ((X.pull h).badge (g.pull h) hm) (X.hat_pull h d t m).le).trans
    ((congrArg _ (X.badge_pull h g hm)).trans ((Q.soft e.toContext s).map_id _))


lemma capture (g : X.Gate d t) (hm : m.Nonempty) :
    (X.tray.box (X.hat d t m)).Captures
      (fun i => ((X.band i).wire e.toContext).dressE (X.cap d t m i)) :=
  X.lay.records.capturesE _ (X.high g hm)

variable (Y : e.Roster hs b k)

/-- A static calculation at two high corners of two squares identifies
the action here, in the exact Arch slot, with the action on Cable. -/
lemma badge_onE (g : X.Gate d t) (g' : Y.Gate d' t')
    (hm : m.Nonempty) (hm' : m'.Nonempty)
    {z} (f : Sat X.slot Y.slot z)
    (l : X.hat d t m + z ≤ Y.hat d' t' m')
    {a : ∀ i, (X.spool i).wide ⟶ (Y.spool i).wide}
    (ha : e.signal.GoodMap (e.base s b) a)
    (pay : ∀ i, (a i).Allows (e.square d t m i) (e.square d' t' m' i))
    (u : (X.capture g hm).Lifts (Y.capture g' hm') (f.Γ.app _ _ l)
      (fun i => (a i).onE ((g.pole hm).high i) ((g'.pole hm').high i) (pay i))) :
    (X.badge g hm).send (Y.badge g' hm') (((hs.ink b.u).push f).Γ.app _ _ l) =
      X.ready.onE Y.ready.toGood ha (g.pole hm) (g'.pole hm') pay :=
  Cable.finite_ext (b := e.base s b) (fun i =>
    (X.strict.badge_send Y.strict (X.high g hm) (Y.high g' hm') f l u i).trans
      (X.ready.eval_onE Y.ready.toGood ha (g.pole hm) (g'.pole hm') pay i).symm)


lemma softBadge_send (P : Rail b.u) (g : X.Gate d t) (g' : Y.Gate d' t')
    (hm : m.Nonempty) (hm' : m'.Nonempty)
    {z} (f : Sat X.slot Y.slot z) (l : X.hat d t m + z ≤ Y.hat d' t' m') :
    (X.softBadge P g hm).send (Y.softBadge P g' hm') (((P.paint hs).push f).Γ.app _ _ l) =
      (P.soft e.toContext s).map
        ((X.badge g hm).send (Y.badge g' hm') (((hs.ink b.u).push f).Γ.app _ _ l)) :=
  P.lighten_send (X.badge g hm) (Y.badge g' hm') f l

end Roster
end P6.Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
