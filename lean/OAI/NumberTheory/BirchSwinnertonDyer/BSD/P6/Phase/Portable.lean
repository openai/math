module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch.EvalKron
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Freeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Played

/-!
# Transport of phases by marking
-/

@[expose] public noncomputable section
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 Time BSD.Bound
open scoped Cut

variable {C : Context} {s : Finset ℝ} {hs : C.Zone s}
  {I J : Type} {u : I → ℝ} {v : J → ℝ} {P : Rail u}

variable {e : Crossing (hs.wx u)} {f : (hs.wx u).Depth} {F : Flavor I}
  {w : (hs.wx u).α → Wrd (hs.wx u).I} {ps : List (Cut (hs.wx u).T)}

variable {t : Finset ℝ} {ht : C.Zone t} {Q : Rail v}
  {τ : TMap (hs.wx u).T (ht.wx v).T}
  {k : (hs.wx u).Step (ht.wx v)}
  {K : C.exactCat s u ⥤ C.exactCat t v}
  {L : P.Cat C s ⥤ Q.Cat C t}
  {iso : P.soft C s ⋙ L ≅ K ⋙ Q.soft C t}

structure Portable (k : (hs.wx u).Step (ht.wx v))
    (τ : TMap (hs.wx u).T (ht.wx v).T)
    {K : C.exactCat s u ⥤ C.exactCat t v}
    {L : P.Cat C s ⥤ Q.Cat C t}
    (iso : P.soft C s ⋙ L ≅ K ⋙ Q.soft C t) : Prop where
  lin : τ.lin = k.tm.lin
  rays : τ.Rays (hs.wx u).rays (ht.wx v).rays
  lit : (hs.wx u).arch.Illuminates (ht.wx v).arch k.r K
  exp : PMBase.PreservesExp (A := P.pm C s) (B := Q.pm C t) K L iso.symm.app

namespace Portable

lemma sync (p : Portable k τ iso) (x) :
    Sync τ k.r x (k.e x) :=
  sync_of_reindex τ _ k.linLe.lin fun a => by
    rw [← a.tm k x]
    exact Subtype.ext (DFunLike.congr_fun p.lin _)

lemma fee (p : Portable k τ iso) (e : Crossing (hs.wx u)) (f : (hs.wx u).Depth) :
    Txn.Fee τ τ (charge e f) (charge (e.step k) (feeStep k f)) := by
  rw [Txn.fee_iff,p.lin,step_charge]

variable [iK : K.Additive] [L.Additive]

lemma tuned (p : Portable k τ iso) {c : Deck P hs} {d : Deck Q ht}
    (m : Tuned c e F) (n : Tuned d (e.step k) (F.reindex k.r))
    {a : Txn (Obj.change K) τ c.X d.X} {b : Txn (Obj.change L) τ c.Y d.Y}
    (sq : a.RepSquare b c.txn d.txn iso) :
    b.NatRel b m.phase n.phase := by
  have h := n.sounds
  rw [Flavor.dynamic_reindex] at h
  refine m.sounds.transmit (F := K) (f := a) h p.rays iso p.exp ?_ ?_
  · exact @sq
  let K' : (hs.wx u).arch.Cat ⥤ (ht.wx v).arch.Cat := K
  have : K'.Additive := iK
  exact m.calibration.view.signal_txn (K := K') n.calibration.view a p.lit p.rays (p.sync _) (p.sync _)
    m.calibration.ok.audible n.calibration.ok.audible

abbrev shift (k : (hs.wx u).Step (ht.wx v)) (a : Marker (hs.wx u).b.u) :=
  a.reindex k.r k.linLe.lin

abbrev marks (e : Crossing (hs.wx u)) (a : Marker (hs.wx u).b.u) :=
  [a.atCut e.x,e.cut]

variable {v' : (ht.wx v).α → Wrd (ht.wx v).I}
  {F' : Flavor J}

lemma transfer (p : Portable k τ iso)
    (h : Ready P e f F) (h' : Ready Q (e.step k) (feeStep k f) F')
    (fl : F.reindex k.r = F')
    (hw : (hs.wx u).Valid w) (hv : (ht.wx v).Valid v')
    {b : Txn (Obj.change L) τ ((P.paint hs).slot w [e.cut]) ((Q.paint ht).slot v' [(e.step k).cut])}
    (s : ∀ a, Txn (Obj.change K) τ
      ((hs.ink u).slot w (marks e a))
      ((ht.ink v).slot v' (marks (e.step k) (shift k a))))
    (l : ∀ a, Txn (Obj.change L) τ
      ((P.paint hs).slot w (marks e a))
      ((Q.paint ht).slot v' (marks (e.step k) (shift k a))))
    (sq : ∀ a, (s a).RepSquare (l a)
      (P.softTxn hs w (marks e a)) (Q.softTxn ht v' _) iso)
    (n : ∀ a, b.NatRel (l a) (mark (P.paint hs) e w a)
      (mark (Q.paint ht) (e.step k) v' (shift k a))) :
    b.Rel b (h.edge hw) (h'.edge hv) := by
  subst F'
  refine (cover P e hw).rel p.rays
    ((Q.paint ht).trayPM ((e.step k).blank hv)).toIsWeak (p.fee e f)
    (fun a => mark (Q.paint ht) (e.step k) v' (shift k a)) l n ?_
  intro a
  rw [h.performed hw a,h'.performed hv (shift k a)]
  have z : (l a).NatRel (l a)
      (h.station hw a).phase (h'.station hv (shift k a)).phase :=
    p.tuned (a := s a) (b := l a) (h.station hw a).tuned (h'.station hv (shift k a)).tuned (sq a)
  rw [← book_prepend,← book_prepend]
  exact (z.ofNat.relax h.charge_nonneg h'.charge_nonneg (p.fee e f)).prepend (n a)

end Portable

lemma portable_along (hs : C.Zone s) {r : J → I} (h : P.Pass Q r) :
    Portable (hs.step r h.param) (hs.step r h.param).tm (h.softIso C s) where
  lin := rfl
  rays := (hs.step r h.param).rays
  lit := Arch.Illuminates.reindex (C.exactRe s h.param)
  exp := PMBase.preservesExp_reindex (A := P.pm C s) (B := Q.pm C s)
    (C.exactRe s h.param) (h.re C s)

variable {z : Finset ℝ} (P) (hz : C.Zone z) (d : SplitZone s t z)

lemma portable_l (x : C.exactCat s u) (t₀) :
    Portable (hs := hz.mono d.sub_right) (ht := hz)
      (d.limbR hz u).step ((d.tm hz u).left t₀)
      (Stack.leftIso (P.softCmp hz d) x) where
  lin := rfl
  rays := (d.limbL hz u).raysLeft (d.limbR hz u) t₀
  lit := (hz.exactPair d u).illuminates_left x
  exp := PMBase.preservesExp_left (A := P.pm C s) (D := P.pm C t) (L := P.pm C z)
    (hz.exactKron d u) (P.kron hz d) x

lemma portable_r (y : C.exactCat t u) (u₀) :
    Portable (hs := hz.mono d.sub_left) (ht := hz)
      (d.limbL hz u).step ((d.tm hz u).right u₀)
      (Stack.rightIso (P.softCmp hz d) y) where
  lin := rfl
  rays := (d.limbL hz u).raysRight (d.limbR hz u) u₀
  lit := (hz.exactPair d u).illuminates_right y
  exp := PMBase.preservesExp_right (A := P.pm C s) (D := P.pm C t) (L := P.pm C z)
    (hz.exactKron d u) (P.kron hz d) y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
