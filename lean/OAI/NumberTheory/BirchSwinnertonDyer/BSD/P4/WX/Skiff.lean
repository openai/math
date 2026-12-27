module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.See
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CastStage

/-!
# Sending section operations

Some rules for `SeesG.send` on sections of a Sat operation:
change glass after sending amounts to casting the whole operation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory SharedCat P2

variable {C : Context} {W : WX C} {i : W.α}
variable {X Y : Dress C} {u v : W.Tray}
variable {a b d : W.T} {g : Glass C.R}

namespace Box.SeesG

theorem send_rel (k : g.Over)
    (hx : (u.box a).SeesG g i X) (hy : (v.box b).SeesG g i Y)
    {f : Sat (u.slotG g) (v.slotG g) d}
    {f' : Sat (u.slotG (g.trans k)) (v.slotG (g.trans k)) d}
    (e : (u.moreSlot g k).Rel (v.moreSlot g k) f f') (c : a + d ≤ b) :
    k.push.map (hx.send hy (f.Γ.app a b c)) =
      (hx.more k).send (hy.more k) (f'.Γ.app a b c) := by
  apply hx.send_more hy k
  rw [Box.skip_def,Box.skip_def,Txn.skip_rfl,Txn.skip_rfl]
  exact Skip.square_iff.mpr (e.comm ..)

theorem send_natRel (k : g.Over)
    (hx : (u.box a).SeesG g i X) (hy : (v.box a).SeesG g i Y)
    {f : u.slotG g ⟶ v.slotG g}
    {f' : u.slotG (g.trans k) ⟶ v.slotG (g.trans k)}
    (e : (u.moreSlot g k).NatRel (v.moreSlot g k) f f') :
    k.push.map (hx.send hy ((Γmap f).app a)) =
      (hx.more k).send (hy.more k) ((Γmap f').app a) := by
  apply hx.send_more hy k
  rw [Box.skip_def,Box.skip_def,Txn.skip_rfl,Txn.skip_rfl]
  exact Skip.square_iff.mpr (e.comm a)


variable {V : WX C} {r t : V.Tray} {b' : V.T}

theorem send_stepNat (s : W.Step V) {j : V.α}
    (hx : (u.box a).SeesG g (s.r j) X) (hy : (v.box a).SeesG g (s.r j) Y)
    (hx' : (r.box b').SeesG g j X) (hy' : (t.box b').SeesG g j Y)
    (h : s.MatchTray u r) (k : s.MatchTray v t)
    (l : s.tm a = b')
    {f : u.slotG g ⟶ v.slotG g} {f' : r.slotG g ⟶ t.slotG g}
    (sq : (s.slotTxnG hx.blank hx'.blank h).NatRel (s.slotTxnG hy.blank hy'.blank k) f f') :
    hx.send hy ((Γmap f).app a) = hx'.send hy' ((Γmap f').app b') := by
  apply send_step s hx hy hx' hy' (h.box l) (k.box l)
  subst b'
  change Skip.seq _ ((s.slotTxnG hy.blank hy'.blank k).skip (x := a) rfl) =
    Skip.seq ((s.slotTxnG hx.blank hx'.blank h).skip (x := a) rfl) _
  rw [Txn.skip_rfl,Txn.skip_rfl]
  exact Skip.square_iff.mpr (sq.comm a)

end Box.SeesG

variable {ps qs : List (Cut W.T)} {x y : W.α → Wrd W.I}

abbrev castWindow (W : WX C) (g : Glass C.R) (k : g.Over) (ps) (x) :=
  (W.shelf ps x).moreSlot g k

variable (g) (k : g.Over)

theorem castEval_rel {d} {f : ∀ i, WOp (x i) (y i)} :
    (W.castWindow g k ps x).Rel (W.castWindow g k ps y)
      (W.evalG g ps d f) (W.evalG (g.trans k) ps d f) := by
  rw [← cast_evalG g k]
  exact Tray.rel_castSat ..

theorem castEval0_rel {f : ∀ i, WOp (x i) (y i)} :
    (W.castWindow g k ps x).NatRel (W.castWindow g k ps y)
      (W.evalG0 g ps f) (W.evalG0 (g.trans k) ps f) :=
  (castEval_rel g k).nat

theorem castRes_rel (r : QSlot.Restr (W.XG g x) ps qs) :
    (W.castWindow g k ps x).NatRel (W.castWindow g k qs x)
      (QSlot.res _ _ _ r) (QSlot.res _ _ _ (castRestr g k r)) := by
  rw [← castMap_res g k r]
  exact Tray.rel_castHom _ _ _ _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
