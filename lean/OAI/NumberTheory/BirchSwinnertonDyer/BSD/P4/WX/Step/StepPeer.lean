module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CastStage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpStep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.RelThrough
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Listen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.SatAdd

/-!
# Operation transactions after coefficient change

Coherence of evaluated operations when:

* stepping with changed coefficients — by pasting with
  the coefficient transition for the evaluated operation;
* descending to blanks — by cancellation high.

Also when the slot is not itself sensor-valid; `runG`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Step

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 Filter QSlot

variable {C : Context} {W V : WX C} {s : W.Step V}
variable {ps : List (Cut W.T)} {qs : List (Cut V.T)}
variable {d : W.T} {e : V.T}

section Cast

variable {k : Glass C.R} (l : k.Over)
variable {x y : W.Tray} {x' y' : V.Tray}
variable {hx : x.BlankG k} {hy : y.BlankG k} {hx' : x'.BlankG k} {hy' : y'.BlankG k}
variable {m : s.MatchTray x x'} {n : s.MatchTray y y'}

lemma rel_cast
    {f : Sat (x.slotG k) (y.slotG k) d}
    {g : Sat (x'.slotG k) (y'.slotG k) e}
    (h : (s.slotTxnG hx hx' m).Rel (s.slotTxnG hy hy' n) f g) :
    (s.slotTxnG (hx.more l) (hx'.more l) m).Rel
      (s.slotTxnG (hy.more l) (hy'.more l) n)
      (x.castSat y k l f) (x'.castSat y' k l g) :=
  (x.rel_castSat y k l f).through
    (s.same_slotTxnG_more l hx hx' m).symm
    (s.same_slotTxnG_more l hy hy' n).symm
    (h.trans (x'.rel_castSat y' k l g))

lemma natRel_cast
    {f : x.slotG k ⟶ y.slotG k}
    {g : x'.slotG k ⟶ y'.slotG k}
    (h : (s.slotTxnG hx hx' m).NatRel (s.slotTxnG hy hy' n) f g) :
    (s.slotTxnG (hx.more l) (hx'.more l) m).NatRel
      (s.slotTxnG (hy.more l) (hy'.more l) n)
      (x.castHom y k l f) (x'.castHom y' k l g) :=
  (rel_cast l h.ofNat).nat

end Cast

variable {x y : W.α → Wrd W.I} {x' y' : V.α → Wrd V.I}

section Descend

variable {k : Glass C.R} {rs : List (Cut W.T)} {ts : List (Cut V.T)}

private lemma epi_res
    (h : (W.shelf rs x).BlankG k) (r : Restr (W.XG k x) ps rs) :
    ∀ᶠ t in W.rays.high, Epi ((Γmap (res _ _ _ r)).app t) := by
  filter_upwards [h.regular.epi_high h.ambient.conc_high] with t ht
  have h₀ : Epi ((Γmap (π (W.XG k x) rs)).app t) := ht
  rw [← π_res _ _ _ r, Γmap_comp, NatTrans.comp_app] at h₀
  exact epi_of_epi ((Γmap (π (W.XG k x) ps)).app t) _

private lemma res_desc
    {I : Type*} {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {D : Type*} [Category* D] [Abelian D] {X Y : Sh I T D}
    {ps rs : List (Cut T)} {d : T}
    (f : Sat (QSlot X ps) (QSlot Y ps) d)
    (h : Restr X ps rs) (j : Restr Y ps rs) :
    (f.descend h j).prepend (res _ _ _ h) = f.append (res _ _ _ j) :=
  Sat.ext fun _ _ _ => Sat.res_descend ..

lemma rel_descend (s : W.Step V)
    {hx : (W.shelf ps x).BlankG k} {hy : (W.shelf ps y).BlankG k}
    {hx' : (V.shelf qs x').BlankG k} {hy' : (V.shelf qs y').BlankG k}
    {m : s.MatchTray (W.shelf ps x) (V.shelf qs x')}
    {n : s.MatchTray (W.shelf ps y) (V.shelf qs y')}
    {f : Sat (W.stage k ps x) (W.stage k ps y) d}
    {g : Sat (V.stage k qs x') (V.stage k qs y') e}
    (h : (s.slotTxnG hx hx' m).Rel (s.slotTxnG hy hy' n) f g)
    (bx : (W.shelf rs x).BlankG k) (by₀ : (W.shelf rs y).BlankG k)
    (bx' : (V.shelf ts x').BlankG k) (by' : (V.shelf ts y').BlankG k)
    (a : s.MatchTray (W.shelf rs x) (V.shelf ts x'))
    (b : s.MatchTray (W.shelf rs y) (V.shelf ts y'))
    (rx : Restr (W.XG k x) ps rs) (ry : Restr (W.XG k y) ps rs)
    (rx' : Restr (V.XG k x') qs ts) (ry' : Restr (V.XG k y') qs ts) :
    (s.slotTxnG bx bx' a).Rel (s.slotTxnG by₀ by' b)
      (f.descend rx ry) (g.descend rx' ry') := by
  refine Txn.rel_cancel s.rays by'.pm.toIsWeak (epi_res bx rx)
    (s.natRel_res hx hx' m bx bx' a rx rx') ?_
  rw [res_desc, res_desc]
  exact h.append (s.natRel_res hy hy' n by₀ by' b ry ry')

end Descend

namespace Matches

variable {f : ∀ i, WOp (x i) (y i)} {g : ∀ i, WOp (x' i) (y' i)}

lemma rel_evalG
    (h : s.Matches ps qs f g) (k : Glass C.R)
    (hf : W.station.Has ps d f)
    (hg : V.station.Has qs e g)
    (m : s.MatchTray (W.shelf ps x) (V.shelf qs x'))
    (n : s.MatchTray (W.shelf ps y) (V.shelf qs y'))
    (le : e ≤ s.tm.lin d) :
    (s.slotTxnG (hf.src.wxBlank.push k) (hg.src.wxBlank.push k) m).Rel
      (s.slotTxnG (hf.tgt.wxBlank.push k) (hg.tgt.wxBlank.push k) n)
      (W.evalG k ps d f) (V.evalG k qs e g) :=
  rel_cast k (h.rel hf hg m n le)

lemma rel_runG
    (h : s.Matches [] [] f g) {k : Glass C.R}
    (hf : W.station.Has [] d f)
    (hg : V.station.Has [] e g)
    (hx : (W.shelf ps x).BlankG k) (hy : (W.shelf ps y).BlankG k)
    (hx' : (V.shelf qs x').BlankG k) (hy' : (V.shelf qs y').BlankG k)
    (m : s.MatchTray (W.shelf ps x) (V.shelf qs x'))
    (n : s.MatchTray (W.shelf ps y) (V.shelf qs y'))
    (le : e ≤ s.tm.lin d) :
    (s.slotTxnG hx hx' m).Rel (s.slotTxnG hy hy' n)
      (W.runG k ps d f) (V.runG k qs e g) := by
  have a := h.rel_evalG k hf hg ⟨m.w,.nil⟩ ⟨n.w,.nil⟩ le
  have H := s.rel_descend a hx hy hx' hy' m n
    (by simp) (by simp) (by simp) (by simp)
  rw [Sat.descend_nil, Sat.descend_nil] at H
  exact H

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Step.Matches
