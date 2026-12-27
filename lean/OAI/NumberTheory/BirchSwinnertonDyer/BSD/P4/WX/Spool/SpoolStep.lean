module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Spool.SpoolPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.WeftStep

/-!
# Window-step compatibility of joint gauges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Spool
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log

section
open VP
variable {I J R : Type} [Ring R] {L : Plot R} {b : Budget I} {S T U : I → Subring R}
variable (h : ∀ i, Cross (S i) (T i) (U i))
variable (r : J → I) {c : Budget J} (le : (b.comp r).Le c)
    {S' T' U' : J → Subring R}
    (h' : ∀ j, Cross (S' j) (T' j) (U' j))
    (s : ∀ j, S (r j) ≤ S' j) (t : ∀ j, T (r j) ≤ T' j) (u : ∀ j, U (r j) ≤ U' j)

def pulCmp : (tensor h (L := L)).Compare (tensor h') (VP.pull r le s) (VP.pull r le t) (VP.pull r le u) where
  app _ _ := Iso.refl _
  naturality _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

lemma pulCmp_pointed : (pulCmp (L := L) h r le h' s t u).Pointed :=
  Vec.ap_id _
end

variable {C : Context} {g : Glass C.R} {V W : WX C} {s : V.Step W}
variable {L M : V.Limb} {L' M' : W.Limb}
variable (f : s.Link L L') (l : s.Link M M') (h : L.Apart M) (h' : L'.Apart M')

variable (g) in
def scmp : (h.tensorG g).Compare (h'.tensorG g)
    (f.step.pullG g) (l.step.pullG g) (s.pullG g) :=
  pulCmp (h.cross g) s.r s.linLe.le (h'.cross g) _ _ _

variable (g) in
lemma scmp_pointed : (scmp g f l h h').Pointed :=
  pulCmp_pointed (h.cross g) s.r s.linLe.le (h'.cross g) _ _ _

variable {x : L.wx.Tray} {y : M.wx.Tray} {z : V.Tray}
variable {x' : L'.wx.Tray} {y' : M'.wx.Tray} {z' : W.Tray}
variable {X : L.wx.vpG g} {Y : M.wx.vpG g}
variable {d : L.wx.T} {e : M.wx.T} {d' : L'.wx.T} {e' : M'.wx.T}
variable {p : Spool g x d X} {q : Spool g y e Y}
variable {p' : Spool g x' d' ((f.step.pullG g).obj X)}
  {q' : Spool g y' e' ((l.step.pullG g).obj Y)}

theorem match_pair (a : Match f.step p p') (b : Match l.step q q')
    (w : L.QWeft M g x y z) (w' : L'.QWeft M' g x' y' z') (c : s.MatchTray z z')
    (hw : ∀ i j k j' k', HEq j j' → HEq k k' →
      HEq (w.pair (s.r i) (j,k)) (w'.pair i (j',k'))) :
    Match s (p.pair q w) (p'.pair q' w') := by
  have m := (p.pair q w).match_carry s w'.final_blank c
    ((f.joinMap l d e).trans (congrArg₂ _ a.degree b.degree))
  have t := Stack.transAt_pt (S := w.stack) (S' := w'.stack)
    (p := a.txn) (q := b.txn) (w := m.txn)
    (scmp_pointed g f l w.apart w'.apart).day p.spanned q.spanned
    (fun _ _ => (w.pt_step f l w' a.geometry b.geometry c hw _ _).le)
  exact ⟨c, m.degree, Spool.ext <| Stack.rep_eq <| t.repIso a.along b.along m.along⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Spool
