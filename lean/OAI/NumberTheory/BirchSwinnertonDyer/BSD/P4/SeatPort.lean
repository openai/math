module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotPort
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Shelf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DaySlot

/-!
# Scans on panels

Restriction of an (ordinary) Scan or Slot, the resulting rig `seatRig`,
and compatibility with ports.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat Log _root_.CategoryTheory CategoryTheory
open Short (Panel seat)

variable {R : Realization} [R.World]
variable {α β I J K : Type} [Finite I] [LinearOrder I]
    [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {a : Budget α} {b : Budget β} {A : α → AxBlock ℝ I}
variable {X : Room R A (.ord a I)} {X' : ∀ s : Sonde R a A, s.Room}

namespace Scan

variable (S : Scan (.ord a I) X X')
variable (P : Panel a I) (hx : S.Reg P.cuts)

def panel : (h : S.Reg P.cuts) → Scan (.ord a I) (QSlot X P.cuts)
    (fun s => QSlot (X' s) (P.on s)) :=
  P.elim (fun _ h => h.scan)

lemma panel_ofList (ps) (h : S.Reg ps) :
    S.panel (.ofList ps) h = h.scan := rfl

lemma panel_nil : S.panel .nil S.reg_nil = S := rfl

lemma natRel_panel (s : Sonde R a A) :
    (S.test s).NatRel ((S.panel P hx).test s) (QSlot.π ..) (QSlot.π ..) := by
  cases P; exact S.natRel_π hx.reg hx.sense s

lemma Reg.on {S : Scan (.ord a I) X X'} (hx : S.Reg P.cuts) (s : Sonde R a A) :
    QSlot.Regular (X' s) (P.on s) := by cases P; exact hx.sense s

variable {S} {s : Sonde R a A} {m : ℕ} {hm : m ≤ s.n}
    {g : Txn (Obj.change (s.sense.redOver hm)) (.id _) (X' s) (X' (s.power m))}

lemma Red.panel (p : S.Red s hm g) (hg : g.Descends (P.on s) (P.on s)) :
    (S.panel P hx).Red s hm (g.qslot hg) := by
  cases P; exact p.qslot hx.reg hx.sense hg

end Scan

namespace Station

variable {S : Station R A (.ord a I)}
variable (P : Panel a I) {w v : α → Wrd I}

abbrev Slot.panel (h : S.Slot P.cuts w) :
    Scan (.ord a I) (S.slot w P.cuts)
      (fun s => s.sense.slot (w s.i) (P.on s)) :=
  (S.scan h.valid).panel P h.regScan

abbrev Slot.seatRig (h : S.Slot P.cuts w) (x : OTb a I) :
    Rig (saw R a A) (seat R A w x P) :=
  (h.panel P).rig x

lemma Slot.represented (h : S.Slot P.cuts w) {x} (hc : Concentrated (S.slot w P.cuts) x) :
    (h.seatRig P x).Represented :=
  (h.panel P).repr hc

lemma Has.rel_panel {f : ∀ i, WOp (w i) (v i)} {d} (hf : S.Has P.cuts d f)
    (s : Sonde R a A) :
    ((hf.src.panel P).test s).Rel ((hf.tgt.panel P).test s) (S.eval P.cuts d f)
      ((f s.i).eval s.sense (P.on s)) := by cases P; exact hf.rel s

end Station

namespace Scan

variable {S : Scan (.ord a I) X X'}

section
variable {B : β → AxBlock ℝ J}
    {Y : Room R B (.ord b J)} {Y' : ∀ t : Sonde R b B, t.Room}
    {H : Scan (.ord b J) Y Y'} {τ : TMap (OTb a I) (OTb b J)}
variable (P : Panel a I) (Q : Panel b J)

lemma Push.panel_of {s : Sonde R a A} {t : Sonde R b B}
    {L : Obj (House R a A) ⥤ Obj (House R b B)} [Vec.Push L]
    {L' : Obj s.sense.P ⥤ Obj t.sense.P} [Vec.Push L']
    {τ' : TMap (STw s.p I) (STw t.p J)}
    {f : Txn L τ X Y} {g : Txn L' τ' (X' s) (Y' t)}
    (p : S.Push H f s t g) (hx : S.Reg P.cuts) (hy : H.Reg Q.cuts)
    {f₁ : Txn L τ (QSlot X P.cuts) (QSlot Y Q.cuts)}
    {g₁ : Txn L' τ' (QSlot (X' s) (P.on s)) (QSlot (Y' t) (Q.on t))}
    (hf : f.NatRel f₁ (QSlot.π ..) (QSlot.π ..))
    (hg : g.NatRel g₁ (QSlot.π ..) (QSlot.π ..)) :
    (S.panel P hx).Push (H.panel Q hy) f₁ s t g₁ := by
  cases P; cases Q
  exact p.qslot_of hx.reg hx.sense hy.reg hy.sense hf hg

namespace GrowPort

variable {r : β → α} {k : ∀ i, (A (r i)).s ⊆ (B i).s}
variable (L : GrowPort (.ord a I) (.ord b J) r k τ X' Y')

abbrev panel := L.roof P.on Q.on

lemma descends_panel' (h : τ.Arranges P.cuts Q.cuts)
    (px : ∀ s : Sonde R a A, IsPMat s.sense.rays (X' s))
    (py : ∀ t : Sonde R b B, IsPMat t.sense.rays (Y' t))
    (rx : ∀ s, QSlot.Regular (X' s) (P.on s))
    (ry : ∀ t, QSlot.Regular (Y' t) (Q.on t)) :
    L.Descends P.on Q.on := by
  cases P; cases Q
  exact L.descends' h px py rx ry

variable (hx : S.Reg P.cuts) (hy : H.Reg Q.cuts)

include hx hy in lemma descends_panel (h : τ.Arranges P.cuts Q.cuts) :
    L.Descends P.on Q.on :=
  L.descends_panel' P Q h S.pmSense H.pmSense (hx.on P) (hy.on Q)

variable {L} {le : (a.comp r).Le b} {f : Txn (Obj.change (House.grow r le k)) τ X Y}

lemma Fits.panel_of (hf : L.Fits S H f) (df : f.Descends P.cuts Q.cuts) (dp) :
    (L.panel P Q dp).Fits (S.panel P hx) (H.panel Q hy) (f.qslot df) := by
  cases P; cases Q
  exact hf.qslot_of hx hy df dp

lemma Fits.panel (hf : L.Fits S H f) (h : τ.Arranges P.cuts Q.cuts) :
    (L.panel P Q (L.descends_panel P Q hx hy h)).Fits (S.panel P hx) (H.panel Q hy)
      (f.qslot (hf.descends hx hy h)) :=
  hf.panel_of P Q hx hy _ _

end GrowPort
end

section

attribute [local instance] Vec.pushId

variable {r : β → α} {le : (a.comp r).LinLe b} (P : Panel a I)
variable {Y : Room R (fun i => A (r i)) (.ord b I)}
variable {H : Scan (.ord b I) Y (fun t => X' (t.over a A r))}
    {f : PullTxn X r le Y}
variable (hx : S.Reg P.cuts) (hy : H.Reg (P.pull r le).cuts)

include hx hy in lemma FitsPull.descends (_hf : S.FitsPull r le H f) :
    f.Descends P.cuts (P.pull r le).cuts :=
  f.descends (Twist.reindexMap_rays _ _) S.pm.toIsWeak H.pm.toIsWeak S.pm.conc_high
    hx.reg hy.reg (fun _ => Iff.rfl)

lemma FitsPull.panel (hf : S.FitsPull r le H f) :
    (S.panel P hx).FitsPull r le (H.panel (P.pull r le) hy)
      (f.qslot (hf.descends P hx hy)) := by
  refine (iff_push ..).mpr fun t => ?_
  refine (((iff_push ..).mp hf) t).panel_of P (P.pull r le) hx hy
    (f.natRel_π (hf.descends P hx hy)) ?_
  intro x
  exact (Category.comp_id _).trans (Category.id_comp _).symm

lemma Pulls.panel (h : S.Pulls r le H) :
    (S.panel P hx).Pulls r le (H.panel (P.pull r le) hy) :=
  ⟨_, h.fits.panel P hx hy⟩

end

namespace StackPort

variable {B : α → AxBlock ℝ J}
    {Y : Room R B (.ord a J)} {Y' : ∀ t : Sonde R a B, t.Room}
    {H : Scan (.ord a J) Y Y'}
variable {C : α → AxBlock ℝ K}
    {Z : Room R C (.ord a K)} {Z' : ∀ u : Sonde R a C, u.Room}
    {G : Scan (.ord a K) Z Z'}
variable {k : ∀ i, Forked (A i).s (B i).s (C i).s} {τ : TMap₂ (OTb a I) (OTb a J) (OTb a K)}
variable (P : Panel a I) (Q : Panel a J) (N : Panel a K)
variable (L : StackPort (.ord a I) (.ord a J) (.ord a K) k τ X' Y' Z')

abbrev panel := L.roof P.on Q.on N.on

lemma descends_panel' (h : τ.Arranges P.cuts Q.cuts N.cuts)
    (px : ∀ s : Sonde R a A, IsPMat s.sense.rays (X' s))
    (py : ∀ t : Sonde R a B, IsPMat t.sense.rays (Y' t))
    (pz : ∀ u : Sonde R a C, IsPMat u.sense.rays (Z' u))
    (rx : ∀ s, QSlot.Regular (X' s) (P.on s))
    (ry : ∀ t, QSlot.Regular (Y' t) (Q.on t))
    (rz : ∀ u, QSlot.Regular (Z' u) (N.on u)) :
    L.Descends P.on Q.on N.on := by
  cases P; cases Q; cases N
  exact L.descends' h px py pz rx ry rz

variable (hx : S.Reg P.cuts) (hy : H.Reg Q.cuts) (hz : G.Reg N.cuts)

include hx hy hz in lemma descends_panel (h : τ.Arranges P.cuts Q.cuts N.cuts) :
    L.Descends P.on Q.on N.on :=
  L.descends_panel' P Q N h S.pmSense H.pmSense G.pmSense (hx.on P) (hy.on Q) (hz.on N)

variable {L} {f : Stack (House.tensor k).day τ X Y Z}

lemma Fits.panel_of (hf : L.Fits S H G f)
    (df : f.Descends P.cuts Q.cuts N.cuts) (dp) :
    (L.panel P Q N dp).Fits (S.panel P hx) (H.panel Q hy) (G.panel N hz) (f.qslot df) := by
  cases P; cases Q; cases N
  exact hf.qslot_of hx hy hz df dp

lemma Fits.panel (hf : L.Fits S H G f) (h : τ.Arranges P.cuts Q.cuts N.cuts) :
    (L.panel P Q N (L.descends_panel P Q N hx hy hz h)).Fits
      (S.panel P hx) (H.panel Q hy) (G.panel N hz) (f.qslot (hf.descends hx hy hz h)) :=
  hf.panel_of P Q N hx hy hz _ _

end StackPort
end Scan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
