module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Recore
public import OAI.NumberTheory.Langlands.Cloud.Emb.EmbOp
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Notes
public import OAI.NumberTheory.Langlands.Cloud.Emb.Clear.CenterEmb
import OAI.NumberTheory.Langlands.Low.Door.Basic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Reindex

/-!
# Rehousing currency
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open CategoryTheory.Langlands
open Filter
open scoped _root_.Topology Ac
open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} (t : Timbral m)


variable (h : t.Valid) (x : Host l y) {b : Cabin} (j : b.Reindex x.2)

abbrev recut := (t.slide x.1.a).incl j
abbrev recast := (t.recut x j).op

variable {e : ℝ} (he : 0 < e)

theorem rehouse_issue {X : B.N} (p : (t.sys x).pred X) :
    (t.recut x j).sub (X := (t.here x).emb X) (((t.issuer x).issue he).sp p) =
      ((t.issuer (x.swap b)).issue he).sp (t.rehouse h x j p) := by
  have q := (t.tunnel h _ j).pair ((t.issuer x).pair he p)
  exact (q.eq ((t.issuer (x.swap b)).pair he (t.rehouse h x j p))).mpr
    (t.rehouse_genRed h x j p he).symm

variable (g : Foundry B S) (u : Sigils)

theorem issue_coin (p : (t.sys x).pred (B.wire S u)) :
    (t.here x).coin he g u (genRed e p.val) =
      Sb.op (X := (t.here x).A.W.eval e ((t.here x).emb (g.lib.v u).unop))
        (((t.issuer x).issue he).sp ((t.sys x).ten.cyl (g.ribbon.v u).unop p)) := by
  have eq := ((t.issuer x).pair he p).cut
  erw [((t.issuer x).issue he).sp_cyl (g.ribbon.v u).unop p, ← eq]
  rfl


theorem rehouse_coin (p : (t.sys x).pred (B.wire S u)) :
    (t.recast x j).sub ((t.here x).coin he g u (genRed e p.val)) =
      (t.here (x.swap b)).coin he g u (genRed e (t.rehouse h x j p).val) := by
  erw [t.issue_coin, t.issue_coin, ← (t.rehouse h x j).app_cyl (g.ribbon.v u).unop p]
  exact ((t.recut x j).op_sub_op _).trans (congrArg Sb.op (t.rehouse_issue h x j he _))


include h in
theorem recast_clear : (t.recast x j).Clear := by
  obtain ⟨_,_,pair⟩ := m.A.S.split
  exact Cloud.Emb.clear_of_twins ((h.valid _).incl_central j).op
    (Showroom.separate x.2.V pair) (Showroom.separate b.V pair)
    ((h.valid _).incl_move j _).op ((h.valid _).incl_move j _).op

include h in
theorem recast_seed :
    (t.recast x j).Carries (t.here x).seed (t.here (x.swap b)).seed :=
  ((h.valid _).incl_carries j (fun _ => m.seed)).op

abbrev reframe := (t.recast_clear h x j).centerTF


variable [QLinear B.N]

lemma reframe_wire {X Y : B.N.op} (f : Mor X Y) :
    (t.reframe h x j).map ((t.here x).wire.map f) = (t.here (x.swap b)).wire.map f :=
  (t.recast_clear h x j).wire_centerTF ((t.here x).emb.op.map f)

lemma reframe_mul (X Y : (t.here x).armor.B.N) :
    ((t.reframe h x j).mul X Y).hom = aid _ :=
  ((t.here (x.swap b)).A.op.intoCenter.F.map_aid _)

lemma reframe_wire_mul (X Y : B.N.op) :
    (t.reframe h x j).map ((t.here x).wire.mul X Y).hom =
      ((t.here (x.swap b)).wire.mul X Y).hom := by
  change (t.reframe h x j).map (aid _ ≫ₐ _) = aid _ ≫ₐ _
  erw [Mor.aid_seq, Mor.aid_seq]
  exact (t.recast_clear h x j).wire_centerTF ((t.here x).emb.op.mul X Y).hom

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

