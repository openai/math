module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Courier.CrateTransfer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Passage.Ribbon.Haft

/-!
# Yarn for packets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open Filter LatticeModifications
open scoped Ac
open Coat Cloud
variable [Wires.ExtensionKit.{0,0}]
namespace Courier
open Passage Passage.Ribbon
variable (q : Courier)

abbrev whorl (g : PIT.Grade) : q.Ribbon (q.R.v g) (q.R'.v g) := ⟨q.gear g⟩
abbrev pink (g : PIT.Grade) : q.Ribbon (q.left.A.v g) (q.right.A.v g) := ⟨q.pigment g⟩
abbrev sliver (X) (g : PIT.Grade) := (q.straight X).weave (q.whorl g)
abbrev part (x : Atom q.N PIT.Grade) := q.sliver x.aux x.g

variable (g : PIT.Grade)

abbrev gris := q.straight (q.base.v g)

private lemma lines_π :
    (q.gris g).Lines (q.pink g) (q.left.π.app g) (q.right.π.app g) :=
  (q.F_π g).trans (Mor.aid_seq _).symm

private lemma lines_σ :
    (q.pink g).Lines (q.gris g) (q.left.σ g) (q.right.σ g) :=
  (Mor.seq_aid _).trans (q.F_σ g).symm

private lemma lines_i :
    (q.whorl g).Lines (q.pink g) (q.left.i.app g) (q.right.i.app g) := q.F_i g

private lemma lines_ρ :
    (q.pink g).Lines (q.whorl g) (q.left.ρ g) (q.right.ρ g) := q.F_ρ g


open Vista

lemma holds_panel (X) :
    (q.straight _).Holds (q.sliver X g)
      (panelPad q.left X g)
      (panelPad q.right (q.img X) g) := by
  let r := q.straight X
  have e := holds_split (r.weave (q.gris g)) (q.sliver X g) (r.weave (q.pink g))
    ((lines_π q g).wl r) ((lines_σ q g).wl r)
    ((lines_i q g).wl r) ((lines_ρ q g).wl r)
  dsimp only [r,gris] at e
  erw [weave_straight] at e
  exact e

def spool (p : q.PP) : q.Ribbon (p.val q.R) ((q.pkt p).val q.R') :=
  yarn (p.bipro q.R) ((q.pkt p).bipro q.R') (fun i => q.part (p.term i))

lemma lines_proj (p : q.PP) (i) :
    (q.spool p).Lines (q.part (p.term i)) (p.proj q.R i) ((q.pkt p).proj q.R' i) :=
  Ribbon.lines_proj _ _ _ i

lemma lines_incl (p : q.PP) (i) :
    (q.part (p.term i)).Lines (q.spool p) (p.incl q.R i) ((q.pkt p).incl q.R' i) :=
  Ribbon.lines_incl _ _ _ i


lemma sews_eval {p s} (f : q.M p s) :
    (q.spool p).Sews (q.spool s) f.eval (q.mat f).eval := by
  unfold Mat.eval
  apply Sews.sum
  intro i
  apply Sews.sum
  intro j
  apply (q.lines_proj p i).active.seq
  refine Sews.seq ?_ (q.lines_incl s j).active
  exact q.car_act (f i j) _

variable (p : q.PP)
abbrev bundle := fun i => (p.term i).val q.base
abbrev bundle' := fun i => ((q.pkt p).term i).val q.base'

variable (A : BiproData (q.bundle p)) (B : BiproData (q.bundle' p))

def sash := yarn A B (fun i => q.straight (q.bundle p i))

lemma holds_pad : (q.sash p A B).Holds (q.spool p)
    (packetPad q.left p A) (packetPad q.right (q.pkt p) B) :=
  holds_stack A B _ _ _ _ (fun _ => q.holds_panel ..)

variable {w : ℝ} (u : (q.ink w).Adder) (v : (q.ink' w).Adder)

abbrev wears := q.sash p (u.sum _ _) (v.sum _ _)

lemma safe_wears : (q.wears p u v).Safe w :=
  safe_yarn _ _ _ _ (u.incl _ _) (u.proj _ _) (v.incl _ _) (v.proj _ _)
    (fun _ => safe_straight ..)

end Courier
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
