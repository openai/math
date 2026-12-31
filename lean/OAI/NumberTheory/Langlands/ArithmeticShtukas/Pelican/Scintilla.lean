module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Cackle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Horn

/-! S sleeve signal -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {s : ℕ → ℕ} {d : ℕ} {x y : Panel} [GeneralizedBooleanAlgebra M]

variable {c : Course M s d x y} {p : Camp c a}

open Probe DG.Brand
open scoped Fuel
variable [Db.Law]

variable [Fuel] [S.Pulls] [a.U.CI] [o.U.CI]
variable {δ : ℝ} {t : Tour c u}


open Hall Brine


lemma Glimmer.cuff {A : a.br.Bundle} {A' : o.br.Bundle} {P : a.br.C.Obj} {P' : o.br.C.Obj}
    {s : Spot A P} {s' : Spot A' P'}
    (c : s.Clear) (c' : s'.Clear)
    (k : Echo u ⟨A,c.short⟩ ⟨A',c'.short⟩)
    {W : u.Awake F (big r)}
    {l : Luff a.bow F (big r)}
    {R : o.br.Spool} (q : Echo u l.V R)
    (h : l.Ready W q.cover)
    {ξ} (v : Glimmer u s s' k.palm ξ) :
    Zip W.pier (tip (l.leg W q.cover) P ξ)
      (sig (PairCell.startIso W l.v (q.mul k)))
      (sig (h.left.cuff c)) (sig (h.right.cuff c')) := by
  obtain ⟨f,rfl,gl⟩ := v
  rw [Zip, tip, mul_assoc, ← Fits.sig_iso h.leg_fits, ← sig_vertex, push, push, ← sig_map,
    ← sig_map, ← sig_trans, ← sig_trans, ← sig_trans]
  refine congrArg _ (Iso.ext ?_)
  exact (h.cuff_glints c c' gl k.cert).symm


omit [GeneralizedBooleanAlgebra M] [Fuel] [Db.Law] [S.Pulls] [a.U.CI] [o.U.CI] in
lemma PairCell.bird_bud {wx : u.Crew F} {i j} (b : PairCell wx.low i j) :
    b.bud = b.bird.bud ∧ b.puff.bud = b.bird.bud := by
  cases b; exact ⟨rfl,rfl⟩

namespace Tour

@[instance_reducible]
def Harness.side :
    ∀ {v w}, t.Harness v w → PairCell t.wy.top v.1.baseS w.1.baseS
  | _,_,.base .. => .pair _ (.unit _)
  | _,_,.extra _ _ k _ => .pair _ k

namespace Good

variable (h : t.Good δ) {v w} (k : t.Harness v w)
    {i : c.D.Input a} {j : c.D.Input o}
    (b : PairCell t.wx.low (decode i) (decode j)) (m : c.X)

abbrev flash : Echo u ⟨_,h.left.shortS v i m⟩ ⟨_,h.right.shortS w j m⟩ :=
  Echo.receive (t.mate.billS k.twin b.bird (c.xline m)).wire

abbrev pairS : PairCell t.wy.top (h.left.dynS v i m) (h.right.dynS w j m) :=
  k.side.add (h.flash k b m)

lemma sparks :
    Glimmer u (t.left.stitch v i m) (t.right.stitch w j m)
      (h.flash k b m).palm (h.spark k b m) := by
  have see := h.left.seesInlet v i m
  have low := h.sx.inlet (h.mark k)
  cases k with
  | base =>
    have z := b.puff.pupil h.sx.top (t := c.xline m) see
    rw [PairCell.listen, b.bird_bud.2] at z
    exact z
  | extra =>
    have z := b.pupil low (t := c.xline m) see
    rw [PairCell.listen, b.bird_bud.1] at z
    exact z


lemma zip_cuffS :
    Zip t.wy.top.pier (h.light k b m) (h.pairS k b m).signal
      (h.left.cuffS v i m) (h.right.cuffS w j m) := by
  refine (h.zip_flame k b m).trans ?_
  have z := Glimmer.cuff (l := (h.mark k).guide)
    (h.left.neat v i m) (h.right.neat w j m) (h.flash k b m)
    k.load (h.sy.guide_ready _) (h.sparks k b m)
  cases k <;> exact z

lemma payS (n : c.Y) :
    (h.pairS k b m).listen t.ay.antenna (c.yline n) =
      (t.mate.filmS k.twin b.bird (c.xline m) (c.yline n)).wire := by
  cases k <;> rfl

end Good
end Tour

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
