module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.SpectatorRibbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Remove
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.BranchPose.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More.Deck

/-!
# Exteriority for branch removal

Each vertex of the zigzag has a peel too. Form a square of zigzags
using exteriority for restrictions, and use uniqueness to conclude.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat _root_.CategoryTheory CategoryTheory

namespace WX.Limb.PeelBox

attribute [local irreducible] Γ Γmap

variable {C : Context} {W : WX C} {L M : W.Limb}
variable {x x' : L.wx.Box} {y : M.wx.Box} {z z' : W.Box}
variable {n : L.wx.Needle} {n' : W.Needle}
variable (a : PeelBox L M x y z) (b : PeelBox L M x' y z')

include a
lemma cut_head {p q} (e : L.step.tm.cut p = q) :
    PeelBox L M (x.cut p) y (z.cut q) := by
  subst q
  exact ⟨⟨a.toTwo, a.ps.cons _⟩,a.d⟩

include b
lemma mid (e : L.step.tm.cut n.P = n'.P) :
    PeelBox L M (n.mid x x') y (n'.mid z z') := by
  refine ⟨b.toPeelTray,?_⟩
  change L.joinMap M (x.d+n.P.val) y.d = z.d+n'.P.val
  rw [TMap₂.add₁,a.d,← e]
  rfl

variable (hx : x.Blank) (hy : y.Blank) (hz : z.Blank) (hx' : x'.Blank) (hz' : z'.Blank)

lemma sq_fills (i : x.Fills x') (j : z.Fills z') :
    a.Square b hx hy hz hx' hy hz' i.hom (𝟙 _) j.hom := by
  rw [← (Box.Fills.refl y).sends.hom_id]
  exact a.square_sends b hx hy hz hx' hy hz' i.sends _ j.sends

lemma sq_fired
    (px : n.Fired x x') (pz : n'.Fired z z')
    (f : L.step.tm.cut n.F = n'.F)
    (p : L.step.tm.cut n.P = n'.P)
    (q : L.step.tm.cut n.Z = n'.Z)
    (xF : (x'.cut n.F).Blank) (xZ : (x'.cut n.Z).Blank)
    (zF : (z'.cut n'.F).Blank) (zZ : (z'.cut n'.Z).Blank) :
    a.Square b hx hy hz hx' hy hz' px.hom (𝟙 _) pz.hom := by
  let functor' := (a.apart.tensorG (.clear _)).day.right y.sec
  suffices sq : (px.zig.map functor').Sq pz.zig
      (a.iso hx hy hz).hom (b.iso hx' hy hz').hom from
    sq.comm (px.through.map functor') pz.through pz.monic pz.mono
  have m := a.mid b p
  have g := m.cut_head f
  have k := (b.mid b p).cut_head q
  exact ⟨(g.iso xF hy zF).hom,(m.iso hx' hy hz').hom,(k.iso xZ hy zZ).hom,
    a.sq_fills g hx hy hz xF zF px.toGate pz.toGate,
    m.sq_fills g hx' hy hz' xF zF px.midGate pz.midGate,
    m.sq_fills k hx' hy hz' xZ zZ px.midLock pz.midLock,
    b.sq_fills k hx' hy hz' xZ zZ px.toLock pz.toLock⟩

end WX.Limb.PeelBox

namespace Branch.Fits

open Ribbon WX

variable {C : Context} {X X' Y Y' : Ribbon} {D : C.R.Rect} {b : Branch}

public lemma moves_impl (r : b.Fits X X') (h : More C X D Y) (h' : More C X' D Y')
    (s : b.Fits Y Y') (matchLeaf : b.MatchLeaf Y Y' X X') :
    h.Moves h' (𝟙 _) (Ribbon.remove C X X' b) (Ribbon.remove C Y Y' b) := by
  apply h.decks h' (h.crossed h')
  intro W i L M p p' q q' hx hy hx' hy' t t'
  have : Nonempty W.α := ⟨i⟩
  have := t.one
  obtain ⟨xx⟩ := hx.branchPose hx' (b := fun _ => b) (fun _ => r) i
  obtain ⟨yy⟩ := hy.branchPose hy' (b := fun _ => b) (fun _ => s) i
  refine t.moves t' _ _ _ h.canMove_id fun z => ?_
  obtain ⟨k,hk,le⟩ := (X.wide C).exists_high_ge z
  let a : W.Cap := .const _ k
  let u := a+xx.cost
  let v := a+yy.cost
  obtain ⟨l,hl,ge⟩ := (X'.wide C).exists_high_ge (u i ⊔ v i)
  let c : W.Cap := .const _ l
  have pu : a+xx.cost ≤ c := fun j => by rw [t.one.elim j i]; exact le_sup_left.trans ge
  have pv : a+yy.cost ≤ c := fun j => by rw [t.one.elim j i]; exact le_sup_right.trans ge
  refine ⟨a,c,le,hk,hl,_,_,_,xx.onE pu,t.sees.send_id,yy.onE pv,?_⟩
  refine Limb.PeelBox.sq_fired _ _ _ _ _ _ _ (xx.fired pu) (yy.fired pv) ?_ ?_ ?_
    xx.blank_F xx.blank_Z yy.blank_F yy.blank_Z
  · exact stamp_cut_ext fun j => by rw [Step.stamp_cut_tm,xx.stamp_F,yy.stamp_F]
  · apply Subtype.ext
    exact stamp_lin_ext fun j => by
      rw [TMap.coe_cut,Step.stamp_lin_tm,xx.stamp_P,yy.stamp_P,matchLeaf.padTwist]
  · exact stamp_cut_ext fun j => by
      rw [Step.stamp_cut_tm,xx.stamp_Z,yy.stamp_Z,matchLeaf.pinCut]

end Branch.Fits
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
