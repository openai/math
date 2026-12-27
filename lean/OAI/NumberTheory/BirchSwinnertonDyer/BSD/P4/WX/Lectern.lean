module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardJet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log

variable {C : Context}

open scoped ObjLinear
variable {W : WX C}

abbrev Box.onRep {x : W.Box} {g : Glass C.R} {X : W.vpG g}
    (u : RepBy (x.secG g) X) (k : g.Over) :
    RepBy (x.secG (g.trans k)) ((k.pushVP W).obj X) :=
  (u.change (k.pushVP W)).pre (x.moreSec g k).symm

def colRep {P K V : Type*} [Category* P] [Preadditive P] [Field K] [Linear K P]
    [AddCommGroup V] [Module K V] {X Y : Obj P} (d : Columns K V X Y)
    {x y : P} (u : RepBy X x) (v : RepBy Y y) : Columns K V x y where
  col t := u.send v (d.col t)
  row l := v.send u (d.row l)
  col_row t l := by rw [← RepBy.send_comp,d.col_row,u.send_smul,u.send_id]
  span := by
    obtain ⟨ι,i,b,h⟩ := d.span
    exact ⟨ι,i,b,by simp only [← RepBy.send_comp,← RepBy.send_sum,h,v.send_id]⟩


def colSec {P K V I T : Type*} [Category* P] [Preadditive P] [Field K] [Linear K P]
    [AddCommGroup V] [Module K V] [Category* T]
    [Finite I]
    {X Y : Sh I T (Obj P)} (c : Columns K V X Y)
    (d : T) {x y : P} (u : RepBy ((Γ X).obj d) x) (v : RepBy ((Γ Y).obj d) y) :
    Columns K V x y :=
  letI : ((evaluation T (Obj P)).obj d).Linear K := ⟨fun _ _ => rfl⟩
  colRep ((c.push (sectionsFunctor ..)).push ((evaluation ..).obj d)) u v

namespace Ward

variable {ps : List (Cut W.T)} {x : W.I} {c : ℝ}
variable (h : W.Ward ps x c) (r : W.Rear) (V : Primary) (d : W.T)
variable {X Y : W.vpG (.rat _)}
variable (u : RepBy (((W.shelf ps r.word).box d).secG (.rat _)) X)
variable (v : RepBy (((W.shelf ps (r.voice V x c)).box d).secG (.rat _)) Y)

def readVP (p : Nat.Primes) :=
  colSec (h.jetRear r V p) d (Box.onRep u (Glass.ratTowerPlus _ p)) (Box.onRep v (Glass.ratTowerPlus _ p))

def read (i : W.α) (p : Nat.Primes) :
    Columns ℚ_[p] (V.dR p)
      ((Raw.baseChange (C.R.af p)).obj (X.raw i)) ((Raw.baseChange (C.R.af p)).obj (Y.raw i)) :=
  (h.readVP r V d u v p).push (VP.eval i)

end Ward
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
