module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Lines
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk

/-!
# Mixed clearance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]


namespace Fleet

variable (q : Fleet) (w : Height)

/--
Horizontal D, vertical A.
```
              f
       a ---------> b
       |            |
     h |            | g
       v            v
       c ---------> d
              k
```
-/
def Square {a b c d : q.PP}
    (f : q.DMat a b) (g : q.AMat b d) (h : q.AMat a c) (k : q.DMat c d) :=
  ∃ u v r s, q.LiftDM w f u ∧ q.LiftAM w g v ∧ q.LiftAM w h r ∧
    q.LiftDM w k s ∧ q.NearM w (u.seq v) (r.seq s)

namespace Square

variable {q w} {a b c d : q.PP}
variable {f : q.DMat a b} {g : q.AMat b d} {h : q.AMat a c} {k : q.DMat c d}
variable {u : q.EMat w a b} {v : q.EMat w b d} {r : q.EMat w a c} {s : q.EMat w c d}

lemma near (p : q.Square w f g h k)
    (tu : q.LiftDM w f u) (tv : q.LiftAM w g v)
    (tr : q.LiftAM w h r) (ts : q.LiftDM w k s) :
    q.NearM w (u.seq v) (r.seq s) := by
  obtain ⟨_,_,_,_,tu',tv',tr',ts',p⟩ := p
  exact ((tu.near tu').seq (tv.near tv')).trans
    (p.trans ((tr'.near tr).seq (ts'.near ts)))

lemma top (p : q.Square w f g h k) : q.Clean w f := by
  obtain ⟨_,_,_,_,tu,-⟩ := p; exact tu.clean

lemma bot (p : q.Square w f g h k) : q.Clean w k := by
  obtain ⟨_,_,_,_,_,_,_,ts,-⟩ := p; exact ts.clean

open Filter

lemma ae {g' h'} (p : q.Square w f g h k)
    (eg : ∀ᶠ i in q.U.f, g i = g' i) (eh : ∀ᶠ i in q.U.f, h i = h' i) :
    q.Square w f g' h' k := by
  obtain ⟨_,_,_,_,tu,tv,tr,ts,p⟩ := p
  obtain ⟨_,tv'⟩ := q.hasAM w _ _ g'
  obtain ⟨_,tr'⟩ := q.hasAM w _ _ h'
  exact ⟨_,_,_,_,tu,tv',tr',ts,
    ((tu.near tu).seq (tv.near_ae tv' eg).symm).trans
      (p.trans ((tr.near_ae tr' eh).seq (ts.near ts)))⟩

lemma wl (p : q.Square w f g h k) (z : q.PP) :
    q.Square w (c := z.mul c) (d := z.mul d) (f.wl z) (fun i => (g i).wl (q.pA z i))
      (fun i => (h i).wl (q.pA z i)) (k.wl z) := by
  obtain ⟨_,_,_,_,tu,tv,tr,ts,p⟩ := p
  refine ⟨_,_,_,_,tu.wl z,tv.wl z,tr.wl z,ts.wl z,?_⟩
  erw [← Mat.wl_seq, ← Mat.wl_seq]
  exact p.wl z

lemma wr (p : q.Square w f g h k) (z : q.PP) :
    q.Square w (c := c.mul z) (d := d.mul z) (f.wr z) (fun i => (g i).wr (q.pA z i))
      (fun i => (h i).wr (q.pA z i)) (k.wr z) := by
  obtain ⟨_,_,_,_,tu,tv,tr,ts,p⟩ := p
  refine ⟨_,_,_,_,tu.wr z,tv.wr z,tr.wr z,ts.wr z,?_⟩
  erw [← Mat.wr_seq, ← Mat.wr_seq]
  exact p.wr z

end Square

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
