module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ElementOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.GlobalPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.BandMapTame

/-!
# Base change of supported wide data

Transfer support data along a ring homomorphism. Component allowances
may improve after base change, so for morphisms (and likewise elements)
we use supported frames on the wide systems.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide
open CategoryTheory Log

variable {R R' : Type*} [Ring R] [Ring R'] {V : Type}
variable (f : R →+* R') {S : Subring R} {S' : Subring R'}
  (h : ∀ x ∈ S, f x ∈ S')
include h

variable {U : Raw R}

namespace Band
variable {X Y : Band (Raw R)} {F : X.Frame} {G : Y.Frame}

theorem Over.baseChange (hx : X.Over S) (ex : X.CanPush (Raw.baseChange f)) :
    (X.push _ ex).Over S' where
  B _ _ i j := h _ (hx.B _ _ i j)
  tr hk hl i j := h _ (hx.tr hk hl i j)

theorem Frame.Over.baseChange (hx : F.Over S) :
    (F.push (Raw.baseChange f)).Over S' where
  obj := hx.obj.baseChange f h _
  split hk hl := {
    r := fun i j => h _ ((hx.split hk hl).r i j)
    s := fun i j => h _ ((hx.split hk hl).s i j)
  }


theorem Hom.Over.baseChange {m : X ⟶ Y} (hm : m.Over S) (hF : F.Over S) (hG : G.Over S) :
    (m.push (Raw.baseChange f) (F.canPush _) (G.canPush _)).Over S' := by
  refine of_test (MapTest.of_tests (hF.baseChange f h).tame (hG.baseChange f h).tame ?_)
  intro k l' _ _
  obtain ⟨k',hk⟩ := m.low (k ())
  obtain ⟨l,hl⟩ := m.high (l' ())
  refine ⟨fun _ => k',fun _ => l,.const ..,.const ..,
    fun | () => hk.push _ _ _,fun | () => hl.push _ _ _,fun | () => ?_⟩
  dsimp only
  rw [push_app _ _ _ _ hk hl]
  exact fun i j => h _ (hm.app hk hl i j)

theorem Local.Over.baseChange {x : X.Local U} (hx : x.Over S) (hF : F.Over S) :
    (x.push (Raw.baseChange f) (F.canPush _)).Over S' := by
  obtain ⟨_,hk⟩ := x.exists_depth
  refine of_one_app (hF.baseChange f h) (hk.push _ _) (fun l => ?_)
  rw [push_app _ _ hk]
  exact fun i j => h _ (hx.app hk l i j)

end Band

variable {X Y : Wide V (Raw R)} {F : X.Frame} {G : Y.Frame}

theorem Over.baseChange (hx : X.Over S) (ex : X.CanPush (Raw.baseChange f)) :
    (X.push _ ex).Over S' where
  E ha i j := h _ (hx.E ha i j)
  band v := (hx.band v).baseChange f h (ex.band v)
  inc ha hab i j := h _ (hx.inc ha hab i j)
  read v l ha hk i j := h _ (hx.read v l ha hk i j)

theorem Frame.Over.baseChange (hx : F.Over S) :
    (F.push (Raw.baseChange f)).Over S' where
  obj := hx.obj.baseChange f h _
  band v := (hx.band v).baseChange f h
  bump ha hab := {
    r := fun i j => h _ ((hx.bump ha hab).r i j)
    s := fun i j => h _ ((hx.bump ha hab).s i j)
  }
  detect ha hb hab i j := h _ (hx.detect ha hb hab i j)

theorem Hom.Over.baseChange [Nontrivial V] {m : X ⟶ Y} (hm : m.Over S)
    (hF : F.Over S) (hG : G.Over S) :
    (m.push (Raw.baseChange f) (F.canPush _) (G.canPush _)).Over S' := by
  refine of_onE (hF.baseChange f h) (hG.baseChange f h) (fun a ha => ?_)
  change X.High a at ha
  obtain ⟨b,hb,_,e⟩ := m.preserves ha
  have ab : m.Allows a b := e.allows
  refine ⟨b,hb,ab.push _ _ _,?_⟩
  rw [push_onE _ _ _ _ ha hb ab]
  exact fun i j => h _ (hm.onE ha hb ab i j)

theorem Global.Over.baseChange [Nonempty V] {x : X.Global U} (hx : x.Over S) (hF : F.Over S) :
    (x.push (Raw.baseChange f) (F.canPush _)).Over S' := by
  obtain ⟨_,ha,hk⟩ := x.exists_bound
  refine of_one_app (hF.baseChange f h) ha (hk.push _ _) ?_
  rw [push_app _ _ ha hk]
  exact fun i j => h _ (hx.app ha hk i j)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide
