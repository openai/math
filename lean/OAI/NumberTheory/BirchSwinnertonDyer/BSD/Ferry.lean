module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TranslateBridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.RelThrough
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Detection


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P3.Vol P4 BSD.Bound

set_option maxHeartbeats 30000
open QSlot Divide

lemma SharedCat.Sat.prepend_res {T D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* D] [Abelian D] {X Y : T ⥤ D} {b us vs}
    (f : Sat (QSlot X us) (QSlot Y us) b) (i : Restr X us vs) (j : Restr Y us vs) :
    (f.descend i j).prepend (res _ _ _ i) = f.append (res _ _ _ j) :=
  Sat.ext (f.res_descend i j)

namespace P4.WX.Step

variable {C : Context} {W V : WX C}

/-- Slot ends matching over a step. -/
structure Binds (s : W.Step V) (x ps y qs) : Prop where
  src : (W.shelf ps x).Blank
  tgt : (V.shelf qs y).Blank
  sync : s.MatchTray (W.shelf ps x) (V.shelf qs y)

variable {x x' : W.α → Wrd W.I} {y y' : V.α → Wrd V.I}
variable {ps rs : List (Cut W.T)} {qs ts : List (Cut V.T)}
variable {d : W.T} {e : V.T}
variable {s : W.Step V}
variable {A B : Type*} [Category.{0} A] [Category.{0} B] [Preadditive A] [Preadditive B]
variable {p : W.Paint A} {q : V.Paint B} {F : A ⥤ B} [F.Additive]

namespace Binds

variable (w : s.Binds x ps y qs) (v : s.Binds x' ps y' qs) (a : p.Along q s F)

abbrev txn := a.txn w.src w.tgt w.sync

lemma nat_res (w' : s.Binds x rs y ts) (i : Restr (p.pa x) ps rs) (j : Restr (q.pa y) qs ts) :
    (w.txn a).NatRel (w'.txn a) (res _ _ _ i) (res _ _ _ j) :=
  a.natRel_res w.src w.tgt w.sync w'.src w'.tgt w'.sync i j

private lemma through {T D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* D] [Abelian D] {X Y : T ⥤ D} {b us vs}
    (f : Sat (QSlot X us) (QSlot Y us) b) (i : Restr X us vs) (j : Restr Y us vs) :
    (f.descend i j).prepend (π _ vs) =
      (f.prepend (π _ us)).append (res _ _ _ j) :=
  Sat.ext fun _ _ _ => by
    rw [Sat.prepend_app,← π_res _ _ _ i,NatTrans.comp_app,Category.assoc,
      Sat.res_descend,Sat.append_app,Sat.prepend_app,Category.assoc]

variable {w v a}
variable {f : Sat (p.slot x ps) (p.slot x' ps) d} {g : Sat (q.slot y qs) (q.slot y' qs) e}

lemma descend (r : (w.txn a).Rel (v.txn a) f g)
    (w' : s.Binds x rs y ts) (v' : s.Binds x' rs y' ts)
    (i : Restr (p.pa x) ps rs) (i' : Restr (p.pa x') ps rs)
    (j : Restr (q.pa y) qs ts) (j' : Restr (q.pa y') qs ts) :
    (w'.txn a).Rel (v'.txn a) (f.descend i i') (g.descend j j') := by
  apply a.rel_of_π
  rw [through, through]
  exact (r.prepend (a.natRel_π w.src w.tgt w.sync)).append (v.nat_res a v' i' j')

lemma dip_test (w : s.Binds x ps y qs) (v : s.Binds x' ps y' qs)
    (fee : Txn.Fee s.tm s.tm d e)
    (test : ∀ k : W.T, ∃ rs ts, ∃ (p' : Press ps rs) (q' : Press qs ts)
      (w' : s.Binds x rs y ts) (v' : s.Binds x' rs y' ts),
      Mono ((Γmap (res (p.pa x') _ _ (p'.restrict _))).app k) ∧
      (w'.txn a).Rel (v'.txn a)
        (f.descend (p'.restrict _) (p'.restrict _))
        (g.descend (q'.restrict _) (q'.restrict _))) :
    (w.txn a).Rel (v.txn a) f g := by
  refine ⟨fee,fun b k h => ?_⟩
  obtain ⟨_,_,i,j,w',v',m,r⟩ := test k
  exact test_append (v.nat_res a v' (i.restrict _) (j.restrict _)) (by
    rw [← f.prepend_res (i.restrict _) _, ← g.prepend_res (j.restrict _) _]
    exact r.prepend (w.nat_res a w' _ _)) b k h m

end Binds
end P4.WX.Step

def P2.Sees {I T D : Type*} [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* D] [Abelian D] (X : Sh I T D) (ps qs : List (Cut T)) (d : T)
    (h : Restr X ps qs) : Prop :=
  Mono ((Γmap (res X ps qs h)).app d)

namespace P4.WX.Paint

variable {C : Context} {W : WX C} {D : Type*} [Category.{0} D] [Preadditive D]
variable (p : W.Paint D)
variable {w v : W.α → Wrd W.I} {ps : List (Cut W.T)}

open LegTwist

lemma detector (hw : W.Valid w) {vs : List W.I} (f : W.Rooted false ps vs) {x y : W.I}
    (hy : ∃ d ∈ ps, Mark false y d) (ne : y ≠ x) (hx : x ∉ vs) (d : W.T) :
    ∃ v, ∀ e : Cut W.S, W.Forest false (edgeCut y x e :: ps) → v ≤ mass (rev e.val) →
      Sees (p.pa w) ps (edgeCut y x e :: ps) d (Press.more.restrict _) := by
  let ⟨a,H⟩ := Divide.detector (W.loose_ord (.clear _)) hw f hy ne hx d
  exact ⟨a,fun e he le => P6.Phase.paint_mono p (List.subset_cons_of_subset _ (.refl _)) d (by
    rw [gridRes, res_cons_pi]
    exact H e he le)⟩

end P4.WX.Paint

namespace P4.Divide.Coast

variable {C : Context}

section Paint
variable {W : WX C} {D : Type*} [Category.{0} D] [Preadditive D]
variable (c : Coast W) (p : W.Paint D)
variable {w : W.α → Wrd W.I}

lemma blank (hw : W.Valid w) : (W.shelf c.rim w).Blank :=
  (W.loose_ord _).blankG hw c.rooted.forest

lemma detect (hw : W.Valid w) (d : W.T) :
    ∃ a, Beacon c.q a ∧
      Sees (p.pa w) c.rim (c.atSea a) d (Press.more.restrict _) := by
  obtain ⟨v,H⟩ := p.detector hw c.rooted ⟨_,List.mem_cons_self,.pin _⟩ c.m.ne
    (by simpa using c.m.ne.symm) d
  obtain ⟨a,h,l⟩ := beacon_mass c.lin v
  exact ⟨a,h,H a (c.atSea_forest h.short) l⟩

lemma reg_beam (hw : W.Valid w) (a) : Reg (p.slot w (c.atSea a)) c.m.beam :=
  (p.da w (c.atSea a)).reg (((apart_unit hw _ (by
    rintro i (v|v)
    · exact .inl (c.mark.anchor i v)
    · exact .inr (Lane.sun_pure i v))).res (Press.more.restrict _)).reg)

end Paint

end P4.Divide.Coast

namespace P4.Divide.Coast.Meets

variable {C : Context}

section WX

variable {W V : WX C} {c : Coast W} {d : Coast V}
variable {s : W.Step V} (e : Meets s c d)
include e

lemma inL : s.Binds c.X c.rim d.X d.rim :=
  ⟨c.blank c.validX,d.blank d.validX,e.wordX,.of_eq e.cuts⟩

lemma inR : s.Binds c.Y c.rim d.Y d.rim :=
  ⟨c.blank c.validY,d.blank d.validY,e.wordY,.of_eq e.cuts⟩

variable {a : Edge W.b.u} (h : Beacon c.q a)
include h

lemma test {x y} (w : s.Binds x c.rim y d.rim) :
    s.Binds x (c.atSea a) y (d.atSea (reedge s a)) :=
  ⟨(W.loose_ord _).blankG w.src.valid (c.atSea_forest h.short),
    (V.loose_ord _).blankG w.tgt.valid (d.atSea_forest (e.beacon h).short),
    w.sync.cut (e.edge a)⟩

lemma stick {x y} (w : s.Binds x c.rim y d.rim) :
    s.Binds x [c.m.e a] y [d.m.e (reedge s a)] :=
  ⟨(W.loose_ord _).blankG w.src.valid (c.m.rooted h.short).forest,
    (V.loose_ord _).blankG w.tgt.valid (d.m.rooted (e.beacon h).short).forest,
    w.sync.w,.of_eq (congrArg (fun t => [t]) (e.edge a))⟩

lemma leverRel :
    ((e.stick h e.inL).txn s.inkAlong).Rel ((e.stick h e.inR).txn s.inkAlong)
      (W.ink.push (c.lever a)) (V.ink.push (d.lever (reedge s a))) :=
  s.inkAlong.rel ((e.shipMatches h).rel (shipWorks c h).has (shipWorks d (e.beacon h)).has
    (e.stick h e.inL).sync (e.stick h e.inR).sync e.beam.ge)

lemma leverOnRel :
    ((e.test h e.inL).txn s.inkAlong).Rel ((e.test h e.inR).txn s.inkAlong)
      (W.ink.push (c.leverOn a)) (V.ink.push (d.leverOn (reedge s a))) := by
  rw [leverOn,leverOn,W.ink.push_descend,V.ink.push_descend]
  exact WX.Step.Binds.descend (e.leverRel h) ..

lemma tailRel :
    ((e.test h e.inR).txn s.inkAlong).NatRel ((e.test h e.inR).txn s.inkAlong)
      (c.tailwind a) (d.tailwind (reedge s a)) := by
  obtain ⟨m,b⟩ := c.inkWeather h
  obtain ⟨n,t⟩ := d.inkWeather (e.beacon h)
  exact (m.xp_txn n _ s.archPass.illuminates s.rays (e.x ▸ s.sync _)
    b.ymark t.ymark _).pasteComp
    (m.xp_txn n _ s.archPass.illuminates s.rays (e.y ▸ s.sync _)
      b.xmark t.xmark _)

lemma gustRel :
    ((e.test h e.inL).txn s.inkAlong).Rel ((e.test h e.inR).txn s.inkAlong)
      (c.gust a) (d.gust (reedge s a)) :=
  (e.leverOnRel h).comp (e.tailRel h).ofNat

end WX

open P6

variable {I J : Type} {u : I → ℝ} {v : J → ℝ} {s : Finset ℝ} {z : C.Zone s}
variable {c : Coast (z.wx u)} {d : Coast (z.wx v)}
variable {P : Rail u} {Q : Rail v} {r : J → I}
variable (h : P.Pass Q r) (e : Meets (z.step r h.param) c d)
variable {a : Edge (z.wx u).b.u} {p : Cut (z.wx u).P} {q : Cut (z.wx v).P}

lemma tiltRel (b : Beacon c.q a) :
    ((e.test b e.inL).txn (h.along z)).Rel ((e.test b e.inR).txn (h.along z))
      (c.tilt P a) (d.tilt Q (reedge (z.step r h.param) a)) :=
  (h.softSquare z ..).rel (h.softSquare z ..) (e.gustRel b) (Dab.rel ..) (Dab.rel ..)

variable (f : c.Ferry P p) (g : d.Ferry Q q)

lemma back_ferry :
    (e.inR.txn (h.along z)).Rel (e.inL.txn (h.along z)) f.back g.back := by
  have b : Txn.Fee (z.step r h.param).tm (z.step r h.param).tm 0 0 :=
    Txn.fee_iff.mpr (_root_.map_zero _).ge
  refine WX.Step.Binds.dip_test e.inR e.inL b (fun k => ?_)
  obtain ⟨p,a,m⟩ := c.detect (P.paint z) c.validX k
  refine ⟨_,_,.more,.more,e.test a e.inR,e.test a e.inL,m,
    rel_inverse (e.tiltRel h a) b (f.right a).symm (g.right (e.beacon a)).symm ?_⟩
  convert c.reg_beam (P.paint z) c.validX p using 1
  exact Subtype.ext ((add_zero _).trans (add_zero _))

end P4.Divide.Coast.Meets
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
