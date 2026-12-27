module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Spell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Glint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG

/-!
# Positive glints

A positive roster yields a Dawn glint on its pane of four masks.
The three high seals are the stellar badges; the pin and presentation
are the `Twine` pin and split presentation. For bicartesianness
we use CRT: the mask changes are pins at distinct places.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P4 Dawn P6

namespace P4.Dawn

/-! ## Shortening by an iso -/

lemma Present.post {A : Type*} [Category* A] [Preadditive A]
    {X Y D E H : A} {f : X ⟶ D} {g : Y ⟶ D} {q : D ⟶ E}
    (h : Present f g q) (i : E ≅ H) :
    Present f g (q ≫ i.hom) := by
  obtain ⟨fq,gq,r,t,s,fr,gr,ft,gt,sq,tot⟩ := h
  refine ⟨?_,?_,r,t,i.inv ≫ s,fr,gr,ft,gt,?_,?_⟩
  · rw [← Category.assoc,fq,zero_comp]
  · rw [← Category.assoc,gq,zero_comp]
  · rw [Category.assoc,← Category.assoc s,sq,Category.id_comp,Iso.inv_hom_id]
  · rw [Category.assoc,Iso.hom_inv_id_assoc,tot]

namespace Glint

variable {I : Type*} [Finite I] [LinearOrder I]
  {T : Type*} [Preorder T]
  {P : Type*} [Category.{0} P] [Preadditive P]
  {X Y : Sh I T (Obj P)}
  {t u : T} {x y x' y' : P} {g : Glint X t x} {k : Glint Y u y}

def post (g : Glint X t x) (i : x ≅ x') : Glint X t x' :=
  ⟨g.pane,g.top,g.hat,g.pin ≫ i.hom,by infer_instance⟩

lemma Lit.post (h : g.Lit) (i : x ≅ x') : (g.post i).Lit := by
  obtain ⟨t,a,b,A,B,k,l,u,v,p⟩ := h
  exact ⟨t,a,b,A,B,k,l,u,v,p.post i⟩

lemma Map.post {f : X.obj t ⟶ Y.obj u} {a : x ⟶ y}
    (h : g.Map k f a)
    {i : x ≅ x'} {j : y ≅ y'} {b : x' ⟶ y'} (z : a ≫ j.hom = i.hom ≫ b) :
    (g.post i).Map (k.post j) f b := by
  obtain ⟨w,e,c,r,p⟩ := h
  refine ⟨w,e,c,r,?_⟩
  change e ≫ k.pin ≫ j.hom = (g.pin ≫ i.hom) ≫ _
  rw [← Category.assoc,p,Category.assoc,z,Category.assoc]

end Glint
end P4.Dawn

namespace P6

lemma Cable.Twine.present {A : Type*} [Category* A] [Preadditive A]
    {X Y D E : A} {f : X ⟶ D} {g : Y ⟶ D} {q : D ⟶ E}
    (h : Cable.Twine f g q) : Dawn.Present f g q := by
  obtain ⟨s⟩ := h
  exact ⟨s.f_π,s.g_π,s.r,s.t,s.s,s.f_r,s.g_r,s.f_t,s.g_t,s.s_π,s.total⟩

namespace Epoch.Roster

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
  {I : Type} {b : Bgt I} {k : I → Docking}
  (X : e.Roster hs b k) (p : Spend b)
  {d t : Rise b.u} (g : X.Gate d t)
  {ps : List (Cut (hs.wx b.u).T)} (hp : ps = X.ps)
  {u : (hs.wx b.u).T} (hu : u = X.hat d t ∅)

@[instance_reducible] def corners (hu : u = X.hat d t ∅) : Pane u where
  high := X.crown d t
  arm i := X.hat d t {i}
  low _ := hu.le.trans (X.hat_mono le_rfl le_rfl (Finset.empty_subset _))
  reach _ := X.hat_mono le_rfl le_rfl (Finset.subset_univ _)

variable {P : Type*} [Category.{0} P] [Preadditive P]

abbrev sheet (L : (hs.wx b.u).Paint P) :=
  L.slot X.w X.ps

def wash (L : (hs.wx b.u).Paint P) (d t : Rise b.u) :=
  fun m => (X.sheet L).obj (X.hat d t m)

def brush (L : (hs.wx b.u).Paint P) (d t : Rise b.u) {m m'} (l : m ⊆ m') :
    X.wash L d t m ⟶ X.wash L d t m' :=
  (X.sheet L).map (homOfLE (X.hat_mono le_rfl le_rfl l))

/-- A common interface: the high-mask badges
of an exact or soft roster, with incidence maps. -/
structure Bevel (hs : e.Zone s) (b : Bgt I) (k : I → Docking) (L : (hs.wx b.u).Paint P)
    (F : e.exactCat s b.u ⥤ P) where
  badge {X : e.Roster hs b k} {d t} (g : X.Gate d t) {m : Finset Bool} (hm : m.Nonempty) :
    Seal (X.sheet L) (X.hat d t m) (F.obj (X.E g hm))

  inc {X : e.Roster hs b k} {d t d' t'} (g : X.Gate d t) (g' : X.Gate d' t')
    {m m' : Finset Bool} (hm : m.Nonempty) (hm' : m'.Nonempty)
    (l : X.hat d t m ≤ X.hat d' t' m') :
    (badge g hm).rep.send (badge g' hm').rep ((Γ (X.sheet L)).map (homOfLE l)) =
      F.map (X.ready.inc (g.pole hm) (g'.pole hm') (X.hat_le.mp l))

abbrev exactBevel (hs : e.Zone s) (b : Bgt I) (k : I → Docking) :
    Bevel hs b k (hs.ink b.u) (𝟭 _) where
  badge {X} {_ _} g {_} hm := ⟨X.badge g hm,X.conc_film g hm⟩
  inc {X} {_ _ _ _} g g' {_ _} := X.badge_inc g g'

abbrev softBevel (hs : e.Zone s) (k : I → Docking) (p : Spend b) :
    Bevel hs b k (p.rail.paint hs) (p.atZone e s).embed where
  badge {X} {_ _} g {_} hm := ⟨X.softBadge _ g hm,X.conc_soft _ g hm⟩
  inc {X} {_ _ _ _} g g' {_ _} := X.softBadge_inc _ g g'

namespace Bevel

variable {X}
  {L : (hs.wx b.u).Paint P} {F : e.exactCat s b.u ⥤ P}
  (B : Bevel hs b k L F)

def stamp (g : X.Gate d t) (hp : ps = X.ps) {m : Finset Bool} (hm : m.Nonempty) :
    Seal (L.slot X.w ps) (X.hat d t m) (F.obj (X.E g hm)) :=
  hp ▸ B.badge g hm

variable [F.Additive]

@[instance_reducible] def shine (g : X.Gate d t) (hp : ps = X.ps) (hu : u = X.hat d t ∅) :
    Glint (L.slot X.w ps) u (F.obj (X.y.cut d)) where
  pane := X.corners hu
  top := F.obj (X.E g Finset.univ_nonempty)
  hat := B.stamp g hp Finset.univ_nonempty
  pin := F.map (X.pin g)
  split := ((X.ready.twine g).map F).splitEpi

section
open WX

variable {C : Context} {W : WX C}

-- as P4 Anvil pin_nail
private lemma nail (i : W.I) (v : W.Plc) (t : W.Depth) :
    W.pin i v t = LegTwist.pinCut i
      (RefinesPole.pinCutCtrl Pole v v.ctrl ⟨max t 0,le_sup_right⟩) := by
  refine Subtype.ext ?_
  rw [coe_pin,pole_apply,LegTwist.coe_pinCut,Places.uniform_single]
  rfl

private lemma pane_cr {P : Type*} [Category.{0} P] [Preadditive P]
    (p : W.Paint P) (i : W.I) (v w : W.Plc) (d : W.Depth)
    (ne : ∀ a, v.val a ≠ w.val a)
    {x : W.Tray} (h : x.Blank) :
    CartSq (p.tray x) (W.pin i v d) (W.pin i w d) ∧
      CoCartSq (p.tray x) (W.pin i v d) (W.pin i w d) := by
  have z : CartSq x.slot (W.pin i v d) (W.pin i w d) ∧
      CoCartSq x.slot (W.pin i v d) (W.pin i w d) := by
    rw [nail,nail]
    exact h.regular.crt h.ambient.toIsSheaf
      ((W.frameG _ h.valid).sliced.cr i
        (RefinesPole.apart_pinCutCtrl Pole ne v.ctrl w.ctrl _ _))
  let F := (Functor.whiskeringRight (Chart W.I) _ _).obj p.obs
  have : PreservesFiniteLimits F := by constructor; unfold F; infer_instance
  have : PreservesFiniteColimits F := by constructor; unfold F; infer_instance
  exact ⟨(z.1.map F).of_iso (p.da ..).iso, (z.2.map F).of_iso (p.da ..).iso⟩

end

private lemma shine_tight : (B.shine g hp hu).facet.Tight := by
  subst hp hu
  have h := pane_cr L X.rx
    (Places.const _ (bumpSite e false)) (Places.const _ (bumpSite e true))
    (X.surge d t) (fun _ => e.station.ne) X.blank
  have a (i) : X.hat d t ∅ + (X.bump d t i).val = X.hat d t {i} :=
    (X.hat_insert d t i (Finset.notMem_empty _)).symm
  have b : X.hat d t {false} + (X.bump d t true).val = X.crown d t := by
    rw [← X.hat_insert d t true (by simp),
      show insert true ({false} : Finset Bool) = Finset.univ from by decide]
  apply Facet.tight
  · exact h.1.at' (a false) (a true) b _ _ _ _
  · exact h.2.at' (a false) (a true) b _ _ _ _

omit [F.Additive] in
private lemma badge_rel (g : X.Gate d t)
    {m m' : Finset Bool} (hm : m.Nonempty) (hm' : m'.Nonempty)
    (l : X.hat d t m ≤ X.hat d t m') :
    (B.badge g hm).Rel (B.badge g hm')
      ((X.sheet L).map (homOfLE l))
      (F.map (X.ready.inc (g.pole hm) (g.pole hm') (X.hat_le.mp l))) := by
  rw [← B.inc]
  exact RepBy.rel_send ..

lemma lit (g : X.Gate d t) (hp : ps = X.ps) (hu : u = X.hat d t ∅) :
    (B.shine g hp hu).Lit := by
  subst hp
  exact ⟨B.shine_tight g rfl hu, _, _,
    B.badge g (Finset.singleton_nonempty false),
    B.badge g (Finset.singleton_nonempty true), _, _,
    B.badge_rel g _ _ ((X.corners hu).reach false),
    B.badge_rel g _ _ ((X.corners hu).reach true),
    ((X.ready.twine g).map F).present⟩

lemma compare {Y : e.Roster hs b k} {d' t' : Rise b.u}
    (g : X.Gate d t) (g' : Y.Gate d' t')
    (A : ∀ m, X.wash L d t m ⟶ Y.wash L d' t' m)
    (sq : ∀ {m m'} (l : m ⊆ m'),
      X.brush L d t l ≫ A m' = A m ≫ Y.brush L d' t' l)
    {a : F.obj (X.y.cut d) ⟶ F.obj (Y.y.cut d')}
    (top : F.map (X.pin g) ≫ a =
      (B.badge g Finset.univ_nonempty).rep.send (B.badge g' Finset.univ_nonempty).rep
        ((sections _ (Obj P)).map (A Finset.univ)) ≫ F.map (Y.pin g')) :
    (B.shine g rfl rfl).Map (B.shine g' rfl rfl) (A ∅) a :=
  ⟨A Finset.univ, _, ⟨⟨A {false},A {true},
    sq (Finset.empty_subset _),sq (Finset.empty_subset _),
    sq (Finset.subset_univ _),sq (Finset.subset_univ _)⟩⟩, RepBy.rel_send ..,top.symm⟩

end Bevel

abbrev stamp {m : Finset Bool} (hm : m.Nonempty) :
    Seal ((p.rail.paint hs).slot X.w ps) (X.hat d t m) (X.softE p.rail g hm) :=
  (softBevel hs k p).stamp g hp hm

/-- Glint at a cut list `ps` and empty twist `u` matching the
roster. This flexibility in the arguments avoids dependent
rewriting with placement-specific glint expressions. -/
@[instance_reducible] def shine (hp : ps = X.ps) (hu : u = X.hat d t ∅) :
    Glint ((p.rail.paint hs).slot X.w ps) u (X.hem p d) :=
  (softBevel hs k p).shine g hp hu

lemma shine_lit : (X.shine p g hp hu).Lit :=
  (softBevel hs k p).lit g hp hu

variable {X p g} {Y : e.Roster hs b k} {d' t' : Rise b.u} {g' : Y.Gate d' t'}

/-- Extending to a square comparison on the masks: if a spell
at the crown computes that comparison, it's a map on glints. -/
lemma shine_map
    (L : ∀ m, X.wash (p.rail.paint hs) d t m ⟶ Y.wash (p.rail.paint hs) d' t' m)
    (sq : ∀ {m m'} (l : m ⊆ m'),
      X.brush (p.rail.paint hs) d t l ≫ L m' = L m ≫ Y.brush (p.rail.paint hs) d' t' l)
    {z} {f : X.Op Y p z} {a}
    (h : Spell p g g' f a)
    (top : L Finset.univ = f.app _ _ h.paid) :
    (X.shine p g rfl rfl).Map (Y.shine p g' rfl rfl) (L ∅) a := by
  apply (softBevel hs k p).compare g g' L sq
  rw [top]
  exact h.square

variable (X g)

/-- After a step, one can continue to a higher gate: top badge and
projection continue to compute the crown square. -/
lemma softPin_step
    {J : Type} {c : Bgt J} {q : Spend c} {r : J → I}
    (h : p.Change q r) {d' t' : Rise c.u} (g' : (X.pull h.budget).Gate d' t')
    (hd : d' ≤ d.pull r h.budget.param) (ht : t.pull r h.budget.param ≤ t')
    (l) :
    (X.softTxn h.budget h.pass).repMap
      (X.softBadge _ g Finset.univ_nonempty)
      ((X.pull h.budget).softBadge _ g' Finset.univ_nonempty) l ≫
        (X.pull h.budget).softPin q g' =
    (h.pass.pull e.toContext s).map (X.softPin p g) ≫
      (q.atZone e s).π (X.pull h.budget).y (d.pull r h.budget.param) d' := by
  have b := (Spell.id q (g.pull h.budget) g' hd ht).square
  rw [Sat.Γ_id,Sat.id_app] at b
  rw [← Txn.repMap_inc _ _
    ((X.pull h.budget).softBadge _ (g.pull h.budget) Finset.univ_nonempty)
    _ (X.hat_pull ..).le
    ((X.pull h.budget).hat_mono hd ht (Finset.subset_univ _)),
    softBadge_pull]
  erw [Category.id_comp]
  exact b.symm

end Epoch.Roster
end P6
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
