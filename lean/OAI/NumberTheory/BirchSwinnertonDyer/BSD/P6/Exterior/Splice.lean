module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Badge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Zone.Pose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Emboss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr

/-!
# Geometry of adding spectator axes

We compare rosters that have the *same* stellar mask family,
the same roots and faces, compatible docking on the old zone,
and the same cutoff family (at the roster root).
-/

set_option maxHeartbeats 30000

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Exterior

open _root_.CategoryTheory CategoryTheory SharedCat P2 P3.Vol P4 BSD.Bound Log Epoch

variable {I J : Type}
variable {e : Epoch} {s t z : Finset ℝ}
variable {hs : e.Zone s} {hz : e.Zone z}
variable {b : Bgt I} {c : Bgt J} {r : J → I}
variable {k l : I → Docking}
variable {p : I → End e.R.W.arch}

/-- Larger-zone roster obtained by adding spectator, with the
difference-zone carrier projector p. Proof-irrelevant. -/
structure Splice (X : e.Roster hs b k) (Z : e.Roster hz b l)
    (p : I → End e.R.W.arch) : Prop extends e.Grows s k 0 z l 0 p where
  root : X.root = Z.root
  face : X.face = Z.face
  masks : X.a = Z.a
  prices : X.q = Z.q


namespace Splice
variable {X : e.Roster hs b k} {Z : e.Roster hz b l}
variable (g : Splice X Z p)
include g

lemma pull (h : b.Change c r) : Splice (X.pull h) (Z.pull h) (p ∘ r) :=
  ⟨g.toGrows.pull r,g.root,g.face,congrArg (· ∘ r) g.masks,congrArg (· ∘ r) g.prices⟩

lemma point (i : I) : Splice (X.point i) (Z.point i) (fun _ => p i) :=
  g.pull (b.change_point i)


lemma leaves : X.leaves = Z.leaves := by rw [Roster.leaves,Roster.leaves,g.face,g.root]

abbrev incl := incZone g.sub

abbrev wing := hz.limb g.sub b.u

lemma rx : g.incl X.rx = Z.rx := Subtype.ext g.root

lemma cutoff : X.cutoff = Z.cutoff := by
  funext i
  rw [Roster.cutoff_eq,Roster.cutoff_eq,g.prices,Docking.logLen,Docking.logLen,
    g.agreeDock i X.root_fits,g.root]

lemma word : g.wing.step.word X.w = Z.w := by
  funext i
  change (X.w i).reaxis g.incl = _
  rw [Roster.w_eq,Roster.w_eq,WW.reaxis_ins,g.rx,g.cutoff]

lemma scale : X.scale = Z.scale := by
  funext i
  rw [Roster.scale_len,Roster.scale_len,g.agreeDock i X.root_fits,g.root]


lemma spur {x} (hx : x ∈ s) : X.spur x = Z.spur x := by
  funext i m
  ext a
  change ((k i).physical (X.a i)).wind x () a = ((l i).physical (Z.a i)).wind x () a
  have rx : (X.a i).root ∈ s := X.vertex i ▸ X.root_fits
  rw [Docking.physical_wind,Docking.physical_wind]
  unfold Docking.logLen
  rw [g.agreeDock i hx, g.agreeDock i rx, g.masks]

lemma incl_pose (j) :
    g.incl j ∈ Z.pose.leaves ↔ j ∈ X.pose.leaves := by
  rw [Z.mem_pose,X.mem_pose,g.leaves]; rfl

lemma nodes :
    X.pose.nodes.map g.incl = Z.pose.nodes :=
  List.SortedLT.eq_of_mem_iff
    (List.sortedLT_iff_pairwise.mpr (X.pose_sorted.pairwise.map _ fun _ _ h => h)) Z.pose_sorted
    (fun a => List.mem_map.trans
      ⟨by rintro ⟨j,h,rfl⟩; exact (g.incl_pose j).mpr h,
       fun h => by
        have h' := g.leaves.symm ▸ ((Z.mem_pose a).mp h)
        exact ⟨X.lx a h',(X.mem_pose _).mpr h',rfl⟩⟩)

lemma edge {j} (hj : j ∈ X.pose.leaves) :
    g.wing.step.tm.cut (X.edge j) = Z.edge (g.incl j) :=
  (X.lay.cut_step g.wing.step j).symm.trans <|
    (X.lay.step g.wing.step).cut_eq Z.lay (by simpa) ((g.incl_pose _).mpr hj)
      (fun i => (X.band_root i).trans (g.root.trans (Z.band_root i).symm))
      (fun i => congrFun (g.spur j.property) i)


lemma ps : X.ps.map g.wing.step.tm.cut = Z.ps := by
  rw [X.ps_eq,Z.ps_eq,← g.nodes,List.map_map,List.map_map]
  exact List.map_inj_left.mpr fun _ h => g.edge h

lemma matchTray : g.wing.step.MatchTray X.tray Z.tray :=
  ⟨g.word,g.ps ▸ .refl _⟩

lemma cap (d h : Rise b.u) (m) :
    g.wing.step.tm.lin ((hs.wx b.u).pole X.rx (X.cap d h m)) =
      (hz.wx b.u).pole Z.rx (Z.cap d h m) := by
  have c : g.wing.step.ctrl (X.cap d h m) = Z.cap d h m := by
    refine Ctrl.ext (funext fun i => ?_)
    ext v
    change X.cap d h m i v = _
    rw [X.cap_apply,Z.cap_apply,g.scale]
  refine (g.wing.step.tm_pole ..).trans ?_
  rw [c,show g.wing.step.e X.rx = _ from g.rx]

variable (D : SplitZone s t z)

lemma peel : WX.Limb.PeelTray (D.limbL hz b.u) (D.limbR hz b.u)
    X.tray (((D.zoneR hz).wx b.u).unitTray) Z.tray where
  apart := D.apart hz b.u
  scalar := rfl
  word := g.word
  ps := by simpa [WX.unitTray] using g.matchTray.ps

lemma hat (d h : Rise b.u) (m) :
    D.tm hz b.u (X.hat d h m) ((D.zoneR hz).anchor b.u (fun i => (l i).dock)) =
      Z.hat d h m := by
  rw [X.hat_eq,Z.hat_eq,TMap₂.add₁, hs.anchor_congr b.u g.agreeDock,D.tm_anchor]
  exact congrArg (_ + ·) (g.cap d h m)


abbrev stitch : D.Stitch hz b.u X.tray (((D.zoneR hz).wx b.u).unitTray) Z.tray :=
  (g.peel D).qWeft X.blank (((D.zoneR hz).wx b.u).blank_unit _) Z.blank

lemma pair (i a b) : HEq ((g.stitch D).pair i (a,b)) a :=
  (g.peel D).pair_heq _ i a b

lemma stepStitch (h : b.Change c r) :
    StepStitch h.param (g.stitch D) ((g.pull h).stitch D) where
  left := X.matchTray h
  right := ((D.zoneR hz).step r h.param).match_unit
  total := Z.matchTray h
  pair j a b _ _ ha _ := (g.pair D _ a b).trans (ha.trans ((g.pull h).pair D j ..).symm)

end Splice


variable {d h : Rise b.u} {m : Finset Bool}

abbrev badgeStamp (X : e.Roster hs b k) (a : X.Gate d h) (hm : m.Nonempty) :
    Stamp hs b.u where
  tray := X.tray
  twist := X.hat d h m
  ess := X.blank.pm.repr (X.conc a hm)
  obj := X.E a hm
  rep := X.badge a hm

section
variable {C : Context} (H : C.Zone t) (u : I → ℝ)

abbrev poseStamp (l : I → Docking) : Stamp H u where
  tray := (H.wx u).unitTray
  twist := H.mark u l
  ess := ((H.wx u).blank_unit _).pm.repr (H.anchor_conc ..)
  obj := H.image u l
  rep := H.pose u l

end


namespace Splice

variable {X : e.Roster hs b k} {Z : e.Roster hz b l}
variable (g : Splice X Z p)
variable (D : SplitZone s t z)

/-- An allowable docking for the spectator, agreeing with the larger-zone
docking on the spectator zone. -/
def Allows (_g : Splice X Z p) (_D : SplitZone s t z) (n : I → Docking) : Prop :=
  ∀ i, Set.EqOn (n i).dock (l i).dock t

lemma allows : g.Allows D l := fun _ _ _ => rfl

namespace Allows

variable {g D} {n : I → Docking} (v : g.Allows D n)
include v

lemma pull (h : b.Change c r) : (g.pull h).Allows D (n ∘ r) :=
  fun _ => v _

lemma vac :
    (D.zoneR hz).vac b.u n = (D.zoneR hz).vac b.u l :=
  (D.zoneR hz).vac_congr _ v

lemma adds :
    (e.region s).Adds ((D.zoneR hz).vac b.u n) (e.region z) p :=
  v.vac.symm ▸ g.toGrows.adds _ D

lemma mark : (D.zoneR hz).mark b.u n = (D.zoneR hz).mark b.u l :=
  (D.zoneR hz).anchor_congr b.u v

lemma hat (d h : Rise b.u) (m) :
    D.tm hz b.u (X.hat d h m) ((D.zoneR hz).mark b.u n) = Z.hat d h m := by
  rw [v.mark]
  exact g.hat D d h m


variable (x : X.Gate d h) (z' : Z.Gate d h) (hm : m.Nonempty)

abbrev printBadge :
    Match D (badgeStamp X x hm) (poseStamp (D.zoneR hz) b.u n) (badgeStamp Z z' hm) :=
  ⟨g.stitch D,v.hat ..⟩

/-- Exterior comparison on the square corner. -/
abbrev corner :
    (hz.exactTensor D b.u).obj (X.E x hm) ((D.zoneR hz).image b.u n) ≅ Z.E z' hm :=
  (v.printBadge x z' hm).iso

omit v in
private lemma imageeqAux {C : Context} {u : I → ℝ} {a b : (C.region t).Vacuum u} (p : a = b) :
    a.obj.inclusion ≫ b.obj.projection = eqToHom (congrArg (fun a => a.obj) p) := by
  cases p
  exact a.obj.inclusion_projection


lemma image {n'} (v' : g.Allows D n') :
    (D.zoneR hz).image b.u n = (D.zoneR hz).image b.u n' :=
  congrArg (fun a => a.obj) (v.vac.trans v'.vac.symm)

lemma corner_inc
    {d' h' : Rise b.u} {m' : Finset Bool}
    {n'} (v' : g.Allows D n')
    (x' : X.Gate d' h') (z'' : Z.Gate d' h') (hm' : m'.Nonempty)
    (le : e.square d h m ≤ e.square d' h' m') :
    (hz.exactTensor D b.u).map
        (X.ready.inc (x.pole hm) (x'.pole hm') le)
        (eqToHom (v.image v')) ≫
      (v'.corner x' z'' hm').hom =
    (v.corner x z' hm).hom ≫ Z.ready.inc (z'.pole hm) (z''.pole hm') le := by
  rw [← X.badge_inc x x' hm hm' (X.hat_le.mpr le),
      ← Z.badge_inc z' z'' hm hm' (Z.hat_le.mpr le)]
  have hp := (D.zoneR hz).pose_le b.u (v.mark.trans v'.mark.symm).le
  have hpi : (D.zoneR hz).imageι b.u n ≫ (D.zoneR hz).imageπ b.u n' =
      eqToHom (v.image v') :=
    imageeqAux (v.vac.trans v'.vac.symm)
  rw [hpi] at hp
  exact Stack.compares _ _ _ _ _ _ _ _ (RepBy.rel_send ..) hp (RepBy.rel_send ..)
    (Stack.naturalityTo ..)


omit v in
private lemma squareClean
    {P Q R : Type*} [Category* P] [Category* Q] [Category* R]
    [Preadditive P] [Preadditive Q] [Preadditive R]
    (μ : BiAdd P Q R) {a : P} {b : Q} {c : R}
    {g : a ⟶ a} {h : b ⟶ b} {k : c ⟶ c}
    {u v : μ.obj a b ⟶ c}
    (hg : g = 𝟙 _) (hh : h = 𝟙 _) (hk : k = 𝟙 _)
    (hs : μ.map g h ≫ u = 𝟙 _ ≫ v ≫ k) : v = u := by
  rw [hg,hh,hk,BiAdd.map_id,Category.id_comp,Category.id_comp,Category.comp_id] at hs
  exact hs.symm

omit v in
private lemma map_iso
    {I J K : Type} [Finite I] [Finite J] [Finite K] [LinearOrder I] [LinearOrder J] [LinearOrder K]
    {T U V : Type} [AddCommGroup T] [AddCommGroup U] [AddCommGroup V]
    [Preorder T] [Preorder U] [Preorder V]
    [IsOrderedAddMonoid T] [IsOrderedAddMonoid U] [IsOrderedAddMonoid V]
    {P Q R : Type 1} [Category.{0} P] [Category.{0} Q] [Category.{0} R]
    [Preadditive P] [Preadditive Q] [Preadditive R]
    {A : Sh I T (Obj P)} {B : Sh J U (Obj Q)} {C : Sh K V (Obj R)}
    {μ : BiAdd P Q R} {τ : TMap₂ T U V} (S : Stack μ.day τ A B C)
    {a b c x y z} (p : RepAt A a x) (q : RepAt B b y) (r : RepAt C c z)
    (e : τ a b = c) :
    S.repMap p q r e.le = (S.repIsoTo e p q r).hom := rfl


omit v in
private lemma repMap_id
    {I J : Type} [Finite I] [Finite J] [LinearOrder I] [LinearOrder J]
    {T U : Type} [AddCommGroup T] [AddCommGroup U] [Preorder T] [Preorder U]
    [IsOrderedAddMonoid T] [IsOrderedAddMonoid U]
    {P Q : Type 1} [Category.{0} P] [Category.{0} Q] [Preadditive P] [Preadditive Q]
    {A : Sh I T (Obj P)} {B : Sh J U (Obj Q)}
    {F : P ⥤ Q} [F.Additive] {τ : TMap T U}
    {S : Txn (Obj.change F) τ A B}
    {a b x} {p : RepAt A a x} {q : RepAt B b (F.obj x)}
    {e : τ a = b}
    (h : S.repIsoTo e p q = Iso.refl _) : S.repMap p q e.le = 𝟙 _ :=
  congrArg Iso.hom h


set_option maxHeartbeats 60000 in
lemma corner_pull (k : b.Change c r) :
    (e.exactPull z k.param).map (v.corner x z' hm).hom =
      ((v.pull k).corner (x.pull k) (z'.pull k) hm).hom := by
  let H := D.zoneR hz
  let ey := (H.step_anchor b.u r k.param (fun i => (n i).dock)).le
  have hy := repMap_id (H.step_pose b.u n k.param)
  have hp := ((g.stepStitch D k).ink (X.hat d h m) (H.mark b.u n)).repMap
    (X.badge x hm) (H.pose b.u n) (Z.badge z' hm)
    ((X.pull k).badge (x.pull k) hm) (H.pose c.u (n ∘ r)) ((Z.pull k).badge (z'.pull k) hm)
    (X.hat_pull ..).le ey (Z.hat_pull ..).le (v.hat ..).le ((v.pull k).hat ..).le
  rw [map_iso,map_iso] at hp
  rotate_left
  · exact v.hat ..
  · exact (v.pull k).hat ..
  exact squareClean (hz.exactTensor D c.u) (X.badge_pull k x hm) hy
    (Z.badge_pull k z' hm) hp

end Allows
end Splice
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Exterior
