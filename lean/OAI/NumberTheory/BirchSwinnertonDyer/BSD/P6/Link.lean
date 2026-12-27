module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.EpochVia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.AccessVia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.AccessMark
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Exterior.Splice.Shuttle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Solar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint.Res

/-!
# Linking the exterior isomorphisms with stellar switches

The raw static comparison on admissible switches combines with
phase glow. For nonadmissible switches one increases the target
cutoff, using also that all the comparison isomorphisms were defined
independently of cutoff choices at other stars.
-/

set_option maxHeartbeats 30000

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open _root_.CategoryTheory CategoryTheory


namespace Exterior.Splice

open SharedCat P2 P3.Vol P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log Epoch Roster Time Phase

variable {I : Type}
variable {e : Epoch} {s t z : Finset ℝ}
variable {hs : e.Zone s} {hz : e.Zone z}
variable {u : I → ℝ} {k l : I → Docking}
variable {p : I → End e.R.W.arch}
variable {X : e.Roster hs (Bgt.basic u) k} {Z : e.Roster hz (Bgt.basic u) l}
variable (g : Splice X Z p)
include g
variable {x : ℝ} (hx : x ∈ X.leaves) (hx' : x ∈ Z.leaves)
variable (D : SplitZone s t z)

lemma ray_eq :
    (X.ray hx).step g.wing.step = Z.ray hx' := by
  refine Crossing.mk.injEq .. |>.mpr ⟨rfl,g.rx,Ctrl.ext (funext fun i => ?_)⟩
  change (X.spur x i).seam = (Z.spur x i).seam
  rw [g.spur (X.lx x hx).property]


include hx in
lemma solar_eq : X.solar x = Z.solar x := by
  refine congrArg Flavor.exp (funext fun i => ?_)
  unfold lag Docking.logLen
  rw [g.agreeDock i (X.lx x hx).property, g.agreeDock i X.root_fits,g.root]


abbrev rayStitch :
    D.Stitch hz u ((X.ray hx).tray X.w) (((D.zoneR hz).wx u).unitTray)
      ((Z.ray hx').tray Z.w) :=
  { toWeft := (g.stitch D).toWeft
    left_blank := (X.ray hx).blank X.blank.valid
    right_blank := (g.stitch D).right_blank
    final_blank := (Z.ray hx').blank Z.blank.valid
    cuts p := by
      change p ∈ [_] ↔ p ∈ [g.wing.step.tm.cut (X.ray hx).cut] ∨ p ∈ []
      rw [Crossing.tm,g.ray_eq hx hx']; simp }

variable {S : Spend (Bgt.basic u)} {F : Flavor I} {d d' : Rise u}

lemma fee :
    feeStep g.wing.step (X.room d d') = Z.room d d' := by
  ext i
  change X.room d d' i = _
  rw [room_val,room_val,g.scale]

lemma transfer_tune (h : X.Tuned hx S (X.room d d') F) :
    Z.Tuned hx' S (Z.room d d') F := by
  have t := h.step g.wing.step S.rail.pass_id
  rw [g.ray_eq hx hx', g.fee,show F.reindex g.wing.step.r = _ from F.reindex_id] at t
  exact t

lemma pair_note (h : X.Tuned hx S (X.room d d') F)
    (k : Z.Tuned hx' S (Z.room d d') F) :
    ((S.rail.pair hz D).stack (g.stitch D)).Rel
      ((S.rail.pair hz D).stack (g.stitch D)) (note h) (Sat.id _) (note k) := by
  have t := h.pair_left (hz := hz) (d := D) k (g.ray_eq hx hx') g.fee (g.rayStitch hx hx' D)
    rfl rfl rfl
  rw [Ready.on_self,Ready.on_self] at t
  have r := (S.rail.pair hz D).rel_descend _ t (g.stitch D) rfl
    ((S.rail.paint hs).restrict (X.ray_forced hx)) (.refl _ _)
    ((S.rail.paint hz).restrict (Z.ray_forced hx'))
  rw [Sat.descend_self] at r
  exact r


lemma cut_solar
    {f : X.y ⟶ X.y} {j : Z.y ⟶ Z.y} (bi : S.bi = true)
    (hf : X.Echo hx S (X.solar x) f)
    (hj : Z.Echo hx' S (Z.solar x) j)
    (n : Rise u) :
    ∃ d d' : Rise u, n ≤ d ∧ n ≤ d' ∧
      (S.atZone e z).cut d d' (g.extend.map f ≫ g.pass.hom)
        ((S.atZone e z).ok_of_bi bi _) =
      (S.atZone e z).cut d d' (g.pass.hom ≫ j)
        ((S.atZone e z).ok_of_bi bi _) := by
  rw [← g.solar_eq hx] at hj
  obtain ⟨d,d',hd,hd',T⟩ := (X.solar_cost hx).ticket S (fun _ => bi) (n ⊔ g.head)
  obtain ⟨t,a,b⟩ := g.gate (le_sup_right.trans hd)
  obtain ⟨r,a',b'⟩ := g.gate (le_sup_right.trans hd')
  have hr : r ≤ t ⊔ r := le_sup_right
  exact ⟨d,d',le_sup_left.trans hd,le_sup_left.trans hd',
    g.shuttleSoft g (g.pair_note hx hx' g.diff T.tuned (g.transfer_tune hx hx' T.tuned))
      (hf _ a (a'.rise hr) le_sup_left le_rfl)
      (hj _ b (b'.rise hr) le_sup_left le_rfl)⟩


lemma comm_solar
    {f : X.y ⟶ X.y} {j : Z.y ⟶ Z.y}
    (hf : X.Reprise hx (X.solar x) f)
    (hj : Z.Reprise hx' (Z.solar x) j) :
    g.extend.map f ≫ g.pass.hom = g.pass.hom ≫ j := by
  apply PCat.point_ext
  intro i
  have h := Trial.const (Bgt.basic u) i
  obtain ⟨d,d',hd,hd',eq⟩ :=
    (g.pull h).cut_solar hx hx' (S := Trial.p) rfl (hf h _) (hj h _) Trial.low
  refine Trial.detect hd hd' ?_
  unfold Trial.cut
  simp only [Functor.map_comp]
  exact eq

end Exterior.Splice

namespace Exterior.Link

open Epoch

variable {e : Epoch} {s z : Finset ℝ}
variable {k l : Docking} {q r : ℝ → ℝ} {p : End e.R.W.arch}
variable (g : e.Widen s k q z l r p)

lemma point_splice (A : Short s) {a a' : ℝ} (ha : a = a') :
    Splice
      (Roster.fixed e g.source (Bgt.orb_const Bgt.spark k) a A)
      (Roster.fixed e g.zone (Bgt.orb_const Bgt.spark l) a' (g.lift A)) (fun _ => p) :=
  Make.splicePt e
    (show e.Widen s k (fun _ => a) z l (fun _ => a') p from
      ⟨g.sub,g.zone,g.agreeDock,fun _ _ => ha,g.p_eq⟩) A

abbrev cmp (A : Short s) {a a' : ℝ} (ha : a = a') :
    (g.extend (fun _ => 0)).obj (e.y g.source k a A) ≅
      e.y g.zone l a' (g.lift A) :=
  (point_splice g A ha).pass


variable {A B : Short s} {a b : ℝ}

lemma phase_square {x} (hx : x ∈ B.val.face) :
    (g.extend (fun _ => 0)).map (e.phase g.source k b B x) ≫
      (cmp g B rfl).hom =
    (cmp g B rfl).hom ≫ e.phase g.zone l b (g.lift B) x := by
  by_cases root : x = B.val.root
  · subst x
    rw [Roster.phase_root, Roster.phase_root, CategoryTheory.Functor.map_id,
      Category.id_comp,Category.comp_id]
  have hx₁ : x ∈ (Roster.single e g.source k b B).leaves := Finset.mem_erase.mpr ⟨root,hx⟩
  have hx₂ : x ∈ (Roster.single e g.zone l b (g.lift B)).leaves := Finset.mem_erase.mpr ⟨root,hx⟩
  exact (point_splice g B rfl).comm_solar hx₁ hx₂
    (Roster.phase_reprise e _ k b B hx₁) (Roster.phase_reprise e _ l b (g.lift B) hx₂)

private lemma factor (hs : e.Zone s) (h : A ≤ B) (c : A.val.CanSwitch B.val a b)
    {d} (hd : Adm d a b A B) :
    e.pointMap hs k a b h =
      e.pointRaw hs k hd ≫ e.phase hs k b B A.val.root := by
  rw [pointMap,atlas_eq,Pilot.atlas_eq _ _ _ c]; rfl

lemma link_adm (h : A ≤ B) (c : A.val.CanSwitch B.val a b) :
    (g.extend (fun _ => 0)).map (e.pointMap g.source k a b h) ≫
      (cmp g B rfl).hom =
    (cmp g A rfl).hom ≫ e.pointMap g.zone l a b h := by
  obtain ⟨d,hd⟩ := Short.adm h c
  rw [factor _ h c hd, factor _ (show g.lift A ≤ g.lift B from h) c hd, Functor.map_comp,Category.assoc,
    phase_square g (h.1 A.val.root_mem), ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) ((point_splice g A (a := a) rfl).switch
    (point_splice g B (a := b) rfl) ⟨d, fun _ => hd⟩ ⟨d,fun _ => hd⟩)


lemma link (h : A ≤ B) {a' b'} (ha : a = a') (hb : b = b') :
    (g.extend (fun _ => 0)).map (e.pointMap g.source k a b h) ≫
      (cmp g B hb).hom =
    (cmp g A ha).hom ≫ e.pointMap g.zone l a' b' h := by
  cases ha; cases hb
  obtain ⟨u,hu,c⟩ := Short.existsCan h a b
  rw [← cancel_mono (e.pointMap g.zone l b u (le_refl (g.lift B))),
    Category.assoc, Category.assoc, pointMap_comp,
    ← link_adm g le_rfl (B.can_same hu),
    ← Category.assoc, ← Functor.map_comp,pointMap_comp]
  exact link_adm g h c

end Exterior.Link

namespace Epoch

public theorem porter_links_impl (e : Epoch) : e.porter.Links := by
  rw [porter_eq]
  intro s z k l q r p g A B f
  exact Exterior.Link.link g (leOfHom f)
    (g.agreeCut (A.face_subset A.val.root_mem)) (g.agreeCut (B.face_subset B.val.root_mem))

end Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
