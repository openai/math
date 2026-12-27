module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cascade.TossPeel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cascade.TossWindow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Fluor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Critical.Stage.Duo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BandRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PadApi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.BranchPose.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Consonant

/-!
# Carrying a critical image test through removal

We compare three sections x,y,z on the same tray, containing a fixed
critical cut. x and y agree after increasing twist and imposing a new
cut F; likewise y and z with Z. To conclude x lies in the critical
projection image if z does, we use two funnels: double vanishings for
inserting first F then a twist increase at x, and first Z then a
twist increase at y.

In our application y comes directly from the cleared zigzag for
removal.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section
namespace BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Critical

attribute [local irreducible] Γ Γmap

variable {C : Context} {W : WX C} (m : W.Mist)
variable {t : W.Tray} {p q : Cut W.T} {a b d e : W.T}

structure Funnel (t : W.Tray) (p q : Cut W.T) (d e : W.T) : Prop where
  early : Vanish ((t.box d).vapor m) t.ps (d-p-q)
  late : ∃ r : Cut W.T, e = d+r.val ∧
    Vanish ((t.box d).vapor m) (r :: q :: t.ps) (e-p)

namespace Funnel

variable {m} (h : Funnel m t p q d e)

include h in
lemma le : d ≤ e := by
  obtain ⟨r,rfl,_⟩ := h.late
  exact le_add_of_nonneg_right r.property

abbrev mouth (t : W.Tray) (p q : Cut W.T) e :=
  ((t.box e).cut q).cut p

private lemma top (t : W.Tray) (q : Cut W.T) (le : d ≤ e) :
    ((t.box d).cut q).Refines ((t.box e).cut q) :=
  .of_subset rfl le (fun _ hz => hz)

private lemma rise (t : W.Tray) (q : Cut W.T) (le : d ≤ e) :
    (t.box d).Refines ((t.box e).cut q) :=
  ((t.box d).shoot q).trans (top _ _ le)

variable (good : ((t.cut p).cut q).Blank)
include good h

private lemma backward :
    Backward (((t.box d).shoot p).ray m)
      ((((t.box e).cut q).shoot p).ray m)
      (((rise t q h.le).cut p).ray m) := by
  have g : ((t.cut q).cut p).Blank := good.same ⟨rfl,.swap ..⟩
  intro S x hx
  apply Box.shoot_back g h.early
  obtain ⟨r,he,v⟩ := h.late
  apply Box.sun_back (t:=t.cut q) (top t q h.le) g he v
  rw [Category.assoc, Box.Refines.ray_comp]
  exact hx

omit good h in
private lemma compare {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {A B H K : C} {U : D} {u : A ⟶ B} {v : A ⟶ H}
    {b : B ⟶ K} {g : H ⟶ K} (x : U ⟶ F.obj A)
    (e : u ≫ b = v ≫ g) :
    (x ≫ F.map u) ≫ F.map b = (x ≫ F.map v) ≫ F.map g := by
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,e]

private lemma matchAt {G}
    (u : G ⟶ ((t.box d).cut p).sec) (v : G ⟶ ((t.box b).cut p).sec)
    (le : b ≤ e)
    (w : ∀ (r : ((t.box d).cut p).Sends (mouth t p q e))
           (s : ((t.box b).cut p).Sends (mouth t p q e)), u ≫ r.hom = v ≫ s.hom)
    {S} (x : S ⟶ m.change.obj G)
    (hx : InImage (((t.box b).shoot p).ray m) (x ≫ m.change.map v)) :
    InImage (((t.box d).shoot p).ray m) (x ≫ m.change.map u) := by
  have f := rise t q le
  apply backward h good
  let r := ((rise t q h.le).cut p).sends
  refine Eq.mp (congrArg (InImage _) (compare m.change x (w r (f.cut p).sends)).symm) ?_
  exact hx.forward (f.ray m) _ <|
    ((t.box b).shoot p).ray_comp m (f.cut p) |>.trans (f.ray_comp m _).symm

end Funnel

namespace Needle.Pass

open Funnel

variable {n : W.Needle} {A A₀ B B₀ L X : W.Box}
variable (h : n.Pass L B)

/-- Return via removal, feeding it with a lowered section. -/
def Hop (X : W.Box) (f : A.sec ⟶ B.sec) : Prop :=
  ∃ (g : A.sec ⟶ L.sec) (r : L.sec ⟶ B.sec), f = g ≫ r ∧
    (∃ (wx : A.Sends X) (lx : L.Sends X), g ≫ lx.hom = wx.hom) ∧
    h.zig.Through r

private lemma later {G T : W.Box} {s : A.Sends G} {t : B.Sends G} {U}
    {u : U ⟶ A.sec} {v : U ⟶ B.sec} (w : u ≫ s.hom = v ≫ t.hom)
    (gt : G.Sends T) (aT : A.Sends T) (bT : B.Sends T) :
    u ≫ aT.hom = v ≫ bT.hom := by
  have e := w =≫ gt.hom
  rw [Category.assoc, Category.assoc,s.hom_comp,t.hom_comp] at e
  exact e

private def hit {G : W.Box} (T : W.Box) (u : G.sec ⟶ A.sec) (v : G.sec ⟶ B.sec) : Prop :=
  ∀ (aT : A.Sends T) (bT : B.Sends T), u ≫ aT.hom = v ≫ bT.hom

private lemma contact (f : A.sec ⟶ B.sec) (hop : h.Hop X f) {T Z : W.Box}
    (xT : X.Sends T) (gt : (n.gate L B).Sends T) (kz : (n.lock B).Sends Z) :
    ∀ M, M = n.mid L B → ∃ v : A.sec ⟶ M.sec, hit T (𝟙 _) v ∧ hit Z v f := by
  rintro _ rfl
  obtain ⟨g,r,rfl,⟨wx,lx,e⟩,l,lg,lk⟩ := hop
  have ik : (g ≫ l) ≫ h.midLock.sends.hom = (g ≫ r) ≫ h.toLock.sends.hom := by
    rw [Category.assoc,Category.assoc]; exact g ≫= lk
  refine ⟨g ≫ l, ?_, later ik kz⟩
  have ig : (g ≫ l) ≫ h.midGate.sends.hom = g ≫ h.toGate.sends.hom := by
    rw [Category.assoc]; exact g ≫= lg
  intro aT mT
  have w : 𝟙 _ ≫ wx.hom = g ≫ lx.hom := by rw [e,Category.id_comp]
  exact (later w xT aT (lx.trans xT)).trans (later ig.symm gt _ mT)

private lemma swap (t : W.Tray) (p q : Cut W.T) (le : d ≤ e) :
    (((t.box d).cut p).cut q).Sends (mouth t p q e) :=
  Box.Refines.sends (.of_subset rfl le (List.Perm.swap ..).subset)

lemma relay
    (f : A.sec ⟶ B.sec) (hop : h.Hop X f)
    (ha : A = (t.box a).cut p) (ha₀ : A₀ = t.box a)
    (hb : B = (t.box b).cut p) (hb₀ : B₀ = t.box b)
    (hx : X = mouth t p n.F d) (hd : d ≤ b)
    (gf : (B.toTray.cut n.F).Blank) (gz : (B.toTray.cut n.Z).Blank)
    (fir : Funnel m t p n.F a (b+n.P))
    (sec : Funnel m t p n.Z (L.d+n.P) (b+n.P))
    (i : A₀.Sends A) (j : B₀.Sends B) :
    Backward (m.change.map i.hom) (m.change.map j.hom) (m.change.map f) := by
  subst A A₀ B B₀ X
  intro S x hx
  have le := le_add_of_nonneg_right (a := b) n.P.property
  obtain ⟨v,hf,hz⟩ := contact h f hop
    (T:=mouth t p n.F (b+n.P))
    ((top (t.cut n.F) p (hd.trans le)).sends)
    (swap t p n.F sec.le)
    (swap t p n.Z (le_refl (b+n.P))) ((t.box (L.d+n.P)).cut p) rfl
  have mid := matchAt sec gz v f le hz x hx
  have start := matchAt (b:=L.d+n.P.val) fir gf (𝟙 _) v sec.le hf x mid
  rw [CategoryTheory.Functor.map_id,Category.comp_id] at start
  exact start

end Needle.Pass
end BSD.P4.WX
end

/-!
# Return in the window

Presents the return arrow geometrically, reducing the
critical image-reflection claim to two funnels.
-/

noncomputable section
namespace BSD.P4.Ribbon.Cascade
open WX P2 SharedCat _root_.CategoryTheory CategoryTheory BSD.P4.Critical

variable {C : Context} {W : WX C}

attribute [local irreducible] Γ Γmap

namespace Scene

variable (S : Scene W)

abbrev L k := lower (S.X k) (W.k k S.j)

lemma drop k : Drop C (S.X k) (S.Y k) (W.k k S.j) := (S.shot k).toDrop

lemma kiL : Kit C W.b.u (footprint W) S.L := S.kit.dipped S.drop

lemma laysL : S.px.Lays S.L :=
  ⟨⟨S.kiL.toCtrl,.inl S.light,S.kiL.axes⟩,S.apex,S.laysX.leaves⟩

abbrev branch k := bill (S.X k) (W.k k S.j)

@[instance_reducible]
def branchPose : W.BranchPose S.laysL S.laysY S.branch :=
  ⟨fun k => (S.shot k).fits,S.kit.billed S.drop,S.j,S.root,fun _ => rfl,S.apex⟩

abbrev extra : W.Cap := ⟨_, S.kit.advanceCtrl (fun k => (S.shot k).leaf)⟩
abbrev t := S.a + S.extra

lemma at_le : S.a ≤ S.t := fun k => (S.shot k).advance_le

lemma pay : S.t + S.branchPose.cost ≤ S.b := fun k => (S.shot k).last
lemma tb_le : S.t ≤ S.b := S.branchPose.pay_le S.pay

lemma highL : S.laysL.wireBox.High S.t :=
  (S.laysL.records.high _).mpr (fun k => (S.shot k).half)

lemma highX : S.laysX.wireBox.High S.t :=
  (S.laysX.records.high _).mpr (fun k => (S.shot k).high')

abbrev lc := S.laysL.records.capturesE _ S.highL
abbrev xc := S.laysX.records.capturesE _ S.highX

abbrev x := S.laysX.wireBox.boxE S.t
abbrev yB := S.laysY.wireBox.boxE S.b
abbrev l := S.laysL.wireBox.boxE S.t
abbrev n := S.branchPose.needle

lemma descends :
    ∃ f, S.A.Lifts S.lc f (fun k => (S.shot k).down) :=
  S.offer S.strictA ((S.laysL.strict S.light).strictE _ S.highL)
    (S.kit.downs (pair_sparse S.shot) (fun k => (S.shot k).toShot) S.a.poleCtrl.smallPole)

section

variable [Nonempty W.α]

lemma liftsA :
    ∃ r : (S.laysZ.wireBox.boxE S.a).Sends (S.laysY.wireBox.boxE S.a),
      S.A0.Lifts S.A r.hom (fun k => (S.shot k).entry) :=
  ⟨_, (S.laysZ.onE_sends S.laysY (fun k => (S.add k).restrict) le_rfl).lifts S.highA0 S.highA⟩

lemma liftsB :
    ∃ r : (S.laysZ.wireBox.boxE S.b).Sends S.yB,
      S.B0.Lifts S.B r.hom (fun k => (S.shot k).exit) :=
  ⟨_, (S.laysZ.onE_sends S.laysY (fun k => (S.add k).restrict) le_rfl).lifts S.highB0 S.highB⟩

lemma launches : S.n.Pass S.l S.yB := (S.branchPose.fired S.pay).toPass

lemma liftsHop :
    ∃ f, S.A.Lifts S.B f (fun k => (S.shot k).run) ∧ S.launches.Hop S.x f := by
  obtain ⟨g,lg⟩ := S.descends
  refine ⟨_, ?_, g,_,rfl,?_,(S.branchPose.fired S.pay).through⟩
  · exact fun k => (lg.comp ((S.branchPose.onE S.pay).lifts S.highL S.highB) k).trans
      (S.shot k).down_remove
  · have rwx := (S.laysY.onE_sends S.laysX (fun k => (S.shot k).add.restrict) S.at_le).lifts
      S.highA S.highX
    have rlx := (S.laysL.onE_sends S.laysX (fun k => (S.shot k).back) le_rfl).lifts S.highL S.highX
    exact ⟨_,_,(lg.comp rlx).inject fun k =>
      (rwx k).trans ((S.shot k).down_up.trans (Wide.Hom.onE_inc ..)).symm⟩
end

abbrev st : Stage W := ⟨_, _, S.laysX, fun k => (S.shot k).gem.crit⟩

lemma mi : S.i ∈ S.st.l := List.mem_cons_self
lemma mj : S.j ∈ S.st.l := List.mem_cons_of_mem _ List.mem_cons_self
lemma diff : S.i ≠ S.j := by
  have h := S.nodup
  simp at h
  exact h.2

abbrev R : W.Tray := ⟨S.st.w,[]⟩
abbrev p := S.st.cut S.i
def top (c : W.Cap) : W.T := S.st.base + W.pole S.root c

lemma F : S.n.F = S.st.cut S.j := by
  apply Subtype.ext
  rw [BranchPose.F_val]
  refine congrArg (LegTwist.pair S.j S.root) (P2.Ctrl.ext (funext fun k => ?_))
  exact (S.laysX.seam_apply S.mj k).symm

lemma p_eq : S.p = S.laysY.cut S.i :=
  S.laysX.cut_eq S.laysY S.mi List.mem_cons_self (fun k => (S.drop k).add.root.symm)
    (fun k => (congrFun (S.drop k).add.spoke _).symm)

lemma top_mono {c d} (le : c ≤ d) : S.top c ≤ S.top d :=
  add_le_add le_rfl ((W.pole_le ..).mpr le)

private lemma eqn {U : W.α → Ribbon} {pu : W.Pose} (u : pu.Lays U)
    (f : ∀ k, AddOn C (U k) (S.X k)) (c : W.Cap) (rt : pu.root = S.root)
    {ps} (e : pu.nodes.map u.cut = ps) :
    u.wireBox.boxE c = (⟨S.st.w,ps⟩ : W.Tray).box (S.top c) := by
  refine Box.ext (u.w_eq S.laysX fun k => (f k).restrict.word) e ?_
  have w := u.twist_eq S.laysX.toSample (fun k => (f k).base)
  have h := congrArg (fun i => W.pole i c) rt
  exact congrArg₂ (· + ·) w h

lemma eqZ (c) : S.laysZ.wireBox.boxE c = S.R.box (S.top c) :=
  S.eqn _ (fun k => (S.add k).trans (S.drop k).add) _ rfl rfl

lemma eqY (c) : S.laysY.wireBox.boxE c = (S.R.box (S.top c)).cut S.p :=
  S.eqn _ (fun k => (S.drop k).add) _ rfl (ps:=[S.p]) (by rw [S.p_eq]; rfl)

lemma eqX : S.x = Funnel.mouth S.R S.p S.n.F (S.top S.t) := by
  rw [S.F]; rfl

lemma by_funnels [Nonempty W.α]
    (F : ∀ m, Funnel m S.R S.p S.n.F (S.top S.a) (S.top S.b+S.n.P))
    (Z : ∀ m, Funnel m S.R S.p S.n.Z (S.l.d+S.n.P) (S.top S.b+S.n.P)) :
    S.trial := by
  obtain ⟨r,e⟩ := S.liftsA
  obtain ⟨s,g⟩ := S.liftsB
  obtain ⟨f,h,k⟩ := S.liftsHop
  exact ⟨_,f,_,e,h,g,fun m =>
    S.launches.relay m f k (S.eqY _) (S.eqZ _) (S.eqY _) (S.eqZ _)
      S.eqX (S.top_mono S.tb_le) S.branchPose.blank_F S.branchPose.blank_Z (F m) (Z m) r s⟩

end Scene
end BSD.P4.Ribbon.Cascade
end

/-!
# The critical return test, conclusion

The two funnels are as follows.

* Gate. Imposing F: double-critical. Then root increase on this
  slot (second-seam root lemma), then pad increase (disjoint; tail
  lemma).
* Lock. Imposing Z: the twist already contains the pad, at the
  lowered input width, and the pin brings that back to zero width:
  double-critical. Then leaf increase (.two, disjoint from Z),
  then root increase (second-seam root lemma).
-/

noncomputable section
namespace BSD.P4.Ribbon.Cascade

open WX P2 SharedCat BSD.P4.Critical
local notation "wd" => BSD.P4.Critical.width

variable {C : Context} {W : WX C}

namespace Scene

variable (S : Scene W)

abbrev D : S.st.Duo := ⟨_,_,S.mi,S.mj,S.diff⟩

lemma at_top (c) : S.D.At (S.top c - S.p) := by
  rw [top, ← sub_add_eq_add_sub,pole_apply]
  exact S.D.base.shift ⟨rfl,rfl⟩ (fun k _ kr => by simp [BSD.P4.Critical.width,show k ≠ S.root from kr])

lemma width_top (c) : wd (S.top c - S.p.val) S.j = S.st.len S.j := by
  rw [width_sub,(show wd S.p.val S.j = 0 from S.st.width_cut_out S.diff.symm S.D.jr),sub_zero]
  exact (S.st.strip_pole c).leaf _ S.mj

lemma rises {c d} (le : c ≤ d) :
    ∃ r, S.top d = S.top c + (S.st.band r).val := by
  refine ⟨⟨(d-c).uniform,?_⟩,?_⟩
  · simpa using (P2.Ctrl.uniform_le_uniform ..).mpr (sub_nonneg.mpr le)
  · change _ = S.top c + W.pole S.root (d-c)
    rw [top,top,add_assoc,← map_add,add_sub_cancel]

abbrev pad : Cut W.S := ⟨_,S.branchPose.pad_nonneg⟩

lemma capped : S.pad.val.Capped :=
  ⟨_, S.branchPose.ctrl.edge.stop S.branchPose.ctrl.inverse,
    fun k _ => (S.branch k).edge.pad_below _⟩

lemma apart_pad : apart S.pad.val (S.st.stripCut S.j).val := by
  intro k
  change apart _ (S.laysX.seam S.j k)
  rw [S.laysX.seam_apply S.mj]
  exact (S.branch k).edge.pad_apart _

lemma at_pad (c) : S.D.At (S.top c + S.n.P - S.p) := by
  rw [← sub_add_eq_add_sub]
  exact (S.at_top c).plus S.capped

lemma first (m : W.Mist) : Funnel m S.R S.p S.n.F (S.top S.a) (S.top S.b+S.n.P) := by
  rw [S.F]
  constructor
  · exact ((S.at_top S.a).minus (S.st.capped_cut S.j)).two m (by
      rw [width_sub]
      exact sub_eq_zero.mpr ((S.width_top S.a).trans (S.st.width_cut S.mj).symm))
  · obtain ⟨r,e⟩ := S.rises (S.at_le.trans S.tb_le)
    refine ⟨S.st.band r + S.n.P,by rw [e, add_assoc];rfl, Vanish.add ?_ ?_⟩
    · exact (S.at_pad S.b).apart_edge m (fun _ h => h.band_arch_rank)
        S.capped (S.st.short_cut _) S.apart_pad
    · rw [sub_right_comm,add_sub_cancel_right]
      exact ((S.at_top S.b).blade_band m (S.st.capped_cut S.j) r).swap

abbrev scale : Cut W.Depth :=
  ⟨⟨_, S.kit.scale⟩, fun k => (S.kit.valid k).pos.le⟩

abbrev two (W : WX C) : W.Plc := .const _ Place.two
abbrev step : Cut W.P := nail (two W) S.scale
abbrev v := peg S.j S.step

lemma width_v : wd S.v.val S.j = S.scale.val :=
  (width_peg _).trans (mass_nail _ _)

lemma width_pad : wd S.n.P.val S.j = S.scale.val :=
  (S.st.width_blade S.D.jr S.pad).trans (P2.Ctrl.ext (funext fun k =>
    ((S.branch k).edge.pad_mass _).trans (S.shot k).gap))

lemma lower_twist : S.laysL.twist = S.st.base - S.v.val := by
  rw [Stage.base,v,peg_val,Sample.twist,Sample.twist]
  refine LegTwist.ext (Twist.ext (funext fun i => ?_) (by simp)) (by simp)
  by_cases hi : i = S.j
  · subst i
    simp
    refine P2.Ctrl.ext (funext fun k => ?_)
    change (S.L k).base _ = (S.X k).base _ - (S.X k).scale • Pole.atBase .two
    rw [L,lower,base_reset,dip,ite_eq_left rfl,sub_right_comm,sub_self,zero_sub,neg_smul,sub_eq_add_neg]
  · simpa [hi] using (P2.Ctrl.ext (funext fun k => lower_away _ _ ((W.k k).injective.ne hi)) :
      S.laysL.base i = S.st.h.base i)

lemma lower_d : S.l.d = S.top S.t - S.v.val := by
  change S.laysL.twist + _ = _
  rw [S.lower_twist,sub_add_eq_add_sub]; rfl

abbrev pinlen : Cut W.Depth := ⟨max S.branchPose.duration 0,le_sup_right⟩
abbrev pin : Cut W.P := nail S.branchPose.place S.pinlen
abbrev zcut := peg S.j S.pin

lemma z_eq : S.n.Z = S.zcut := pin_nail _ _

lemma z_width : wd S.zcut.val S.j = S.st.len S.j :=
  (width_peg _).trans ((mass_nail _ _).trans ((sup_eq_left.mpr S.branchPose.duration_nonneg).trans
    (P2.Ctrl.ext (funext fun k => (S.shot k).pin.trans (S.st.len_apply S.mj k).symm))))

lemma step_pin : apart S.step.val S.pin.val :=
  fresh_nail (v:=two W) (v':=S.branchPose.place) (fun _ => by
    change Place.two ≠ Place.three
    intro h; simpa using congrArg Place.size h) _ _

lemma second (m : W.Mist) :
    Funnel m S.R S.p S.n.Z (S.l.d+S.n.P) (S.top S.b+S.n.P) := by
  rw [S.lower_d,sub_add_eq_add_sub,S.z_eq]
  constructor
  · rw [sub_right_comm _ S.v.val]
    apply (((S.at_pad S.t).second (.sub_peg S.step)).second (.sub_peg S.pin)).two
    rw [width_sub,width_sub,← sub_add_eq_add_sub,width_add]
    exact show wd (S.top S.t - S.p.val) S.j + _ - wd S.v.val S.j - wd S.zcut.val S.j = 0 by
      rw [S.width_top,S.width_pad,S.width_v,S.z_width, add_sub_cancel_right,sub_self]
  · obtain ⟨r,e⟩ := S.rises S.tb_le
    refine ⟨S.v + S.st.band r, ?_, Vanish.add
      ((S.at_pad S.b).peg_band m _ r).swap (S.st.cr m S.step_pin List.mem_cons_self)⟩
    rw [e,add_right_comm]
    change _ = _ + (S.v.val + _)
    rw [← add_assoc,sub_add_cancel]

end Scene

public theorem lite (C : Context) : Lite C :=
  lite_of_trials (fun _ _ S => S.by_funnels S.first S.second)

end BSD.P4.Ribbon.Cascade

end
end OAI.NumberTheory.BirchSwinnertonDyer
