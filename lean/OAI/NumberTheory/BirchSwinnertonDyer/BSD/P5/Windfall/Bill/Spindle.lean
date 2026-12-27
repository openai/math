module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Course
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Peel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Restore.Badge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Commission
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.YardWorks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Detector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProjectiveOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GraftRow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WireBatch

/-!
# Sharp lift on wide twists

Apply the insertion theorem to each job coming from the drape.

The job inserts into word one. To compare with the single-letter
word, remove the trailing unit factor at both wire and marker.
At the marker we check that this matches at the level of lifted
readings, via the scalar weaves on the washed words.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P5.Windfall.Bill

open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat
open Restore ShelfSpot

variable {α β I : Type} [Finite I] [LinearOrder I]
  {C : Context} {P : Primary} {b : Budget α}
  {B : α → AxBlock ℝ I} {x : I} {c : α → ℝ}
  (u : Bill C P b B x c)

abbrev Loom (C : Context) := Dawn.Yard (S := drape C.R) (dawn C.R) C.model.catalog

lemma has_loom (C : Context) : Nonempty (Loom C) :=
  Dawn.exists_yard (S := drape C.R) (dawn C.R) C.model.catalog (drape_fits C.R)

def loom (C : Context) : Loom C := Classical.choice (has_loom C)

abbrev cloth := (loom C).patch u.course

abbrev orig (d : OTb b.loose I) : OTb b I := d.reindex id b.loose_lin

omit [Finite I] [LinearOrder I] in
lemma margin_orig :
    u.job.margin = fun y => Ctrl.reindex id b.loose_lin (u.margin y) := by
  funext y
  rw [margin_eq]
  rfl

omit [LinearOrder I] in
lemma wide_orig {d} (h : u.Wide d) : u.job.Wide (orig d) := by
  unfold Factor.Job.Wide
  rw [u.margin_orig]
  exact h.reindex id b.loose_lin

open Short

abbrev play := (seats (b := b.loose) C.R B u.word).map (echo C.R b.loose B)

abbrev wash : WashAll ∅ u.job.P u.word :=
  fun i => .weave _ (.rUnit (u.word i))

def bridge (z : ShelfSpot b I) :
    u.job.web z ≅ ((seats C.R B u.word).map (echo C.R b B)) z :=
  (echo C.R b B).mapIso ((openOn_empty C.R B z.panel).iso u.wash z.twist)

lemma bridge_hop {z z'} (h : z ≤ z') :
    u.job.web.hop h ≫ (u.bridge z').hom = (u.bridge z).hom ≫
      ((seats C.R B u.word).map (echo C.R b B)).hop h :=
  ((echo C.R b B).map_comp ..).symm.trans
    ((congrArg _ ((openOn_empty C.R B z.panel).step_hom
      (openOn_empty C.R B z'.panel) u.wash (ShelfSpot.step C.R B h))).trans
      ((echo C.R b B).map_comp ..))

abbrev bridgeWire (d : OTb b.loose I) :
    u.job.web (wire (orig d)) ≅ u.play (wire d) :=
  u.bridge (wire (orig d))

abbrev bridgePin (d : OTb b.loose I) (s : Cut (Ctrl b.loose.u ℝ)) :
    u.job.web (mark x (orig d) (Draft.atPaper s)) ≅ u.play (mark x d s) :=
  u.bridge (mark x (orig d) (Draft.atPaper s))

private lemma marker_match (d : OTb b.loose I) (s : Cut (Ctrl b.loose.u ℝ)) :
    (u.job.pm C.model.catalog (orig d) (Draft.atPaper s)).LIso (u.paperPin d s)
      ((openOn_empty C.R B (u.paperPanel s)).iso u.wash (orig d)) := by
  refine C.model.catalog.wash_weave (u.paper_open s)
    ((mark_safe x (orig d) (Draft.atPaper s)).slot C.model.catalog u.job.ok₀)
    (u.paper_slot s) u.job.pop u.clearWash (fun _ => .rUnit _)
    (fun _ => .weave _ (.rUnit _)) (orig d) ?_
  intro i p g
  dsimp only [Factor.Job.pop]
  rw [Wash.pop_hom_mat]
  exact ((WW.Weave.rUnit (u.word i)).uniform.act
    (fun a _ => a.coeff.act p (ArchSector.ofRep (g x)).gal)).symm

variable {d e : OTb b.loose I}

lemma paper_repr (h : u.Wide d) (s) : (u.paperPin d s).Represented := by
  let z := C.model.catalog.urn u.paperValid
  have f : z.Frame 0 := by
    have hm : u.paperValid.margin = 0 :=
      u.paperValid.ctrl.tab_short _ (fun _ => rfl)
    rw [← hm]
    exact C.model.frame u.paperValid
  have ht := Panel.toast_nil ((u.wide_orig h).wideWith.mono u.job.margin_nonneg)
  have ht := ht.flag x (Draft.atPaper s)
  have hs := Panel.safe_beacon x (Draft.atPaper s)
  exact (f.warm hs ht).repr hs

/-! ## Sharp lift after untwisting -/

abbrev spin (h : u.Wide d) : Rig (listen C.R b B) (u.play (wire d)) :=
  (u.cloth.tie (u.wide_orig h)).trans (u.bridgeWire d)

abbrev paperSign (h : u.Wide d) (s) := sign (u.paper_repr h s)

abbrev hardPin (h : u.Wide d) (s) :
    Tag ((Obj.change (step C.R b B)).obj (u.paperPin d s).rep)
      (u.play (mark x d s)) :=
  (u.paperSign h s).loose

lemma spin_bridge (h : u.Wide d) :
    (u.cloth.tie (u.wide_orig h)).LIso (u.spin h) (u.bridgeWire d) :=
  Rig.lIso_trans ..

private lemma pin_bridge (h : u.Wide d) (s)
    (k : (u.job.pm C.model.catalog (orig d) (Draft.atPaper s)).Represented) :
    (stamp k).test.LIso (u.hardPin h s).test (u.bridgePin d s) :=
  stamp_lIso _ (u.paper_repr h s) (u.marker_match ..)

structure HardRead (h : u.Wide d) (s : Cut (Ctrl b.loose.u ℝ)) : Prop where
  lift : (u.spin h).Lift (u.hardPin h s).test (u.play.hop (rd ..))
  detect : d.width x + u.margin x ≤ s.val →
    (u.spin h).LSM (u.hardPin h s).test (u.play.hop (rd ..))
  onto : u.Wide (d - (iarch x s).val) →
    (u.spin h).LSE (u.hardPin h s).test (u.play.hop (rd ..))

private lemma backward {S : Type*} [Category* S] {a b c d : S}
    {f : a ⟶ c} {g : b ⟶ d} {i : a ≅ b} {j : c ≅ d}
    (h : f ≫ j.hom = i.hom ≫ g) :
    g ≫ j.symm.hom = i.symm.hom ≫ f := by
  rw [← cancel_mono j.hom, Category.assoc, Category.assoc, h]
  simp

lemma hard_read (h : u.Wide d) {s : Cut (Ctrl b.loose.u ℝ)} (hs : Slate c s.val) :
    u.HardRead h s := by
  have p := (loom C).samples u.course (Draft.atPaper s) hs
  have w := u.wide_orig h
  have l := u.pin_bridge h s (p.repr w)
  have t := (u.spin_bridge h).symm
  have e := backward (u.bridge_hop (rd x (orig d) (Draft.atPaper s)))
  exact {
    lift := (p.pixel w).lift.of_conjugate t l.symm e
    detect := fun k => ((p.pixel w).lsm (by
      rw [u.margin_orig]
      unfold orig
      rw [Twist.width_reindex]
      exact k)).of_conjugate t l.symm e
    onto := fun k => ((p.pixel w).lse (u.wide_orig k)).of_conjugate t l.symm e }

private lemma rise_rev (g : d ≤ e) :
    u.play.hop (wi g) ≫ (u.bridgeWire e).symm.hom =
      (u.bridgeWire d).symm.hom ≫ u.job.web.hop (wi (show orig d ≤ orig e from g)) :=
  backward (u.bridge_hop _)

lemma spin_lsm (h : u.Wide d) (k : u.Wide e) (g : d ≤ e) :
    (u.spin h).LSM (u.spin k) (u.play.hop (wi g)) :=
  (u.cloth.rise _ _ g).of_conjugate (u.spin_bridge h).symm (u.spin_bridge k).symm
    (u.rise_rev g)

lemma spin_map (h : u.Wide d) (k : u.Wide e) (g : d ≤ e) :
    (u.spin h).ap (u.spin k) (u.cloth.canvas.map
      (homOfLE (show (⟨_, u.wide_orig h⟩ : u.job.Wides) ≤ ⟨_, u.wide_orig k⟩ from g))) =
      u.play.hop (wi g) :=
  Rig.ap_trans_sq (u.bridgeWire d).symm (u.bridgeWire e).symm
    (u.cloth.ap_map faithful
      (homOfLE (show (⟨_, u.wide_orig h⟩ : u.job.Wides) ≤ ⟨_, u.wide_orig k⟩ from g))) (u.rise_rev g)

lemma spin_pull (h : u.Wide d) (q : β → α) :
    ((u.spin h).push ((dawn C.R).pullSense b B q .rfl)).LIso
      ((u.pull q).spin (Draft.Wide.pull h q)) (.refl _) :=
  ((loom C).matches_pull u.course q (u.wide_orig h)).of_conjugate
    (((u.spin_bridge h).symm).push ((dawn C.R).pullSense b B q .rfl))
    (((u.pull q).spin_bridge (Draft.Wide.pull h q)).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

private lemma via_cover
    {K L : Type*} [Category* K] [Category* L] {p : K ⥤ L} {t : L ⥤ K}
    {a : BatchAdj p t}
    {M : Type*} [Category* M] {F : M ⥤ L}
    {x y : L} {v w : K}
    {X : Rig F x} {Y : Rig F y}
    {V : Rig F (p.obj v)} {W : Rig F (p.obj w)}
    {f : x ⟶ p.obj v} {g : y ⟶ p.obj w}
    {i : x ≅ y} {j : v ≅ w}
    (hf : Rig.Cover a X V f)
    (hi : X.LIso Y i) (hj : V.LIso W (p.mapIso j))
    (e : f ≫ p.map j.hom = i.hom ≫ g) :
    Rig.Cover a Y W g := by
  have c := hf.post (k := j.hom) hj.hom hj.inv j.inv_hom_id
  have k := c.pre hi.symm.lse
  rw [e] at k
  simpa using k

variable {y : I} {f : Fringe b.loose}
    {A N D} (w : f.Fan y A N D)

/-- The fan row after sensing (loose or sharp). -/
abbrev note :
    (u.pull f.drop).play (wire N) ⟶
      (SensorPi.pull f.drop).obj (u.play (wire D)) :=
  without_expected_type (u.pull f.drop).play.hop (wi w.ND)

lemma spin_cover (h : u.Wide A) :
    Rig.Cover (SensorPi.adj f.fiber)
      ((u.pull f.drop).spin (w.wideN h))
      ((u.spin (w.wideD h)).push ((dawn C.R).pullSense b B f.drop .rfl))
      (u.note w) := by
  let f' := f.reindex (c := b) id b.loose_lin
  let w' := w.relax (c := b) b.loose_lin
  have c := (loom C).splays u.course f' w' (u.wide_orig h)
  refine Rig.Cover.replace ?_ (Rig.lIso_refl _) (u.spin_pull (w.wideD h) f.drop).symm
  exact via_cover (j := u.bridgeWire D) c
    ((u.pull f.drop).spin_bridge (w.wideN h))
    ((u.pull f.drop).spin_bridge (Draft.Wide.pull (w.wideD h) f.drop))
    ((u.pull f.drop).bridge_hop (wi w'.ND))

end BSD.P5.Windfall.Bill
end

/-!
# From the sharp insertion canvas to a matrix on the twists

Extend the wide diagram and carry badges relating its sections to sensing.
The diagrams are reindexed so that both sharp and loose models use twists
controlled by the loose budget.
-/

@[expose] public noncomputable section

namespace BSD.P5.Windfall.Bill

open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat
open Restore ShelfSpot

variable {α β I : Type} [Finite I] [LinearOrder I]
  {C : Context} {P : Primary} {b : Budget α}
  {B : α → AxBlock ℝ I} {x : I} {c : α → ℝ}
  (u : Bill C P b B x c)

abbrev Wides := Subtype u.Wide

abbrev route : u.Wides ⥤ u.job.Wides :=
  (show Monotone (fun d : u.Wides => (⟨_, u.wide_orig d.2⟩ : u.job.Wides))
    from fun _ _ h => h).functor

abbrev mesh : u.Wides ⥤ Shed C.R b B :=
  u.route ⋙ u.cloth.canvas

lemma mesh_frame : IsProjectiveFrame u.margin u.margin FrameRule u.mesh :=
  IsProjectiveFrame.precomp_frameRule (GeoMap.reindex Pole Seam id b.loose_lin)
    ((loom C).frame u.course)
    (GeoMap.preservesApart_reindex ..) (PreservesSite.reindex Pole _ b.loose_lin)
    u.margin_orig.symm u.margin_orig.symm

def warp := (atlas _).matrix u.margin u.mesh

lemma warp_pmat : IsPMat (blankRays b I) u.warp :=
  u.mesh_frame.crSquares.isPMat_matrix _

lemma warp_frame : IsFrame u.margin u.margin FrameRule (RΓ u.warp) :=
  u.mesh_frame.matrix_isFrame _

@[no_expose] def warpIso : u.mesh ⋙ reps _ ≅ includePred u.Wide ⋙ Γ u.warp :=
  (u.mesh_frame.crSquares.extendible _).Γiso.symm

variable {d e : OTb b.loose I}

abbrev knot (h : u.Wide d) :
    Tag ((Γ u.warp).obj d) (u.play (wire d)) :=
  ⟨u.spin h, u.warpIso.app ⟨_, h⟩⟩

lemma knot_sees (h : u.Wide d) (k : u.Wide e) (g : d ≤ e) :
    (u.knot h).Sees (u.knot k) ((Γ u.warp).map (homOfLE g))
      (u.play.hop (wi g)) :=
  ⟨_, u.spin_map h k g, (Rig.ap_eq_iff ..).mpr
    (u.warpIso.hom.naturality (homOfLE (show (⟨_, h⟩ : u.Wides) ≤ ⟨_, k⟩ from g)))⟩

end BSD.P5.Windfall.Bill
end

/-!
# Loose-wire badge and compatibility with markers, rises, pullbacks, rows
-/

@[expose] public noncomputable section

namespace BSD.P5.Windfall.Bill

open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat
open Restore ShelfSpot

variable {α β I : Type} [Finite I] [LinearOrder I]
  {C : Context} {P : Primary} {b : Budget α}
  {B : α → AxBlock ℝ I} {x : I} {c : α → ℝ}
  (u : Bill C P b B x c)

open Short

variable {d e : OTb b.loose I}

private abbrev box := C.model.catalog.urn u.valid

lemma conc (h : u.Wide d) : Concentrated u.X d :=
  u.frameX.toInertia.inZero h

lemma wire_repr (h : u.Wide d) : (u.wireRig d).Represented :=
  u.box.wire_repr (u.conc h)

abbrev emblem (h : u.Wide d) := sign (u.wire_repr h)

abbrev cotton (h : u.Wide d) : LooseTag (u.Wire d) (u.play (wire d)) :=
  stamp (u.wire_repr h)

abbrev steam (_u : Bill C P b B x c) := Obj.change (step C.R b.loose B)

private lemma rising (g : d ≤ e) :
    rise C.R B u.word .nil g = (seats C.R B u.word).hop (wi g) :=
  rise_eq ..

lemma cotton_sees (h : u.Wide d) (k : u.Wide e) (g : d ≤ e) :
    (u.cotton h).Sees (u.cotton k) (u.steam.map ((Γ u.X).map (homOfLE g)))
      (u.play.hop (wi g)) :=
  stamp_sees (u.wire_repr h) (u.wire_repr k) ((u.box.wire_ap g).trans (u.rising g))

lemma cotton_lsm (h : u.Wide d) (k : u.Wide e) (g : d ≤ e) :
    (u.cotton h).test.LSM (u.cotton k).test (u.play.hop (wi g)) :=
  stamp_lsm (u.wire_repr h) (u.wire_repr k)
    (show (u.wireRig _).LSM _ ((seats ..).hop (wi g)) from by
      rw [← u.rising]
      exact u.box.wire_lsm (u.conc h) g)

abbrev redone (h : u.Wide d) (q : β → α) :=
  ((u.emblem h).redo q .rfl).loose

lemma cotton_pull (h : u.Wide d) (q : β → α) :
    (u.redone h q).Sees ((u.pull q).cotton (Draft.Wide.pull h q))
      (((u.pull q).steam.mapIso ((u.pullTxn q).app d)).hom) (𝟙 _) := by
  have a : (C.model.scan u.valid).FitsPull q .rfl (C.model.scan (u.pull q).valid) (u.pullTxn q) :=
    C.model.reindex_test u.valid q .rfl
  exact stamp_sees_reindex q .rfl (u.wire_repr h)
    ((u.pull q).wire_repr (Draft.Wide.pull h q)) (a.lands d)

/-! ### Marker -/

lemma pin_repr (h : u.Wide d) (s) : (u.pinRig d s).Represented := by
  have f : (C.model.catalog.urn u.blankValid).Frame 0 := u.frameBlank
  have hw : d.WideWith 0 := h.mono u.margin_nonneg
  exact (f.warm (Panel.safe_beacon x s) ((Panel.toast_nil hw).flag x s)).repr (Panel.safe_beacon x s)

abbrev soft (h : u.Wide d) (s) := stamp (u.pin_repr h s)

abbrev softPaper (h : u.Wide d) (s) :=
  ((u.paperSign h s).redo id b.linLe_loose.le).loose

lemma soft_sees (h : u.Wide d) (s) :
    (u.softPaper h s).Sees (u.soft h s)
      ((u.steam.mapIso (u.paper_pin d s)).hom) (𝟙 _) :=
  stamp_sees_reindex id b.linLe_loose.le (u.paper_repr h s) (u.pin_repr h s) (u.paper_pin_ap d s)

lemma coupon (h : u.Wide d) (s) :
    (u.cotton h).Sees (u.softPaper h s)
      (u.steam.map (u.post d s ≫ (u.paper_pin d s).inv))
      (without_expected_type u.play.hop (rd x d s)) :=
  ((stamp_sees (u.wire_repr h) (u.pin_repr h s) (u.post_seen d s)).comp
    ((u.soft_sees h s).inv (e := .refl _))).congr
      (u.steam.map_comp ..).symm (Category.comp_id _)

/-- Cf. the parallel bound `slate_poly` in Porch. -/
lemma ratio_bound {s : Cut (Ctrl b.loose.u ℝ)} (hs : Slate c s.val) :
    Poly b.loose.u (fun i => s.val i / Real.exp (c i)) := by
  refine (Poly.const _ hs.choose).of_le' fun i => ?_
  have p := Real.exp_pos (c i)
  rw [abs_of_nonneg (div_nonneg (s.2 i) p.le)]
  exact (div_le_iff₀ p).mpr (hs.choose_spec i)

variable {s : Cut (Ctrl b.loose.u ℝ)}

private lemma via_marker (d : OTb b.loose I) (hs : Slate c s.val) :
    (u.xSeat d s).LIso (u.pinRig d s) (.refl _) := by
  have h : (u.xSeat d s).LIso (u.blankSeat d s) ((u.arch_open s).iso u.clearWash d) :=
    .of_iso ((Γiso (u.exitIso s (ratio_bound hs))).app d) (u.ap_exit d s)
  simpa using! h.trans (Rig.lIso_trans _ ((u.arch_open s).iso u.clearWash d).symm)

lemma cotton_read (h : u.Wide d) (hs : Slate c s.val)
    (w : u.hc.mult 1 + u.margin x + d.width x ≤ s.val) :
    (u.cotton h).test.LSM (u.hardPin h s).releaseTag.test (u.play.hop (rd ..)) := by
  have fr : u.box.Frame u.margin := u.frameX
  have hc : 0 ≤ u.hc.mult 1 := fun _ => mul_nonneg zero_le_one (Real.exp_pos _).le
  have width : u.margin x + d.width x ≤ s.val :=
    (add_le_add (le_add_of_nonneg_left hc) le_rfl).trans w
  have m : (u.wireRig d).LSM (u.xSeat d s) ((seats ..).hop (rd ..)) :=
    fr.detect h width
  have k := m.replace (Rig.lIso_refl _) (u.via_marker d hs)
  exact (stamp_lsm (u.wire_repr h) (u.pin_repr h s) k).replace
    (Rig.lIso_refl _) ((u.soft_sees h s).lIso (e := .refl _)).symm

/-! ### Fan -/

omit [Finite I] [LinearOrder I] in
private lemma cover_step {R : Realization} [R.World]
    {δ : α → Type} [∀ i, Fintype (δ i)]
    {X : Seen R b B} {Z}
    {v : Rig (saw ..) ((Seen.reindex (Sigma.fst (β := δ))).obj X)}
    {w : Rig (saw ..) Z} {f}
    (h : Rig.Cover (Seen.adj δ) w v f)
    (hw : w.Represented) (hv : v.Represented) :
    Rig.Cover (x := (echo R b B).obj X) (SensorPi.adj δ)
      (stamp hw).test (stamp hv).test (without_expected_type (echo ..).map f) := by
  obtain ⟨g, hg, e⟩ := h.section_
  refine ⟨(dawn R).tint_lift hw hv h.lift, _, (dawn R).tint_lift hv hw hg, ?_⟩
  erw [← CategoryTheory.Functor.map_comp]
  exact ((horizon R).scrub_sum (g ≫ f)).symm.trans
    ((congrArg (echo R b B).map e).trans ((echo R b B).map_id _))

variable {y : I} {f : Fringe b.loose}
    {A N D} (w : f.Fan y A N D)

lemma cotton_row (h : u.Wide A) :
    ((u.pull f.drop).cotton (w.wideN h)).Sees (u.redone (w.wideD h) f.drop)
      ((u.pull f.drop).steam.map (u.row w)) (u.note w) :=
  (((u.pull f.drop).cotton_sees (w.wideN h) (Draft.Wide.pull (w.wideD h) f.drop) w.ND).comp
    ((u.cotton_pull (w.wideD h) f.drop).inv (e := .refl _))).congr
      ((u.pull f.drop).steam.map_comp ..).symm (Category.comp_id _)

lemma cotton_cover (h : u.Wide A) :
    Rig.Cover (SensorPi.adj f.fiber)
      ((u.pull f.drop).cotton (w.wideN h)).test
      ((u.cotton (w.wideD h)).pull f.drop).test
      (u.note w) := by
  have hg := ((u.cotton_pull (w.wideD h) f.drop).lIso (e := .refl _)).symm
  refine Rig.Cover.replace ?_ (Rig.lIso_refl _) hg
  have pulls : u.box.Pulls f.drop .rfl (u.pull f.drop).box :=
    C.model.catalog.urn_pulls ..
  have k := (pulls.cover w (u.conc h) (u.conc (w.wideD h))).replace
    (Rig.lIso_refl _) (pulls.sameWire _)
  have e : w.inward C.R B u.word .nil =
      (without_expected_type (seats C.R (B ∘ f.drop) (u.pull f.drop).word).hop (wi w.ND)) :=
    (u.pull f.drop).rising w.ND
  rw [e] at k
  exact cover_step k ((u.pull f.drop).wire_repr (w.wideN h))
    ((u.pull f.drop).wire_repr (Draft.Wide.pull (w.wideD h) f.drop))

end BSD.P5.Windfall.Bill
end

end OAI.NumberTheory.BirchSwinnertonDyer
