module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Crossings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Daybreak


namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section
namespace BSD.P4.Time
open _root_.CategoryTheory CategoryTheory Limits SharedCat Log BSD.Bound Filter P2 P3.Vol

section
variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜] {W : Ban 𝕜 P}
    {I J : Type} {A : Arch W I} {X : A.Virtual} {T : A.exact.Cat}
    (x : A.Snap X T)

include x in
private lemma snap_dim (i : I) :
    ((Ban.evalEnd W).obj (X.raw i)).dim = ((A.eval i).obj T).dim :=
  Ban.dim_iso ((Ban.evalEnd W).mapIso ((VP.eval i).mapIso x.iso))

private lemma snap_spot (i : I) {f g : X ⟶ X} (e : f.raw i = g.raw i) :
    (A.eval i).map (x.send x f) = (A.eval i).map (x.send x g) := by
  have h : (A.glance i).map (x.send x f) = (A.glance i).map (x.send x g) := by
    apply Proj.Hom.ext_matrix
    change (x.send x f).mat i = (x.send x g).mat i
    rw [x.send_mat,x.send_mat,e]
  exact congrArg (Ban.evalEnd W).map h

private lemma snap_joint (r : J → I) (f : J → (X ⟶ X))
    (g : (VP.reindex r).obj X ⟶ (VP.reindex r).obj X)
    (e : ∀ j, (f j).raw (r j) = g.raw j) :
    Weight (fun j => A.budget.u (r j)) (fun _ => 0)
      (fun j => (A.eval (r j)).map (x.send x (f j))) := by
  let p := A.pass_pull r
  let y := x.pull p
  have eq (j : J) : (A.eval (r j)).map (x.send x (f j)) =
      ((A.pull r).eval j).map (y.send y g) := by
    change ((A.pull r).eval j).map (p.e.map (x.send x (f j))) = _
    rw [x.pull_send]
    exact snap_spot y j (e j)
  simp_rw [eq]
  exact (A.pull r).weight_eval _

end

variable {C : Context} (W : WX C)

abbrev beams : W.vp ⥤ W.arch.Virtual :=
  (Glass.real C.R).pushVP W

abbrev rise : W.vp ⥤ W.arch.Cat :=
  (Glass.rat C.R).pushVP W ⋙ W.toArch

lemma rise_map {R : W.vp} (f : R ⟶ R) :
    (rise W).map f = let x := W.arch.snap ((beams W).obj R); x.send x ((beams W).map f) :=
  (Arch.Snap.snap_send ..).symm

lemma dawn : Dawn (rise W) where
  rank R i := le_of_eq ((snap_dim (W.arch.snap ((beams W).obj R)) i).symm.trans
    (C.R.rankA_proj (R.raw i)).symm)
  clear h _ _ r := by
    simp_rw [rise_map]
    constructor
    · exact fun e => snap_spot _ _ (congrArg (Raw.baseChange (Glass.real C.R).f).map (h.spot r e))
    obtain ⟨g,k⟩ := h.joint r Prod.fst Prod.snd
    let V := W.pull (Prod.fst : W.α × Zone → W.α) (W.b.comp Prod.fst)
    refine snap_joint _ Prod.fst _ ((beams V).map g) ?_
    exact fun j => congrArg (Raw.baseChange (Glass.real C.R).f).map (k j).symm

/-! ### Changes of scene -/

variable {W}
universe h
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
    [Preadditive P] [Preadditive Q] [Preadditive R]
    {X Y : Scene W P} {U V : Scene W Q}

abbrev run (W : WX C) (F : P ⥤ Q) [F.Additive] :
    Scene W P ⥤ Scene W Q := Sh.push (Obj.change F)

open _root_.CategoryTheory.Functor CategoryTheory.Functor in
private lemma wr {A B D : Type*} [Category* A] [Category* B] [Category* D]
    (K : Type*) [Category* K] {f : A ⥤ B} {g : B ⥤ D} {h : A ⥤ D} (e : h = f ⋙ g) :
    (whiskeringRight K _ _).obj h =
      (whiskeringRight K _ _).obj f ⋙ (whiskeringRight K _ _).obj g := by
  subst h
  rfl

lemma run_comp (W : WX C) (F : P ⥤ Q) (G : Q ⥤ R) [F.Additive] [G.Additive] :
    run W (F ⋙ G) = run W F ⋙ run W G :=
  wr _ (wr _ (Obj.change_comp ..))

variable {F : P ⥤ Q} [F.Additive]

abbrev Link (F : P ⥤ Q) [F.Additive] (X : Scene W P) (U : Scene W Q) :=
  (run W F).obj X ≅ U

def Match (F : P ⥤ Q) [F.Additive] (f : X ⟶ Y) (g : U ⟶ V) : Prop :=
  ∃ i : Link F X U, ∃ j : Link F Y V, (run W F).map f ≫ j.hom = i.hom ≫ g

open QSlot
variable (ps : List (Cut W.T))

lemma Link.matchπ (i : Link F X U) : Match F (π X ps) (π U ps) := by
  refine ⟨i,Sh.pushSlot _ X ps ≪≫ mapIso ps i, ?_⟩
  rw [Iso.trans_hom,Sh.pushSlot_hom_assoc]
  exact π_map _ _

lemma Match.post (G : Q ⥤ R) [G.Additive] {f : X ⟶ Y} {g : U ⟶ V} (h : Match F f g) :
    Match (F ⋙ G) f ((run W G).map g) := by
  obtain ⟨i,j,k⟩ := h
  unfold Match Link
  rw [run_comp]
  refine ⟨(run W G).mapIso i,(run W G).mapIso j, ?_⟩
  rw [Functor.comp_map,Functor.mapIso_hom,Functor.mapIso_hom,← Functor.map_comp,
    ← Functor.map_comp,k]

lemma Match.txn {f : X ⟶ Y} {g : U ⟶ V} (h : Match F f g) :
    ∃ D : Txn (Obj.change F) (.id _) X U, ∃ E, D.NatRel E f g :=
  let ⟨_,_,k⟩ := h
  ⟨_,_,Txn.natRel_viaPush k⟩

lemma Quality.Onto.run (F : P ⥤ Q) [F.Additive] {f : X ⟶ Y} (h : Onto f) :
    Onto ((Time.run W F).map f) := by
  filter_upwards [h] with d epi
  let u := (Obj.change F).map ((Γmap f).app d) ≫ ((Txn.push (Obj.change F) Y).app d).hom
  have : Epi u := by unfold u; infer_instance
  exact @epi_of_epi_fac _ _ _ _ _ _ _ u this ((Txn.natRel_push (Obj.change F) f d).symm)

lemma project (f : (run W F).obj X ⟶ V) (h : Quality.Onto f)
    (k : ∀ p ∈ ps, Killed V p) :
    ∃ a : (run W F).obj (QSlot X ps) ⟶ V, Quality.Onto a := by
  let g := (Sh.pushSlot (Obj.change F) X ps).hom ≫ down ps f k
  refine ⟨g, ?_⟩
  have eq : (run W F).map (π X ps) ≫ g = f := by
    dsimp only [g]
    rw [Sh.pushSlot_hom_assoc,π_down]
  filter_upwards [h] with d epi
  exact epi_of_epi_fac (by rw [← NatTrans.comp_app,← Γmap_comp,eq])

variable {t : W.Tray} {g : Glass C.R}

lemma onto (h : t.BlankG g) : Quality.Onto (t.πG g) :=
  h.regular.epi_high h.ambient.conc_high

abbrev Day (t : W.Tray) : Daylit W :=
  (run W W.toArch).obj (t.slotG (.rat _))

section
variable (h : t.BlankG (.rat _))
include h

lemma palette_day : Palette W (Day t) := (palette h).push _
lemma pm_day : IsPMat W.rays (Day t) := h.pm.change _

lemma project_day (k : ∀ p ∈ ps, Killed (Day t) p) :
    ∃ a : Day (⟨t.w,ps⟩ : W.Tray) ⟶ Day t, Quality.Onto a :=
  project ps _ ((onto h).run W.toArch) k

end

abbrev Rat (W : WX C) := (Glass.rat C.R).pushVP W

lemma ratMatch (t : W.Tray) :
    Match (Rat W) t.π (t.πG (.rat _)) :=
  Link.matchπ _ (eqToIso (W.XG_trans (.clear _) (Glass.rat _) t.w).symm)

lemma breaks (t : W.Tray) :
    Nonempty (Daybreak (rise W) t.slot (Day t)) :=
  let ⟨_,u,_⟩ := ((ratMatch t).post W.toArch).txn
  ⟨u⟩

lemma onto_one (pm : IsPMat W.rays X) {p} (k : Reg X p) :
    Quality.Onto (π X [p]) :=
  (regular_singleton.mpr k).epi_high pm.conc_high

namespace Crossing
variable (e : Crossing W) (w : W.α → Wrd W.I) (a : Marker W.b.u)

lemma markMatch : Match (rise W) (e.markG w (.clear _) a) (e.mark w a) :=
  let ⟨_,i,_⟩ := ratMatch (e.tray w)
  (Link.matchπ [a.atCut e.x] i).post W.toArch

variable {w}
lemma mark_onto (hw : W.Valid w) : Quality.Onto (e.markG w (.clear _) a) :=
  onto_one (e.blank hw).pm (e.blank_at hw a).head

lemma gleams_day (hw : W.Valid w) : Gleam W (e.atDay w a) e.x e.y :=
  (palette_day (e.blankG_at hw _ a)).gleam e (e.killed_atDay w a) (e.marked_atDay w a)

lemma overcasts (hw : W.Valid w) : Overcast (e.atDay w a) e.x e.y :=
  (breaks (e.trayAt w a)).some.overcast (dawn W) (e.blank hw).pm
    (e.blank_at hw a).pm (e.lamp hw a) (e.shoal hw) (e.mark_onto a hw) (e.gleams_day a hw)
end Crossing

lemma sunlight (h : t.BlankG (.rat _)) (light : W.b.Light) : Sunlit (Day t) := by
  have pal := palette_day h
  have pm := pm_day h
  refine pal.sunlit pm light ?_ ?_
  · rintro x ⟨a,k⟩
    have b := Bright.axis h.valid x a
    have c := (palette_day (b.blank.push _)).crt
    have m : Marked (Day (axis t.w x a)) x := ⟨a,day_killed List.mem_cons_self⟩
    have z := (breaks _).some.monochrome (dawn W) b.blank.pm b.crt c b.marked m b.flickers
    obtain ⟨_,epi⟩ := project_day [a.atCut x] h (by simpa using k)
    exact z.onto c pal.crt m ⟨a,k⟩ pm epi
  · rintro e k ⟨a,j⟩
    obtain ⟨_,epi⟩ := project_day [a.atCut e.x,e.cut] h (by simp [k,j])
    exact (e.overcasts a h.valid).onto (e.gleams_day a h.valid)
      (pal.gleam e k ⟨a,j⟩) pm epi

end BSD.P4.Time
end

namespace BSD.P4.Time
open Filter P2

public theorem buildSky {C : Context} {W : WX C} (light : W.b.Light) : ClearSky W where
  sunlit h := sunlight h light
  high e _ hw f := by
    have rep := (e.blank hw).pm.repr_high
    have add := W.rays.high_shift (e.pay f).val
    filter_upwards [rep,add.eventually rep,add.eventually (e.high_post hw)] with d hd hm hi
    obtain ⟨_,⟨r⟩⟩ := RepBy.exists_repBy hd
    obtain ⟨_,⟨s⟩⟩ := RepBy.exists_repBy hm
    refine hi.mono fun a p => ?_
    obtain ⟨D,E,k⟩ := (e.markMatch _ a).txn
    have sun := sunlight (e.blankG_at hw _ a) light
    exact Daybreak.sounding D E k (dawn W) sun
      (sun.watches e (e.killed_atDay _ a) (e.marked_atDay _ a))
      (e.lamp hw a) (e.shoal hw) f r s p

end BSD.P4.Time

end OAI.NumberTheory.BirchSwinnertonDyer
