module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.HodgeWick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Flare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Vent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Layout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.See
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ActivateImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.BeadHdr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.BeadRead
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PlayRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot.KnotPort


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory SharedCat P2 Log Rect
open P3.Raw (Sheet)

variable {C : Context} (B : Bead C)
local notation "D₀" => Backdrop.nominal C

@[expose] public section

/-! ## Beneath a step -/

abbrev slab : Slab := ⟨B.lo,B.hi⟩
abbrev scene : Scene := P3.Stars.Aster.single B.x

lemma here : Here C B.scene.face := by
  simp [Here,scene,P3.Stars.Aster.single]

abbrev foyer (n) := (D₀).legging_zero n B.scene B.slab
abbrev airlock (Y) := (D₀).legging Y B.scene B.slab B.hi 0

lemma foyer_valid (n) : (B.foyer n).Valid :=
  (D₀).legging_zero_valid n B.here B.slab

lemma airlock_valid (Y) : (B.airlock Y).Valid :=
  (D₀).legging_valid Y B.here B.slab B.hi 0

lemma slab_support : (D₀).foot B.scene.face = {B.x.val} := by
  simp [scene,P3.Stars.Aster.single]

lemma cuts_slab (n) :
    (Rect.Packet.step B.scene B.slab).cuts n = {B.cut n} := by
  rw [Rect.Packet.step_cuts, uniformCuts_single, Multiset.cons_zero]
  congr 1
  apply Subtype.ext
  change n • LegTwist.oneLeg B.x.val B.slab.leg = LegTwist.oneLeg B.x.val (n • B.leg)
  rw [← map_nsmul, Slab.leg, B.slab.bottom_eq B.lt.le]
  rfl

lemma foyer_cell (n) : (B.foyer n).cell = (B.dressS n).cell := by
  rw [Backdrop.pocket_cell, Rect.Packet.pole_zero, add_zero, cuts_slab]
  simp only [dressS,dress_cell,cell,map_zero,add_zero]
  rfl

lemma airlock_cell (Y) :
    (B.airlock Y).cell = (B.dressD Y Y.height).cell := by
  unfold airlock Backdrop.legging Backdrop.cuff
  rw [Backdrop.pocket_cell, Rect.Packet.pole_zero, add_zero, cuts_slab]
  simp only [dressD,dress_cell,cell,map_zero,add_zero]
  rfl

lemma lamp_refines (n) : (Sheet.base C).lampDress.cell.Refines (B.dressS n).cell := by
  rw [← B.foyer_cell]
  exact Backdrop.nominal_refines_legging_zero ..

/-- Scalar lamp restriction. -/
abbrev welcome (n) : (Sheet.base C).lamp ⟶ B.S n :=
  (Sheet.base C).lampDress.res (B.dressS n)

abbrev enter (Y) : B.D Y Y.height ⟶ (B.airlock Y).raw :=
  (B.dressD Y Y.height).res _

/-- The step projection on the bead leg. -/
abbrev stage (Y) : (B.D Y Y.height).rational ⟶ (D₀).step Y B.scene B.slab :=
  (B.enter Y).rational ≫ (D₀).stepMap Y B.scene B.slab B.hi 0

end

/-! ## Finite realization -/

/-- Change of dresses on box sections by res. -/
public lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.SeesG.send_id_res
    {W : WX C} {g : Glass C.R} {x : W.Box} {u : W.α} {a b : Dress C}
    (s : x.SeesG g u a) (t : x.SeesG g u b) :
    s.send t (𝟙 _) = g.push.map (a.res b) := by
  rw [← s.send_resG t (.refl x)]
  rw [WX.Box.SendsG.hom_id]

section
variable (W : WX C) (b : W.b.Bounded)
  (u : W.α) (x : W.I) (r : Spec)
  (Y : Primary) (p : Nat.Primes)
local notation "A" => W.beadAt x r u
local notation "n" => Y.height
local notation "w" => plus Y r.hi
local notation "box" => fun z => W.beadBox b.light x r z n
local notation "h" => W.beadWard x r n b
local notation "G" => Glass.towerPlus C.R p

private lemma sight (z) :
    ((box) z).SeesG G u ((A).dress z n) :=
  (W.beadBox_captures b.light x r z n (W.loose_bounded G b)).sees u

local notation "sa" => sight W b u x r Y p 1
local notation "ta" => sight W b u x r Y p w

open scoped ObjLinear

private abbrev vector (v : Y.dR p) :
    ((box) 1).secG G ⟶ ((box) w).secG G :=
  (Γmap (((h).jet Y p).col v)).app (LegTwist.base W.ref)

private lemma sent_vector (v : Y.dR p) :
    ((A).jetD Y p n).col v = (sa).send (ta) (vector W b x r Y p v) := by
  rw [← W.read_bead b]
  have cal (z) :=
    (W.beadBox_calibrated b.light x r z n W.loose_rat).more (Glass.ratTowerPlus C.R p)
  have e := (cal 1).rel (cal w) u (RepBy.rel_send _ _ (vector W b x r Y p v))
  exact (Category.comp_id _).symm.trans (e.trans (Category.id_comp _))

private lemma see_foyer :
    ((box) 1).SeesG G u ((A).foyer n) where
  blank := (sa).blank
  valid := (A).foyer_valid _
  subset := by
    rw [Backdrop.legging_zero_support,slab_support]
    exact (sa).subset
  addr := by rw [foyer_cell]; exact (sa).addr

private lemma see_airlock :
    ((box) w).SeesG G u ((A).airlock Y) where
  blank := (ta).blank
  valid := (A).airlock_valid _
  subset := by
    rw [Backdrop.legging_support,slab_support]
    exact (ta).subset
  addr := by rw [airlock_cell]; exact (ta).addr

local notation "sf" => see_foyer W b u x r Y p
local notation "tf" => see_airlock W b u x r Y p

private lemma see_square {g : Glass C.R} {i : W.α} {a b' : W.Box}
    {S T S' T' : Dress C} (s : a.SeesG g i S) (t : b'.SeesG g i T)
    (s' : a.SeesG g i S') (t' : b'.SeesG g i T') (f : a.secG g ⟶ b'.secG g) :
    s.send t f ≫ g.push.map (T.res T') = g.push.map (S.res S') ≫ s'.send t' f := by
  rw [← t.send_id_res t',← s.send_id_res s',← WX.Box.SeesG.send_comp,
    ← WX.Box.SeesG.send_comp,Category.comp_id,Category.id_comp]

private abbrev inner (v : Y.dR p) :
    ((A).foyer n).raw.finite p ⟶ ((A).airlock Y).raw.finite p :=
  (sf).send (tf) (vector W b x r Y p v)

private lemma through_gate (v : Y.dR p) :
    ((A).jetD Y p n).col v ≫ ((A).enter Y).finite p =
      (((A).dressS n).res ((A).foyer n)).finite p ≫ inner W b u x r Y p v := by
  rw [sent_vector W b]
  exact see_square W (sa) (ta) (sf) (tf) _

private lemma foyer_res (m) :
    (B.welcome m).finite p ≫ ((B.dressS m).res (B.foyer m)).finite p =
      ((Sheet.base C).lampDress.res (B.foyer m)).finite p :=
  ((rho C p).map_comp ..).symm.trans (congrArg (rho C p).map
    ((Sheet.base C).valid_lampDress.res_comp (B.valid _ m) (B.foyer_valid _)
      (B.lamp_refines _) (by rw [B.foyer_cell]; exact .refl _)))

include b in
private lemma stage_window [Subsingleton W.α] (P : Pool C)
    (fresh : (A).x.val ∉ P.active) (v : Y.dR p) :
    ((A).welcome n).finite p ≫ ((A).jetD Y p n).col v ≫ ((A).stage Y).toFinite p =
      (Sheet.flame C).hom.finite p ≫ (P.jetJ Y p).col (Y.tan p v) ≫
        (ignite P Y (A).x (A).slab).toFinite p := by
  have e :
    ((A).stage Y).toFinite p =
      ((A).enter Y).finite p ≫ ((D₀).stepMap Y (A).scene (A).slab r.hi 0).toFinite p :=
    (Raw.baseChange (C.R.af p)).map_comp ..
  rw [e, ← Category.assoc (((A).jetD Y p n).col v), through_gate W b,
    Category.assoc, ← Category.assoc, foyer_res]
  exact ignite_jet P Y (A).x.prop fresh (A).slab le_rfl p v
    (u := u) rfl h (sf) (tf)

end

/-- Calculation of the projection on a finite jet column. -/
private lemma stage_jet (Y : Primary) (P : Pool C)
    (fresh : B.x.val ∉ P.active) (p : Nat.Primes) (v : Y.dR p) :
    (B.welcome Y.height).finite p ≫ (B.jetD Y p Y.height).col v ≫ (B.stage Y).toFinite p =
      (Sheet.flame C).hom.finite p ≫ (P.jetJ Y p).col (Y.tan p v) ≫
        (ignite P Y B.x B.slab).toFinite p := by
  let W := (hub C).spot B.x
  have : Subsingleton W.α := inferInstanceAs (Subsingleton Unit)
  exact stage_window W W.b.bounded_finite () () B.toSpec Y p P fresh v

end BSD.P4.Bead

namespace BSD.P4.Bead
open _root_.CategoryTheory CategoryTheory Log Rect
open P3.Raw (Sheet)

variable {C : Context} (B : Bead C)
local notation "U" => Raw.unit C.R.A

/-! ## Rational identification -/

private abbrev current (n) : U ⟶ B.S n :=
  (Sheet.flame C).inv ≫ B.welcome n

private lemma current_over (n) (g : Glass C.R) :
    (g.push.map (B.current n)).over (g.live B.support) := by
  have w : (B.welcome n).over (C.R.palette.live B.support) := by
    have s := (Sheet.base C).valid_lampDress.res_over (B.valid 1 n) (B.lamp_refines _)
    have e : (Sheet.base C).lampDress.support = ∅ := P2.Box.live_base
    rw [e,Set.empty_union,dress_support,Context.inBlock,C.model.spread_singleton] at s
    exact s
  intro i j
  exact g.mem_live _ _ (((Sheet.flame_inv_over C _).comp w) i j)

variable (P : Pool C) (V : Primary)

private abbrev key := P.hdr (B.native V V.height)

/-- Send pool vectors to bead leg vectors. -/
private abbrev usher : (P.D V).rational ⟶ (B.D V V.height).rational :=
  (B.key P V).plug (B.current V.height).rational

variable (fresh : B.x.val ∉ P.active)
include fresh

private lemma room : Disjoint B.support P.supp := by
  rw [support, ← C.model.spread_singleton]
  exact C.model.spread_disjoint
    (Set.singleton_subset_iff.mpr B.x.prop) P.active_subset
    (Set.disjoint_singleton_left.mpr fresh)

private lemma usher_jet (p : Nat.Primes) (v : V.dR p) :
    (P.jetD V p).col v ≫ (B.usher P V).toFinite p =
      (B.current V.height).finite p ≫ (B.jetD V p V.height).col v := by
  have d := B.room P fresh
  have a : (B.usher P V).toFinite p =
      ((B.key P V).push _).plug ((B.current V.height).finite p) :=
    Knot.push_plug _ _ _
  have t : (Knot.waist _ _).map ((B.key P V).push (C.R.af p)) (𝟙 _) ((P.jetD V p).col v) =
      (B.jetD V p V.height).col v :=
    (B.hdrLaw P V d V.height).write p v _ (fun u => (B.jetD V p V.height).col_row v u)
  rw [a,← t]
  have hp : (P.D V).rational.over (C.R.paletteAQ.live P.supp) :=
    fun i j => C.R.aAQ_mem_aqSupport.mpr (P.overD V i j)
  exact (Pool.simple_unit_finite C p).col_plug
    ((C.R.paletteFPlus p).live.crossUnion d) (hp.toFinitePlus p)
    (B.current_over V.height (.towerPlus _ p)) ((P.jetD_over V p).col v)

/-- Hence the usher followed by the stage computes activation.
Check on jet columns in any one finite realization. -/
private lemma usher_stage :
    B.usher P V ≫ B.stage V =
      (P.projJ V).rational ≫ ignite P V B.x B.slab := by
  let p : Nat.Primes := default
  have := Raw.faithful_baseChange _ (C.R.af_injective p)
  apply (Raw.baseChange (C.R.af p)).map_injective
  rw [Functor.map_comp,Functor.map_comp _ (P.projJ V).rational]
  change (B.usher P V).toFinite p ≫ _ =
    (P.projJ V).finite p ≫ _
  refine (P.jetD V p).col_ext fun v => ?_
  have e : (B.current V.height).finite p =
      (Sheet.flame C).inv.finite p ≫ (B.welcome V.height).finite p :=
    (rho C p).map_comp ..
  have c : (Sheet.flame C).inv.finite p ≫ (Sheet.flame C).hom.finite p = 𝟙 _ :=
    ((rho C p).mapIso _).inv_hom_id
  rw [← Category.assoc,usher_jet B P V fresh,e,Category.assoc,Category.assoc,
    stage_jet B V P fresh,← Category.assoc,c,Category.id_comp,
    ← Category.assoc ((P.jetD ..).col v), P.jetD_projJ]

/-! ## Real realization -/

open scoped _root_.Matrix

private lemma usher_real (z : V.obj.ι → ℤ) (hz : V.obj.conj *ᵥ z = z) :
    P.cCol V (fun i => z i) ≫ (B.usher P V).toReal =
      (B.current V.height).real ≫ (Bell.chord ⟨B,V.height⟩ V z) := by
  have d := B.room P fresh
  have a : (B.usher P V).toReal =
      (P.door ⟨B,V.height⟩ V).plug (B.current V.height).real :=
    Knot.push_plug _ _ _
  refine (congrArg _ a).trans ?_
  refine Eq.trans ?_ (congrArg ((B.current V.height).real ≫ ·)
    (P.door_chord ⟨B,V.height⟩ d V z hz))
  exact ((Knot.simple_unit.push _).push _).col_plug
    (K := P.door ⟨B,V.height⟩ V) (C.R.paletteReal.live.crossUnion d)
    (fun i j => C.R.aAQ_mem_aqSupport.mpr (P.overD V i j))
    (i := (B.current V.height).real)
    (B.current_over V.height (.real _)) (P.cCol_over V _)

omit fresh in
private lemma current_real (n) :
    (Sheet.flame C).hom.real ≫ (B.current n).real = (B.welcome n).real := by
  let F := Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange C.R.W.archAQ
  exact (F.map_comp ..).symm.trans (congrArg F.map ((Sheet.flame C).hom_inv_id_assoc _))

private lemma welcome_chord (z : V.obj.ι → ℤ) (hz : V.obj.conj *ᵥ z = z) :
    (Sheet.flame C).hom.real ≫ P.cCol V (fun i => z i) ≫ (B.usher P V).toReal =
      (B.welcome V.height).real ≫ Bell.chord ⟨B,V.height⟩ V z := by
  rw [usher_real B P V fresh _ hz,← Category.assoc,current_real]

private lemma stage_real :
    (B.usher P V).toReal ≫ (B.stage V).toReal =
      (P.projJ V).real ≫ (ignite P V B.x B.slab).toReal :=
  let F := Raw.baseChange C.R.W.archAQ
  (F.map_comp ..).symm.trans
    ((congrArg F.map (B.usher_stage P V fresh)).trans (F.map_comp ..))

/-- The leg value with Betti coordinates the marking vector times
scalar restriction exists; its step projection is the activation
of `wickCol`. -/
public theorem stage_wickCol {Y} (m : Marking Y) :
    ∃ f : (Sheet.base C).lamp.real ⟶ (B.D m.E m.E.height).real,
      (∀ i, f ≫ B.psi m.E i m.E.height = m.lift i • (B.welcome m.E.height).real) ∧
      f ≫ (B.stage m.E).toReal =
        P.wickCol m ≫ (P.mapJ m.ι).real ≫ (ignite P m.E B.x B.slab).toReal := by
  refine ⟨(Sheet.flame C).hom.real ≫ P.cCol m.E (fun i => m.lift i) ≫
    (B.usher P m.E).toReal, ?_, ?_⟩
  · intro i
    have v : (Bell.chord ⟨B,m.E.height⟩ m.E m.lift) ≫ B.psi m.E i m.E.height =
        m.lift i • 𝟙 _ :=
      Bell.chord_row ..
    rw [welcome_chord B P _ fresh _ m.conj_lift,Category.assoc,v,
      Preadditive.comp_zsmul,Category.comp_id]
  · rw [Category.assoc,Category.assoc,stage_real B P _ fresh,P.wickCol_mapJ_assoc]
    rfl

end BSD.P4.Bead

end OAI.NumberTheory.BirchSwinnertonDyer
