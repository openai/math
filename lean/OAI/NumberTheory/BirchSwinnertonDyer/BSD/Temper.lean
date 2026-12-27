module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Roc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Reduction
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.MapIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Marks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Fixture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Move
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.EvalJ

/-!
# Getting the ready estimates for reduction

From a dictionary of estimates on the arithmetic vertical output,
via evaluation to lattice-depth, we get a ready input and can apply
the reduction theorem. Then on any such reduction attach coordinates:
a tune, identifying the lamp and its powers as seeds. We get the
reduced marking cycles (`Pack.key`) as arrows in seeds too.

For the global ascent argument (see `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wake.Cross`),
we exhibit the homotopy equivalence after rational realization, carrying
the marks (`Pack.fly`).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Graph

open CategoryTheory Limits

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]

/-! ## Testing marks -/

open _root_.HomologicalComplex HomologicalComplex

local notation "cx(" F "," K ")" => Functor.obj (Functor.mapHomologicalComplex F _) K

section
variable {K : CochainComplex D ℤ} {U : D} {m : U ⟶ K.X 1}
  (c : m ≫ K.d 1 2 = 0)
  (F : D ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

include c in
omit [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
lemma dies_image :
    F.map m ≫ cx(F, K).d 1 2 = 0 :=
  ((F.map_comp ..).symm.trans (congrArg F.map c)).trans (F.map_zero ..)

lemma classOf_image :
    F.map (K.classOf 1 m c) ≫ (K.mapHomologyIso F 1).inv =
      CochainComplex.classOf cx(F, K) 1 _ (dies_image c F) := by
  rw [CochainComplex.classOf, CochainComplex.classOf, F.map_comp, Category.assoc,
    mapHomologyIso_inv_π, ← Category.assoc]
  congr 1
  rw [← cancel_mono (iCycles _ _), liftCycles_i, Category.assoc,
    mapCyclesIso_inv_iCycles, ← F.map_comp, liftCycles_i]

/-- Good marks in the target, tested on images of homology data. -/
lemma goodMarks_image (hz : K.d 0 1 = 0) :
    GoodMarks cx(F, K) (F.map m) ↔ IsIso (F.map (K.classOf 1 m c)) ∧
      ∀ n : ℤ, 1 < n → IsZero (F.obj (K.homology n)) := by
  have hz : cx(F, K).d 0 1 = 0 := (congrArg F.map hz).trans (F.map_zero ..)
  rw [goodMarks_iff _ _ (dies_image c F) hz]
  apply and_congr
  · rw [← isIso_comp_right_iff _ (K.mapHomologyIso F 1).inv, classOf_image]
    rfl
  · exact forall_congr' fun n => forall_congr' fun _ => by
      rw [exactAt_iff_isZero_homology]
      let e := K.mapHomologyIso F n
      exact ⟨fun h => h.of_iso e.symm, fun h => h.of_iso e⟩

end

end BSD.P4.Graph

namespace BSD.Depth.IEmbed

open P4.Rec

variable {P : Probe.{0}} [P.Saturated]
  {C D : Type*} [Category* C] [Preadditive C] [RankCat C] [IntegralCat C]
  [Category* D] [Preadditive D] [RankCat D] [IntegralCat D]
  {T : TameSys C} {S : TameSys D}
  [T.Law] [T.RankComplete] [S.Law] [S.RankComplete]
  {F : C ⥤ D} [F.Additive] (p : IEmbed T S F) {r : Regime}
  {I : Type} {u : I → ℝ}

lemma chargeAt {X Y : I → RCat T r} {f : ∀ i, X i ⟶ Y i} {a : ℝ}
    (h : ChargeAt u a f) : ChargeAt u a (fun i => (p.functor r).map (f i)) :=
  let ⟨_,e,g⟩ := h
  ⟨_,e,p.srwt g⟩

lemma easySlots {X : Slots (RCat T r)} (h : EasySlots X) :
    EasySlots (X.image (p.functor r)) :=
  ⟨⟨p.chargeAt h.sum.fst, p.chargeAt h.sum.snd, p.chargeAt h.sum.inl, p.chargeAt h.sum.inr⟩⟩

lemma whole {x y : RCat T r} {f : x ⟶ y} (h : Whole f) :
    Whole ((p.functor r).map f) where
  source i := p.intObj (h.source i)
  target i := p.intObj (h.target i)
  integral i j := (p.intMap_iff (h.source j) (h.target i)).mpr (h.integral i j)

lemma intFrame {x y z : RCat T r} {s : SumFrame x y z} (h : IntFrame s) :
    IntFrame (s.image (p.functor r)) :=
  .mk' (p.whole h.wfst) (p.whole h.wsnd) (p.whole h.winl) (p.whole h.winr)

lemma intSlots {X : Slots (RCat T r)} (h : IntSlots X) :
    IntSlots (X.image (p.functor r)) :=
  ⟨fun i => p.intFrame (h.sum i)⟩

lemma rowFrame {x y z : RCat T r} {s : SumFrame x y z} (h : RowFrame s) :
    RowFrame (s.image (p.functor r)) :=
  ⟨h.fst.map F, h.snd.map F, h.inl.map F, h.inr.map F⟩

lemma light {X : ℤ → RCat T r} (h : Light X) :
    Light (fun i => (p.functor r).obj (X i)) :=
  h.map F.obj (fun _ _ => by unfold mass; rw [← F.map_id, p.rk_eq])

end BSD.Depth.IEmbed

namespace BSD.P4.Graph

open Depth P3.Vol Rec

variable {P : Probe.{0}} [P.Saturated]

local notation "fog" => SCat.forget (Lat.tameSys P) Regime.H

lemma mass_eq_load : mass = load (P := P) := by
  funext x
  rw [mass, load, ← Lat.rank_id]
  rfl

lemma breezy_of {X : Lane P} (h : Easy (fun i => (fog).obj (X i)))
    (s : ∀ i, Sunny ((fog).obj (X i)))
    (w : Light (fun i => (fog).obj (X i))) : Breezy X := by
  rw [Light, mass_eq_load] at w
  exact ⟨h,w,s⟩

lemma clean_of {x y z : Strong P} {s : SumFrame x y z} (h : RowFrame (s.image fog)) :
    Clean s :=
  ⟨h.fst,h.snd,h.inl,h.inr⟩

namespace Roc

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C] [IntegralCat C]
  {T : TameSys C} [T.Law] [T.RankComplete] [T.integral.RankComplete]
  {F : C ⥤ Lat P} [F.Additive] {R : Stack (RCat T .H)} {q : Reactor R} {L : Loft q}
  {ι : Type} [Fintype ι] {W : SCat T .H}
  (a : Roc ι W L) (p : IEmbed T (Lat.tameSys P) F)

/-- Arithmetic pre-flight complex in lattice depth. -/
abbrev glider := a.pre (p.strong .H)

local notation "we" => p.functor Regime.H
local notation "st" => p.strong Regime.H

lemma fb : (a.glider p).fb = L.legs.image we := rfl

lemma fx : (a.glider p).fx = L.slot.image we := rfl

lemma fd (i) : (a.glider p).fd i = (we).map (L.vert.d i) := rfl

lemma glider_dev : ChargedLo 1 (fun i => (a.glider p).fd i - (a.glider p).fx.d0 i) := by
  apply (p.chargeAt a.cost.dev).congr
  intro i
  rw [Functor.map_sub, Slots.map_d0]
  rfl

lemma glider_port (i) :
    Whole (((a.glider p).fb.seat i).inl ≫ (a.glider p).fd i ≫
      ((a.glider p).fb.seat (i+1)).fst) := by
  rw [fb, fd, ← Layers.image_seat, ← Layers.image_seat]
  have h := p.whole (a.cost.port i)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

lemma ready (d : Light L.P.lane) (r : Light (R.slot L.start).lane) :
    (a.glider p).Ready where
  deep _ h := (st).map_isZero (a.lowD h)
  low _ h := (st).map_isZero (a.stack.neg _ h)
  firm := (firmSlots_iff _).mpr (p.intSlots a.cost.P.int)
  port := breezy_of (p.easySlots a.cost.P.easy).lane a.cost.sunnyP.lane (p.light d)
  seed := breezy_of (p.easySlots (a.cost.reactor.slot _)).lane
    (a.cost.reactor.sunny _).lane (p.light r)
  warm := a.cost.sunny.lane
  legs i := clean_of (p.rowFrame (a.cost.row i))
  dev := (a.glider p).rate_dev (p.easySlots a.cost.slot.easy) (a.glider_dev p)
  int i := (a.glider p).drift_int (p.intSlots a.cost.P.int) _ (a.glider_port p i)

end Roc

@[instance_reducible]
def Seed.rootBin (x y z : Seed P) (s : SumFrame x.under y.under z.under) :
    BinSum x y where
  pt := z
  fst := s.fst
  snd := s.snd
  inl := s.inl
  inr := s.inr
  inl_fst := s.inl_fst
  inl_snd := s.inl_snd
  inr_fst := s.inr_fst
  inr_snd := s.inr_snd
  total := s.total

namespace Roc

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C] [IntegralCat C]
  {T : TameSys C} [T.Law] [T.RankComplete] [T.integral.RankComplete] [T.AllObj] [T.AllMap]
  {F : C ⥤ Lat P} [F.Additive] {S : Stack C}

local notation "rack" => S.image (RCat.core T Regime.H)

variable {q : Reactor (S.image (RCat.core T .H))} {L : Loft q} {ι : Type} [Fintype ι] {W : SCat T .H}
  (a : Roc ι W L) (p : IEmbed T (Lat.tameSys P) F)

abbrev resi := a.low.image (p.strong .H)

abbrev seedLane (i : ℤ) : Seed P :=
  ⟨F.obj ((S.slot L.start).lane i), ((a.resi p).lane i).iseq⟩

abbrev seedTerm (i : ℤ) : Seed P :=
  ⟨F.obj ((S.slot L.start).term i), ((a.resi p).term i).iseq⟩

@[instance_reducible]
def seeds : Slots (Seed P) where
  lane := a.seedLane p
  sum i := Seed.rootBin _ _ (a.seedTerm p i) ((a.resi p).sum i).fixed

lemma seeds_spec : Seed.raised (a.seeds p) = a.resi p := rfl

/-- Reduction of the glider. -/
abbrev Pack := Reduction (R := a.seeds p) (a.glider p)

end Roc
end BSD.P4.Graph

/-! ## Global ascent -/

namespace BSD.P4.Graph

open Depth P3.Vol P3.Paired Rec

variable {P : Probe.{0}} [P.Saturated]

abbrev rational (P : Probe.{0}) [P.Saturated] :=
  Seed.forget P ⋙ Lat.toQFunctor P

namespace Reduction

variable {R : Slots (Seed P)} {a : Pre (Seed.raised R)} {sl : Sleeve R} (k : Reduction a sl)

/-- Complex on the root objects. -/
abbrev root := k.after.complex' k.N.sum

lemma plant_d (i) : (Seed.plant P).map (k.root.d i (i+1)) =
    (k.flight.red a.x).d (Seed.raised k.N).sum i := by
  rw [k.after.complex'_d k.N.sum]
  exact Seed.plant_root_d ..

abbrev K := ((rational P).mapHomologicalComplex _).obj k.root

end Reduction

/-! ## Extended rational realization -/

variable {B : Type*} [Category* B] [Abelian B]
  (I : Ind (QForm P) ⥤ B) [I.Additive]

abbrev incline := Ind.yoneda ⋙ I
abbrev thin := Lat.tameJ P .H ⋙ Lat.evalJ P ⋙ I
abbrev tunnel := SCat.forget (Lat.tameSys P) .H ⋙ thin I

def toJSource (P : Probe.{0}) [P.Saturated] :=
  Seed.plant P ⋙ SCat.forget (Lat.tameSys P) .H ⋙ Lat.tameJ P .H

def seedEval (P : Probe.{0}) [P.Saturated] :
    toJSource P ⋙ Lat.evalJ P ≅ rational P ⋙ Ind.yoneda :=
  NatIso.ofComponents (fun x => Lat.evalJCoreIso x.out)
    (fun f => Lat.evalJ_core ((toJSource P).map f))

def seedTunnel : Seed.plant P ⋙ tunnel I ≅ rational P ⋙ incline I :=
  Functor.isoWhiskerRight (seedEval P) I

namespace Reduction

variable {R : Slots (Seed P)} {a : Pre (Seed.raised R)} {sl : Sleeve R} (k : Reduction a sl)

abbrev tailD := (k.flight.red a.x).d (Seed.raised k.N).sum

lemma tail_sq : Square k.tailD :=
  (k.flight.isDiff _ k.S.sum (Seed.raised k.N).sum a.isDiff k.fit).d_sq _

def tailIso (i : ℤ) : (tunnel I).obj ((Seed.raised k.N).term i) ≅
    (incline I).obj (k.K.X i) :=
  (seedTunnel I).app (k.N.term i)

omit [Abelian B] [I.Additive] in
lemma tail_comm (i : ℤ) :
    (tunnel I).map (k.tailD i) ≫ (k.tailIso I (i+1)).hom =
      (k.tailIso I i).hom ≫ (incline I).map (k.K.d i (i+1)) := by
  have e : k.tailD i = (Seed.plant P).map (k.root.d i (i+1)) := (k.plant_d _).symm
  rw [e]
  exact (seedTunnel I).hom.naturality (k.root.d i (i+1))

end Reduction

namespace Roc

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C] [IntegralCat C]
  {T : TameSys C} [T.Law] [T.RankComplete] [T.integral.RankComplete]
  {F : C ⥤ Lat P} [F.Additive] {R : Stack (RCat T .H)} {q : Reactor R}
  {ι : Type} [Fintype ι] {W : SCat T .H}
  (L : Loft q) (p : IEmbed T (Lat.tameSys P) F)

/-- The extended evaluation (weak version). -/
abbrev air := p.functor .H ⋙ thin I

/-- The extended evaluation (strong version). -/
abbrev gas := p.strong .H ⋙ tunnel I

/-- Realized vertical complex before augmentation. -/
abbrev altitude : CochainComplex B ℤ :=
  ((air I p).mapHomologicalComplex _).obj
    (CochainComplex.of _ _ L.vert.sq)

omit [T.integral.RankComplete] in
lemma altitude_d (i : ℤ) :
    (altitude I L p).d i (i+1) = (air I p).map (L.vert.d i) :=
  congrArg (air I p).map (CochainComplex.of_d _ _ i)

variable {L} (a : Roc ι W L)

/-- Realized marking columns. -/
abbrev ray (j : ι) :
    (gas I p).obj W ⟶ (altitude I L p).X 1 :=
  (air I p).map (a.mark j)

lemma ray_cycle (j) : a.ray I p j ≫ (altitude I L p).d 1 (1+1) = 0 := by
  erw [ray, altitude_d, ← Functor.map_comp, a.cycle, Functor.map_zero]

end Roc

end BSD.P4.Graph

/-! ## In Λ-coordinates -/

namespace BSD.P4.Graph

open _root_.HomologicalComplex HomologicalComplex

section

variable {C : Type*} [Category* C] [Abelian C]

variable (V K : CochainComplex C ℤ) {Y : ℤ → C} {d : Up V.X} {d' : Up Y}
  (M : Move d d') (sq : Square d')
  (eq₁ : ∀ i, V.d i (i+1) = d i)
  (e : ∀ i, Y i ≅ K.X i)
  (eq₂ : ∀ i, d' i ≫ (e (i+1)).hom = (e i).hom ≫ K.d i (i+1))

/-- Comparison from move data. -/
def forward : HomotopyEquiv V K :=
  let R := CochainComplex.of Y d' sq
  have r (i) : R.d i (i+1) = d' i := CochainComplex.of_d ..
  let u : R ≅ K := Hom.isoOfComponents e (by
    rintro i _ rfl; rw [r]; exact (eq₂ i).symm)
  (M.realize V R eq₁ r).trans (.ofIso u)

end

end BSD.P4.Graph

namespace BSD.P4.Graph.Roc

open Depth P3.Vol Rec

variable {P : Probe.{0}} [P.Saturated] {V : Lat P} (c : V.IsControlled)

abbrev index : IEmbed V.tameΛ (Lat.tameSys P) V.eval :=
  V.eval_iembed (b := true) (fun _ => c)

end BSD.P4.Graph.Roc

namespace BSD.P4.Graph.Roc

open Depth P3.Vol P3.Paired Rec

variable {P : Probe.{0}} [P.Saturated]
  {C : Type*} [Category* C] [Preadditive C] [RankCat C] [IntegralCat C]
  {T : TameSys C} [T.Law] [T.RankComplete] [T.integral.RankComplete] [T.AllObj] [T.AllMap]
  {F : C ⥤ Lat P} [F.Additive] {p : IEmbed T (Lat.tameSys P) F} {S : Stack C}
  {q : Reactor (S.image (RCat.core T .H))} {L : Loft q} {ι : Type} [Fintype ι]
  {W : SCat T .H} {a : Roc ι W L}

local notation "G" => p.strong Regime.H

/-- Models for a lamp and the mark-source object (copies of that lamp). -/
structure Tune (p : IEmbed T (Lat.tameSys P) F) (ι : Type) [Fintype ι] (W : SCat T .H) where
  oil : Seed P
  chest : Seed P
  lamp : oil.under ≅ (p.strong Regime.H).obj W
  rack : Fixture ι oil chest

variable {sl : Sleeve (a.seeds p)} (k : a.Pack p sl) (t : Tune p ι W)

abbrev hold (a : Roc ι W L) (p : IEmbed T (Lat.tameSys P) F) : Seed P :=
  ⟨F.obj S.J, ((p.strong .H).obj a.stack.J).iseq⟩

namespace Pack

lemma padded : Padded k.after.blocks := by
  have hp : Padded (a.glider p).x :=
    (padded_iff _ (a.glider p).X.sum).mpr ⟨k.start.nonneg, by
      rw [← Pre.d_eq]
      exact (congrArg (p.strong .H).map a.d_zero).trans ((p.strong .H).map_zero ..)⟩
  have q := k.start.padded _ hp (a.glider p).X.sum k.S.sum (Seed.raised k.N).sum
  exact ⟨fun i h => (IsZero.iff_id_eq_zero _).mpr
    ((IsZero.iff_id_eq_zero ((Seed.raised k.N).lane i)).mp (q.nonneg i h)), q.p, q.c⟩

/-- Identification of the Lie lane with the seat in reduced, muted degree zero. -/
def throne : a.hold p ≅ k.N.term 0 :=
  have : IsIso (k.core.seat 0).inl :=
    (k.core.seat 0).isIso_inl (k.hangar.aux_zero k.start)
  let e := (G).mapIso (a.stack.foot L.start) ≪≫ asIso (k.core.seat 0).inl
  ⟨e.hom,e.inv,e.hom_inv_id,e.inv_hom_id⟩

lemma throne_map :
    (Seed.plant P).map k.throne.hom =
      (G).map (a.stack.foot L.start).hom ≫ (k.core.seat 0).inl := rfl

def chords (j : ι) : t.oil ⟶ k.N.term 1 :=
  (t.lamp.hom ≫ (G).map (a.raised j) ≫ k.move.hom 1 : t.oil.under ⟶ (Seed.raised k.N).term 1)

/-- The mark arrow on the reduced pair. -/
def key : t.chest ⟶ k.N.term 1 :=
  t.rack.desc (k.chords t)

lemma col_key (j : ι) :
    (Seed.plant P).map (t.rack.col j ≫ k.key t) =
      t.lamp.hom ≫ (G).map (a.raised j) ≫ k.move.hom 1 :=
  congrArg (Seed.plant P).map (t.rack.col_desc _ _)

lemma key_cycle : k.key t ≫ k.root.d 1 2 = 0 := by
  apply t.rack.col_ext
  intro j
  rw [comp_zero, ← Category.assoc]
  apply (Seed.plant P).map_injective
  erw [Functor.map_comp, col_key, Category.assoc, Category.assoc,
    k.plant_d, ← k.move.commute_hom, ← Category.assoc ((G).map _), ← Pre.d_eq]
  erw [← Functor.map_comp, a.cycle_v]
  erw [Functor.map_zero, Functor.map_zero, zero_comp, comp_zero]

abbrev lead : (rational P).obj t.chest ⟶ k.K.X 1 :=
  (rational P).map (k.key t)

lemma lead_cycle : k.lead t ≫ k.K.d 1 2 = 0 :=
  ((rational P).map_comp ..).symm.trans <|
    (congrArg (rational P).map (k.key_cycle t)).trans ((rational P).map_zero ..)

lemma d_zero : k.K.d 0 1 = 0 :=
  (congrArg (rational P).map ((k.after.complex'_d k.N.sum 0).trans
    (k.padded.d k.N.sum))).trans ((rational P).map_zero ..)

variable {B : Type*} [Category* B] [Abelian B]
  (I : Ind (QForm P) ⥤ B) [I.Additive]

def melted : (incline I).obj ((rational P).obj t.oil) ≅ (gas I p).obj W :=
  ((seedTunnel I).app t.oil).symm ≪≫ (tunnel I).mapIso t.lamp

lemma wf (j : ι) :
    (melted t I).hom ≫ a.ray I p j ≫ (k.move.map (tunnel I)).hom 1 ≫ (k.tailIso I 1).hom =
      (incline I).map ((t.rack.image (rational P)).col j ≫ k.lead t) := by
  let s := t.rack.col j ≫ k.key t
  trans ((seedTunnel I).app t.oil).inv ≫
    (tunnel I).map ((Seed.plant P).map s) ≫ (k.tailIso I 1).hom
  · erw [melted, k.col_key t j, Functor.map_comp, Functor.map_comp, Iso.trans_hom]
    erw [Category.assoc, Category.assoc, Category.assoc]
    rfl
  · erw [Fixture.image_col, lead, ← Functor.map_comp]
    erw [(seedTunnel I).hom.naturality s, Iso.inv_hom_id_assoc]
    rfl

def fly : HomotopyEquiv (altitude I L p) (((incline I).mapHomologicalComplex _).obj k.K) :=
  forward _ _ (k.move.map (tunnel I)) (k.tail_sq.map _)
    (fun i => by
      rw [altitude_d]
      exact congrArg (tunnel I).map ((a.glider p).d_eq i))
    (k.tailIso I) (k.tail_comm I)

lemma fly_wf (j : ι) :
    (melted t I).hom ≫ a.ray I p j ≫ (k.fly I).hom.f 1 =
      (incline I).map ((t.rack.image (rational P)).col j ≫ k.lead t) :=
  k.wf t I j

end Pack

end BSD.P4.Graph.Roc

end OAI.NumberTheory.BirchSwinnertonDyer
