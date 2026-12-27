module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Temper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GraphVerse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Buoyancy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Stage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Chase

/-!
# The verse of an arithmetic reduction

From a quorum with a call, we take a reduction. On forgetting strong depth
the reduced complex in seeds yields a verse. We also construct the local
frames to send along it, yielding the local pairs to which we will apply
the archimedean and finite comparisons.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Graph

open _root_.CategoryTheory CategoryTheory Depth Rec P3.Vol P3.Paired

namespace Roc.Pack

variable {P : Probe.{0}} [P.Saturated]
  {C : Type*} [Category* C] [Preadditive C] [RankCat C] [IntegralCat C]
  {T : TameSys C} [T.Law] [T.RankComplete] [T.integral.RankComplete] [T.AllObj] [T.AllMap]
  {F : C ⥤ Lat P} [F.Additive] {p : IEmbed T (Lat.tameSys P) F} {S : Stack C}
  {q : Reactor (S.image (RCat.core T .H))} {L : Loft q} {ι : Type} [Fintype ι]
  {W : SCat T .H} {a : Roc ι W L}
  {sl : Sleeve (a.seeds p)} (k : a.Pack p sl) (t : Tune p ι W)

/-- A packing and a tune give a verse. -/
@[instance_reducible]
def lyric : Verse (a.hold p).out t.chest.out where
  x := k.after.map (Seed.forget P)
  slim := k.slim
  padded := k.padded.map (Seed.forget P)
  s := fun n => (k.N.sum n).image (Seed.forget P)
  seat := (Seed.forget P).mapIso k.throne
  note := (Seed.forget P).map (k.key t)
  cycle := by
    erw [← Blocks.map_d, ← k.after.complex'_d k.N.sum, ← (Seed.forget P).map_comp]
    exact (congrArg _ (k.key_cycle t)).trans ((Seed.forget P).map_zero ..)

lemma lyric_d (n : ℤ) :
    (k.lyric t).x.blocks.d (k.lyric t).s n =
      (Seed.forget P).map (k.root.d n (n+1)) := by
  erw [k.after.complex'_d k.N.sum]
  exact (Blocks.map_d ..).symm

end Roc.Pack

namespace Nest

open Log Landing P3.Raw

variable (R : P2.Realization)

abbrev kernel := gem R ⋙ ballastR R

/-- Model integral raw objects as seeds. -/
@[instance_reducible]
def bud : Raw R.A ⥤ Seed R.sat where
  obj x := ⟨R.W.evalA.obj x, ((kernel R).obj x).iseq⟩
  map f := (kernel R).map f
  map_id x := (kernel R).map_id x
  map_comp f g := (kernel R).map_comp f g

instance : (bud R).Additive where
  map_add := (kernel R).map_add

lemma forget : bud R ⋙ Seed.forget R.sat = R.W.evalA := rfl
lemma plant : bud R ⋙ Seed.plant R.sat = kernel R := rfl

variable (p : Nat.Primes) (X : Raw R.A)

/-- Calibrate the finite lattice realization to the bridge. -/
def head : (R.W.evalA.obj X).adic p ≅ berg p X :=
  (Seed.calib (flotilla R p)).app ((bud R).obj X)

variable (B : Basin) (ι : Type) [Fintype ι]

abbrev wick := (Sheet.base B.toContext).lamp

open Classical in
@[instance_reducible]
def clutch := Raw.sum (fun _ : ι => wick B)

open Classical in
def clutchFrame : Fixture ι (wick B) (clutch B ι) where
  col := Raw.sumIncl _
  row := Raw.sumProj _
  col_row_self := Raw.sumIncl_proj
  col_row_ne := Raw.sumIncl_proj_ne
  total := Raw.sum_total _

abbrev tune : Roc.Tune (Roc.index B.R.W_isControlled) ι (wick B).bulb where
  oil := (bud B.R).obj (wick B)
  chest := (bud B.R).obj (clutch B ι)
  lamp := .refl _
  rack := (clutchFrame B ι).image (bud B.R)

abbrev eggs := (clutchFrame B ι).image B.R.W.evalA


abbrev source := B.R.W.evalA.obj (clutch B ι)
abbrev target (Y : Primary) := B.R.W.evalA.obj (B.pool.J Y)

abbrev arch := Ban.evalRaw (RingHom.id (End B.R.W.arch))

end Nest

end BSD.P4.Graph

namespace BSD.P4.Basin.Bout

open _root_.CategoryTheory CategoryTheory Depth Rec P3.Vol P3.Paired
open Graph Landing Nest

variable {B : Basin} {Y : Primary} {ι : Type} [Fintype ι]
variable {s : Soundings} {S : Finset Nat.Primes} (h : B.Bout Y s S)

local notation "gown" => Envelope.trim (Loom.envelope (B.refrain Y) (s.pin S)) r₀.ν_ell
local notation "π" => Roc.index B.R.W_isControlled

include h in
lemma gown_good : (gown).Good :=
  ((B.refrain Y).good_envelope (B.song Y).motif.weather h.stable.tidy).trim _

/-- Use envelope lattices on the residue lanes (globally, via the
arithmetic model determined by the fixed pin). -/
def fit (a : Roc ι (Nest.wick B).bulb ((B.song Y).motif.loft h.stable)) :
    Sleeve (a.seeds π) where
  lane i := ⟨B.R.W.eval.obj ((gown).core.lane i),
    ((ballastR B.R).obj (((small B.R).obj _).raiseStrong
      ((h.gown_good.lane.potent i).source))).iseq⟩
  iso i := (ballastR B.R).mapIso <|
    raiseIso ((gown).laneIso i) (h.gown_good.lane.potent i) (h.gown_good.lane_inv.potent i)
  rate := (π).chargeAt h.gown_good.lane
  back := (π).chargeAt h.gown_good.lane_inv

end BSD.P4.Basin.Bout

namespace BSD.P4.Graph

open _root_.CategoryTheory CategoryTheory Depth Rec P3.Vol P3.Paired

namespace Quorum

open Landing Nest

variable {B : Basin} {Y : Primary} {ι : Type} [Fintype ι] (Q : Quorum B Y ι)

/-- The archimedean frame: sending from marks to Lie. -/
def clef : (source B ι).arch ≅ (target B Y).arch :=
  ((eggs B ι).image (Lat.archFunctor _)).mapIso
    (Q.atReal.image (Nest.arch B)) (.refl _)

lemma clef_col (i : ι) :
    ((eggs B ι).col i).arch ≫ Q.clef.hom = (Nest.arch B).map (Q.atReal.col i) :=
  (((eggs B ι).image (Lat.archFunctor _)).col_map ..).trans (Category.id_comp _)

/-- The finite-place frame: sending from marks to Lie. -/
def pitch (p : Nat.Primes) : (source B ι).adic p ≅ (target B Y).adic p :=
  ((eggs B ι).image (Lat.adicFunctor _ p)).mapIso (Q.present p) (head _ p _) ≪≫
    (head _ p _).symm

lemma pitch_col (p : Nat.Primes) (i : ι) :
    ((eggs B ι).col i).adic p ≫ (Q.pitch p).hom ≫ (head B.R p (B.pool.J Y)).hom =
      (head B.R p (wick B)).hom ≫ (Q.present p).col i := by
  rw [pitch, Iso.trans_hom, Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
  exact ((eggs B ι).image (Lat.adicFunctor _ p)).col_map ..

open Filter

lemma eventually_call_all :
    ∀ᶠ s in atTop, ∀ S : Finset Nat.Primes, Guarded S → Entry S Y →
      (∀ i, Entry S (Q.ms i).E) → Q.Call s S := by
  filter_upwards [B.eventually_brisk Y, Soundings.eventually_ge_const (fun _ => 1)]
    with s b a S g y m
  exact ⟨⟨b, g, y, a⟩, m⟩

lemma eventually_call : ∀ᶠ s in atTop, ∀ᶠ S in atTop, Q.Call s S := by
  filter_upwards [eventually_call_all Q] with s h
  have e : ∀ᶠ S : Finset Nat.Primes in atTop, ∀ i, Entry S (Q.ms i).E :=
    eventually_all.mpr fun _ => eventually_entry _
  filter_upwards [eventually_guarded, eventually_entry Y, e] with S g y m
  exact h S g y m

namespace Call

variable {Q} {s : Soundings} {S : Finset Nat.Primes} (h : Q.Call s S)

local notation "π" => Roc.index B.R.W_isControlled

abbrev sleeve := h.toBout.fit h.roc

abbrev Load := h.roc.Pack π h.sleeve

lemma ready : h.pre.Ready :=
  h.roc.ready _ (B.light_flats Y _ h.stable.tidy) (B.light_stack Y _)

/-- Reduce a quorum. -/
def defaultLoad : h.Load :=
  h.ready.reduction h.sleeve

variable {h} (k : h.Load)

/-- The verse of the reduction. -/
abbrev Load.verse : Verse (target B Y) (source B ι) :=
  k.lyric (tune B ι)

/-- Augmentation at the archimedean place. -/
abbrev Load.sing := k.verse.send (Lat.archFunctor _) Q.clef

abbrev Load.listen := k.sing.map (Ban.forget ..)

/-- The family of finite augmentations. -/
abbrev Load.whistle : Flection B.R.sat :=
  fun p => k.verse.send _ (Q.pitch p)

end Call
end Quorum

end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
