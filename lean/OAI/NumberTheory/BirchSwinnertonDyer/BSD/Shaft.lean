module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.ChamberArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Region
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Funnel.LitExp

/-!
# Ray chamber and smoke edges

End point for luminous phase and stellar pulse actions.

A Ray test chamber uses exact coefficients, the Shaft soft precision,
and _intermediate_ hard precision at the shaft depth. For consistency
it also pays to track the _lower_ hard precision at the jet target,
called row precision. Here chamber and row have exactly the same
indices; thus the distinction between intermediate and row is only
important for morphisms (not objects). Accuracy is stepped down when
computing the action on edges.

* `h : C.Covers R.G s`. `u := lamp`, parameter ell n.
  `h.edge lamp` the exact source.
* `P := R.shaft bi` soft chamber rail.
  `h.smoke bi` Funnel. `h.jet bi` jet edges.
* `h.meter` at intermediate hard precision (Funnel.plain).
  `h.dim` exact to intermediate coefficients.
  `h.fade` exact edges → meter via `h.shine` direct to row.
  Then `h.fire bi` embeds meter into jet.
  `h.fiber bi` composite.
* `h.fiber_exp` transfer equivariance for exponential.
* Region-hard to intermediate-hard via `h.hardSample`;
  `h.meterSample` edges defeq identity.
  Region-soft to chamber-soft via `h.softSample bi`
  (alias pull by `R.samplePass bi` from `Rail.roam bi`).
  `h.jetSample bi` edges defeq identity.
  Thus `h.fire_test_iff` check region action equivariance at chamber.
* `hz.meterPair d` product of intermediate edges, compatible
  sample and fade.

Soft-chamber slot-edge actions derived in Flame via vertical
transactions.

-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}
open P6 Motion


namespace P6.Motion

lemma depth_bound : ExpLin walkParam (fun i => i.2) :=
  (Lin.refl walkParam).of_le' (fun i => by
    rw [abs_of_nonneg (ell_nonneg _)]
    exact le_add_of_nonneg_left (abs_nonneg _))

end P6.Motion

abbrev P6.Rail.roam (bi : Bool) : Rail walkParam :=
  Rail.unit (fun _ => Nat.cast_nonneg _) depth_bound bi

namespace P6.Motion.Lens

abbrev shaft (L : Lens) (bi : Bool) : Rail (mag lamp L.t) :=
  Rail.unit (N := fun i => L.depth i.1) (fun _ => Nat.cast_nonneg _)
    (L.depth_expLin.comp Prod.fst) bi

lemma samplePass (L : Lens) (bi : Bool) :
    (Rail.roam bi).Pass (L.shaft bi) (L.sample) :=
  (Rail.roam bi).pass_pullTo _ L.sample_lin

end P6.Motion.Lens


namespace P4.Context.Covers
variable {C : Context} {R : Ray C.R.W.arch} {s t z : Finset ℝ}
variable (h : C.Covers R.G s) (bi : Bool)

lemma smoke (_h : C.Covers R.G s) (bi : Bool) :
    Funnel ((R.shaft bi).pm C s) id (R.optic bi) (R.row (C.region s)) where
  poly := Poly.refl _
  neg := Poly.const _ (if bi then 1 else 0)
  pos := Poly.const _ 1
  prec c hc := (testDepth_prec c hc).imp (fun _ h p => h (R.prec p.1))
  support _ := le_rfl
  closed := (C.region s).closed
  tame := R.tame_optic bi
  positive := (R.funnel (C.region s) bi).positive
  strict := rfl

/-- Bimodule for chamber edge test. -/
abbrev jet (h : C.Covers R.G s) (bi : Bool) : Bimod ((R.shaft bi).Cat C s) :=
  (h.smoke bi).jet R.G

/-- Change from chamber-exact to row-hard. -/
abbrev shine (h : C.Covers R.G s) : (h.base lamp).Change id (R.row (C.region s)) :=
  (R.row (C.region s)).fromExact


variable {x y x' y' : C.exactCat s (mag lamp R.t)}

/-- Taking hard precision then row precision gives the direct pull. -/
lemma shine_map (f : x ⟶ y) :
    (h.smoke bi).reindex.functor.map (((R.shaft bi).toHard C s).map f) =
      (h.shine.reindex _).functor.map f :=
  ((R.shaft bi).pm C s).arch.fromExact.map_map (h.smoke bi).reindex f

/-- Plain intermediate operation on edges for embedding into jets. -/
@[instance_reducible]
def whorl : Bimod.Map (h.edge lamp) ((h.smoke bi).plain R.G) ((R.shaft bi).toHard C s) where
  edge := (R.G.pull h.shine).edge
  add := (R.G.pull h.shine).add
  pre f _ := ((R.G.pull h.shine).pre ..).trans
    (congrArg (fun u => (R.G.edge _).pre u _) (h.shine_map bi f).symm)
  post _ f := ((R.G.pull h.shine).post ..).trans
    (congrArg (fun u => (R.G.edge _).post _ u) (h.shine_map bi f).symm)


lemma whorl_square_iff (a : (h.edge lamp).Hom x y) (b : (h.edge lamp).Hom x' y')
    (f : x ⟶ x') (g : y ⟶ y') :
    ((h.smoke bi).plain R.G).Square ((h.whorl bi).edge a) ((h.whorl bi).edge b)
      (((R.shaft bi).toHard C s).map f) (((R.shaft bi).toHard C s).map g) ↔
      (R.G.edge _).Square ((R.G.pull h.shine).edge a) ((R.G.pull h.shine).edge b)
        ((h.shine.reindex _).functor.map f) ((h.shine.reindex _).functor.map g) := by
  rw [← h.shine_map bi f, ← h.shine_map bi g]
  rfl

/-- Edges embed in jet test via whorl (hard row). -/
@[instance_reducible]
def fiber : Bimod.Map (h.edge lamp) (h.jet bi) ((R.shaft bi).soft C s) where
  edge a := ((h.smoke bi).embed R.G).edge ((h.whorl bi).edge a)
  add := by intros; rw [Bimod.Map.add,Bimod.Map.add]
  pre := by intros; rw [Bimod.Map.pre,Bimod.Map.pre]; rfl
  post := by intros; rw [Bimod.Map.post,Bimod.Map.post]; rfl

lemma fiber_eq (a : (h.edge lamp).Hom x y) :
    (h.fiber bi).edge a = ((h.smoke bi).embed R.G).edge ((h.whorl bi).edge a) := rfl


lemma moderate_shine (_h : C.Covers R.G s) :
    Moderate (R.row (C.region s)).u (R.row (C.region s)).prec := R.budget.moderate

/-- Equivariant exponential from hard-row equivariance of its argument. -/
lemma fiber_exp (a : (h.edge lamp).Hom x x)
    {f : End x} {g} (hg : ((R.shaft bi).pm C s).Exponential f g)
    (q : (R.G.edge _).Equivar ((h.shine.reindex _).functor.map f)
      ((R.G.pull h.shine).edge a) ((R.G.pull h.shine).edge a)) :
    (h.jet bi).Equivar g ((h.fiber bi).edge a) ((h.fiber bi).edge a) :=
  (h.smoke bi).literal_exp R.G h.moderate_shine
    (fun _ => by cases bi; exact zero_le_one; exact le_rfl) (fun _ => le_rfl) ((h.whorl bi).edge a) hg
    ((h.whorl_square_iff bi a a f f).mpr q)


/-! ### Normalization at the intermediate hard-precision layer -/

abbrev meterBase (_h : C.Covers R.G s) := (R.shaft false).hard C s

/-- Sampling chamber-exact to chamber-hard. -/
abbrev dim (_h : C.Covers R.G s) := (R.shaft false).toHard C s

abbrev meter (h : C.Covers R.G s) : Bimod h.meterBase.Cat :=
  (h.smoke false).plain R.G

/-- Precision-reducing edge operation. -/
abbrev fade (h : C.Covers R.G s) : Bimod.Map (h.edge lamp) h.meter h.dim :=
  h.whorl false

abbrev fire (h : C.Covers R.G s) (bi : Bool) :
    Bimod.Map h.meter (h.jet bi) (((R.shaft bi).pm C s).static.functor) :=
  (h.smoke bi).embed R.G

lemma fiber_fade (a : (h.edge lamp).Hom x y) :
    (h.fiber bi).edge a = (h.fire bi).edge (h.fade.edge a) := rfl

lemma hardTest :
    Reindex (C.region s).arch.ctrl (R.sample) h.meterBase.ctrl :=
  ((C.region s).arch.rePull (R.sample)).trans
    (Arch.weaken _ h.meterBase (R.sample_lin).poly (fun _ => le_refl _) (fun _ => ⟨rfl,fun _ => le_refl _⟩))

abbrev hardSample : (C.region s).arch.Cat ⥤ h.meterBase.Cat :=
  h.hardTest.functor

abbrev meterSample : Bimod.Map (R.plain (C.region s)) h.meter h.hardSample :=
  (R.funnel _ false).rebasePlain (h.smoke false) R.G h.hardTest

variable {X Y X' Y' : (C.region s).arch.Cat}


lemma hardSample_map {X Y : (C.region s).arch.exact.Cat} (f : X ⟶ Y) :
    h.hardSample.map ((C.region s).hard.map f) =
      h.dim.map ((C.exactPull s (R.sample_lin)).map f) := rfl

/-- Hard sample reflects edge squares. -/
lemma meter_square_iff (a : (R.plain (C.region s)).Hom X Y) (b : (R.plain (C.region s)).Hom X' Y')
    (f : X ⟶ X') (g : Y ⟶ Y') :
    h.meter.Square (h.meterSample.edge a) (h.meterSample.edge b)
      (h.hardSample.map f) (h.hardSample.map g) ↔
      (R.plain (C.region s)).Square a b f g := by
  rw [Bimod.Square, ← Bimod.Map.pre, ← Bimod.Map.post]
  rfl

abbrev softSample (_h : C.Covers R.G s) (bi : Bool) :
    ((C.region s).pm bi).Cat ⥤ (R.shaft bi).Cat C s :=
  (R.samplePass bi).pull C s

abbrev jetSample : Bimod.Map (R.jet (C.region s) bi) (h.jet bi) (h.softSample bi) :=
  (R.funnel _ bi).rebase (h.smoke bi) R.G ((R.samplePass bi).re C s)

lemma jet_square_iff {X Y X' Y'}
    (a : (R.jet (C.region s) bi).Hom X Y) (b : (R.jet (C.region s) bi).Hom X' Y')
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (h.jet bi).Square ((h.jetSample bi).edge a) ((h.jetSample bi).edge b)
      ((h.softSample bi).map f) ((h.softSample bi).map g) ↔
      (R.jet (C.region s) bi).Square a b f g :=
  (R.funnel _ bi).rebase_square_iff (h.smoke bi) R.G _ ..


lemma jetSample_embed (a : (R.plain (C.region s)).Hom X Y) :
    (h.jetSample bi).edge ((R.embed (C.region s) bi).edge a) =
      (h.fire bi).edge (h.meterSample.edge a) := rfl

lemma fire_test_iff (a : R.Act (C.region s) X) (b : R.Act (C.region s) Y)
    (f : ((C.region s).static bi).obj X ⟶ ((C.region s).static bi).obj Y) :
    (h.jet bi).Equivar ((h.softSample bi).map f)
      ((h.fire bi).edge (h.meterSample.edge a)) ((h.fire bi).edge (h.meterSample.edge b)) ↔
      R.Test (C.region s) bi a b f :=
  h.jet_square_iff bi ((R.embed (C.region s) bi).edge a) ((R.embed (C.region s) bi).edge b) f f

/-! ### Pairing -/

variable (hz : C.Covers R.G z) (d : SplitZone s t z)

abbrev meterTensor : BiAdd (hz.left d).meterBase.Cat (hz.right d).meterBase.Cat hz.meterBase.Cat :=
  ((R.shaft false).hardKron hz.zone d).biAdd

abbrev meterPair :
    Bimod.Map₂ (hz.left d).meter (hz.right d).meter hz.meter
      (hz.meterTensor d).obj (hz.meterTensor d).map :=
  ((hz.left d).smoke false).tensorPlain ((hz.right d).smoke false) (hz.smoke false) R.G
    ((R.shaft false).hardKron hz.zone d) ((d.joint hz.zone).external R.toLens)


lemma dim_tensor {x y x' y'} (f : x ⟶ y) (g : x' ⟶ y') :
    hz.dim.map ((hz.zone.exactTensor d (mag lamp R.t)).map f g) =
      (hz.meterTensor d).map ((hz.left d).dim.map f) ((hz.right d).dim.map g) := rfl

lemma fade_tensor {x y x' y'}
    (a : ((hz.left d).edge lamp).Hom x y) (b : ((hz.right d).edge lamp).Hom x' y') :
    hz.fade.edge ((hz.tensor d lamp).edge a b) =
      (hz.meterPair d).edge ((hz.left d).fade.edge a) ((hz.right d).fade.edge b) :=
  R.G.pull_tensor (hz.external d lamp) ((d.joint hz.zone).external R.toLens)
    (hz.left d).shine (hz.right d).shine hz.shine a b

lemma hardSample_tensor {x y x' y'} (f : x ⟶ y) (g : x' ⟶ y') :
    hz.hardSample.map ((d.joint hz.zone).kArch.map f g) =
      (hz.meterTensor d).map ((hz.left d).hardSample.map f) ((hz.right d).hardSample.map g) :=
  (d.joint hz.zone).kArch.reindex_map ((R.shaft false).hardKron hz.zone d)
    (hz.left d).hardTest (hz.right d).hardTest hz.hardTest f g

lemma meterSample_tensor {x y x' y'}
    (a : (R.plain (C.region s)).Hom x y) (b : (R.plain (C.region t)).Hom x' y') :
    hz.meterSample.edge ((R.tensor (d.joint hz.zone)).edge a b) =
      (hz.meterPair d).edge ((hz.left d).meterSample.edge a) ((hz.right d).meterSample.edge b) := rfl


lemma meterSample_bijective :
    Function.Bijective (fun a : (R.plain (C.region s)).Hom X Y => h.meterSample.edge a) :=
  Function.bijective_id

end P4.Context.Covers
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
