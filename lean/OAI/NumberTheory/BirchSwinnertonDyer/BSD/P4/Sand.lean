module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings.Drift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Wedge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coast
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPairLimit
import OAI.NumberTheory.BirchSwinnertonDyer.FiberSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vert
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Gravel
import OAI.NumberTheory.BirchSwinnertonDyer.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ExactTransport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tower.Milnor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Seabed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESESBand

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject BSD.SharedCat Opposite
namespace BSD.P4

/-! # Exact sequences in Lines and at depth conditions -/

namespace Splice

open Category
variable {C : Type*} [Category* C] [Abelian C] {X Y Z : C}

/-- SES on specified subobjects, under restriction. -/
structure Bar (f : X ⟶ Y) (g : Y ⟶ Z)
    (S : Subobject X) (T : Subobject Y) (U : Subobject Z) : Prop where
  left : MapsTo f S T
  right : MapsTo g T U
  ses : IsSES left.restrict right.restrict

namespace Bar
variable {f : X ⟶ Y} {g : Y ⟶ Z}

private lemma move {S S' : Subobject X} {T T' : Subobject Y}
    (h : MapsTo f S T) (h' : MapsTo f S' T') (s : S ≤ S') (t : T ≤ T') :
    ofLE _ _ s ≫ h'.restrict = h.restrict ≫ ofLE _ _ t := by
  rw [← cancel_mono T'.arrow, assoc, h'.restrict_arrow, ofLE_arrow_assoc,
    assoc, ofLE_arrow, h.restrict_arrow]

section
variable {ι : Type*} [Preorder ι]
  {S : ι → Subobject X} {T : ι → Subobject Y} {U : ι → Subobject Z}

private def rise (h : ∀ i, MapsTo f (S i) (T i)) (s : Monotone S) (t : Monotone T) :
    directedSystem s ⟶ directedSystem t where
  app i := (h i).restrict
  naturality _ _ p := move _ _ (s (leOfHom p)) (t (leOfHom p))

lemma join [SubobjectComplete C] [IsFiltered ι] [HasColimitsOfShape ι C]
    [HasExactColimitsOfShape ι C]
    (s : Monotone S) (t : Monotone T) (u : Monotone U)
    (h : ∀ i, Bar f g (S i) (T i) (U i)) :
    Bar f g (⨆ i, S i) (⨆ i, T i) (⨆ i, U i) where
  left := .iSup fun i => (h i).left
  right := .iSup fun i => (h i).right
  ses := IsSES.of_isColimit (directedIsColimit s) (directedIsColimit t)
    (directedIsColimit u) (rise (fun i => (h i).left) s t)
    (rise (fun i => (h i).right) t u) (fun i => (h i).ses)
    (fun i => move (h i).left _ (le_iSup S i) (le_iSup T i))
    (fun i => move (h i).right _ (le_iSup T i) (le_iSup U i))
end

variable {A B D : C} {f' : A ⟶ B} {g' : B ⟶ D} (x : A ⟶ X) (y : B ⟶ Y) (z : D ⟶ Z)

private lemma nests (hf : x ≫ f = f' ≫ y) :
    MapsTo f (imageSubobject x) (imageSubobject y) := by
  unfold MapsTo
  rw [← image_comp, hf, image_comp]
  exact push_le_image ..

private lemma sync [Mono x] [Mono y] (hf : x ≫ f = f' ≫ y)
    (h : MapsTo f (Subobject.mk x) (Subobject.mk y)) :
    (underlyingIso x).inv ≫ h.restrict = f' ≫ (underlyingIso y).inv := by
  rw [← cancel_mono (Subobject.mk y).arrow, assoc, h.restrict_arrow,
    underlyingIso_arrow_assoc, hf, assoc, underlyingIso_arrow]

lemma image [Mono x] [Mono y] [Mono z]
    (h : IsSES f' g') (hf : x ≫ f = f' ≫ y) (hg : y ≫ g = g' ≫ z) :
    Bar f g (imageSubobject x) (imageSubobject y) (imageSubobject z) := by
  have hn := nests x y hf
  have hm := nests y z hg
  simp only [imageSubobject_mono] at hn hm ⊢
  exact ⟨hn, hm, h.of_iso (underlyingIso x).symm (underlyingIso y).symm
    (underlyingIso z).symm (sync x y hf hn) (sync y z hg hm)⟩

end Bar

end Splice

namespace Splice
open P3.Paired

variable {C : Type*} [Category* C] [Abelian C] {ι : Type}

namespace Lines

-- Compare Strict/Plumb.Hom.
public structure Move (X Y : Lines ι C) where
  G : X.G ⟶ Y.G
  B : X.B ⟶ Y.B
  L : ∀ q, X.L q ⟶ Y.L q
  arch : G ≫ Y.arch = X.arch ≫ B
  fin (q) : G ≫ Y.fin q = X.fin q ≫ L q

attribute [reassoc] Move.arch Move.fin

variable {X Y Z : Lines ι C}

structure SES (f : Move X Y) (g : Move Y Z) : Prop where
  G (i) : IsSES (f.G.f i) (g.G.f i)
  B (i) : IsSES (f.B.f i) (g.B.f i)
  L (q i) : IsSES ((f.L q).f i) ((g.L q).f i)
end Lines

public abbrev Lantern.move {D : Type*} [Category* D] [Preadditive D] [HasLimitsOfShape ℕᵒᵖ C]
    (A : Lantern D ι C) {X Y : Pair D ℤ} (f : X ⟶ Y) : (A.lines X).Move (A.lines Y) where
  G := (Sweep.all C).map (A.pairG.map f)
  B := (Sweep.all C).map (A.pairB.map f)
  L q := (Sweep.all C).map ((A.pairL q).map f)
  arch := by dsimp only [Lantern.lines]; rw [← Functor.map_comp, ← Functor.map_comp, NatTrans.naturality]
  fin q := by dsimp only [Lantern.lines]; rw [← Functor.map_comp, ← Functor.map_comp, NatTrans.naturality]

end Splice

namespace Splice
open P3.Paired
variable {C : Type*} [Category* C] [Abelian C]

section
variable {X Y Z X' Y' Z' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (x : BinSum X X') (y : BinSum Y Y') (z : BinSum Z Z')

private lemma sum_ses (h : IsSES f g) (h' : IsSES f' g') :
    IsSES (x.map y f f') (y.map z g g') := by
  have t := h.biprod_map h'
  rw [← BinSum.std_map, ← BinSum.std_map] at t
  apply t.of_iso ((BinSum.std _ _).iso x) ((BinSum.std _ _).iso y) ((BinSum.std _ _).iso z) <;>
    simp [BinSum.iso, BinSum.map_map]

lemma Bar.sum {S : Subobject X} {T : Subobject Y} {U : Subobject Z}
    {S' : Subobject X'} {T' : Subobject Y'} {U' : Subobject Z'}
    (h : Bar f g S T U) (h' : Bar f' g' S' T' U') :
    Bar (x.map y f f') (y.map z g g') (x.subobj S S') (y.subobj T T') (z.subobj U U') where
  left := (x.mapsTo_map y).mpr ⟨h.left, h'.left⟩
  right := (y.mapsTo_map z).mpr ⟨h.right, h'.right⟩
  ses := by
    rw [x.restrict_map y h.left h'.left, y.restrict_map z h.right h'.right]
    exact sum_ses _ _ _ h.ses h'.ses
end

variable {X Y Z : Pair C ℤ} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma pair_ses (h : ∀ i, IsSES (f.f i) (g.f i)) : IsSES f g :=
  ((Pair.shortExact_iff (ShortComplex.mk f g (Pair.hom_ext fun i => (h i).zero))).mpr
    (fun i => (h i).shortExact)).ses

lemma Bar.total {S : ∀ i, Subobject (X.R i)} {T : ∀ i, Subobject (Y.R i)}
    {U : ∀ i, Subobject (Z.R i)} (h : ∀ i, Bar (f.f i) (g.f i) (S i) (T i) (U i)) (i) :
    Bar (((Pair.complexFunctor C ℤ).map f).f i) (((Pair.complexFunctor C ℤ).map g).f i)
      ((std _).total S i) ((std _).total T i) ((std _).total U i) :=
  Bar.sum _ _ _ (h _) (h _)

open Glaze _root_.CochainComplex CochainComplex

lemma Bar.cx {S : Cove X} {T : Cove Y} {U : Cove Z}
    (h : ∀ i, Bar (f.f i) (g.f i) (S.lan i) (T.lan i) (U.lan i))
    (s : Cove.Maps S T f) (t : Cove.Maps T U g) :
    IsSES s.cx t.cx :=
  (show IsSES s.full t.full from .of_f fun i => (Bar.total h i).ses).map down

open FM

lemma Ferries.mono {ι : Type} [Finite ι] {G : C} {L : ι → C}
    {f : ∀ q, G ⟶ L q} {S T : ∀ q, Subobject (L q)}
    (h : Ferries f S) (k : ∀ q, S q ≤ T q) : Ferries f T := by
  rw [ferries_iff] at *
  intro y
  obtain ⟨x, hx⟩ := h y
  exact ⟨x, fun q => mem_of_le (k q) (hx q)⟩

end Splice

/-! # Vertical exactness at the place slots -/

namespace Splice

open Category
variable {C : Type*} [Category* C] [Abelian C]

namespace BedBar
variable {X Y Z A B D : ℕᵒᵖ ⥤ C} {f : X ⟶ Y} {g : Y ⟶ Z}

private def bundle (x : A ⟶ X) (y : B ⟶ Y) (hy : ∀ n, Mono (y.app n))
    (u : ∀ n, A.obj n ⟶ B.obj n)
    (h : ∀ n, x.app n ≫ f.app n = u n ≫ y.app n) : A ⟶ B where
  app := u
  naturality i j t := by
    rw [← cancel_mono (y.app j), assoc, ← h, x.naturality_assoc,
      f.naturality, ← assoc, h, assoc, ← y.naturality, assoc]

variable [HasLimitsOfSize.{0,0} C]

omit [Abelian C] in
private lemma lim_square (x : A ⟶ X) (y : B ⟶ Y) (u : A ⟶ B)
    (h : ∀ n, x.app n ≫ f.app n = u.app n ≫ y.app n) :
    limMap x ≫ limMap f = limMap u ≫ limMap y := by
  change lim.map x ≫ lim.map f = lim.map u ≫ lim.map y
  rw [← Functor.map_comp, ← Functor.map_comp, show x ≫ f = u ≫ y from
    NatTrans.ext (funext h)]

variable [Replete C] [CountableAB4Star C] {p : ℕ}

lemma lim_ses (hx : Adic.FlatTower p X) (h : ∀ n, IsSES (f.app n) (g.app n)) :
    IsSES (limMap f) (limMap g) := by
  let : HasCountableLimits C := {}
  exact (Tower.shortExact_lim (IsSES.of_app h).shortExact
    (Tower.acyclic_of_epi (fun i => hx.epi i.le_succ))).ses

lemma lim_bar [SubobjectComplete C] {S : Levels X} {T : Levels Y} {U : Levels Z}
    (x : A ⟶ X) (y : B ⟶ Y) (z : D ⟶ Z)
    (hx : ∀ n, Mono (x.app n) ∧ imageSubobject (x.app n) = S n)
    (hy : ∀ n, Mono (y.app n) ∧ imageSubobject (y.app n) = T n)
    (hz : ∀ n, Mono (z.app n) ∧ imageSubobject (z.app n) = U n)
    (h : Adic.FlatTower p A)
    (hn : ∀ n, ∃ u v, IsSES u v ∧ x.app n ≫ f.app n = u ≫ y.app n ∧
      y.app n ≫ g.app n = v ≫ z.app n) :
    Bar (limMap f) (limMap g) (bed S) (bed T) (bed U) := by
  rw [← image_lim x hx, ← image_lim y hy, ← image_lim z hz]
  have := mono_lim x fun i => (hx i).1
  have := mono_lim y fun i => (hy i).1
  have := mono_lim z fun i => (hz i).1
  choose u v huv hu hv using hn
  let u' := bundle x y (fun i => (hy i).1) u hu
  let v' := bundle y z (fun i => (hz i).1) v hv
  exact Bar.image _ _ _ (lim_ses h huv) (lim_square x y u' hu) (lim_square y z v' hv)
end BedBar
end Splice

open Wide Splice P2
namespace Shore

namespace Launch

private lemma strict {C : Type*} [Category* C] [Abelian C] {V : Type} [Nontrivial V]
    {X Y Z : Wide V C} {f : X ⟶ Y} {g : Y ⟶ Z} (e : ESES f g)
    (F : X.Frame) (G : Y.Frame) (H : Z.Frame) : WSES f g := by
  let a := Finsupp.single (Classical.arbitrary V) e.ceil
  have ha : e.ceil ≤ deg a := (deg_single ..).ge
  exact .of_one e.first e.second
    (fun v k l => (Splits.ses ⟨e.band F G H v k l⟩).isSES)
    (e.x.trans ha) (e.y.trans ha) (e.z.trans ha)
    (Splits.ses ⟨e.split ha⟩).isSES

variable {R : Realization} {X Y Z : Calm R} {f : X ⟶ Y} {g : Y ⟶ Z} (p : Nat.Primes)
  {a : ℝ} (e : ESES (f.app a) (g.app a))
include e

private lemma hear_ses (n) :
    WSES (hear p n (f.app a)) (hear p n (g.app a)) :=
  strict (e.push _ _ _ _) ((X.frame a).push _) ((Y.frame a).push _) ((Z.frame a).push _)

variable (x : X.Buoyant p) (y : Y.Buoyant p) (z : Z.Buoyant p)
include x y z

lemma bay {Ω : Finset Nat.Primes} (hp : p ∈ Ω)
    (hf : f.carry.In Ω) (hg : g.carry.In Ω) :
    IsSES (limMap (f.carry.mapBay p Ω hf)) (limMap (g.carry.mapBay p Ω hg)) := by
  let s := Common.Splaces ℚ Ω
  have hm : Place.finite p ∈ s := hp
  have := x.bayι_iso hm a
  have := y.bayι_iso hm a
  have := z.bayι_iso hm a
  refine BedBar.lim_ses (X.flat_bay p s) fun n => ?_
  exact ((hear_ses p e n).mapM s).of_iso
    (asIso ((X.bayι p s a).app n))
    (asIso ((Y.bayι p s a).app n))
    (asIso ((Z.bayι p s a).app n))
    ((f.rep a).bayι_smooth p hf n)
    ((g.rep a).bayι_smooth p hg n)

lemma wave (v : Place ℚ) :
    IsSES (limMap (f.carry.mapWave p v)) (limMap (g.carry.mapWave p v)) := by
  have := x.waveι_iso v a
  have := y.waveι_iso v a
  have := z.waveι_iso v a
  refine BedBar.lim_ses (X.flat_wave p v) fun n => ?_
  exact ((hear_ses p e n).mapL v).of_iso
    (asIso ((X.waveι p v a).app n))
    (asIso ((Y.waveι p v a).app n))
    (asIso ((Z.waveι p v a).app n))
    ((f.rep a).waveι_smooth p v n)
    ((g.rep a).waveι_smooth p v n)

omit e x y z in
private lemma betti_sq {X Y : Shore R} (f : X ⟶ Y) :
    lim.map (X.waveToBetti p) ≫ lim.map ((currents R p).map f.betti) =
      lim.map (f.mapWave p arch) ≫ lim.map (Y.waveToBetti p) := by
  rw [← Functor.map_comp, ← Functor.map_comp, Hom.mapWave_waveToBetti]

lemma betti :
    IsSES (lim.map ((currents R p).map f.carry.betti)) (lim.map ((currents R p).map g.carry.betti)) :=
  (wave p e x y z arch).of_iso
    (lim.mapIso (asIso (X.waveToBetti p)))
    (lim.mapIso (asIso (Y.waveToBetti p)))
    (lim.mapIso (asIso (Z.waveToBetti p)))
    (betti_sq p _) (betti_sq p _)

omit e x y z

private abbrev mesh (X : Calm R) (v : Place ℚ) (a d) :
    X.foam p v d a ⟶ X.wave p v :=
  (X.jetNet p v d).app a ≫ X.waveι p v a

private lemma mesh_app (X : Calm R) (v : Place ℚ) (a d) (n) :
    (mesh p X v a d).app n =
      (((X.test p n).X a).band v).jetι d ≫ (X.waveι p v a).app n := rfl

-- Compare `Buoyant.shoal` in [Seabed](Shore/Seabed.lean).
include x in
private lemma mesh_ok (v : Place ℚ) (a d) (n) :
    Mono ((mesh p X v a d).app n) ∧
    imageSubobject ((mesh p X v a d).app n) = X.shingle p v a d n := by
  have := x.waveι_iso v a
  rw [mesh_app]
  exact ⟨inferInstance, image_comp ..⟩

private lemma mesh_square (v : Place ℚ) (a d) (n)
    (h : ((hear p n (f.app a)).localMap v).Allows d d) :
    (mesh p X v a d).app n ≫ (f.carry.mapWave p v).app n =
      ((hear p n (f.app a)).localMap v).mapJ h ≫ (mesh p Y v a d).app n := by
  rw [mesh_app, Category.assoc, (f.rep a).waveι_smooth,
    Band.Hom.jetι_mapL_assoc _ h, mesh_app]

include e x y z in
lemma beach (q : Nat.Primes) (d : ℝ) :
    Bar (limMap (f.carry.mapWave p (.finite q))) (limMap (g.carry.mapWave p (.finite q)))
      (X.beach p q a d) (Y.beach p q a d) (Z.beach p q a d) :=
  BedBar.lim_bar _ _ _ (mesh_ok p x _ a d) (mesh_ok p y _ a d) (mesh_ok p z _ a d)
    (X.flat_foam p _ d a)
    (fun n => ⟨_, _, (hear_ses p e n).mapJ _ d,
      mesh_square p _ a d n _, mesh_square p _ a d n _⟩)

end Launch
end Shore

namespace Basin
open Soundings Shore

variable (b : Basin) {Ω : Finset Nat.Primes} (x : Guarded Ω) (p : Nat.Primes)
  {Y Z T : Primary} (y : Entry Ω Y) (z : Entry Ω Z) (t : Entry Ω T)
  (f : Y ⟶ Z) (g : Z ⟶ T)

public abbrev zoneMove (f : Y ⟶ Z) : (zone (b.enter x y) p).Move (zone (b.enter x z) p) :=
  (lantern b.R p Ω).move
    ((b.enters x).map (X := ⟨Y,y⟩) (Y := ⟨Z,z⟩) ⟨f⟩)

private lemma lane_hydrous (Y : Primary) (i : ℤ) : (b.hub D₀ Y i).Buoyant p :=
  ((Classical.arbitrary b.Gravel).lane Y p i).buoyant

lemma zoneMove_ses (hp : p ∈ Ω) (h : Coeff.Designated f.hom g.hom) :
    Lines.SES (b.zoneMove x p y z f) (b.zoneMove x p z t g) where
  G i := Launch.bay p (b.hubSES f g h D₀ i 0)
    (b.lane_hydrous p Y i) (b.lane_hydrous p Z i) (b.lane_hydrous p T i)
    hp (b.laneCoeff_in f i) (b.laneCoeff_in g i)
  B i := Launch.betti p (b.hubSES f g h D₀ i 0)
    (b.lane_hydrous p Y i) (b.lane_hydrous p Z i) (b.lane_hydrous p T i)
  L q i := Launch.wave p (b.hubSES f g h D₀ i 0)
    (b.lane_hydrous p Y i) (b.lane_hydrous p Z i) (b.lane_hydrous p T i) (.finite q.val)

/-- Local slot arrow independent of support; definitionally also
the corresponding `zoneMove` local component, for q in support. -/
public abbrev basinCoeff (q : Nat.Primes) (f : Y ⟶ Z) :
    basin (b.pair Y) p q ⟶ basin (b.pair Z) p q :=
  (P3.Paired.Pair.mapFunctor ℤ (reefswell _ p q)).map (b.pairs.map f)

lemma basinCoeff_bar (q : Nat.Primes) (h : Coeff.Designated f.hom g.hom) (i : ℤ) (a d : ℝ) :
    Bar ((b.basinCoeff p q f).f i) ((b.basinCoeff p q g).f i)
      ((b.lane Y i).beach p q a d) ((b.lane Z i).beach p q a d)
      ((b.lane T i).beach p q a d) :=
  Launch.beach p (b.hubSES f g h D₀ i a)
    (b.lane_hydrous p Y i) (b.lane_hydrous p Z i) (b.lane_hydrous p T i) q d

variable (q : Nat.Primes) (h : Coeff.Designated f.hom g.hom)
include h

private lemma coast_bar (i : ℤ) (d : ℝ) :
    Bar ((b.basinCoeff p q f).f i) ((b.basinCoeff p q g).f i)
      ((b.lane Y i).coast p q d) ((b.lane Z i).coast p q d)
      ((b.lane T i).coast p q d) :=
  Bar.join (fun _ _ r => beach_mono _ _ _ r d)
    (fun _ _ r => beach_mono _ _ _ r d) (fun _ _ r => beach_mono _ _ _ r d)
    (fun a => b.basinCoeff_bar p f g q h i a d)

private lemma inlet_bar (i : ℤ) (S : Finset Nat.Primes) :
    Bar ((b.basinCoeff p q f).f i) ((b.basinCoeff p q g).f i)
      ((b.lane Y i).inlet p q S) ((b.lane Z i).inlet p q S)
      ((b.lane T i).inlet p q S) := by
  unfold Shore.inlet
  split
  · exact Bar.join (ι := ℝᵒᵈ)
      ((b.lane Y i).coast_anti p q).dual_left
      ((b.lane Z i).coast_anti p q).dual_left
      ((b.lane T i).coast_anti p q).dual_left
      (fun d => b.coast_bar p f g q h i d)
  exact b.coast_bar p f g q h i _

end Basin

/-!
# Wedges

Pass to shallows and dunes (compact and open conditions).
For the remaining ingredient of Wedge, take an input on the
**whole trench** (independent of supports and chosen depths).
-/

@[expose] public section
namespace Basin

open Soundings Shore Glaze

variable (b : Basin) (p : Nat.Primes) {Y Z T : Primary} (f : Y ⟶ Z) (g : Z ⟶ T)

abbrev abyss (Y : Primary) : Cove (basin (b.pair Y) p p) :=
  ⟨_, stable_trench (b.pair Y) p p⟩

lemma abyss_map : Cove.Maps (b.abyss p Y) (b.abyss p Z) (b.basinCoeff p p f) :=
  fun i => (b.laneCoeff f i).mapsTo_oceanic p p

structure Windrose (Y : Primary) where
  R : CochainComplex b.R.sat.RAb ℤ
  residue : (b.abyss p Y).full ⟶ R

variable {b p}

def Windrose.Natural (f : Y ⟶ Z) (Y' : b.Windrose p Y) (Z' : b.Windrose p Z) (i : Y'.R ⟶ Z'.R) : Prop :=
  (b.abyss_map p f).full ≫ Z'.residue = Y'.residue ≫ i

variable (b)

lemma laneCoeff_allows (q : Nat.Primes) (i : ℤ) (d : ℝ) :
    (b.laneCoeff f i).Allows q d d :=
  (b.fits_hubCoeff D₀ f i).carry_allows (by simp)

structure Beachhead (s : Soundings) (S Ω : Finset Nat.Primes) (Y : Primary) : Prop where
  entry : Entry Ω Y
  seas : Seas (b.pair Y) S
  brisk : s.Brisk (b.pair Y)

namespace Beachhead

variable {b} (p) {s : Soundings} {S Ω : Finset Nat.Primes}
  (y : b.Beachhead s S Ω Y) (z : b.Beachhead s S Ω Z) (t : b.Beachhead s S Ω T)

abbrev compact (y : b.Beachhead s S Ω Y) (q) : Cove (basin (b.pair Y) p q) :=
  ⟨_, y.brisk.stable_shallows p q y.seas⟩

abbrev wide (y : b.Beachhead s S Ω Y) (q) : Cove (basin (b.pair Y) p q) :=
  ⟨_, y.seas.stable_dune p q⟩

lemma compact_map (q) : Cove.Maps (y.compact p q) (z.compact p q) (b.basinCoeff p q f) :=
  fun i => (b.laneCoeff_allows f q i _).coast p q

lemma wide_map (q) : Cove.Maps (y.wide p q) (z.wide p q) (b.basinCoeff p q f) :=
  fun i => Hom.mapsTo_inlet p q (fun _ => b.laneCoeff_allows f q i _)

abbrev exit : (y.wide p p).full ⟶ (b.abyss p Y).full :=
  (y.wide p p).stable.isSub.ofLE _ (P3.Paired.Pair.totals_mono _ (dune_le_trench S _ p p))

open _root_.HomologicalComplex HomologicalComplex

@[reassoc]
lemma exit_map : (y.wide_map p f z p).full ≫ z.exit p =
    y.exit p ≫ (b.abyss_map p f).full := by
  rw [← cancel_mono (b.abyss p Z).stable.isSub.ι, exit, exit, Category.assoc, Category.assoc]
  rw [IsSub.ofLE_ι, Cove.Maps.full, Cove.Maps.full, IsSub.restrict_ι,
    IsSub.restrict_ι, IsSub.ofLE_ι_assoc]

variable {p}

lemma fill (x : Guarded Ω) (p : Nat.Primes) (i : ℤ) :
    Ferries (fun q => ((zone (b.enter x y.entry) p).fin q).f i)
      (fun q => (y.compact p q).lan i) :=
  Ferries.mono
    ((b.lane_hydrous p Y i).beach_ferries Ω 0 (fun q => s.depth S i q))
    (fun q => (b.lane Y i).beach_le_coast p q 0 _)

abbrev wedge (y : b.Beachhead s S Ω Y) (Y' : b.Windrose p Y)
    (x : Guarded Ω) (hp : p ∈ Ω) :
    Wedge (⟨p,hp⟩ : Ω) (zone (b.enter x y.entry) p) where
  c q := y.compact p q
  o q := y.wide p q
  le q := shallows_le_dune s S (b.pair Y) p q
  fill i := y.fill x p i
  R := Y'.R
  residue := y.exit p ≫ Y'.residue

variable {f g} {Y' : b.Windrose p Y} {Z' : b.Windrose p Z} {T' : b.Windrose p T}
  {i : Y'.R ⟶ Z'.R} {j : Z'.R ⟶ T'.R}

abbrev map (k : Windrose.Natural f Y' Z' i) (x : Guarded Ω) (hp : p ∈ Ω) :
    Wedge.Hom (y.wedge Y' x hp) (z.wedge Z' x hp) :=
  let m := b.zoneMove x p y.entry z.entry f
  { G := m.G, B := m.B, L := m.L, arch := m.arch, fin := m.fin
    compact := fun q => y.compact_map p f z q
    wide := fun q => y.wide_map p f z q
    R := i
    residue := (y.exit_map_assoc p f z _).trans
      ((congrArg (y.exit p ≫ ·) k).trans (Category.assoc ..).symm) }

theorem ses (k : Windrose.Natural f Y' Z' i) (l : Windrose.Natural g Z' T' j)
    (h : Coeff.Designated f.hom g.hom) (h' : IsSES i j)
    (x : Guarded Ω) (hp : p ∈ Ω) :
    Wedge.SES (y.map z k x hp) (z.map t l x hp) :=
  let r := b.zoneMove_ses x p y.entry z.entry t.entry f g hp h
  { G := pair_ses r.G, B := pair_ses r.B
    L := fun q => pair_ses (r.L q)
    compact := fun q => Bar.cx
      (fun n => b.coast_bar p f g q h n (s.depth S n q))
      (y.compact_map p f z q) (z.compact_map p g t q)
    wide := fun q => Bar.cx
      (fun n => b.inlet_bar p f g q h n S)
      (y.wide_map p f z q) (z.wide_map p g t q)
    R := h' }

end Beachhead
end Basin
end
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
