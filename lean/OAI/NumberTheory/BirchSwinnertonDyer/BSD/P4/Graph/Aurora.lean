module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Twin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Temper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Lat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Sum

/-!
# Transport to archimedean propagation

Objects in nonnegative depths suffice for our pairs and flights,
so we have archimedean functoriality with values in ordinary
propagation objects (not just mixed).

Here we transport the muted reduction, and show how to apply it
just as well if we have first inserted a local marking column.

We also give the winding-measure argument through reduction,
assuming availability of transports (foldability of various legs
and ghost pivot property).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Graph

open P3 Vol Paired Depth Rec Fold Compare

variable {P : Probe.{0}} [P.Saturated]

abbrev corona (P : Probe.{0}) [P.Saturated] :=
  SCat.forget (Lat.tameSys P) Regime.H ⋙ (Lat.visible P).mixedFunctor

abbrev Day (X : Strong P) := X.seq.toShape.Nonneg

abbrev sun (X : Strong P) := unmixObj ((corona P).obj X)

section
variable {X Y Z : Strong P}

abbrev shine (h : Day X) (f : X ⟶ Y) : sun X ⟶ sun Y :=
  unmix (A := (corona P).obj X) h ((corona P).map f)

lemma shine_id (h : Day X) : shine h (𝟙 _) = 𝟙 _ :=
  congrArg (unmix _) ((corona P).map_id _)


lemma shine_comp (hx : Day X) (hy : Day Y) (f : X ⟶ Y) (g : Y ⟶ Z) :
    shine hx (f ≫ g) = shine hx f ≫ shine hy g :=
  congrArg (unmix _) ((corona P).map_comp f g)

lemma shine_sub (h : Day X) (f g : X ⟶ Y) :
    shine h (f - g) = shine h f - shine h g :=
  congrArg (unmix _) ((corona P).map_sub)

lemma shine_zero (h : Day X) : shine h (0 : X ⟶ Y) = 0 :=
  congrArg (unmix _) ((corona P).map_zero ..)

end

@[instance_reducible]
def sunrise (P : Probe.{0}) [P.Saturated] : Strip (Day (P := P)) ⥤ PropCat (Ban ℝ P) where
  obj X := sun X.val
  map {X} _ f := shine X.good f
  map_id _ := shine_id _
  map_comp _ _ := shine_comp _ _ _ _

instance : (sunrise P).Additive where
  map_add {X} := congrArg (unmix (A := (corona P).obj X.val) X.good) ((corona P).map_add)

abbrev noon (P : Probe.{0}) [P.Saturated] := sunrise P ⋙ PropCat.complexify P

namespace Seed

lemma day (x : Seed P) : Day x.under := fun _ => le_refl 0

lemma arch {x y : Seed P} (f : x ⟶ y) :
    Dot.val (shine (day x) ((plant P).map f)) = ((forget P).map f).arch := rfl

end Seed

section
variable {C : Type*} [Category* C] [Preadditive C]

namespace Flight

variable {X S N : ℤ → C} (G : Flight X S N)
  {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]

lemma atStart_image (h : G.AtStart) : (G.image F).AtStart where
  deep i hi := F.map_isZero (h.deep i hi)
  aux i hi := F.map_isZero (h.aux i hi)
  finite i hi := F.map_isZero (h.finite i hi)

lemma map_mapAt (s : Sums X) (n : Sums N) (i : ℤ) :
    F.map (G.mapAt s n i) =
      (G.image F).mapAt (fun j => (s j).image F) (fun j => (n j).image F) i := by
  rw [mapAt, BinSum.image_map, F.map_comp, F.map_comp, mapAt,
    ← image_head, ← image_echo]
  rfl

variable (x y : Blocks X) (s : Sums X)

lemma fits_replace (h : G.AtStart) (g : G.Fits x)
    (e : ∀ i, i ≠ 0 → y.d s i = x.d s i) :
    G.Fits y := by
  intro i
  by_cases hi : i = 0
  · subst i
    exact (h.deep 0 le_rfl).eq_of_src ..
  rw [← y.inr_d_πecho s, e i hi, x.inr_d_πecho]
  exact g i

lemma red_d_congr (t : Sums S) (n : Sums N) (i)
    (e : x.d s i = y.d s i) :
    (G.red x).d n i = (G.red y).d n i := by
  rw [G.red_d _ t, G.red_d _ t, G.stable_d _ s, G.stable_d _ s, e]

/-- Effect of the reduction in degree zero, using only `mapAt`.
This allows variation of the column. -/
lemma first_effect (h : G.AtStart) (hx : IsDiff x) (g : G.Fits x)
    (t : Sums S) (n : Sums N) :
    G.mapAt s n 0 ≫ (G.red x).d n 0 = x.d s 0 ≫ G.mapAt s n 1 := by
  let m := G.move x s t n hx g
  have e (i) (hi : i ≤ 0) : m.hom (i+1) = G.mapAt s n (i+1) :=
    h.hom_zero _ _ _ _ _ _ i hi
  erw [← e (-1) (by decide), ← e 0 le_rfl]
  exact (m.commute_hom 0).symm

end Flight

lemma Strip.zero_of {p : C → Prop} {A : Strip p} (ha : IsZero A.val) : IsZero A := by
  rw [IsZero.iff_id_eq_zero]
  exact ha.eq_of_src (𝟙 _) _

lemma Strip.Skyline.atStart {X S N : ℤ → C} {p : C → Prop}
    {G : Flight X S N} (h : Strip.Skyline p G)
    (b : G.AtStart) : h.here.AtStart where
  deep i hi := Strip.zero_of (b.deep i hi)
  aux i hi := Strip.zero_of (b.aux i hi)
  finite i hi := Strip.zero_of (b.finite i hi)

lemma Strip.Zone.map_d {p : C → Prop} {A : Slots C} (h : Strip.Zone p A)
    (x : Blocks A.lane) (i : ℤ) :
    (valF p).map ((blocks h.lane x).d h.here.sum i) = x.d A.sum i :=
  Blocks.map_d ..

end

lemma shining_zero {x : Strong P} (d : Day x) (h : IsZero x) : IsZero (sun x) :=
  (sunrise P).map_isZero (Strip.zero_of (A := ⟨x,d⟩) h)

/-! ## Complexified winding -/

section

abbrev zenith (X : Strong P) := (PropCat.complexify P).obj (sun X)
abbrev high {X Y : Strong P} (h : Day X) (f : X ⟶ Y) := (PropCat.complexify P).map (shine h f)
abbrev clearDay (X : Lane P) := ∀ i, Day (X i)
abbrev tops (X : Lane P) := fun i => zenith (X i)

namespace Strip.Zone

variable {A : Slots (Strong P)} (h : Zone Day A)

abbrev bright := h.here.image (sunrise P)
abbrev brightD (d : Rising A) : Rising h.bright := fun i => shine (h.term i) (d i)

abbrev crest := h.here.image (noon P)
abbrev slope (d : Rising A) : Rising h.crest := fun i => high (h.term i) (d i)

end Strip.Zone
end

namespace Flight

variable {X S N : Lane P} {G : Flight X S N}

namespace Economy

variable (h : Economy G)

include h in
lemma skyline : Strip.Skyline Day G :=
  ⟨h.initial.warm,h.stable.warm,h.final.warm,h.port.warm,h.resi.warm,h.aux.warm⟩

abbrev rise : Flight (tops X) (tops S) (tops N) := h.skyline.here.image (noon P)

structure Temper (h : Economy G) (s : Speed) : Prop where
  transit : Transit h.rise s
  ghost (i) : Ghost (folded _ _ s s .id (fun n => (h.rise.A n).hom) i)

end Economy
end Flight

lemma Seed.dayZone (N : Slots (Seed P)) : Strip.Zone Day (raised N) :=
  ⟨fun _ => day _,fun _ => day _⟩

namespace Pre

variable {R : Slots (Strong P)}

/-- Replace the zero column locally at infinity. We require the
result still to be a differential. -/
structure Dawn (a : Pre R) where
  sky : Strip.Zone Day a.X
  d : Rising sky.bright
  sq : Square d
  unchanged : ∀ i, i ≠ 0 → d i = sky.brightD a.d i

abbrev Dawn.x {a : Pre R} (l : Dawn a) : Blocks l.sky.bright.lane :=
  .ofD _ l.d

end Pre

namespace Reduction

variable {R : Slots (Seed P)} {a : Pre (Seed.raised R)}
  {sl : Sleeve R} (k : Reduction a sl) (l : a.Dawn)

abbrev g := k.economy.skyline.here.image (sunrise P)
abbrev bay := (Seed.dayZone k.N).bright
abbrev lit := k.g.red l.x
abbrev litD : Rising k.bay := (k.lit l).d k.bay.sum

lemma sunStart : k.g.AtStart :=
  Flight.atStart_image _ _ (k.economy.skyline.atStart k.start)

abbrev dark := (Strip.blocks k.ready.initial.warm a.x).map (sunrise P)

lemma changed (i) (hi : i ≠ 0) : l.x.d l.sky.bright.sum i = k.dark.d l.sky.bright.sum i := by
  rw [Pre.Dawn.x, Blocks.d_ofD, l.unchanged i hi]
  have e := l.sky.map_d a.x i
  rw [Strip.Zone.brightD, a.d_eq, ← e]
  exact Blocks.map_d (sunrise P) (Strip.blocks l.sky.lane a.x) l.sky.here.sum i

lemma sunFit : k.g.Fits l.x :=
  Flight.fits_replace _ _ _ _ k.sunStart
    (Flight.fits_image _ _ (k.economy.skyline.fits k.fit)) (k.changed l)

lemma lit_unchanged (i) (hi : i ≠ 0) :
    k.litD l i =
      shine (Seed.day _) ((k.flight.red a.x).d (Seed.raised k.N).sum i) := by
  let : HasBinaryBiproducts (PropCat (Ban ℝ P)) :=
    hasBinaryBiproducts_of_finite_biproducts _
  have red : k.g.red k.dark =
      (Strip.blocks k.economy.final.warm (k.flight.red a.x)).map (sunrise P) :=
    (k.economy.skyline.here.map_red (sunrise P)
      (Strip.blocks k.economy.skyline.initial a.x)).symm.trans
      (congrArg (Blocks.map (sunrise P)) (k.economy.skyline.red a.x).symm)
  unfold litD lit
  rw [Flight.red_d_congr _ _ _ _ (std _) _ _ (k.changed l i hi), red,
    ← (Seed.dayZone k.N).map_d]
  exact (Blocks.map_d (sunrise P) _ (Seed.dayZone k.N).here.sum i).symm

lemma lit_mapAt (i) (hi : i ≤ 0) :
    shine (l.sky.term _) (k.move.hom (i+1)) = k.g.mapAt l.sky.bright.sum k.bay.sum (i+1) := by
  have e : k.move.hom (i+1) = k.flight.mapAt a.X.sum (Seed.raised k.N).sum (i+1) :=
    k.start.hom_zero _ _ _ _ _ _ i hi
  rw [e]
  exact k.economy.skyline.here.map_mapAt (sunrise P)
    l.sky.here.sum (Seed.dayZone k.N).here.sum (i+1)

/-- The first differential after reduction matches the
first differential before, on the nose, via the movement arrows
for the muted pair. -/
lemma lit_first :
    shine (l.sky.term _) (k.move.hom 0) ≫ k.litD l 0 =
      l.d 0 ≫ shine (l.sky.term _) (k.move.hom 1) := by
  let : HasBinaryBiproducts (PropCat (Ban ℝ P)) :=
    hasBinaryBiproducts_of_finite_biproducts _
  erw [k.lit_mapAt l (-1) (by decide), k.lit_mapAt l 0 le_rfl, ← Blocks.d_ofD _ l.d 0]
  exact k.g.first_effect l.x l.sky.bright.sum k.sunStart
    (Blocks.isDiff_ofD _ _ l.sq) (k.sunFit l) (std _) k.bay.sum

/-- Transport of the complexified volume through reduction,
assuming estimates for the reduction pivot and foldability of the
legs (Temper). -/
lemma lit_measure {s : Speed} (h : k.economy.Temper s) {c : ℝ}
    (m : Measure s ((k.lit l).map (PropCat.complexify P)) c) :
    Measure s (l.x.map (PropCat.complexify P)) c := by
  apply h.transit.measure (k.g.fits_image (PropCat.complexify P) (k.sunFit l))
    k.slim.stack_finite h.ghost
  unfold lit at m
  rw [Flight.map_red] at m
  exact m

end Reduction
end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
