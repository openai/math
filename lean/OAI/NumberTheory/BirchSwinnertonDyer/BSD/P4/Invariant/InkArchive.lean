module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.FleetInk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reflect


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Depth P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore OpenPort P3.Vol

/-!
## The supported PM category
-/

/-- Arithmetic slots supported in the footprint, with supported PM arrows. -/
structure InkPM (C : Context) where
  raw : L C.R
  over : selvage C raw

namespace InkPM

variable {C : Context}

abbrev obj (X : InkPM C) := pagePM C X.raw

@[instance_reducible]
def Hom (X Y : InkPM C) : AddSubgroup (X.obj ⟶ Y.obj) where
  carrier := {f | PMInk C X.raw Y.raw f}
  zero_mem' := .zero
  add_mem' := PMInk.add
  neg_mem' := PMInk.neg

instance : Category (InkPM C) where
  Hom X Y := Hom X Y
  id X := ⟨𝟙 _, PMInk.id X.over⟩
  comp f g := ⟨f.val ≫ g.val, PMInk.comp f.property g.property⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

theorem hom_ext {X Y : InkPM C} {f g : X ⟶ Y} (h : f.val = g.val) : f = g :=
  Subtype.ext h

theorem ink {X Y : InkPM C} (f : X ⟶ Y) : PMInk C X.raw Y.raw f.val := f.property

instance : Preadditive (InkPM C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Hom X Y))
  add_comp _ _ _ f g h := hom_ext (Preadditive.add_comp _ _ _ f.val g.val h.val)
  comp_add _ _ _ f g h := hom_ext (Preadditive.comp_add _ _ _ f.val g.val h.val)

@[instance_reducible]
def ambient (C : Context) : InkPM C ⥤ PMCat (Ban ℝ C.R.P.up) where
  obj X := X.obj
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (ambient C).Faithful where
  map_injective := hom_ext

instance : (ambient C).Additive where
  map_add := by intros; rfl

abbrev lift {X Y : InkPM C} {f} (h : PMInk C X.raw Y.raw f) : X ⟶ Y := ⟨f,h⟩

open Rope P3.Paired

variable {B : Basin}

/-!
## Star system
-/

section

variable (c : Cove B) (U : Entries c.S)

/-- Supported star coordinates. -/
abbrev star (a : c.Test) : InkPM B.toContext := ⟨_, seat_over c U a⟩

/-- Supported star system. -/
@[instance_reducible]
def slice : Slice c.domain (InkPM B.toContext) where
  obj := star c U
  arr h := lift (pmY_ink c U (.arr h))
  cut a s := lift (pmY_cut_ink c U a s)
  inv h := lift (pmY_ink c U (.inv _ h))

theorem slice_laws : (slice c U).Laws :=
  .of_map (ambient _) (c.pmY_laws U).toLaws

theorem slice_split : (slice c U).Split := by
  intro a b h
  obtain ⟨e,he⟩ := pmY_shrink_ink c U h
  exact ⟨⟨⟨lift he, hom_ext e.id⟩⟩⟩

@[instance_reducible]
def sliceCoeff {U V : Entries c.S} (f : U ⟶ V) (a : c.Test) :
    (slice c U).obj a ⟶ (slice c V).obj a :=
  lift (pmYCoeff_ink c f a)

/-- Coefficient sequences split already on supported stars. -/
theorem slice_delivery {U V W : Entries c.S} (f : U ⟶ V) (g : V ⟶ W)
    (h : Coeff.Designated f.hom.hom g.hom.hom) (a : c.Test) :
    Wide.Splits (sliceCoeff c f a) (sliceCoeff c g a) := by
  have split : ∃ e : Wide.Splitting ((c.pmYCoeff f).app a) ((c.pmYCoeff g).app a),
      PMInk B.toContext (seatTag c V a) (seatTag c U a) e.r ∧
      PMInk B.toContext (seatTag c W a) (seatTag c V a) e.s := by
    rw [c.pmYCoeff_flash,c.pmYCoeff_flash]
    obtain ⟨e,r,s⟩ := deliveryY _ (c.bay a) f.hom g.hom h 0 (opens c.S) 0 (arch_mem_opens _)
    exact ⟨(e.map (lit _)).map _, PMInk.staticMap (.litMap r), PMInk.staticMap (.litMap s)⟩
  obtain ⟨e,r,s⟩ := split
  exact splits_of_lift (ambient _) e (lift r) (lift s) rfl rfl

end

/-!
## Fleet
-/

variable (F : Fleet B) (U : Entries F.S)

/-- Supported recurrence data. -/
@[instance_reducible]
def sys : Sys F.P (InkPM B.toContext) where
  toSlice := (slice F.cove U).rename F.route
  direct h := lift (step_ink F U (.direct _ h))
  branch h := lift (step_ink F U (.branch _ _ _ h))

theorem split : (sys F U).Split :=
  (slice_split F.cove U).rename _

-- Avoid unnecessary unfolding in the definitional-equality checks of
-- the lifted PM data.
attribute [local irreducible] Mat.comp flashMap

theorem laws : (sys F U).Laws :=
  .of_map (ambient _) (F.laws U)

/-- Supported recurrence coefficient map. -/
@[instance_reducible]
def coeff {U V : Entries F.S} (f : U ⟶ V) : sys F U ⟶ sys F V :=
  Sys.Hom.lift (ambient _) (F.coeff f) (fun _ => sliceCoeff F.cove f _) (fun _ => rfl)

/-!
## Archive in compressed lanes
-/

/-- Supported lane coordinates. -/
abbrev lane (n : ℤ) : InkPM B.toContext := ⟨_, laneTag_over F U n⟩

/-- Supported lane compression. -/
@[instance_reducible]
def lines : Lines (sys F U) (lane F U) where
  give n i := lift (give_ink F U n i)
  take n i := lift (take_ink F U n i)

@[instance_reducible]
def blocks : Blocks (lane F U) where
  a n := lift (blocks_ink F U .a n)
  b n := lift (blocks_ink F U .b n)
  c n := lift (blocks_ink F U .c n)
  p n := lift (blocks_ink F U .p n)

@[instance_reducible]
def panel : Panel F.P (Entries F.S) (InkPM B.toContext) where
  sys := sys F
  coeff f := coeff F f
  lane := lane F
  lines := lines F
  blocks := blocks F
  op f n := lift (laneCoeff_ink F f n)

@[instance_reducible]
def basePanel : Panel F.P (Entries F.S) (PMCat (Ban ℝ B.R.P.up)) where
  sys := F.sys
  coeff f := F.coeff f
  lane := F.lane
  lines := F.lines
  blocks U := (F.pair U).blocks
  op f := F.laneCoeff f

private theorem baseValid : (basePanel F).Valid (program F.P) where
  full := F.full
  isDiff U := (F.pair U).isDiff
  realizes := F.realizes
  comm f := (F.archive.map f).comm
  id := F.laneCoeff_id
  comp := F.laneCoeff_comp
  add := F.laneCoeff_add
  inter := F.inter

theorem panel_ambient : (panel F).map (ambient _) = basePanel F := by
  rfl

theorem valid : (panel F).Valid (program F.P) :=
  .of_map (ambient _) (by rw [panel_ambient]; exact baseValid F)

/-- The recurrence archive in supported slots. -/
abbrev archive := (valid F).archive

theorem archive_ambient : archive F ⋙ Pair.mapFunctor ℤ (ambient _) = F.archive :=
  (valid F).archive_map _ (baseValid F) (panel_ambient F)

theorem full : (lines F U).Full := (valid F).full U

theorem realizes : (program F.P).Realizes ((archive F).obj U) (lines F U) :=
  (valid F).realizes U

theorem inter {U V : Entries F.S} (f : U ⟶ V) :
    (lines F U).Inter (lines F V) (coeff F f) ((archive F).map f).f :=
  (valid F).inter f

/-- Designated splitting on each supported lane, via natural retraction through stars. -/
theorem splits : OpenPort.Splits (archive F) := by
  intro T h n
  refine (full F _).splitting (full F _) (full F _) (inter F T.f)
    (inter F T.g) n (fun i => ?_)
  obtain ⟨s⟩ := slice_delivery F.cove T.f T.g h (F.cell 0 n i)
  exact ⟨s.zero, ⟨⟨s.r,s.s,s.i_r,s.s_p,s.total⟩⟩⟩

end InkPM
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant
