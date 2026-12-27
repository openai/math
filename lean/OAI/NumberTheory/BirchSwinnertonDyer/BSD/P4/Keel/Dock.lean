module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keel.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tower.Milnor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ExactPairMore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Precision


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keel

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open SharedCat
open _root_.CategoryTheory CategoryTheory Limits Opposite Common P3 Raw Reverb

variable {C : Context} (V : Voyage C)
variable {H Q T : Type} [Group H] [Group Q] [Group T]
  [TopologicalSpace H] [TopologicalSpace Q] [TopologicalSpace T]

structure Dock (ι : H →ₜ* Q) where
  n : Node
  room : V.Room n
  seat : Seat n ι
  full : seat.full = true

abbrev Voyage.localDock (v : Place ℚ) : Dock V v.loc :=
  ⟨_, V.laur v, ratLaur v, rfl⟩

namespace Dock
variable {V} {ι : H →ₜ* Q} (D : Dock V ι) (r : Dial ι T) {L M N : FRep T}

abbrev here := D.seat.force D.full

abbrev ship (M : FRep T) : Ship V := ⟨D.n, D.room, D.here.station r M, rfl⟩
abbrev rig (M : FRep T) := (D.ship r M).rig

abbrev lanes : FRep T ⥤ Paired.Pair (Curr C) ℤ where
  obj M := (D.rig r M).pair
  map f := (D.rig r _).wire (D.rig r _) (D.here.coeff r f)
  map_id M := (D.rig r M).wire_refl
  map_comp {L M N} f g := (D.rig r L).wire_trans (D.rig r M) (D.rig r N)
    (D.here.coeff r f) (D.here.coeff r g)

instance : (D.lanes r).Additive where
  map_add {M N} f g := by
    let a k := (D.ship r M).cable (D.ship r N) (D.here.coeff r k)
    let x := D.rig r M
    let y := D.rig r N
    refine x.arrow_eq y (a (f + g)) (x.arrow y (a f) + x.arrow y (a g)) fun n i => ?_
    rw [Paired.Pair.add_f, Preadditive.comp_add, (x.inter ..).give, (x.inter ..).give,
      ← Preadditive.add_comp]
    refine congrArg (· ≫ _) ?_
    exact NatTrans.congr_app ((D.here.system V.D r).map_add (f := f) (g := g)).symm
      ((D.ship r M).spoke (V.P.cell 0 n i))

/-- Finite coefficient complex. -/
abbrev course := D.lanes r ⋙ Splice.air (Curr C)

abbrev axis (M : FRep T) :
    Axis Pro.const (coil V.D V.e (D.here.station r M)) ((D.course r).obj M) :=
  (D.rig r M).axis

lemma square (f : M ⟶ N) :
    (D.axis r M).Square (D.axis r N)
      (coilMap V.D V.e (D.here.coeff r f)) ((D.course r).map f) :=
  (D.rig r M).square (D.rig r N) (D.here.coeff r f)

lemma ses_lanes {f : L ⟶ M} {g : M ⟶ N} (h : FRep.SES f g) :
    IsSES ((D.lanes r).map f) ((D.lanes r).map g) :=
  (D.rig r L).isSES (D.rig r M) (D.rig r N)
    ((D.ship r L).cable (D.ship r M) (D.here.coeff r f))
    ((D.ship r M).cable (D.ship r N) (D.here.coeff r g))
    (fun a => (D.here.system_isSES V.D r h).app ((D.ship r L).spoke a))

lemma epi_lanes (f : M ⟶ N) (h : Function.Surjective f.hom) :
    Epi ((D.lanes r).map f) := by
  let g := (FRep.forgetAb T).map f
  have : Epi g.hom := (ModuleCat.epi_iff_surjective _).mpr h
  let K : FAb := ⟨kernel g.hom, Finite.of_injective _
    ((ModuleCat.mono_iff_injective (kernel.ι g.hom)).mp inferInstance)⟩
  let k : K ⟶ M.ab := ⟨kernel.ι g.hom⟩
  have hk : IsSES k.hom g.hom := .kernel _
  apply (D.rig r M).epi (D.rig r N) ((D.ship r M).cable (D.ship r N) (D.here.coeff r f))
  intro a
  let w := (D.ship r M).spoke a
  change Epi ((((D.seat.force D.full).system V.D r).map f).app w)
  rw [D.seat.system_map_app]
  exact (V.D.view_isSES _ _ (Wheel.valid w) hk).epi

lemma ses_course {f : L ⟶ M} {g : M ⟶ N} (h : FRep.SES f g) :
    IsSES ((D.course r).map f) ((D.course r).map g) := by
  exact ((D.ses_lanes r h).map (Paired.Pair.complexFunctor ..)).map CochainComplex.down

lemma epi_course (f : M ⟶ N) (h : Function.Surjective f.hom) :
    Epi ((D.course r).map f) := by
  have := D.epi_lanes r f h
  exact inferInstanceAs (Epi ((Splice.air _).map ((D.lanes r).map f)))

end Dock

variable (p : Nat.Primes)

open Replay

/-- The precision tower on coefficients. -/
def shades : LRep p T ⥤ ℕᵒᵖ ⥤ FRep T :=
  Precision.restrict _ (LRep.modTower _ _ ⋙ post ℕᵒᵖ CRep.abFunctor)
    (fun M n => (reduced M.obj n.unop).property)

instance : (shades p (T := T)).Additive where
  map_add := by
    intro _ _ f g
    exact NatTrans.ext <| funext fun n => (finiteRep T).hom_ext
      (NatTrans.congr_app ((LRep.modTower p T ⋙ post ℕᵒᵖ CRep.abFunctor).map_add
        (f := f) (g := g)) n)

section Limit

variable {A : Type*} [Category* A]

abbrev levels (F : FRep T ⥤ A) := (Precision.attach (shades p)).obj F

variable [HasLimitsOfShape ℕᵒᵖ A]

/-- Pass to lattice coefficients by limits over precisions. -/
def extend : (FRep T ⥤ A) ⥤ (LRep p T ⥤ A) :=
  Precision.attach (shades p) ⋙ (Functor.whiskeringRight ..).obj lim

abbrev leg (F : FRep T ⥤ A) (M : LRep p T) (n : ℕ) :
    ((extend p).obj F).obj M ⟶ F.obj (reduced M.obj n) :=
  limit.π ((levels p F).obj M) (op n)

lemma leg_square {F G : FRep T ⥤ A} (f : F ⟶ G) (M : LRep p T) (n : ℕ) :
    ((extend p).map f).app M ≫ leg p G M n = leg p F M n ≫ f.app _ :=
  limMap_π _ _

lemma naturality_leg (F : FRep T ⥤ A) {M N : LRep p T} (g : M ⟶ N) (n : ℕ) :
    ((extend p).obj F).map g ≫ leg p F N n = leg p F M n ≫ F.map (reducedMap g.hom n) :=
  limMap_π _ _

open scoped Splice in
instance [Abelian A] (F : FRep T ⥤ A) [F.Additive] : ((extend p).obj F).Additive :=
  inferInstanceAs (shades p ⋙ post ℕᵒᵖ F ⋙ lim).Additive

end Limit

private lemma lim_ses {A : Type*} [Category* A] [Abelian A]
    [HasCountableLimits A] [Replete A] [CountableAB4Star A]
    {X Y Z : ℕᵒᵖ ⥤ CochainComplex A ℤ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ∀ n, IsSES (f.app n) (g.app n)) (hx : ∀ n, Epi (Tower.step X n)) :
    IsSES (limMap f) (limMap g) := by
  refine .of_f (fun i => ?_)
  let F := HomologicalComplex.eval A (ComplexShape.up ℤ) i
  apply IsSES.of_limMap (isLimitOfPreserves F (limit.isLimit X))
    (isLimitOfPreserves F (limit.isLimit Y)) (isLimitOfPreserves F (limit.isLimit Z))
    (Functor.whiskerRight f F) (Functor.whiskerRight g F)
  · exact (Tower.shortExact_lim (IsSES.of_app (fun n => (h n).map F)).shortExact
      (Tower.acyclic_of_epi (fun n => inferInstanceAs <| Epi (F.map (Tower.step X n))))).ses
  · intro n
    simpa only [Functor.map_comp] using! F.congr_map (limMap_π f n)
  · intro n
    simpa only [Functor.map_comp] using! F.congr_map (limMap_π g n)

namespace Dock

variable {V} {ι : H →ₜ* Q} (D : Dock V ι) (r : Dial ι T)

abbrev cruise := (extend p).obj (D.course r)

variable {p}

abbrev cone (M : LRep p T) := limit.cone ((levels p (D.course r)).obj M)

lemma converges (M : LRep p T) : Converges (D.cone r M) where
  limit := ⟨limit.isLimit _⟩
  epi n := D.epi_course r (descend M.obj (homOfLE (Nat.le_add_right n 1)).op)
    (M.obj.modPowDesc_surjective (Nat.le_add_right n 1))

lemma ses_cruise {L M N : LRep p T} {f : L ⟶ M} {g : M ⟶ N}
    (h : CRep.StrictSES f.hom g.hom) :
    IsSES ((D.cruise p r).map f) ((D.cruise p r).map g) :=
  lim_ses ((levels p (D.course r)).map f) ((levels p (D.course r)).map g)
    (fun n => D.ses_course r (f := reducedMap f.hom n.unop) (g := reducedMap g.hom n.unop)
      (IsSES.of_module
        (h.modPow n.unop).injective (h.modPow n.unop).exact (h.modPow n.unop).surjective))
    (D.converges r L).epi

end Dock

variable {V}

namespace Ship.Weave

variable {X Y Z A : Ship V} (x : X.Weave) (y : Y.Weave) (a : A.Weave) (z : Z.Weave)

lemma hawser_square (f : Route X.here Y.here) (g : Route Y.here Z.here)
    (h : Route X.here A.here) (k : Route A.here Z.here)
    (w : f.trans g = h.trans k) :
    x.hawser y f ≫ y.hawser z g = x.hawser a h ≫ a.hawser z k := by
  rw [← hawser_trans, ← hawser_trans, w]

abbrev iso (f : Route X.here Y.here) (g : Route Y.here X.here)
    (w : f.trans g = .refl _) (t : g.trans f = .refl _) :
    x.complex ≅ y.complex where
  hom := x.hawser y f
  inv := y.hawser x g
  hom_inv_id := by rw [← hawser_trans, w, hawser_refl]
  inv_hom_id := by rw [← hawser_trans, t, hawser_refl]

end Ship.Weave

namespace Dock

variable {ι : H →ₜ* Q} (D : Dock V ι) (r : Dial ι T)

/-! ## Gauge change -/

open TopologicalSpace
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [TotallyDisconnectedSpace Q] [SecondCountableTopology Q]
  [CompactSpace H] (h : Function.Injective ι)

abbrev gaugeObj (M : FRep T) :
    (D.course r).obj M ≅ (D.course (.std _ h)).obj (M.res r.hom) :=
  (D.rig r M).iso (D.rig (.std _ h) (M.res r.hom))
    (D.here.toStd r h M) (D.here.ofStd r h M) rfl rfl

abbrev gauge : D.course r ≅ FRep.resFunctor r.hom ⋙ D.course (.std _ h) :=
  NatIso.ofComponents (D.gaugeObj r h) fun {M N} f =>
    (D.rig r M).hawser_square (D.rig r N) (D.rig (.std _ h) (M.res r.hom))
      (D.rig (.std _ h) (N.res r.hom))
      (D.here.coeff r f) (D.here.toStd r h N)
      (D.here.toStd r h M) (D.here.coeff _ ((FRep.resFunctor r.hom).map f)) rfl

lemma gauge_square (M : FRep T) :
    (D.axis r M).Square (D.axis (.std _ h) _) (coilMap V.D V.e (D.here.toStd r h M))
      ((D.gauge r h).hom.app M) :=
  (D.rig r M).square (D.rig (.std _ h) (M.res r.hom)) (D.here.toStd r h M)

abbrev gaugeLimit :
    D.cruise p r ≅ LRep.resFunctor p r.hom ⋙ D.cruise p (.std _ h) :=
  (extend p).mapIso (D.gauge r h)

end Dock

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keel
