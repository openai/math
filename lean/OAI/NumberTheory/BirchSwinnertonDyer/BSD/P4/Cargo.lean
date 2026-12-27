module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.InkFlag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Port.Haven
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Whole


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rope.Script.Raw

open _root_.CategoryTheory CategoryTheory Limits P3.Paired

variable {P : Config} {C : Type*} [Category* C] [Preadditive C]
    {X Y : Sys P C} {s : Script P} (x : s.Raw X) (y : s.Raw Y)

theorem arrow_add {f g h : X ⟶ Y} (add : ∀ a, h.app a = f.app a + g.app a) :
    x.arrow y h = x.arrow y f + x.arrow y g := by
  apply x.arrow_ext
  intro n i
  rw [Pair.add_f,Preadditive.comp_add,(x.inter ..).give,(x.inter ..).give,(x.inter ..).give,
    add,Preadditive.add_comp]

theorem corner (t : Tag) (n : ℤ) (i : Center n) (j : Center (t.dst n)) :
    x.lines.give n i ≫ (x.pair.blocks - Blocks.basic _).get t n ≫ x.lines.take _ j =
      X.run (s.delta t n) i j := by
  rw [x.realizes.blocks, Script.blocks,add_sub_cancel_left,Script.perturbation_get,
    ← Category.assoc,Preadditive.comp_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Preadditive.comp_sum,Preadditive.sum_comp,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [x.whole.self_assoc,Category.assoc,x.whole.self,Category.comp_id]
    · intro k _ h
      rw [x.whole.self_assoc,Category.assoc,x.whole.off h,comp_zero]
  · intro k _ h
    simp only [Preadditive.comp_sum,x.whole.off_assoc h.symm,zero_comp,Finset.sum_const_zero]

end BSD.P4.Rope.Script.Raw

namespace BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Limits P3.Paired P3.Vol Rope Depth OpenPort

attribute [local instance_reducible] Tag.dst
attribute [local irreducible] Mat.comp flashMap

namespace InkPM

variable {B : Basin} (F : Fleet B) {C : Type*} [Category* C] (J : InkPM B.toContext ⥤ C)

abbrev trip (U) := (sys F U).map J

abbrev ticket {U V} (f : U ⟶ V) : trip F J U ⟶ trip F J V :=
  (coeff F f).map J

theorem ticket_id (U) : ticket F J (𝟙 U) = 𝟙 _ :=
  Sys.hom_ext fun a =>
    (congrArg J.map (show (coeff F (𝟙 U)).app a = 𝟙 _ from hom_ext
      (congrArg (fun f => f.app (a.rename F.route)) (F.cove.pmYs.map_id U)))).trans (J.map_id _)

theorem ticket_comp {U V W} (f : U ⟶ V) (g : V ⟶ W) :
    ticket F J (f ≫ g) = ticket F J f ≫ ticket F J g :=
  Sys.hom_ext fun a =>
    (congrArg J.map (show (coeff F (f ≫ g)).app a = (coeff F f).app a ≫ (coeff F g).app a
      from hom_ext (congrArg (fun f => f.app (a.rename F.route)) (F.cove.pmYs.map_comp f g)))).trans (J.map_comp _ _)

theorem ticket_add_app [Preadditive C] [J.Additive] {U V} (f g : U ⟶ V) (a) :
    (ticket F J (f + g)).app a = (ticket F J f).app a + (ticket F J g).app a :=
  (congrArg J.map (show (coeff F (f + g)).app a = (coeff F f).app a + (coeff F g).app a
    from hom_ext (congrArg (fun f => f.app (a.rename F.route)) (F.cove.pmYs.map_add (f := f) (g := g))))).trans J.map_add

end InkPM

variable (B : Basin) (d : Port) (U : Entries d.S)

/-- Supported stars at endpoints. -/
abbrev cratePM (n : ℤ) (i : Center n) :=
  (InkPM.sys (d.fleet B) U).cell 0 n i

abbrev crate (n : ℤ) (i : Center n) :=
  (InkPM.lamp _).obj (cratePM B d U n i)

/-- Whole-star lanes. -/
@[instance_reducible]
def hold (n : ℤ) := DCat.sum (crate B d U n)

namespace Cargo

abbrev system := InkPM.trip (d.fleet B) (InkPM.lamp _) U

abbrev coeff {U V : Entries d.S} (f : U ⟶ V) : system B d U ⟶ system B d V :=
  InkPM.ticket (d.fleet B) (InkPM.lamp _) f

@[instance_reducible]
def lines : Lines (system B d U) (fun n => (hold B d U n).obj) where
  give n := (hold B d U n).ι
  take n := (hold B d U n).π

theorem whole : (lines B d U).Whole where
  self n := (hold B d U n).ι_π_self
  off {n _ _} := (hold B d U n).ι_π_ne
  total n := (hold B d U n).total

theorem sound : (program (d.fleet B).P).Sound (system B d U) :=
  program_sound ((InkPM.laws (d.fleet B) U).map _) ((InkPM.split (d.fleet B) U).map _)

@[instance_reducible]
def stow : (program (d.fleet B).P).Raw (system B d U) :=
  (sound B d U).rawOn (whole B d U)

@[instance_reducible]
def carry : Entries d.S ⥤ Pair (EntCat (InkCat B.toContext)) ℤ where
  obj U := (stow B d U).pair
  map f := (stow B d _).arrow (stow B d _) (InkPM.ticket (d.fleet B) _ f)
  map_id U := by rw [InkPM.ticket_id, Script.Raw.arrow_id]
  map_comp f g := by rw [InkPM.ticket_comp, Script.Raw.arrow_arrow]

instance : (carry B d).Additive where
  map_add := Script.Raw.arrow_add _ _ (InkPM.ticket_add_app _ _ _ _)

end Cargo

open Cargo

/-- Long recurrence on supported coefficients. -/
@[instance_reducible]
def cargo : Entries d.S ⥤+ Pair (EntCat (InkCat B.toContext)) ℤ :=
  ⟨carry B d, inferInstanceAs (carry B d).Additive⟩

theorem cargo_inter {U V : Entries d.S} (f : U ⟶ V) :
    (Cargo.lines B d U).Inter (Cargo.lines B d V) (Cargo.coeff B d f) ((cargo B d).obj.map f).f :=
  (stow B d U).inter (stow B d V) _

variable (n : ℤ)

/-- Setting pivot probes in supported coefficients. -/
@[instance_reducible]
def rawPM (i j : Center n) : cratePM B d U n i ⟶ cratePM B d U n j :=
  InkPM.lift (pmInk_expr _ (seat_over (d.cove B) U) (pmY_ink (d.cove B) U)
    ((d.setting B).whole n i j))

theorem run_eq_rawPM (i j : Center n) :
    (InkPM.sys (d.fleet B) U).run ((program (d.fleet B).P).delta .p n) i j = rawPM B d U n i j := by
  apply (InkPM.ambient _).map_injective
  rw [Sys.map_run]
  exact (d.setting B).raw _ ((d.cove B).pmY_laws U) ((d.cove B).pmY_split U) n i j

theorem residual_rawPM (i j : Center n) :
    (InkPM.sys (d.fleet B) U).residual 0 n i ≫ rawPM B d U n i j = rawPM B d U n i j := by
  have l := InkPM.laws (d.fleet B) U
  have s := (program_sound l (InkPM.split _ _)).supports
  rw [← run_eq_rawPM,← s.pre_delta,l.residual_active_assoc]

theorem rawPM_residual (i j : Center n) :
    rawPM B d U n i j ≫ (InkPM.sys (d.fleet B) U).residual 0 n j = rawPM B d U n i j := by
  have l := InkPM.laws (d.fleet B) U
  have s := (program_sound l (InkPM.split _ _)).supports
  rw [← run_eq_rawPM,← s.delta_post,Category.assoc]
  exact congrArg (_ ≫ ·) (l.active_residual _ _ _)

abbrev cargoShift := ((cargo B d).obj.obj U).blocks.p n - 𝟙 _

theorem cargo_corner (i j : Center n) :
    (hold B d U n).ι i ≫ cargoShift B d U n ≫ (hold B d U n).π j =
      (InkPM.lamp _).map (rawPM B d U n i j) := by
  rw [← run_eq_rawPM,Sys.map_run]
  exact (stow B d U).corner .p n i j

theorem cargo_image (j : Center n) :
    cargoShift B d U n ≫ (hold B d U n).π j ≫
        (InkPM.lamp _).map ((InkPM.sys (d.fleet B) U).residual 0 n j) =
      cargoShift B d U n ≫ (hold B d U n).π j := by
  apply (hold B d U n).ext_from
  intro i
  rw [← Category.assoc (cargoShift ..),← Category.assoc,cargo_corner,
    ← Functor.map_comp,rawPM_residual]

/-!
## Comparison

Both recurrences on supported coefficients have a reading against
the same narrow-star formal faces, including after further additive
realizations. Use the same ambient system on small stars and calculate
this before going down to invariant coefficients.
-/

namespace Cargo

open P3.Stars SharedCat

variable {C : Type*} [Category* C] [Preadditive C]
    (J : EntCat (InkCat B.toContext) ⥤ C) [J.Additive]

@[instance_reducible]
def muster : Muster (d.fleet B).P (pairAdd (cargo B d) J).obj where
  sys x := (InkPM.sys (d.fleet B) x).map (InkPM.lamp _ ⋙ J)
  laws x := (InkPM.laws (d.fleet B) x).map (InkPM.lamp _ ⋙ J)
  split x := (InkPM.split (d.fleet B) x).map (InkPM.lamp _ ⋙ J)
  lines x := (lines B d x).map J
  realizes x := (stow B d x).realizes.map J
  op f := (InkPM.coeff (d.fleet B) f).map (InkPM.lamp _ ⋙ J)
  inter f := (cargo_inter B d f).after J

variable [Linear ℂ C]
variable {D : Type*} [Category* D] [Abelian D] [HasLimitsOfSize.{0,0} D]
    (H : C ⥤ D) [H.Additive]

def reading (n) :
    FromFace (InkPM.commonWake (InkPM.lamp _ ⋙ J) H d.S d.guarded)
      (pairAdd (cargo B d) J).obj H n :=
  ((muster B d J).fromFace H n).restrict (domain _) narrow_domain (narrow_le _)

theorem compare (n) :
    Nonempty (View (coho H n)
      (pairAdd (ledger (shortFleet B d.S d.guarded)) J).obj
      (pairAdd (cargo B d) J).obj) := by
  change Nonempty (View _ ((InkPM.archive _ ⋙ _) ⋙ _) _)
  rewrite [regroup _ _ _ _ rfl]
  exact ⟨FromFace.compare narrow_domain
    (InkPM.reading (shortFleet B d.S d.guarded) (InkPM.lamp _ ⋙ J) H n)
    (reading B d J H n)⟩

end Cargo
end BSD.P4.Invariant

end OAI.NumberTheory.BirchSwinnertonDyer
