module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Panorama
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Fleet.FleetArchive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Parts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Fleet.Licence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.P3DepthGeom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.LiteralMap

/-! # Exact, natural enlargement to the panorama -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.OpenPort.Panorama
open _root_.CategoryTheory CategoryTheory Rope

variable {B : Basin} {d : Port} {n : ℤ} (p : Panorama B d n)
  (U : Entries d.S)

section
variable {C : Context} {X Y : Ribbon} (x : X.Valid C) (y : Y.Valid C)
  (h : X.Reset Y Place.two)

lemma dropBack_in (d : Port) (A : Primary) :
    (x.dropBack y h A).carry.In d.S := by
  apply (x.fits_dropBack y h A).carry_in
  intro q hq
  have t : Place.two ≠ Place.finite q := by
    intro e
    cases Place.finite.inj e
    exact hq d.guarded.two_mem
  simp [Ribbon.dropCost,t]

lemma dropBack_coeff (d : Port) {A D : Primary} (f : A ⟶ D) :
    flashMap d.S (x.dropBack y h A) ≫ flashMap d.S (x.coeff f) =
      flashMap d.S (y.coeff f) ≫ flashMap d.S (x.dropBack y h D) := by
  rw [← flashMap_comp (x.fits_coeff f).strict_in,
    ← flashMap_comp (dropBack_in x y h d D),x.dropBack_coeff]

end

private lemma pair_flash {R : P2.Realization} {X Y : Calm R} {f : X ⟶ Y} {g : Y ⟶ X}
    (h : f ≫ g = 𝟙 _) (hg : g.carry.In d.S) :
    flashMap d.S f ≫ flashMap d.S g = 𝟙 _ := by
  rw [← flashMap_comp hg,h,flashMap_id]

@[reassoc]
lemma inflate_deflate (i) : p.inflate U i ≫ p.deflate U i = 𝟙 _ :=
  pair_flash ((p.valid_start i).dropBack_symm (p.valid i) (p.reset i) _)
    (dropBack_in _ _ _ _ _)

lemma up_down (i) : p.up U i ≫ p.down U i = 𝟙 _ := by
  rw [up,down,Category.assoc,inflate_deflate_assoc]
  exact (p.frill i).split ((d.haven B).pmY_laws U)

lemma ration_id (i) : p.ration (𝟙 U) i = 𝟙 _ :=
  (congrArg (flashMap d.S) ((p.valid i).coeff_id U.obj)).trans (flashMap_id ..)

variable {U} {V W : Entries d.S}

lemma ration_add (f g : U ⟶ V) (i) :
    p.ration (f + g) i = p.ration f i + p.ration g i :=
  (congrArg (flashMap d.S) ((p.valid i).coeff_add f.hom g.hom)).trans (flashMap_add ..)

lemma ration_comp (f : U ⟶ V) (g : V ⟶ W) (i) :
    p.ration (f ≫ g) i = p.ration f i ≫ p.ration g i :=
  (congrArg (flashMap d.S) ((p.valid i).coeff_comp f.hom g.hom)).trans
    (flashMap_comp ((p.valid i).fits_coeff g.hom).strict_in _)

variable (f : U ⟶ V) (i : Center n)

local notation "mm" => Pond.Hom.app (Cove.pmYCoeff (d.haven B) f) (p.jewel i)
local notation "ss" => Pond.Hom.app (Cove.pmYCoeff (d.haven B) f) (base B d n i)

private lemma enterSq : CommSq (p.enter U i) ss mm (p.enter V i) := by
  unfold enter
  rw [Expr.eval_single,Expr.eval_single]
  exact ⟨((d.haven B).pmYCoeff f).naturality _⟩

private lemma leaveSq : CommSq (p.leave U i) mm ss (p.leave V i) := by
  unfold leave
  rw [Expr.eval_single,Expr.eval_single]
  exact ⟨((d.haven B).pmYCoeff f).naturality _⟩

private lemma inflateSq : CommSq (p.inflate U i) mm (p.ration f i) (p.inflate V i) := by
  rw [Cove.pmYCoeff_flash]
  exact ⟨dropBack_coeff (p.valid i) (p.valid_start i) (p.reset i).symm d f.hom⟩

private lemma deflateSq : CommSq (p.deflate U i) (p.ration f i) mm (p.deflate V i) := by
  rw [Cove.pmYCoeff_flash]
  exact ⟨dropBack_coeff (p.valid_start i) (p.valid i) (p.reset i) d f.hom⟩

lemma up_naturality :
    p.up U i ≫ p.ration f i =
      ((d.cove B).pmYCoeff f).app ((d.setting B).cell n i) ≫ p.up V i :=
  ((p.enterSq f i).horiz_comp (p.inflateSq f i)).w

lemma down_naturality :
    p.down U i ≫ ((d.cove B).pmYCoeff f).app ((d.setting B).cell n i) =
      p.ration f i ≫ p.down V i :=
  ((p.deflateSq f i).horiz_comp (p.leaveSq f i)).w

end BSD.P4.OpenPort.Panorama

/-! # Static comparisons along the panorama -/

namespace BSD.P4.OpenPort
open _root_.CategoryTheory CategoryTheory Rope Depth P5.Windows

section
variable {B : Basin} {c : Cove B} (U : Entries c.S) {a b : c.Test}

/-- A step about a fixed center. -/
private lemma pin (e : c.Step a b) (hs : e.Simple) (h : a.center = b.center) :
    Pinned ((beam _).map ((Expr.single e).eval (c.pmY U).val)) := by
  rw [Expr.eval_single]
  have s := (Cove.Control.const pace c).sailsY Fleet.pace_poly Fleet.speed_exp
    (fun _ => U.property)
  exact ((s.step (fun _ => e) (.fix ..) (.fix ..) (fun _ => hs)).congr_delay
    (fun _ => e.lo_same h) (fun _ => e.upper_same h)).beam.pinned 0

end

section
variable {R : P2.Realization} {X Y Z : WetCat R}

private lemma chain {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Pinned ((beam _).map f)) (hg : Pinned ((beam _).map g)) :
    Pinned ((beam _).map (f ≫ g)) := by rw [Functor.map_comp]; exact hf.comp hg

end

namespace Panorama
variable {B : Basin} {d : Port} {n : ℤ} (p : Panorama B d n)
  (U : Entries d.S) (i : Center n)

lemma pinned_up : Pinned ((beam _).map (p.up U i)) :=
  chain
    (pin (c := d.haven B) U (p.frill i).enter (p.frill i).rect (p.frill i).clip.center.symm)
    (pinned_flash d.S _)

lemma pinned_down : Pinned ((beam _).map (p.down U i)) :=
  chain
    (pinned_flash d.S _)
    (pin (c := d.haven B) U (p.frill i).leave (Pond.Step.simple_arr _) (p.frill i).clip.center)

end Panorama

/-!
Endo coefficients are actually nondecreasing on Y: they allow
k → k above the head gap, and all slots in the gap are at depth zero.
-/

section
open Wide Laurent

private lemma gap {C : Type*} [Category* C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {V : Type} {X : Wide V C} {c : X.Coords} {s : Finset V} {a : Pole V}
    (M : Laurent.Model c s a) {f : X ⟶ X} (h : f.Fits 1) :
    (M.actY M f).mat.Nondec := by
  rintro i (_|j) nz
  · exact M.Y_nonneg i
  · exact M.actY_allows M (M.pos.trans_le j.2) j.2 (fun v _ => (h v).refl _) nz le_rfl

private lemma sea_gap
    {R : P2.Realization} {X : Calm R} {f : X ⟶ X} (h : Calm.Fits f 0)
    (s : Finset (Place ℚ)) a hs :
    ((f.sea 0).actY s a a hs).mat.Nondec := by
  rw [Atlantic.ofSmooth_actY _ _ _ (f.wet 0).lifts]
  exact gap _ (by rw [← Fee.shift_zero]; exact h 0)

end

private lemma beam_gap (S : Finset Nat.Primes)
    {R : P2.Realization} {X : Calm R} {f : X ⟶ X} (h : Calm.Fits f 0) :
    ((beam _).map (flashMap S f)).mat.Nondec := by
  unfold flashMap mist
  rw [beam_static]
  exact Mat.drop_zero_iff.mp
    ((((sea_gap h (opens S) 0 (arch_mem_opens _)).drop.map _).map _).map _)

open P3.Vol
private lemma punctual_of_gap {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {X Y : EntCat C} {f : X ⟶ Y} (h : f.mat.Nondec) (K : ℝ) (hK : 0 < K) :
    Punctual 0 K f := by
  obtain ⟨_, _, hb⟩ := f.bound
  refine ⟨.single 0 K hK,le_rfl,le_rfl,hb.relabel_of_support (.const ..) ?_⟩
  intro i y x nz
  rw [Label.s_single,neg_zero,Real.exp_zero,one_mul]
  exact_mod_cast h nz

private lemma plus_flash (S : Finset Nat.Primes)
    {R : P2.Realization} {X : Calm R} {f : X ⟶ X} (h : Calm.Fits f 0) :
    PinnedPlus ((beam _).map (flashMap S f)) where
  toPinned := pinned_flash ..
  timely := punctual_of_gap (beam_gap S h)

variable {B : Basin}

lemma Panorama.plus_ration {d : Port} {n : ℤ} (p : Panorama B d n)
    {U : Entries d.S} (f : U ⟶ U) (i : Center n) :
    PinnedPlus ((beam _).map (p.ration f i)) :=
  plus_flash d.S ((p.valid i).fits_coeff f.hom)

variable (c : Cove B) {U V : Entries c.S}

lemma Cove.pinned_pmYCoeff (f : U ⟶ V) (a) :
    Pinned ((beam _).map ((c.pmYCoeff f).app a)) := by
  rw [pmYCoeff_flash]
  exact pinned_flash ..

lemma Cove.plus_pmYCoeff (f : U ⟶ U) (a) :
    PinnedPlus ((beam _).map ((c.pmYCoeff f).app a)) := by
  rw [pmYCoeff_flash]
  exact plus_flash _ (B.fits_cCoeff f.hom _)

end BSD.P4.OpenPort

end OAI.NumberTheory.BirchSwinnertonDyer
