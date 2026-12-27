module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Splice.SplicePull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Stitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.AssembleSky
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.LatticeMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Construction

/-!
# Recutting the fixed display

Produce an insertion comparison simultaneously at all legs.
Peel the two fixed displays at each leg, then glue.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function
open BSD.P2 BSD.P3.Patch BSD.SharedCat
open scoped BSD.SharedCat.Cut

namespace BSD.P4.Sense

section
universe u v w z
open Space
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}

open BSD.P2
variable {P : Type*} [Category* P] [Preadditive P] {N : Net I T}
variable {F G H : T ⥤ C ⥤ Obj P}
variable {u : Skylight N F} {v : Skylight N G} {w : Skylight N H}
variable {s : Type} [Fintype s] [DecidableEq s]
variable {B : Grid I N.P s}

private theorem pre_pre {d : T} {K : T ⥤ C ⥤ Obj P} (z : Sat H K d)
    (f : F ⟶ G) (g : G ⟶ H) :
    z.prepend (f ≫ g) = (z.prepend g).prepend f := by
  ext; simp

private theorem pre_post {d : T} {K : T ⥤ C ⥤ Obj P} (z : Sat G H d)
    (f : F ⟶ G) (g : H ⟶ K) :
    (z.append g).prepend f = (z.prepend f).append g := by
  ext; simp

theorem pre_comp {d e : T} {K : T ⥤ C ⥤ Obj P}
    (a : F ⟶ G) (f : Sat G H d) (g : Sat H K e) :
    (f.prepend a).comp g = (f.comp g).prepend a :=
  testMap_ext fun _ => by rw [testMap_comp, testMap_prepend, testMap_prepend, testMap_comp]; rfl

theorem post_comp {d e : T} {K : T ⥤ C ⥤ Obj P}
    (a : G ⟶ H) (f : Sat F G d) (g : Sat H K e) :
    (f.append a).comp g = f.comp (g.prepend a) :=
  testMap_ext fun _ => by rw [testMap_comp, testMap_append, testMap_comp, testMap_prepend]; rfl

theorem pre_relax {d e : T} (f : Sat G H d) (h : d ≤ e) (a : F ⟶ G) :
    (f.relax h).prepend a = (f.prepend a).relax h := rfl

variable [Finite I]

private theorem compare (η : Splice u v B) (ζ : Splice u w B) :
    ∃ f : G ⟶ H, IsIso f ∧ v.Respects w (Sat.ofNat f) ∧
      ∀ k hk a, (ζ.out k hk a).prepend f = η.out k hk a := by
  have eqn (i) : ∃ W : Matrix s s N.P.A,
      (B i).val = (B i).val * W.map N.P.incl :=
    ⟨1, by rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one]⟩
  obtain ⟨f,hf⟩ := η.exists_inclusion ζ eqn
  obtain ⟨g,hg⟩ := ζ.exists_inclusion η eqn
  obtain ⟨k,hk⟩ := B.clear
  refine ⟨f, ⟨g, ?_, ?_⟩, ζ.reflects_prepend k hk _ (fun a => ?_), fun l hl => hf l hl hl⟩
  · refine η.out_cancel_nat k hk fun a => ?_
    rw [pre_pre,hg _ hk hk,hf _ hk hk]
    ext; simp
  · refine ζ.out_cancel_nat k hk fun a => ?_
    rw [pre_pre,hf _ hk hk,hg _ hk hk]
    ext; simp
  · rw [hf _ hk hk]
    exact η.respects_out _ _ _

private theorem pre_iso (ζ : Splice u w B) (f : G ⟶ H) (hf : IsIso f)
    (hr : v.Respects w (Sat.ofNat f)) :
    ∃ η : Splice u v B, ∀ k hk a, η.out k hk a = (ζ.out k hk a).prepend f := by
  refine ⟨{
    out := fun k hk a => (ζ.out k hk a).prepend f
    relax_out := fun h hk a => by rw [← ζ.relax_out h hk]; rfl
    respects_out := fun k hk a => by
      rw [Skylight.respects_iff_eval]
      intro r
      rw [testMap_prepend]
      have := (hr.comp (ζ.respects_out k hk a)).test (Obj.eval r)
      rw [testMap_comp] at this
      exact this
    patch := ?_
  }, fun _ _ _ => rfl⟩
  intro k hk r
  let z a := (ζ.out k hk a).prepend f
  let p := Obj.eval r
  have e x : testCol z p x = ζ.testOut k hk p (testNat f p x) := by
    refine pi_ext fun a => ?_
    unfold z
    rw [proj_testCol, testMap_prepend, Map.comp_apply, Splice.testOut, proj_testCol]
  change IsPatch _ _ _ (testCol z p)
  refine ⟨hk, degree_testCol .., ?_, fun x => ?_⟩
  · intro x y g
    rw [e,e] at g
    exact (bijective_testNat f p).1 ((ζ.patch k hk r).injective g)
  · refine ⟨?_,fun h => ?_⟩
    · rintro ⟨y,rfl⟩ i
      rw [e]
      exact (ζ.patch k hk r).pass i _
    · obtain ⟨y,rfl⟩ := ((ζ.patch k hk r).range _).mpr h
      obtain ⟨x,rfl⟩ := (bijective_testNat f p).2 y
      exact ⟨x,e x⟩

end

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

variable {s : Type} [Fintype s] [DecidableEq s] {B : Grid I S.per s}
variable (x y : Wrd I)

open LegTwist

private theorem natural {H : Sh I (STw p I) (Obj S.P)} {u : Skylight S.net H}
    (η : Splice (S.sky y) u B) {l m} (p : l ≤ m) (k hk a) :
    ((η.pull (LegTwist.slice m) S.unet).out k hk a).prepend (promote H p) =
      ((η.pull (LegTwist.slice l) S.unet).out k hk a).append (promote (S.X y) p) := by
  apply Sat.ext
  intro d e h
  erw [Sat.prepend_app, Sat.append_app, promote_app, promote_app,
    Splice.out_pull_app, Splice.out_pull_app, Sat.pre, Sat.post]

private theorem glue (hb : B.Built)
    (z : ∀ l, Splice (S.sliceSky y l) (S.sliceSky x l) B)
    (hz : ∀ {l m} (p : l ≤ m) k hk a,
      ((z m).out k hk a).prepend (promote (S.X x) p) =
        ((z l).out k hk a).append (promote (S.X y) p)) :
    ∃ η : Splice (S.sky y) (S.sky x) B,
      ∀ l, η.pull (LegTwist.slice l) S.unet = z l := by
  obtain ⟨H,u,⟨ζ⟩⟩ := (S.sky y).exists_splice hb
  let Z l := ζ.pull (LegTwist.slice l) S.unet
  choose f hf hr he using fun l => Sense.compare (z l) (Z l)

  have nat {l m} (p : l ≤ m) :
      promote (S.X x) p ≫ f m = f l ≫ promote H p := by
    obtain ⟨k,hk⟩ := B.clear
    refine (Z m).out_cancel_nat k hk fun a => ?_
    erw [pre_pre, he, hz, pre_pre, S.natural, pre_post, he]
  let g : S.X x ⟶ H := ofSheetMap f nat
  have gi : IsIso g := (isIso_iff_sheetMap g).mpr hf
  have gr : (S.sky x).Respects u (Sat.ofNat g) :=
    respects_of_sheet _ S.unet _ g hr
  obtain ⟨η,hη⟩ := pre_iso ζ g gi gr
  refine ⟨η,fun l => Splice.ext ?_⟩
  funext k hk a
  erw [← he, Splice.out_pull, hη]
  rfl

/-- Recut between words when the grid factors with a leg-independent factor. -/
theorem recut (hb : B.Built) (e : s × y.ι ≃ x.ι)
    (he : ∀ l, (B.tensor (S.grid y l)).reindex e = S.grid x l) :
    ∃ η : Splice (S.sky y) (S.sky x) B,
      ∀ l, Stitch (η.pull (LegTwist.slice l) S.unet) (S.fixed y l) (S.fixed x l) e := by
  choose z hz using fun l => Stitch.peel (S.fixed y l) (S.fixed x l) e (he l)
  have glue := S.glue x y hb z (fun {l m} h k hk a => by
    obtain ⟨r,hm⟩ := (S.grid y m).clear
    have hl := S.clears_grid y h hm
    refine (S.fixed y m).out_cancel r hm fun b => ?_
    erw [pre_comp, (hz m).out, pre_relax,
      S.promote_fixed x h _ ((hz l).clear hk hl),
      post_comp, S.promote_fixed y h _ hl,
      (hz l).out])
  obtain ⟨η,hη⟩ := glue
  exact ⟨η,fun l => by rw [hη]; exact hz l⟩


/-- Hidden packages backing the light API. -/
noncomputable opaque etaSeed :
    {η : Splice (S.sky 1) (S.sky x) (S.basis x) //
      ∀ l, Stitch (η.pull (LegTwist.slice l) S.unet) (S.fixed 1 l) (S.fixed x l)
        (Equiv.prodPUnit _)} :=
  Classical.indefiniteDescription _ (S.recut x 1 (S.built_basis x) _
    (fun l => Grid.tensor_line _ (S.legScale l)))

noncomputable opaque attachSeed :
    {η : Splice (S.sky y) (S.sky (x*y)) (S.basis x) //
      ∀ l, Stitch (η.pull (LegTwist.slice l) S.unet) (S.fixed y l) (S.fixed (x*y) l)
        (Equiv.refl _)} :=
  Classical.indefiniteDescription _ (S.recut (x*y) y (S.built_basis x) _
    (fun l => (S.grid_mul x y l).symm))

end BSD.P4.Sense

end OAI.NumberTheory.BirchSwinnertonDyer
