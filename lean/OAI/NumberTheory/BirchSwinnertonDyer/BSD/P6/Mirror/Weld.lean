module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Rule
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Scheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PCat.EvalFlag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Access
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.StarsAccessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.NoWalls
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror.Connect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Glass.Glaze


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror

open _root_.CategoryTheory CategoryTheory SharedCat P3.Stars P4

open Depth Epoch.Glass

private lemma good (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (Y : Entries S)
    {s : Finset ℝ} (h : B.Zone s) (A : Epoch.Short s) :
    OpenPort.Good (port (B.epoch S hs Y) h A) :=
  (OpenPort.inlet B S hs).good Y.obj (P4.Slice.Test.incl h.epoch_le A)

private def weld (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (Y : Entries S)
    {s : Finset ℝ} (h : B.Zone s) :
    ((B.epoch S hs Y).spark h none 0 ⋙ PCat.evalEntire _ ()) ≅
      ((P3.Stars.restrict h.epoch_le).obj
        ((((OpenPort.inlet B S hs).pmY_laws Y).toLaws.system ⋙ PMCat.entire _)) ⋙ FKar.of _) := by
  let e := B.epoch S hs Y
  let c := OpenPort.inlet B S hs
  exact connectorIso (e := e) (hs := h) h.epoch_le (c.keepY Y) (c.pondY_free Y)
    ⟨window e h (good B S hs Y h),
      fun {_ _} hq hr {_ _ _} k => window_raw e h (good B S hs Y h) hq hr k⟩

public theorem spark_weld (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (Y : Entries S)
    {s : Finset ℝ} (h : B.Zone s) :
    Nonempty (((B.epoch S hs Y).spark h none 0 ⋙ PCat.evalEntire _ ()) ≅
      ((P3.Stars.restrict h.epoch_le).obj (OpenPort.stars B S hs Y) ⋙ FKar.of _)) := by
  rw [OpenPort.stars_eq]
  exact ⟨weld B S hs Y h⟩

open Invariant P3.Vol FlagBan

/-- Lift an ordinary spark-to-stars comparison by checking the flags
just on the component isomorphisms. Naturality then costs no more:
forgetting flags is faithful. -/
private lemma rewire {P : Probe} [P.Saturated] {W : FlagBan ℝ P}
    {b : PBase W.obj Unit} {J : Type*} [Category* J]
    (h : (b.S () : Set _) ⊆ {f : End W.obj | W.Pres W f})
    (F : J ⥤ PCat b) (G : J ⥤ EntCat (FlagBan ℝ P))
    (e : (F ⋙ PCat.evalEntire _ ()) ≅ (G ⋙ entU ℝ P ⋙ FKar.of _))
    (he : ∀ j,
      let X := ((PCat.evalFlagEntire W b () h).obj (F.obj j)).X
      EntPres X (G.obj j) (e.hom.app j).f ∧ EntPres (G.obj j) X (e.inv.app j).f) :
    Nonempty ((F ⋙ PCat.evalFlagEntire W b () h) ≅ (G ⋙ FKar.of _)) := by
  let S := F ⋙ PCat.evalFlagEntire W b () h
  let U := entU ℝ P
  let k (j) : (S.obj j).X ⟶ G.obj j := (he j).1.lift
  let l (j) : G.obj j ⟶ (S.obj j).X := (he j).2.lift
  have kl j : k j ≫ l j = (S.obj j).p := by
    apply U.map_injective
    rw [U.map_comp]
    exact congrArg FKar.Hom.f (e.hom_inv_id_app j)
  have lk j : l j ≫ k j = 𝟙 _ := by
    apply U.map_injective
    rw [U.map_comp, U.map_id]
    exact congrArg FKar.Hom.f (e.inv_hom_id_app j)
  refine ⟨NatIso.ofComponents (fun j => Panel.karIso (k j) (l j) (kl j) (lk j)) ?_⟩
  intro i j f
  apply FKar.hom_ext
  apply U.map_injective
  change U.map ((S.map f).f ≫ k j) = U.map (k i ≫ G.map f)
  rw [U.map_comp, U.map_comp]
  exact congrArg FKar.Hom.f (e.hom.naturality f)

/- And thus it suffices to check support against the raw projectors. -/

private lemma pres_from_raw {B : Basin} (d : Datum B) (X : Log.Raw B.R.W.A)
    (f : (d.raw X).obj ⟶ d.main.obj)
    (h : ∀ i, d.main.Pres d.main (Ban.evalIncl B.R.W.actArchA X i ≫ f)) :
    (d.raw X).Pres d.main f := by
  rw [← Category.id_comp f,
    show 𝟙 (d.raw X).obj =
      ∑ i, Ban.evalProj B.R.W.actArchA X i ≫ Ban.evalIncl B.R.W.actArchA X i from
      (Ban.rawFrame B.R.W.actArchA X).total.symm, Preadditive.sum_comp]
  apply Pres.sum
  intro i _
  rw [Category.assoc]
  exact (d.raw_main_proj X i).comp (h i)

public theorem spark_flag_weld {B : Basin} (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S)
    (Y : Entries S) {s : Finset ℝ} (h : B.Zone s)
    (ad : (B.RS s : Set _) ⊆ {f : End _ | d.main.Pres d.main f}) :
    Nonempty (((B.epoch S hs Y).spark h none 0 ⋙
      PCat.evalFlagEntire d.main _ () ad) ≅
      ((P3.Stars.restrict h.epoch_le).obj (starsLift d S hs Y) ⋙ FKar.of _)) := by
  rw [starsLift_eq]
  refine rewire (W := d.main) ad _ _ (weld B S hs Y h) ?_
  intro A
  obtain ⟨fwd,bwd⟩ := window_etched _ _ (good B S hs Y h) A
  let X := slots (B.epoch S hs Y) h A
  constructor
  · intro j i n
    change d.main.Pres (d.raw (X.obj j)) _
    exact d.eval_pres_of_proj (fun k => ad (fwd i j k n))
  · intro i j n
    exact pres_from_raw d (X.obj j) _ (fun k => ad (bwd i j k n))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror
