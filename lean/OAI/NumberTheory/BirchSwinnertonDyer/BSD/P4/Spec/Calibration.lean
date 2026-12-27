module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Inventory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Isobar.Isobar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Geography
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Glaze.Glaze


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Spec
open BSDSpec Ports Thermo

variable (B : Basin) (S : Finset Nat.Primes) (I : Finset ℝ) (live : ↑I ⊆ B.model.axes)
local notation "base_eq" => sheet_base B I live
local notation "N" => lookout B I live
local notation "A" => book B I live S
local notation "stock" => inventory B S _ (scene_opens S)

/-- Identification by entering the deck and via the breeze
of tape/dressed Laurent comparison. -/
@[expose] public def entry : Thermo.Entry N (scene S) A stock where
  reserve X p := Primary.reserve X.obj p 1
  enter X a ha r v p n :=
    Isobar.wet base_eq X.obj r ((N).shape a ha) v p n ≫
      (Afloat.gust _ (berth B X.obj a r) v.val p n).hom

local notation "visit" => Thermo.Entry.enter (entry B S I live)

local instance : Fintype (scene S).W.V := (scene S).fintype

section
variable {C : Type*} [Category* C] {X Y Z E F G : C}

private lemma stack {f : X ⟶ Y} {g : Y ⟶ Z} {r : Z ⟶ G}
    {u : Y ⟶ F} {v : F ⟶ G} {a : X ⟶ E} {b : E ⟶ F}
    (w : g ≫ r = u ≫ v) (h : f ≫ u = a ≫ b) :
    (f ≫ g) ≫ r = a ≫ b ≫ v := by rw [Category.assoc,w,← Category.assoc,h,Category.assoc]

private lemma stack₂ {H : C} {f : X ⟶ Y} {g : Y ⟶ Z} {r : Z ⟶ G}
    {u : Y ⟶ F} {v : F ⟶ G} {a : X ⟶ E} {d : E ⟶ H} {b : H ⟶ F}
    (w : g ≫ r = u ≫ v) (h : f ≫ u = a ≫ d ≫ b) :
    (f ≫ g) ≫ r = a ≫ d ≫ b ≫ v := by
  rw [Category.assoc,w,← Category.assoc,h,Category.assoc,Category.assoc]

private lemma slide (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ E) (i : E ⟶ F) (j : F ⟶ G) :
    (f ≫ g) ≫ h ≫ i ≫ j = f ≫ (g ≫ h ≫ i) ≫ j := by simp only [Category.assoc]

private lemma pair {e : X ⟶ Y} {l : Y ⟶ Z} {r : X ⟶ E} {w : E ⟶ Z}
    {g : Z ⟶ F} (h : e ≫ l = r ≫ w) :
    e ≫ l ≫ g = r ≫ w ≫ g := by rw [← Category.assoc,h,Category.assoc]

end

private lemma quotient (X a ha r p n) (hp : p ∈ S) :
    Presents (fun v => (A).expand v _ _ _ ≫ visit X a ha r v p n)
      (fun v => ((stock).π X a r v).map p n) := by
  obtain ⟨f,hf,h⟩ := Isobar.gathers base_eq X.obj r ((N).shape a ha) p n hp _ (coe_opens S)
  have orig := Afloat.presents _ (berth B X.obj a r) _ (arch_mem_opens S) p n
  have epi : Epi f := inferInstance
  exact @Presents.source _ _ _ _ _ _ _ _ _ _ (orig.reindex (scene_opens S)) _ _
    f epi (fun v => pair (h v))

private lemma disappear {C : Type*} [Category* C] [Abelian C] {X Y Z : C}
    (f : X ⟶ Y) {g : Y ⟶ Z} [Mono g] {s t} (h : Subobject.push g s = t) :
    t.pull (f ≫ g) = s.pull f := by
  rw [← h, Subobject.pull_comp, Subobject.pull_push_of_mono]

private lemma tail (X a ha r v p n l) :
    Laurent.Chronicle.pre (visit X a ha r v p n) (((stock).L X a r v).depth p n l) =
      (((Afloat.lake _ (berth B X.obj a r) p n).band v.val).depth l).pull
        (Isobar.wet base_eq X.obj r ((N).shape a ha) v p n) :=
  disappear (Isobar.wet base_eq X.obj r ((N).shape a ha) v p n)
    (Afloat.depth_gust _ (berth B X.obj a r) v.val p n l)

section

open P3.Raw
variable (X : menu.Entries S) (a : Test) (ha : (lookout B I live).fits a)
  (r : ℝ) (k l : ℤ) (d : P3.Spec.History.Page I)
local notation "v" => Scene.arch (scene S)
local notation "ρ" => Isobar.star S live (Lookout.shape N a ha)
local notation "D" => Sheet.base B.toContext
local notation "E" => P3.Spec.sheet B.toContext live d

public abbrev hearthCoords := (berth B X.obj a r).coords.band (v).val
public abbrev feedBand := (Blush.source D ρ).B k l

local notation "c" => hearthCoords B S X a r
local notation "F" => feedBand B S I live a ha k l

@[expose] public def hearth (f : (E).lamp ⟶ F) (g : F ⟶ (E).lamp) (eq : g ≫ f = 𝟙 _) :
    Hearth N d ((stock).L X a r v) (menu.systemOf X).ι k l where
  Ω := slate E
  wire := slateIso E
  displays := slate_displays E
  column := Glaze.column E c k l (Blush.start D E ρ X.obj r k l f)
  row := Glaze.row E c k l (Blush.rake D E ρ X.obj r k l g)
  split := Glaze.split _ _ _ _ _ _ (Blush.fills _ _ _ _ _ _ _ _ _ eq)

public lemma lit (f : (E).lamp ⟶ F) (g : F ⟶ (E).lamp) (eq : g ≫ f = 𝟙 _)
    (le : (N).base ≤ d)
    (h : Feed (ρ).val D E (v).val k l f) :
    Lit N (scene S) A ((N).shape a ha) (menu.systemOf X) ((stock).L X a r v)
      (visit X a ha r v) k l d le
      (hearth B S I live X a ha r k l d f g eq) := by
  intro p n
  obtain ⟨u,hu,use⟩ := Isobar.steam (S := S) base_eq ((N).shape a ha)
    X.obj r k l d le f h p n
  let sprout := (E).W.map (sprinkle p n)
  refine ⟨sprout ≫ u, (Category.assoc ..).trans (sprout ≫= hu), fun i => ?_⟩
  obtain ⟨z,hz,hf⟩ := use i
  refine ⟨_, Glaze.heat_color S live ((N).shape a ha) X.obj p n i, ?_⟩
  unfold entry
  dsimp only
  erw [slide]
  exact Glaze.read E c k l (Blush.start D E ρ X.obj r k l f) p n
    ((Afloat.canPush _ (berth B X.obj a r) p n).band _) i _ z hz hf

end

private lemma heat (X a ha r) (k l : ℤ) (hk : k ≤ 0) :
    ∃ broad, ∀ d, Heated ((N).shape a ha) (scene S).arch k broad (N).base d →
    ∀ le : (N).base ≤ d,
      Warm N (scene S) A ((N).shape a ha) (menu.systemOf X)
        ((stock).L X a r (scene S).arch) (visit X a ha r (scene S).arch) k l d le := by
  obtain ⟨b,steam⟩ := Isobar.heated (S := S) ((N).shape a ha)
    live (scene S).arch k l (Int.cast_nonpos.mpr hk)
  refine ⟨b,fun d hot le => ?_⟩
  have e := steam hot
  rw [base_eq] at e
  obtain ⟨f,⟨⟨t⟩⟩,h⟩ := e
  exact ⟨_,lit B S I live X a ha r k l d f t.section_ t.id le h⟩

private lemma amount (X : menu.Entries S) (p : Nat.Primes) (n : ℕ) :
    (Primary.reserve X.obj p n : ℝ) = n * ((entry B S I live).reserve X p : ℝ) := by
  dsimp only [entry]
  simp only [Primary.reserve_eq_bank, P3.Raw.Cabin.bank, one_mul, Nat.cast_mul, mul_assoc]
  rfl

public lemma calibration_fits :
    Thermo.Fits N (scene S) A stock (entry B S I live) where
  iso X a ha r v p n := by
    dsimp only [entry]
    infer_instance
  reduce X a ha r v p {m n} h := by
    exact stack (Afloat.gust_reduce _ (berth B X.obj a r) v.val p h)
      (Isobar.thaw base_eq X.obj r ((N).shape a ha) v p (homOfLE h).op)
  coeff {X Y} f a ha r v p n := by
    exact stack (Afloat.gust_lmove _ _ _ _ (attachCoeff_lifts B f.hom a r) v.val p n)
      (Isobar.map base_eq X.obj r ((N).shape a ha) v p n Y.obj f.hom.hom)
  move X {_ _} ha hb h {_ _} g v p n := by
    have l : (N).shape _ ha ≤ (N).shape _ hb := (N).spine.mono h
    refine ⟨Glaze.turn_color S l X.obj v p n, ?_⟩
    exact stack₂ (Afloat.gust_lmove _ _ _ _ (convey_lifts B X.obj h g) v.val p n)
      (Isobar.switch base_eq X.obj _ ((N).shape _ ha) v p n _ _ l (strut_can B g))
  depth X p n a ha r v k := by
    dsimp only
    erw [tail B S I live X a ha r v p n]
    refine ⟨Isobar.catch_depth base_eq X.obj r ((N).shape a ha) v p n k, fun l hk fee => ?_⟩
    refine Isobar.release_depth base_eq X.obj r ((N).shape a ha) v p n l k hk (fun eq => ?_)
    erw [amount B S I live X p n]
    exact fee ((scene_range ..).mpr eq)
  quotient := quotient B S I live
  heat := heat B S I live

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
