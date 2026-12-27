module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Solo
import OAI.NumberTheory.BirchSwinnertonDyer.Presentation
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Limits.IsLimit.LimitEpi

/-!
# Pro variant

Repleteness of Ind over Pro, and integral comparison for the pro target.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P4.Reverb
open Common Strict

open Opposite

namespace Liftings

section
variable {C : Type*} [Category* C] [Abelian C]

/-- An epi onto a constant object covers it via some constant object. -/
lemma stage_epi {A : C} {X : Ind C} (f : X ⟶ Ind.yoneda.obj A) [Epi f] :
    ∃ i, Epi (X.presentationι i ≫ f) := by
  let c := X.presentationCocone.extend f
  let Q := cokernel c.ι
  let q (i) : Ind.yoneda.obj A ⟶ Q.obj i := (cokernel.π c.ι).app i
  have sq {i j} (t : i ⟶ j) : q j = q i ≫ Q.map t :=
    (Category.id_comp _).symm.trans ((cokernel.π c.ι).naturality t)
  have hz i : (X.presentationι i ≫ f) ≫ q i = 0 := NatTrans.congr_app (cokernel.condition c.ι) i
  let b (i) := q i ≫ colimit.ι Q i
  have w {i j} (t : i ⟶ j) : b i = b j := by
    dsimp [b]
    rw [sq t, Category.assoc, colimit.w]
  let i : X.presentation.I := Classical.choice (IsFiltered.nonempty)
  have z : b i = 0 := by
    rw [← cancel_epi f, comp_zero]
    apply X.presentationIsColimit.hom_ext
    intro j
    change X.presentationι j ≫ f ≫ b i = _ ≫ 0
    erw [w (IsFiltered.leftToMax i j), ← w (IsFiltered.rightToMax i j), comp_zero]
    rw [← Category.assoc]
    dsimp [b]
    rw [← Category.assoc, hz, zero_comp]
  obtain ⟨j,t,h⟩ := (Ind.stage_zero_iff (colimit.isColimit Q) (q i)).mp z
  rw [← sq t] at h
  let co := isColimitOfHasCokernelOfPreservesColimit ((evaluation _ _).obj j) c.ι
  refine ⟨j, Preadditive.epi_of_cancel_zero _ fun g hg => ?_⟩
  obtain ⟨l,e⟩ := CokernelCofork.IsColimit.desc' co g hg
  exact e.symm.trans (show q j ≫ l = 0 from h ▸ zero_comp)

lemma local_lift {X Y : Ind C} (f : X ⟶ Y) [Epi f] {A : C} (y : Ind.yoneda.obj A ⟶ Y) :
    ∃ B : C, ∃ e : B ⟶ A, Epi e ∧
      ∃ x : Ind.yoneda.obj B ⟶ X, x ≫ f = Ind.yoneda.map e ≫ y := by
  let P := pullback f y
  obtain ⟨i,hi⟩ := stage_epi (pullback.snd f y)
  obtain ⟨e,he⟩ := Ind.yoneda.map_surjective (P.presentationι i ≫ pullback.snd f y)
  rw [← he] at hi
  exact ⟨_, e, Ind.yoneda.epi_of_epi_map hi, P.presentationι i ≫ pullback.fst _ _,
    by rw [he, Category.assoc, Category.assoc, pullback.condition]⟩


open Tower

lemma epi_first [HasLimitsOfShape ℕᵒᵖ C] [Replete C] (F : ℕᵒᵖ ⥤ Ind C)
    {c : Cone F} (hc : IsLimit c)
    (h : ∀ n, Epi (step F n)) : Epi (c.π.app (op 0)) := by
  refine Preadditive.epi_of_cancel_zero _ fun g hg => ?_
  apply Ind.obj_hom_ext (𝟭 (Ind C))
  intro A x
  change x ≫ g = _ ≫ 0
  choose U e he y hy using (fun (n : ℕ) (B : C) (b : Ind.yoneda.obj B ⟶ F.obj (op n)) =>
    local_lift (step F n) b)
  let r : ∀ n, Σ B : C, Ind.yoneda.obj B ⟶ F.obj (op n) :=
    Nat.rec ⟨A,x⟩ (fun n z => ⟨_, y n _ z.2⟩)
  let G := Functor.ofOpSequence (X := fun n => (r n).1) (fun n => e n _ (r n).2)
  have w (n) : step G n = e n _ (r n).2 := Functor.ofOpSequence_map_homOfLE_succ ..
  have epiG n : Epi (step G n) := by rw [w]; exact he ..
  let s : G ⋙ Ind.yoneda ⟶ F := NatTrans.ofOpSequence (fun n => (r n).2) (fun n => by
    change Ind.yoneda.map (step G _) ≫ _ = _
    rw [w]
    exact (hy ..).symm)
  let z := (Cone.postcompose s).obj (Ind.yoneda.mapCone (limit.cone G))
  have fac : hc.lift z ≫ c.π.app (op 0) = Ind.yoneda.map (limit.π G (op 0)) ≫ x :=
    hc.fac z (op 0)
  have := Replete.epi_π epiG (op 0)
  let e₀ : limit G ⟶ A := limit.π G (op 0)
  have : Epi e₀ := this
  rw [comp_zero, ← cancel_epi (Ind.yoneda.map e₀), ← Category.assoc]
  erw [← fac, Category.assoc, hg, comp_zero, comp_zero]


lemma ind_replete [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape ℕᵒᵖ (Ind C)] [Replete C] :
    Replete (Ind C) := by
  constructor
  rintro F h ⟨i⟩
  -- pass to a tail, as in Probe.Towers
  let t := Monotone.functor (show Monotone (i + ·) from monotone_const.add monotone_id)
  have : t.Final := Functor.final_of_exists_of_isFiltered t
    (fun n => ⟨n, ⟨homOfLE (Nat.le_add_left ..)⟩⟩)
    (fun _ _ => ⟨_, 𝟙 _, Subsingleton.elim ..⟩)
  exact epi_first _
    ((Functor.Initial.isLimitWhiskerEquiv t.op _).symm (limit.isLimit F))
    (fun n => h (i + n))

end


open Tower
section
variable {C : Type*} [Category* C] [Abelian C] [HasCountableLimits C] [Replete C]

/-- Repleteness implies countable product exactness. -/
lemma epi_lim_discrete {F G : Discrete ℕ ⥤ C} (f : F ⟶ G) [Epi f] :
    Epi (limMap f) := by
  let B := Σ V : C, V ⟶ limit G
  let down (n : ℕ) (b : B) : B :=
    ⟨_, pullback.fst (b.2 ≫ limit.π G ⟨n⟩) (f.app ⟨n⟩) ≫ b.2⟩
  let u : ℕ → B := Nat.rec ⟨limit G, 𝟙 _⟩ down
  let p n : (u (n+1)).1 ⟶ (u n).1 := pullback.fst _ _
  let q n : (u (n+1)).1 ⟶ F.obj ⟨n⟩ := pullback.snd _ _
  let X := Functor.ofOpSequence (X := fun n => (u n).1) p
  have w n : step X n = p n := Functor.ofOpSequence_map_homOfLE_succ ..
  have ep n : Epi (step X n) := by
    rw [w]
    exact (inferInstance : Epi (pullback.fst ((u n).2 ≫ limit.π G ⟨n⟩) (f.app ⟨n⟩)))
  let e : limit X ⟶ limit G := limit.π X (op 0)
  have : Epi e := Replete.epi_π ep (op 0)
  have key n : limit.π X (op n) ≫ (u n).2 = e := by
    induction n with
    | zero => exact Category.comp_id _
    | succ n ih =>
      change limit.π X (op (n+1)) ≫ p n ≫ (u n).2 = _
      rw [← Category.assoc, ← w]
      erw [limit.w, ih]
  let s : Cone F :=
    ⟨limit X, Discrete.natTrans (fun n => limit.π X (op (n.as+1)) ≫ q n.as)⟩
  refine epi_of_epi_fac (show limit.lift _ s ≫ limMap f = e from ?_)
  apply limit.hom_ext; rintro ⟨n⟩
  rw [Category.assoc, limMap_π, limit.lift_π_assoc, ← key (n+1)]
  change (limit.π X (op (n+1)) ≫ q n) ≫ _ =
    (limit.π X (op (n+1)) ≫ p n ≫ (u n).2) ≫ _
  erw [Category.assoc, Category.assoc, Category.assoc, pullback.condition]

lemma exact_products : CountableAB4Star C := by
  have : HasExactLimitsOfShape (Discrete ℕ) C := by
    constructor
    have := (lim (J := Discrete ℕ) (C := C)).additive_of_preserves_binary_products
    refine (lim.preservesFiniteColimits_iff_forall_exact_map_and_epi).mpr fun S h => ?_
    have := h.epi_g
    exact ⟨((lim.preservesFiniteLimits_iff_forall_exact_map_and_mono).mp inferInstance S h).1,
      epi_lim_discrete S.g⟩
  exact CountableAB4Star.of_hasExactLimitsOfShape_nat C

end

open Tower

lemma pro_replete {C : Type*} [Category* C] [Abelian C] : Replete (Pro C) := by
  constructor
  intro F h i
  apply (limit.isLimit F).epi_π_of_epi_map
  rcases i with ⟨i⟩
  rintro ⟨k⟩ t
  have le : i ≤ k := leOfHom t.unop
  induction k, le using Nat.le_induction with
  | base =>
    rw [show t = 𝟙 _ by subsingleton, F.map_id]
    infer_instance
  | succ k le ih =>
    rw [show t = (homOfLE (Nat.le_succ k)).op ≫ (homOfLE le).op by subsingleton,
      F.map_comp]
    have := ih ((homOfLE le).op)
    infer_instance

end Liftings

open Plumb
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
variable {p : Nat.Primes} {S : Finset Nat.Primes}

section
variable (j : A ⥤ B) [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
local notation "ι" => j.mapHomologicalComplex (ComplexShape.up ℤ)

lemma Reaches.change {X Y : CochainComplex A ℤ} {f : X ⟶ Y} {full}
    (h : Reaches f full) : Reaches ((ι).map f) full := by
  have w (i : ℤ) : homologyMap ((ι).map f) i =
      (X.mapHomologyIso j i).hom ≫ j.map (homologyMap f i) ≫ (Y.mapHomologyIso j i).inv := by
    rw [← mapHomologyIso_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  apply mk'
  · rw [w]; have := h.two; infer_instance
  intro i hi
  rw [quasiIsoAt_iff_isIso_homologyMap, w]; have := h.at' i hi; infer_instance

lemma Levels.change {X Y : Plumb S A} {f : X ⟶ Y} (h : Levels f p) :
    Levels ((Plumb.map j).map f) p where
  compact := by
    rw [← quasiIso_iff_comp_left (comm j .C X).hom, ← comm_nat, quasiIso_iff_comp_right]
    exact ((Reaches.of_quasi (full := True) h.compact).change j).quasi trivial
  B := h.B.change j
  L q := (h.L q).change j

lemma converges_change [HasLimitsOfShape ℕᵒᵖ B] {Y : ℕᵒᵖ ⥤ Plumb S A} {s : Cone Y}
    (h : PlumbConverges s) :
    PlumbConverges (tip (Y ⋙ Plumb.map j)) := by
  let e := ends_tip (Y ⋙ Plumb.map j)
  have lift {Z : ℕᵒᵖ ⥤ CochainComplex A ℤ} {c : Cone Z} (hc : Converges c) (n : ℕ) :
      Epi ((Z ⋙ ι).map (homOfLE (Nat.le_succ n)).op) := by
    have := hc.epi n
    rw [Functor.comp_map]
    refine HomologicalComplex.epi_of_epi_f _ fun i => ?_
    rw [Functor.mapHomologicalComplex_map_f]
    exact (inferInstance : Epi (j.map ((Z.map (homOfLE (Nat.le_succ n)).op).f i)))
  exact ⟨⟨e.G, lift h.G⟩, ⟨e.B, lift h.B⟩, fun q => ⟨e.L q, lift (h.L q)⟩⟩

variable {W : ModuleCat.{0} ℤ ⥤ A} [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
variable [HasCountableLimits B] [Replete B] [CountableAB4Star B]

/-- Record the comparison at the limit computed after inclusion. -/
abbrev RecordsAfter (r : Ref ℚ) (M : CRep ℤ_[p] (GalS ℚ S)) [IsModuleTopology ℤ_[p] M]
    (u : Spread p (W ⋙ j)) {Y : ℕᵒᵖ ⥤ Plumb S A} (e : Fold.sourceP W r M ⟶ Y) :=
  Fold.Records r M u (tip (Y ⋙ Plumb.map j)) (by exact Functor.whiskerRight e (Plumb.map j))

lemma record_after (r : Ref ℚ) (M : CRep ℤ_[p] (GalS ℚ S)) [IsModuleTopology ℤ_[p] M]
    [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]
    (hp : p ∈ S) (u : Spread p (W ⋙ j))
    {Y : ℕᵒᵖ ⥤ Plumb S A} {s : Cone Y} (conv : PlumbConverges s)
    (e : Fold.sourceP W r M ⟶ Y) (h : ∀ n, Levels (e.app n) p) :
    RecordsAfter j r M u e :=
  Fold.ambient_fold r M u hp (converges_change j conv) _ (fun n => (h n).change j)

end

open P3.Raw

abbrev Twice (C : Context) := Ind (Pro (Curr C))

abbrev insertTwice (C : Context) : Curr C ⥤ Twice C :=
  Pro.const ⋙ Ind.yoneda

variable {C : Context}

lemma twice_replete : Replete (Twice C) :=
  have : Replete (Pro (Curr C)) := Liftings.pro_replete
  Liftings.ind_replete

attribute [local instance] twice_replete

local instance : CountableAB4Star (Twice C) := Liftings.exact_products

variable (D : Sheet C)

theorem twice_spread (p : Nat.Primes) : Nonempty (Spread p (D.W ⋙ insertTwice C)) :=
  spread_for p _

theorem twice_track (e : ℕ ↪o ℝ) (live : ∀ i, e i ∈ C.model.axes)
    (two : ⟨2,Nat.prime_two⟩ ∈ S) (hp : p ∈ S)
    (T : Track (signal D e S) p) (u : Spread p (D.W ⋙ insertTwice C)) :
    RecordsAfter (insertTwice C) (Ref.canon ℚ) T.M u ((chord D e S).precision T) :=
  record_after _ (Ref.canon ℚ) T.M hp u T.conv ((chord D e S).precision T)
    (fun n => (chord D e S).levels_hear
      (Concert.levels D e live two hp _ (Concert.primary _ n.unop ModPow.nsmul_eq_zero))
      (T.axes n.unop))

end BSD.P4.Reverb

end OAI.NumberTheory.BirchSwinnertonDyer
