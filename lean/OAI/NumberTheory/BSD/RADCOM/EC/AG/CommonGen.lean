module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Atlas
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Grid
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Affine

/-!
# Common generizations of points
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG.Space

open CategoryTheory IsLocalRing

variable {A : Type} [CommRing A] {X : Space A} {R S T : LR A}

/-- A point receives a generic generization through which all local lifts
factor. (The chosen arrow to `x` need not be local.) -/
theorem generic_lift [X.Admissible] (x : X R) :
    ∃ S, ∃ z : X S, ∃ f : S →ₐ[A] R, X.mapOne f z = x ∧
      ∀ T (y : X T) (g : T →ₐ[A] R), IsLocalHom g → X.mapOne g y = x →
        ∃ h : S →ₐ[A] T, X.mapOne h z = y ∧ g.comp h = f := by
  obtain ⟨ι,U,hU⟩ := Admissible.exists_atlas (X := X)
  obtain ⟨i,hi⟩ := hU.covers x
  obtain ⟨B,_,_,⟨e⟩⟩ := hU.affine i
  let x' : Spec A B R := e.hom ⟨x,hi⟩
  let p := (maximalIdeal R).comap x'
  have hu (d : p.primeCompl) : IsUnit (x' d) := notMem_maximalIdeal.mp d.property
  obtain ⟨f,hf⟩ := Spec.exists_germ p x' hu
  let j := e.inv ≫ (U i).ι
  refine ⟨_, j (Spec.germ A p), f, ?_, ?_⟩
  · rw [← j.natural_one, hf]
    exact congrArg Subtype.val (inv_hom_apply e ⟨x,hi⟩)
  intro T y g hg he
  have hy := ((hU.basic i).mapOne_iff g y).mp (by rw [he]; exact hi)
  let y' := e.hom (R := T) ⟨y,hy⟩
  have eq : (Spec A B).mapOne g y' = x' :=
    (e.hom.natural_one g ⟨y,hy⟩).symm.trans
      (congrArg (fun t : (U i).space R => e.hom t)
        (show (U i).space.mapOne g ⟨y,hy⟩ = ⟨x,hi⟩ from Subtype.ext he))
  obtain ⟨h,hh⟩ := Spec.exists_germ p y' fun d => (isUnit_map_iff g _).mp (by
    change IsUnit (((Spec A B).mapOne g y') d)
    rw [eq]; apply hu)
  refine ⟨h, ?_, ?_⟩
  · rw [← j.natural_one, hh]
    exact congrArg Subtype.val (inv_hom_apply e ⟨y,hy⟩)
  · exact IsLocalization.algHom_ext (L := Localization.AtPrime p) p.primeCompl
      (show (Spec A B).mapOne g ((Spec A B).mapOne h (Spec.germ A p)) =
        (Spec A B).mapOne f (Spec.germ A p) by rw [hh, eq, hf])


variable {ι : Type} {U : ι → LR A}

theorem factor_regular (g : Grid U S) :
    ∃ (T : LR A) (k : Grid U T) (f : T →ₐ[A] S),
      IsLocalHom f ∧ f.comp k = g ∧
      ∀ z : ∀ i, U i, (∀ i, IsRegular (z i)) → IsRegular (k z) := by
  let D := ∀ i, U i
  let p := (maximalIdeal S).comap g
  have hu (x : p.primeCompl) : IsUnit (g x) := notMem_maximalIdeal.mp x.property
  obtain ⟨f,he⟩ := Spec.exists_germ p (show Spec A D S from g) hu
  let L := Localization.AtPrime p
  refine ⟨_, Spec.germ A p, f, ?_, he, ?_⟩
  · constructor
    intro x hx
    have he' (a : D) : f (algebraMap D L a) = g a := DFunLike.congr_fun he a
    obtain ⟨⟨y,d⟩,hd⟩ := IsLocalization.surj p.primeCompl (S := L) x
    change x * algebraMap D L d = algebraMap D L y at hd
    have hh : IsUnit (g y) := by
      rw [← he', ← hd, map_mul, he']
      exact hx.mul (hu d)
    have hy := (IsLocalization.AtPrime.isUnit_to_map_iff L p y).mpr
      (notMem_maximalIdeal.mpr hh)
    rw [← hd] at hy
    exact isUnit_of_mul_isUnit_left hy
  · intro z hz
    have hr : IsRegular z := ⟨fun _ _ h => funext (fun i => (hz i).1 (congrFun h i)),
      fun _ _ h => funext (fun i => (hz i).2 (congrFun h i))⟩
    rw [isRegular_iff_mem_nonZeroDivisors] at hr ⊢
    exact IsLocalization.nonZeroDivisors_le_comap p.primeCompl L hr

variable {Y : Space A} {L : Line X} {s : X.Fn}

/-- A total relation, single-valued whenever a Cartier section is regular,
has a global solution. -/
theorem Cartier.solve [X.Admissible] (hc : X.Cartier s) (hs : s ∈ L.sects)
    (Z : (X.prod Y).Sub) (he : ∀ R (x : X R), ∃ y, Z (x,y))
    (hu : ∀ R (x : X R) {y y'}, IsRegular (s x) → Z (x,y) → Z (x,y') → y = y') :
    ∃ f : X ⟶ Y, ∀ R (x : X R), Z (x, f x) := by
  have mapOne {R S : LR A} {x : X R} {y} (h : Z (x,y)) (g : R →ₐ[A] S) :
      Z (X.mapOne g x, Y.mapOne g y) :=
    Z.map_mem (.one g) fun _ => h
  have key (R) (x : X R) : ∃ y, Z (x,y) ∧
      ∀ T (x' : X T) (f : T →ₐ[A] R) y',
      IsLocalHom f → X.mapOne f x' = x → IsRegular (s x') → Z (x',y') →
        Y.mapOne f y' = y := by
    obtain ⟨S,z,g,rfl,hg⟩ := generic_lift x
    obtain ⟨w,hw⟩ := he S z
    refine ⟨_,mapOne hw g, ?_⟩
    intro T x' f y' hf he' hr hy'
    obtain ⟨h,rfl,eq⟩ := hg T x' f hf he'
    rw [hu T _ hr hy' (mapOne hw h), ← mapOne_comp, eq]
  choose f hf hkey using key
  refine ⟨⟨fun {R} => f R, ?_⟩, hf⟩
  intro ι R S g x
  choose U z p hp he hr using fun i => hc (x i)
  let y := fun i => f (U i) (z i)
  obtain ⟨T,k,q,hq,hk,hkr⟩ := factor_regular (g.preOne p)
  have reg : IsRegular (s (X.map k z)) := by
    rw [Line.mem_sects_grid.mp hs]
    exact (Units.isUnit _).isRegular.mul (hkr _ hr)
  have hz : X.mapOne q (X.map k z) = X.map g x := by
    rw [← map_post, hk, map_preOne, funext he]
  have hy : Z (X.map k z, Y.map k y) :=
    Z.map_mem k (x := fun i => (z i,y i)) (fun i => hf _ _)
  rw [← hkey S _ T _ _ _ hq hz reg hy, ← map_post, hk, map_preOne]
  refine congrArg (Y.map g) (funext fun i => ?_)
  exact hkey _ _ _ _ _ _ (hp i) (he i) (hr i) (hf _ _)

end OAI.NumberTheory.BSD.RADCOM.AG.Space
