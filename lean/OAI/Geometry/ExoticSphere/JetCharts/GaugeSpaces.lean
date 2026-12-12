import Mathlib.Algebra.MvPolynomial.Funext
import OAI.Geometry.ExoticSphere.JetCharts.CountableCoordinates
import OAI.RepresentationTheory.Algebraic.ReductiveProducts
import OAI.RepresentationTheory.Graded.MatrixJets

/-!
Specify the bouquet edges and peripheral legs of the annulus, pants, and handle, and localize the
graded gauge coordinates.
-/

/-! Shapes for jet charts. -/

namespace OAI.Geometry.ExoticSphere.JetCharts

inductive Surface where
  | annulus
  | pants
  | handle
deriving DecidableEq

abbrev Legs (s : Surface) :=
  Fin ((match s with | .annulus => 0 | .pants | .handle => 2 : ℕ) + 1)

abbrev Edges (s : Surface) :=
  Fin ((match s with | .annulus => 0 | .pants | .handle => 1 : ℕ) + 1)

end OAI.Geometry.ExoticSphere.JetCharts

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts

def legWord {M : Type} [Mul M] [Inv M] (s : Surface) : Legs s → (Edges s → M) → M :=
  match s with
  | .annulus => fun _ x => x 0
  | .pants => ![fun x => x 0, fun x => x 1, fun x => (x 1 * x 0)⁻¹]
  | .handle =>
    ![fun x => x 0, fun x => x 1, fun x => (x 1)⁻¹ * (x 0)⁻¹ * x 1 * x 0]

lemma triple {p : Fin 3 → Prop} (x : p 0) (y : p 1) (z : p 2) (i) : p i := by
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl <;> assumption

lemma legWord_map {G H : Type} [Group G] [Group H] (f : G →* H) (s : Surface) (i : Legs s) (x) :
    f (legWord s i x) = legWord s i (fun j => f (x j)) := by
  cases s
  · rfl
  · revert i; refine triple rfl rfl ?_
    change f ((x 1 * x 0)⁻¹) = _
    rw [map_inv, map_mul]
    rfl
  · revert i; refine triple rfl rfl ?_
    change f ((x 1)⁻¹ * (x 0)⁻¹ * x 1 * x 0) = _
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    rfl

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

namespace JetCharts
open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2
  OAI.RepresentationTheory.Graded.GL2Jet
open PowerSeries hiding X

/-- A graded point-space carrying a left gauge action. -/
structure GaugeSpace where
  X : Type
  O : CoordinateRing X
  scale : ℂˣ → X → X
  reg_scale : IsRegular (puncturedLine.prod O) O (fun p => scale p.1 p.2)
  scale_one (x) : scale 1 x = x
  scale_mul (z t x) : scale (z*t) x = scale z (scale t x)
  act : InvertibleSeries → X → X
  reg_act : IsRegular (proj.prod O) O (fun p => act p.1 p.2)
  act_one (x) : act 1 x = x
  act_mul (g h x) : act (g*h) x = act g (act h x)
  scale_act (z g x) : scale z (act g x) = act (dilate z g) (scale z x)

namespace GaugeSpace

structure Map (S T : GaugeSpace) where
  toFun : S.X → T.X
  reg : IsRegular S.O T.O toFun
  scale (z x) : toFun (S.scale z x) = T.scale z (toFun x)
  act (g x) : toFun (S.act g x) = T.act g (toFun x)

variable {S T U : GaugeSpace}

instance : CoeFun (S.Map T) (fun _ => S.X → T.X) := ⟨Map.toFun⟩

def Map.id (S : GaugeSpace) : S.Map S := ⟨_root_.id, IsRegular.id, fun _ _ => rfl, fun _ _ => rfl⟩

def Map.comp (f : T.Map U) (g : S.Map T) : S.Map U :=
  ⟨fun x => f (g x), f.reg.comp g.reg, by intros; rw [g.scale,f.scale],
    by intros; rw [g.act,f.act]⟩

def Map.pull (f : S.Map T) : T.O →ₐ[ℂ] S.O where
  toFun a := ⟨_, f.reg a.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem Map.pull_apply (f : S.Map T) (a : T.O) (x : S.X) :
    (f.pull a).val x = a.val (f x) := rfl

/-- Gauge invariant and homogeneous. -/
structure InvariantHomogeneous (S : GaugeSpace) (a : S.O) (i : ℤ) : Prop where
  act (g x) : a.val (S.act g x) = a.val x
  scale (z x) : a.val (S.scale z x) = (z : ℂ) ^ i * a.val x

theorem InvariantHomogeneous.pull {a : T.O} {i : ℤ} (h : T.InvariantHomogeneous a i) (f : S.Map T) :
    S.InvariantHomogeneous (f.pull a) i :=
  ⟨fun _ _ => by rw [f.pull_apply,f.pull_apply,f.act,h.act],
   fun _ _ => by rw [f.pull_apply,f.pull_apply,f.scale,h.scale]⟩

end GaugeSpace

/-- Holonomy tuple space. Projective coordinates identify scalar factors. -/
def matrixTuples (E : Type) : GaugeSpace where
  X := E → InvertibleSeries
  O := CoordinateRing.pi (fun _ => proj)
  scale z x i := dilate z (x i)
  reg_scale := by
    refine IsRegular.pi fun i => ?_
    have a :=
      ((reg_line.mpr puncturedLine_val).comp (IsRegular.fst (P := CoordinateRing.pi
              (fun _ : E => proj)))).pair
      ((IsRegular.eval (fun _ => proj) i).comp IsRegular.snd)
    have b := reg_dilate.comp a
    exact b
  scale_one x := funext fun _ => dilate_one _
  scale_mul z t x := funext fun _ => dilate_mul _ _ _
  act g x i := g * x i * g⁻¹
  reg_act := by
    refine IsRegular.pi fun i => ?_
    have a := proj_regular.reg_mul.comp ((IsRegular.fst (O := proj)).pair
      ((IsRegular.eval (fun _ => proj) i).comp IsRegular.snd))
    have b := proj_regular.reg_mul.comp (a.pair (proj_regular.reg_inv.comp IsRegular.fst))
    exact b
  act_one x := by simp
  act_mul g h x := by funext; simp [mul_assoc]
  scale_act z g x := by funext; simp

abbrev holonomies (s : Surface) := matrixTuples (Edges s)

theorem reg_matrixTuples {X : Type} {Q : CoordinateRing X} {E : Type} {f : X → (matrixTuples E).X} :
    IsRegular Q (matrixTuples E).O f ↔ ∀ i, IsRegular Q proj (fun x => f x i) :=
  reg_pi

abbrev leg (s : Surface) : Legs s → (holonomies s).X → InvertibleSeries :=
  legWord s

lemma reg_mulP {X : Type} {Q : CoordinateRing X} {f g : X → InvertibleSeries}
    (hf : IsRegular Q proj f) (hg : IsRegular Q proj g) : IsRegular Q proj (fun x => f x *
        g x) := by
  have a := proj_regular.reg_mul.comp (hf.pair hg)
  exact a

lemma reg_invP {X : Type} {Q : CoordinateRing X} {f : X → InvertibleSeries}
    (hf : IsRegular Q proj f) : IsRegular Q proj (fun x => (f x)⁻¹) := by
  have a := proj_regular.reg_inv.comp hf
  exact a

lemma reg_leg (s : Surface) : ∀ i, IsRegular (holonomies s).O proj (leg s i) := by
  have e (i : Edges s) : IsRegular (holonomies s).O proj (fun x => x i) :=
    IsRegular.eval (fun _ => proj) i
  cases s
  · exact fun _ => e 0
  · have a := reg_invP (reg_mulP (e 1) (e 0))
    exact triple (e 0) (e 1) a
  · have a := reg_mulP (reg_mulP (reg_mulP (reg_invP (e 1)) (reg_invP (e 0))) (e 1)) (e 0)
    exact triple (e 0) (e 1) a

def legMap (s : Surface) (i : Legs s) : (holonomies s).Map (holonomies .annulus) where
  toFun x _ := leg s i x
  reg := reg_matrixTuples.mpr fun _ => reg_leg ..
  scale z x := funext fun _ => (legWord_map (dilate z) s i x).symm
  act g x := funext fun _ => (legWord_map (MulAut.conj g).toMonoidHom s i x).symm

/-- Invert annulus holonomy. -/
def reverse : (holonomies .annulus).Map (holonomies .annulus) where
  toFun x i := (x i)⁻¹
  reg := reg_matrixTuples.mpr fun i => proj_regular.reg_inv.comp (IsRegular.eval (fun _ => proj) i)
  scale z x := funext fun i => (map_inv (dilate z) (x i)).symm
  act g x := funext fun i => (map_inv (MulAut.conj g) (x i)).symm

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts.GaugeSpace

open OAI.RepresentationTheory.Algebraic

variable {S T : GaugeSpace}

def HomogeneousDenominators (S : GaugeSpace) (D : Set S.O) :=
  ∀ d ∈ D, ∃ i, S.InvariantHomogeneous d i

variable {D : Set S.O} {E : Set T.O}

lemma HomogeneousDenominators.pull (l : T.HomogeneousDenominators E) (f : S.Map T) :
    S.HomogeneousDenominators (f.pull '' E) := by
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨i, h⟩ := l d hd
  exact ⟨i, h.pull f⟩

def HomogeneousDenominators.localization (l : S.HomogeneousDenominators D) : GaugeSpace where
  X := nonvanishingLocus D
  O := localizeCoordinates D
  scale z x := ⟨S.scale z x, by
    intro d hd; obtain ⟨i, h⟩ := l d hd
    rw [h.scale]
    exact mul_ne_zero (zpow_ne_zero _ z.ne_zero) (x.property _ hd)⟩
  reg_scale := by
    apply localizeCoordinates.lift
    · exact S.reg_scale.comp (IsRegular.fst.pair ((localizeCoordinates.reg D).comp IsRegular.snd))
    intro d hd; obtain ⟨i, h⟩ := l d hd
    refine (((puncturedLine_zpow (-i)).comp IsRegular.fst).mul
      ((localizeCoordinates.poly_back D d hd).comp IsRegular.snd)).congr ?_
    rintro ⟨z, x⟩
    change (z : ℂ)^(-i) * (d.val x.val)⁻¹ = (d.val (S.scale z x.val))⁻¹
    rw [zpow_neg, h.scale, mul_inv]
  scale_one x := Subtype.ext (S.scale_one x)
  scale_mul _ _ x := Subtype.ext (S.scale_mul _ _ x)

  act g x := ⟨S.act g x, by
    intro d hd; obtain ⟨i, h⟩ := l d hd
    rw [h.act]; exact x.property _ hd⟩
  reg_act := by
    apply localizeCoordinates.lift
    · exact S.reg_act.comp (IsRegular.fst.pair ((localizeCoordinates.reg D).comp IsRegular.snd))
    intro d hd; obtain ⟨i, h⟩ := l d hd
    refine ((localizeCoordinates.poly_back D d hd).comp IsRegular.snd).congr ?_
    rintro ⟨g, x⟩
    exact congrArg Inv.inv (h.act g x.val).symm
  act_one x := Subtype.ext (S.act_one x)
  act_mul _ _ x := Subtype.ext (S.act_mul _ _ x)
  scale_act _ _ x := Subtype.ext (S.scale_act _ _ x)

def HomogeneousDenominators.strip (l : S.HomogeneousDenominators D) : l.localization.Map S :=
  ⟨Subtype.val, localizeCoordinates.reg _, fun _ _ => rfl, fun _ _ => rfl⟩

def localizationMap (l : S.HomogeneousDenominators D) (k : T.HomogeneousDenominators E)
    (f : S.Map T)
    (h : Set.MapsTo f.pull E D) :
    l.localization.Map k.localization where
  toFun x := ⟨f x.val, fun _ hd => x.property _ (h hd)⟩
  reg := localizeCoordinates.lift _ (f.reg.comp (localizeCoordinates.reg D)) (fun _ hd => localizeCoordinates.poly_back D _ (h hd))
  scale z x := Subtype.ext (f.scale z x.val)
  act g x := Subtype.ext (f.act g x.val)

structure LocalizationMap (f : S.Map T) (D : Set T.O) : Prop where
  homogeneousDenominators : T.HomogeneousDenominators D
  inv : ∀ d ∈ D, IsUnit (f.pull d)
  ker : ∀ a, f.pull a = 0 → ∃ d ∈ Submonoid.closure D, d*a = 0
  sur : ∀ g, ∃ d ∈ Submonoid.closure D, ∃ a, f.pull d * g = f.pull a

lemma HomogeneousDenominators.localizationMap (l : S.HomogeneousDenominators D)
    (u : DetectsLocalization S.O) (c : D.Countable) :
    LocalizationMap l.strip D :=
  ⟨l, localizeCoordinates.inv _, fun _ => localizeCoordinates.ker _ u c, localizeCoordinates.sur _⟩

end JetCharts.GaugeSpace

end

end OAI.Geometry.ExoticSphere

/-! Affine series parameters. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts

open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2
  OAI.RepresentationTheory.Graded.GL2Jet
open PowerSeries hiding X
open Function

variable {I J : Type}

def seriesCoordinates (I : Type) : CoordinateRing (I → Series) :=
  Algebra.adjoin ℂ (Set.range
    (fun p : I × ℕ => fun x : I → Series => _root_.PowerSeries.coeff p.2 (x p.1)))

lemma coordinate_regularSeries (i : I) : RegularSeries (seriesCoordinates I) (fun x => x i) :=
  fun n => IsPolynomial.scalar.mpr (Algebra.subset_adjoin ⟨(i, n), rfl⟩)

lemma regular_seriesCoordinates {X : Type} {O : CoordinateRing X} {f : X → I → Series}
    (h : ∀ i, RegularSeries O (fun x => f x i)) :
    IsRegular O (seriesCoordinates I) f := by
  apply IsRegular.adjoin
  rintro _ ⟨p, rfl⟩
  exact IsPolynomial.scalar.mp (h p.1 p.2)

def params (I : Type) : GaugeSpace where
  X := I → Series
  O := seriesCoordinates I
  scale z x i := rescale (z : ℂ) (x i)
  reg_scale := regular_seriesCoordinates fun i =>
    ((coordinate_regularSeries i).comp IsRegular.snd).scale (puncturedLine_val.comp IsRegular.fst)
  scale_one x := by funext; rw [Units.val_one,rescale_one]; rfl
  scale_mul z t x := by funext; rw [rescale_rescale,mul_comm]; rfl
  act _ := id
  reg_act := IsRegular.snd
  act_one _ := rfl
  act_mul _ _ _ := rfl
  scale_act _ _ _ := rfl

abbrev parameters (s : Surface) := params (Legs s)

def coefficient (i : I) (n : ℕ) : (params I).O :=
  ⟨fun x => _root_.PowerSeries.coeff n (x i), IsPolynomial.scalar.mp (coordinate_regularSeries i n)⟩

lemma invariantHomogeneous_coefficient (i : I) (n : ℕ) :
    (params I).InvariantHomogeneous (coefficient i n) n := by
  refine ⟨fun _ _ => rfl, fun _ _ => ?_⟩
  rw [zpow_natCast]
  exact coeff_rescale ..

def paramsMap (f : I → J) : (params J).Map (params I) where
  toFun x i := x (f i)
  reg := regular_seriesCoordinates fun i => coordinate_regularSeries (f i)
  scale _ _ := rfl
  act _ _ := rfl

lemma closedCoordinates_params (I : Type) [Countable I] :
    ClosedCoordinates (params I).O := by
  apply ClosedCoordinates.of_generators (fun p : I × ℕ => coefficient p.1 p.2) rfl
  intro χ
  exact ⟨fun i => mk (fun n => χ (coefficient i n)),
    fun p => (coeff_mk p.2 (fun n => χ (coefficient p.1 n))).symm⟩

def evaluatePolynomial (I : Type) :
    MvPolynomial (I × ℕ) ℂ →ₐ[ℂ] (params I).O :=
  MvPolynomial.aeval (fun p => coefficient p.1 p.2)

lemma evaluatePolynomial_x (i : I) (n) :
    evaluatePolynomial I (MvPolynomial.X (i, n)) = coefficient i n := MvPolynomial.aeval_X ..

lemma evaluatePolynomial_free (I : Type) :
    Bijective (evaluatePolynomial I) := by
  constructor

  · intro p q h
    apply MvPolynomial.funext
    intro v
    let x : (params I).X := fun i => mk (fun n => v (i, n))
    have e : (evaluate _ x).comp (evaluatePolynomial I) = MvPolynomial.aeval v := by
      apply MvPolynomial.algHom_ext
      rintro ⟨i, n⟩
      rw [AlgHom.comp_apply, evaluatePolynomial_x, MvPolynomial.aeval_X]
      exact coeff_mk n (fun m => v (i, m))
    rw [← MvPolynomial.aeval_eq_eval, ←e, AlgHom.comp_apply, AlgHom.comp_apply, h]
  · rw [←AlgHom.range_eq_top, evaluatePolynomial, MvPolynomial.aeval_range]
    apply adjoin_in
    rw [← Set.range_comp]
    rfl

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts
open MvPolynomial

def symmetrizedTrace (z : ℂ) := 2 + z + z⁻¹

def resonantTraces : Set ℂ :=
  symmetrizedTrace '' (⋃ n : ℕ, (Polynomial.nthRootsFinset (n+1) (1 : ℂ) : Set ℂ))

lemma countable_resonantTraces : resonantTraces.Countable :=
  (Set.countable_iUnion (fun _ => (Finset.finite_toSet _).countable)).image symmetrizedTrace

lemma symmetrizedTrace_resonantTraces {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z^n = 1) :
    symmetrizedTrace z ∈ resonantTraces := by
  cases n
  · omega
  case succ n =>
    exact ⟨_, Set.mem_iUnion.mpr ⟨n, (Polynomial.mem_nthRootsFinset hn _).mpr h⟩, rfl⟩

lemma resonantTraces_zero : (0 : ℂ) ∈ resonantTraces := by
  rw [show (0 : ℂ) = symmetrizedTrace (-1) by norm_num [symmetrizedTrace]]
  exact symmetrizedTrace_resonantTraces (n := 2) (by decide) (by norm_num)

lemma resonantTraces_four : (4 : ℂ) ∈ resonantTraces := by
  rw [show (4 : ℂ) = symmetrizedTrace 1 by norm_num [symmetrizedTrace]]
  exact symmetrizedTrace_resonantTraces (n := 1) (by decide) (by norm_num)

variable {R : Type} [CommRing R]

def pantsDiscriminant (x y z : R) := (x+y+z-4)^2 - x*y*z

def handleDiscriminant (x y z : R) := (x*y-4*(x+y-2))^2 - 16*z

variable {I J : Type}

def resonancePolynomials (I : Type) : Set (MvPolynomial I ℂ) :=
  Set.range (fun p : I × resonantTraces => X p.1 - C p.2.val) ∪
  Set.range (fun p : I × I × I => pantsDiscriminant (X p.1) (X p.2.1) (X p.2.2)) ∪
  Set.range (fun p : I × I × I => handleDiscriminant (X p.1) (X p.2.1) (X p.2.2))

lemma countable_resonancePolynomials [Countable I] : (resonancePolynomials I).Countable := by
  have := countable_resonantTraces.to_subtype
  exact ((Set.countable_range _).union (Set.countable_range _)).union (Set.countable_range _)

lemma resonancePolynomials_rename (f : I → J) :
    Set.MapsTo (rename f) (resonancePolynomials I) (resonancePolynomials J) := by
  rintro _ ((⟨⟨i,z⟩,rfl⟩|⟨⟨i,j,k⟩,rfl⟩)|⟨⟨i,j,k⟩,rfl⟩)
  · exact .inl (.inl ⟨(f i, z), by simp⟩)
  · exact .inl (.inr ⟨(f i, f j, f k), by simp [pantsDiscriminant, map_ofNat]⟩)
  · exact .inr ⟨(f i, f j, f k), by simp [handleDiscriminant, map_ofNat]⟩

lemma resonancePolynomials_ne : ∀ p ∈ resonancePolynomials I, p ≠ 0 := by
  rintro _ ((⟨⟨i,z⟩,rfl⟩|⟨⟨i,j,k⟩,rfl⟩)|⟨⟨i,j,k⟩,rfl⟩) e
  · have := congrArg (aeval (fun _ => z.val + 1)) e
    simp at this

  · have := congrArg (aeval (fun _ => (0 : ℂ))) e
    norm_num [pantsDiscriminant, map_ofNat] at this
  · have := congrArg (aeval (fun _ => (0 : ℂ))) e
    norm_num [handleDiscriminant, map_ofNat] at this

def evaluateConstantCoeffs (I : Type) : MvPolynomial I ℂ →ₐ[ℂ] (params I).O :=
  aeval (fun i => coefficient i 0)

lemma evaluateConstantCoeffs_coefficient (i : I) :
    evaluateConstantCoeffs I (X i) = coefficient i 0 := aeval_X ..

lemma evaluateConstantCoeffs_val (p : MvPolynomial I ℂ) (x : (params I).X) :
    (evaluateConstantCoeffs I p).val x = aeval (fun i => PowerSeries.constantCoeff (x i)) p := by
  change ((evaluate _ x).comp (evaluateConstantCoeffs I)) p = _
  rw [evaluateConstantCoeffs, comp_aeval]
  congr 2
  funext i
  exact PowerSeries.coeff_zero_eq_constantCoeff_apply _

lemma constantCoeffs_invariant (p : MvPolynomial I ℂ) :
    (params I).InvariantHomogeneous (evaluateConstantCoeffs I p) 0 := by
  refine ⟨fun _ _ => rfl, fun z x => ?_⟩
  rw [evaluateConstantCoeffs_val, evaluateConstantCoeffs_val, zpow_zero, one_mul,
      show (fun i => PowerSeries.constantCoeff ((params I).scale z x i)) =
        (fun i => PowerSeries.constantCoeff (x i)) from ?_]
  funext i
  change PowerSeries.constantCoeff (PowerSeries.rescale (z : ℂ) (x i)) = _
  rw [←PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul]

lemma evaluateConstantCoeffs_map (f : I → J) (p : MvPolynomial I ℂ) :
    (paramsMap f).pull (evaluateConstantCoeffs I p) = evaluateConstantCoeffs J (rename f p) := by
  apply Subtype.ext; funext x
  rw [GaugeSpace.Map.pull_apply, evaluateConstantCoeffs_val, evaluateConstantCoeffs_val,
      aeval_rename]
  rfl

end JetCharts

end

end OAI.Geometry.ExoticSphere
