module

public import OAI.NumberTheory.Langlands.Challenges.GeneralizedRamanujan
public import OAI.NumberTheory.Langlands.Challenges.WeightMonodromy
public import OAI.NumberTheory.Langlands.ArchBlock
public import OAI.NumberTheory.Langlands.IndSpec.ArchIndDefs
import OAI.NumberTheory.Langlands.Carta.Closure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Reciprocity
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.CartaStock
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.ArchOps
import OAI.NumberTheory.Langlands.GNS
import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Foundation
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.ArchBlocks
import OAI.NumberTheory.Langlands.ArchGLDefs
import OAI.NumberTheory.Langlands.WD.MapReflection
import OAI.NumberTheory.Langlands.ParamBridge
import OAI.NumberTheory.Langlands.BZBridge
import OAI.RepresentationTheory.Langlands.NonarchAdmissibilityClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Interpret
import OAI.NumberTheory.Langlands.BridgeFactors
import OAI.NumberTheory.Langlands.WD.WDFactorsMap
import OAI.NumberTheory.Langlands.WD.MapBasic
import OAI.NumberTheory.Langlands.ArchGalois
import OAI.NumberTheory.Langlands.Carta.Eigen
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ops
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.ParamArchDefs
import OAI.NumberTheory.Langlands.ArchClosure
import OAI.NumberTheory.Langlands.WD.WDEuler
import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Geometry
import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Sound
import OAI.NumberTheory.Langlands.PlacesGalois

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Challenges

open Filter _root_.MeasureTheory _root_.NumberField
open scoped Matrix InnerProductSpace

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}

namespace Atlas

variable (A : Atlas C n)

variable {I : Type} [Fintype I] [LinearOrder I]
variable (v : Place F) (s : Blocks n I)

def delta (g : ∀ i, MGL (s.size i) (C.K v)) : ℝ :=
  ∏ i, ∏ j with i < j,
    A.localNorm v (g i) ^ s.size j / A.localNorm v (g j) ^ s.size i

/-- Inducing from lower standard parabolic. -/
structure Parabolic (coord : ∀ i, Fin (s.size i) → Fin n) (P : Subgroup (MGL n (C.K v)))
    (spec : IndSpec (MGL n (C.K v)) P (∀ i, MGL (s.size i) (C.K v))) : Prop where
  mem (g) : g ∈ P ↔ ∀ i j, i < j → ∀ x y, g.val (coord i x) (coord j y) = 0
  compact : spec.K = A.K v
  emb : spec.emb = P.subtype
  proj (p : P) (i x y) : (spec.proj p i).val x y = p.val.val (coord i x) (coord i y)
  half (p : P) : spec.half p = (Real.sqrt (A.delta v s (spec.proj p)))⁻¹
  mean : ∃ μ : Measure spec.K, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ ∧
    ∀ f, spec.kMean f = ∫ k, f k.val ∂μ


def IsExternal (σ : ∀ i, Local C (s.size i) v)
    (τ : HilbRep (∀ i, MGL (s.size i) (C.K v))) : Prop :=
  τ.Unitary ∧
  ∃ pure : (∀ i, σ i) → τ,
    Dense (Submodule.span ℂ (Set.range pure) : Set τ) ∧
    (∀ x y, ⟪pure x, pure y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ) ∧
    (∀ g x, τ.ρ g (pure x) = pure fun i => (σ i).ρ (g i) (x i))

def Induced (σ : ∀ i, Local C (s.size i) v) (π : Local C n v) : Prop :=
  ∃ (coord : ∀ i, Fin (s.size i) → Fin n), ∃ P spec,
    (∀ i j, (coord i j).val = s.offset i + j.val) ∧ A.Parabolic v s coord P spec ∧
    ∃ τ, IsExternal v s σ τ ∧ ∃ j, spec.CompactModel τ π j

variable (w : InfinitePlace F)

/-- Coefficient for inducing block. Square root in plane case automatically gives zero
on the other component. -/
def bare : (b : ArchBlock) → MGL b.dim (C.K w) → ℂ
  | .real e _, g => (A.axis w g.val.det / ‖g.val.det‖) ^ e.val
  | .complex m _, g => (A.axis w g.val.det / ‖g.val.det‖) ^ m
  | .plane k _, g =>
    let entry : Fin 2 → Fin 2 → ℂ := fun i j => A.axis w (g.val i j)
    ((2 * (Real.sqrt (A.axis w g.val.det).re : ℂ)) /
      (entry 0 0 + entry 1 1 + Complex.I * (entry 1 0 - entry 0 1))) ^ (k.val + 1)

structure Block (b : ArchBlock) (σ : Local C b.dim (Place.infinite w)) : Prop where
  unitary : σ.Unitary
  irred : σ.Irred

  coefficient : (fun g => (A.localNorm w g : ℂ) ^ b.exponent * A.bare w b g) ∈ σ.diagonal

/-- The archimedean component is the indicated normalized parabolic induction. -/
def AtInfinity (π : Global C n) (v : InfinitePlace F) (s : Carta.Shape n) : Prop :=
  (∀ i, (s.b i).degree = A.degree v ∧ (s.b i).Unitary) ∧
  ∃ σ, A.Component π v σ ∧ ∃ τ : ∀ i, Local C (s.b i).dim (Place.infinite v),
    (∀ i, A.Block v (s.b i) (τ i)) ∧ A.Induced v ⟨_, s.shape⟩ τ σ

end Atlas

/-- One representative per isomorphism class of unitary cuspidal representations. -/
structure Cusps (A : Atlas C n) where
  P : Type
  rep : P → Global C n
  cusp (π) : A.Cusp (rep π)
  exhaust (σ) : A.Cusp σ → ∃ π, σ.IsIso (rep π)
  unique (π τ) : (rep π).IsIso (rep τ) → π = τ
  loc (π : P) (v : FinPlace F) : Local C n v.toPlace
  component (π) (v : FinPlace F) : A.Component (rep π) v (loc π v)
  shape (π : P) (v : InfinitePlace F) : Carta.Shape n
  infinity (π v) : A.AtInfinity (rep π) v (shape π v)
  cofinite (π) : ∀ᶠ v in cofinite, ∃ α, A.SatakeMatch (rep π) v α

namespace GaloisTheory

section
variable [Closures] {p : ℕ} [Fact p.Prime] {A : Atlas C n}

namespace Sound

attribute [local instance] scalars tower

variable {v : FinPlace F} {s : Site v} (b : Beaker p) (c : Lift p s) (X : GaloisRep p s.K)

def lattice (j : ℤ) :=
  LinearMap.range (LinearMap.mul ℚ_[p] b.B (b.t ^ j) ∘ₗ b.plus.val.toLinearMap)

/-- The filtered piece on the τ-component of the de Rham periods. -/
def step (τ : s.K →+* Coeff p) (j : ℤ) : Submodule (Coeff p) (T X b.B) :=
  DdR b c X ⊓ LinearMap.range (tensor X X LinearMap.id (lattice b j).subtype) ⊓
  ⨅ a : s.K, LinearMap.ker (times X (b.const (c.bar (algebraMap s.K _ a))) -
    τ a • LinearMap.id)

end Sound

/-- The exponents of the restriction to ℂˣ after twisting by |det|^(-w/2) are integral. -/
def AlgebraicCusp (B : Cusps A) (π : B.P) (w : ℤ) : Prop :=
  ∀ v, ∀ a ∈ (((B.shape π v).labels.map (·.twist (-(w : ℂ)/2))).bind ArchBlock.weights),
    ∃ z : ℤ, a.2 + (a.1 : ℂ)/2 = z

def SamePair {k W : Type} [Field k] [Group W] (D E : Pair k W) : Prop :=
  ∃ f : D.r.ρ.Equiv E.r.ρ, ∀ x, f (D.N x) = E.N (f x)

variable (w : World p F) (ι : Coeff p ≃+* ℂ)
  (φ : ∀ v, (w.s v).W) (B : Cusps A)

def IrreducibleGeometric (n : ℕ) (X : GaloisRep p F) : Prop :=
  X.Simple ∧ w.Geometric X ∧ X.dim = n

/-- Satake parameters for the unitary normalization, using geometric Frobenius. -/
def AtPrime (X : GaloisRep p F) (π : B.P) (a : ℤ) (v : FinPlace F) : Prop :=
  let g := (w.s v).gal ((w.s v).send (φ v))⁻¹
  A.SatakeMatch (B.rep π) v
    (((X.ρ g).charpoly.roots).map fun z => (v.q : ℂ)^(-(a : ℂ)/2) * ι z)

def Match (X : GaloisRep p F) (π : B.P) (a : ℤ) : Prop :=
  ∀ᶠ v in cofinite, AtPrime w ι φ B X π a v

/-- Unramifiedness of the Weil–Deligne pair and its normalized geometric
Frobenius roots, including places over the coefficient prime. -/
def FiniteMatch (X : GaloisRep p F) (π : B.P) (a : ℤ) (v : FinPlace F) : Prop :=
  let d := w.D X v
  let unram := d.N = 0 ∧ ∀ g, (w.s v).deg g = 0 → d.r.ρ g = 1
  (A.Spherical v (B.loc π v) ↔ unram) ∧
    (unram → A.SatakeMatch (B.rep π) v
      (((d.r.ρ (w.s v).frob⁻¹).charpoly.roots).map fun z => (v.q : ℂ)^(-(a : ℂ)/2) * ι z))

/-- Hodge–Tate labels read from the filtered de Rham periods at the embedding η. -/
def HodgeTate (b : Beaker p) (X : GaloisRep p F) (η : F →+* Coeff p) (h : Multiset ℤ) : Prop :=
  ∃ v : FinPlace F, v.p.val = p ∧ ∃ (τ : (w.s v).K →+* Coeff p) (c : Sound.Lift p (w.s v)),
    Isometry τ ∧ τ.comp (w.s v).inc = η ∧
    ∀ j : ℤ, Module.finrank (Coeff p) (Sound.step b c (w.loc X v) τ j) =
      (h.filter (· ≤ -j)).card

open Classical in
/-- Both orientations of the angular weights at infinity. -/
def Angles (b : Beaker p) (X : GaloisRep p F) (π : B.P) (a : ℤ) (v : InfinitePlace F) : Prop :=
  ∀ e : C.K v →+* ℂ, Isometry e →
    ∃ h, HodgeTate w b X (ι.symm.toRingHom.comp (e.comp (C.emb v))) h ∧
      let t := ((B.shape π v).labels.map (·.twist (-(a : ℂ)/2))).bind ArchBlock.weights
      (if e = A.axis v then t else t.map fun z => (-z.1, z.2)) =
        h.map fun i => (a + 2*i, -(a : ℂ)/2)

/-- Real blocks contribute their signs to the trace at j, and plane blocks contribute zero. -/
def Signs (X : GaloisRep p F) (π : B.P) (a : ℤ) (v : InfinitePlace F) : Prop :=
  ∃ (i : Closure F →+* ℂ) (g : Galois F),
    (∀ x, i (algebraMap F _ x) = A.axis v (C.emb v x)) ∧
    (∀ x, i (g x) = star (i x)) ∧
    ι (LinearMap.trace (Coeff p) X (X.ρ g)) = Complex.I ^ a *
      ((B.shape π v).labels.map (ArchBlock.rec (motive := fun _ => ℂ)
        (fun e _ => (-1 : ℂ)^e.val) (fun _ _ => 0) (fun _ _ => 1))).sum

structure Correspondence (b : Beaker p) : Prop where
  forward (X) : IrreducibleGeometric w n X → ∃! t : B.P × ℤ, Match w ι φ B X t.1 t.2
  backward (π a) : AlgebraicCusp B π a →
    ∃ X, IrreducibleGeometric w n X ∧ Match w ι φ B X π a
  unique (X Y π a) : IrreducibleGeometric w n X → IrreducibleGeometric w n Y →
    Match w ι φ B X π a → Match w ι φ B Y π a → X.Iso Y
  algebraic (X π a) : IrreducibleGeometric w n X → Match w ι φ B X π a → AlgebraicCusp B π a
  good (X π a) : IrreducibleGeometric w n X → Match w ι φ B X π a →
    ∀ v : FinPlace F, v.p.val ≠ p → w.Unramified X v → AtPrime w ι φ B X π a v
  finite (X π a) : IrreducibleGeometric w n X → Match w ι φ B X π a →
    ∀ v, FiniteMatch w ι B X π a v
  angles (X π a) : IrreducibleGeometric w n X → Match w ι φ B X π a →
    ∀ v, Angles w ι B b X π a v
  signs (X π a) : IrreducibleGeometric w n X → Match w ι φ B X π a →
    ∀ v : InfinitePlace F, v.IsReal → Signs ι B X π a v
  localCompatibility (X Y π τ a) : IrreducibleGeometric w n X → IrreducibleGeometric w n Y →
    Match w ι φ B X π a → Match w ι φ B Y τ a →
    ∀ v, (B.loc π v).IsIso (B.loc τ v) ↔ SamePair (w.D X v) (w.D Y v)

end

set_option maxHeartbeats 2000000

open Bridge
open WeightMonodromy GlobalLanglandsGroup GaloisReciprocity
open scoped Period.Canonical LocalWD.Canonical

namespace Concrete

attribute [local instance] closures
attribute [local instance] _root_.OAI.RepresentationTheory.Langlands.hasNonarchAdmissibility

variable {p : ℕ} [Fact p.Prime] [NeZero n]

private theorem occurs (π : UCusp F n) : (Carta.atlas F n).Cusp π.rep :=
  ((Carta.haveDictionary F n).cusp _).mpr ⟨π, HilbRep.IsIso.refl _⟩

private theorem arch (π : UCusp F n) (v : InfinitePlace F) :
    ∃ s, (Carta.atlas F n).ArchMatch π.rep v s :=
  (((Carta.haveDictionary F n).charter).regular _ (occurs π)).infinity v

private abbrev list (π : UCusp F n) (v : InfinitePlace F) : Carta.Shape n := (arch π v).choose

omit [NeZero n] in
private lemma bare_eq (B : Carta.Atlas F n) (v : InfinitePlace F) (b : ArchBlock) :
    (atlas B).bare v b = B.bare v b := by
  cases b <;> rfl

private abbrev cusps (F : Type) [Field F] [NumberField F] (n : ℕ) [NeZero n] :
    Cusps (atlas (Carta.atlas F n)) where
  P := UCusp F n
  rep π := π.rep
  cusp π := (cusp _).mpr (occurs π)
  exhaust σ hs := ((Carta.haveDictionary F n).cusp σ).mp ((cusp _).mp hs)
  unique π τ e := UCusp.ext (HilbDual.eq_of_isIso e)
  loc π v := (π.loc v).rep
  component π v := (component _).mpr
    (((Carta.haveDictionary F n).component π (HilbRep.IsIso.refl _) v _).mpr
      (HilbRep.IsIso.refl _))
  shape := list
  infinity π v := by
    let s := list π v
    have h := (arch π v).choose_spec
    obtain ⟨_, _, τ, ht, P, spec, a, σ, hs, j, hj⟩ :=
      (Carta.haveDictionary F n).charter.series.model v s h.1
    let b : Blocks n s.I := ⟨_, s.shape⟩
    refine ⟨h.1, _, (component _).mpr h.2, τ, ?_, b.coord, P, spec,
      fun _ _ => rfl, ?_, σ, hs, j, hj⟩
    · intro i
      refine ⟨(ht i).unitary, (ht i).irred, ?_⟩
      simp only [bare_eq]
      exact (ht i).coefficient
    · exact ⟨a.mem, a.compact, a.emb, a.proj, a.half, a.mean⟩
  cofinite π :=
    (((Carta.haveDictionary F n).charter.regular _ (occurs π)).cofinite).mono
      fun _ h => h.imp fun _ => (satake _).mpr

private theorem archLabels (π : UCusp F n) (v : InfinitePlace F) (a : ℤ) :
    ((raw (π, a)).params.infinite v).archBlocks =
      (list π v).labels.map (·.twist (-(a : ℂ)/2)) := by
  have h := ((Carta.haveDictionary F n).arch π (HilbRep.IsIso.refl _) v _).mp
    (arch π v).choose_spec
  have he : (π.loc v).archParam.archBlocks = (list π v).labels := by
    apply Param.archBlocks_eq
    · intro b hb
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hb
      exact (h.1 i).1
    · rw [show (list π v).labels = (π.loc v).archBlocks from h.2]
      rfl
  change (((π.loc v).archParam).twist ((-((a : ℝ))/2 : ℝ) : ℂ)).archBlocks = _
  rw [Param.archBlocks_twist, he]
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_intCast, Complex.ofReal_ofNat]

private theorem integral (π : UCusp F n) (a : ℤ) :
    AlgebraicCusp (cusps F n) π a ↔ (raw (π, a)).LAlg := by
  constructor
  · intro h τ
    let v := InfinitePlace.mk τ
    have e : ∀ z ∈ (((raw (π,a)).params.infinite v).archBlocks.bind ArchBlock.weights),
        LIntegral z := by
      rw [archLabels]
      exact h v
    unfold archWeightsOf Param.weights
    split
    · exact e
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
      obtain ⟨u, t⟩ := e x hx
      refine ⟨u - x.1, ?_⟩
      push_cast
      rw [← t]
      ring
  · intro h v
    have q := h ((archEmb (Place.infinite v).Comp).comp (algebraMap F _))
    rw [archWeightsOf_comp _ v _ (isometry_archEmb _), Param.weights_archEmb, archLabels] at q
    exact q

private abbrev φ (v : FinPlace F) := (Charter.places v).2.2.2.2.1.choose

variable (ι : QpBar p ≃+* ℂ) (X : FRep (QpBar p) (AbsGal F))

private theorem atPrime (π : UCusp F n) (a : ℤ) (v : FinPlace F) :
    AtPrime (world p F) ι φ (cusps F n) X π a v ↔
      (π.loc v).Spherical ∧ normalizedRoots ι X a v = π.satake v := by
  have e : (Charter.camp v).gal ((Charter.camp v).send (φ v))⁻¹ = v.gFrob :=
    (map_inv (Charter.camp v).gal _).trans <|
      (congrArg Inv.inv (Charter.places v).2.2.2.2.1.choose_spec.2.2).trans
        (Charter.places v).2.2.2.2.2.symm
  unfold AtPrime
  dsimp only
  rw [show ((world p F).s v).gal (((world p F).s v).send (φ v))⁻¹ = v.gFrob from e]
  exact (satake _).trans ((Carta.haveDictionary F n).satake π (HilbRep.IsIso.refl _) v _)

private theorem matched (π : UCusp F n) (a : ℤ) :
    Match (world p F) ι φ (cusps F n) X π a ↔ Reciprocal ι X (raw (π, a)) := by
  rw [(coreResult.field F ι).raw_iff]
  constructor
  · intro h
    exact h.mono fun v hv => by simpa using ((atPrime ι X π a v).mp hv).2.symm
  · intro h
    filter_upwards [h, (cusps F n).cofinite π] with v hv hc
    obtain ⟨α, ha⟩ := hc
    refine (atPrime ι X π a v).mpr ⟨?_, ?_⟩
    · exact (((Carta.haveDictionary F n).satake π (HilbRep.IsIso.refl _) v α).mp
        ((satake _).mp ha)).1
    · simpa using hv.symm

omit [NeZero n] in
private theorem irred :
    IrreducibleGeometric (world p F) n X ↔ IrredGeom n X :=
  and_congr Iff.rfl (and_congr (Charter.geometric X) Iff.rfl)


private theorem atGood (π : UCusp F n) (a : ℤ) (hg : IrredGeom n X)
    (h : Reciprocal ι X (raw (π, a))) (v : FinPlace F) (hv : X.Good v) :
    AtPrime (world p F) ι φ (cusps F n) X π a v := by
  have := purityInput
  have := coreResult.isobar
  have he := ((coreResult.field F ι).normalized n |>.all_places hg h).2.weight
  obtain ⟨j, hj⟩ := hg.2.1.simple_weight hg.1 ι
  have hd : 0 < X.dim := hg.2.2.symm ▸ NeZero.pos n
  have ej : j = a := by
    rw [hg.2.1.arithWeight_eq hj hd, neg_neg] at he
    exact_mod_cast he
  subst j
  obtain ⟨τ, _, hall, hu⟩ := IsobarReciprocity.cusp hg.2.2 hg.1 hg.2.1 hj
  have eq : π = τ := hu π (by
    simpa [IsobarMatch] using ((coreResult.field F ι).raw_iff X π a).mp h)
  subst τ
  exact (atPrime ι X π a v).mpr ⟨(hall v hv).1, (hall v hv).2.symm⟩

omit [NeZero n] in
private theorem atLocal (Y : FRep (QpBar p) (AbsGal F))
    (π τ : UCusp F n) (a : ℤ) (v : FinPlace F)
    (hx : AllPlaces ι X (raw (π, a)) a) (hy : AllPlaces ι Y (raw (τ, a)) a) :
    (π.loc v).rep.IsIso (τ.loc v).rep ↔ SamePair ((world p F).D X v) ((world p F).D Y v) := by
  have := GlobalLanglandsGroup.Fun.cartaStock.2.2.1
  have e : (π.loc v).rep.IsIso (τ.loc v).rep ↔ (X.wd v).Iso (Y.wd v) := by
    rw [← WD.iso_map_iff (σ := ι.toRingHom), ← WD.cl_eq_iff, hx.finite, hy.finite,
      Param.wd_inj, HilbDual.isIso_iff_eq]
    change π.loc v = τ.loc v ↔
      (localRec (π.loc v).toIrr).twist ((raw (π, a)).exponent : ℂ) =
      (localRec (τ.loc v).toIrr).twist ((raw (π, a)).exponent : ℂ)
    rw [Param.twist_inj, (LocalReciprocityGL.isRec v.Comp).bijective.injective.eq_iff,
      HilbDual.toIrr_injective.eq_iff]
  refine e.trans ⟨?_, ?_⟩
  · rintro ⟨f⟩
    exact ⟨f.r, f.map_N'⟩
  · rintro ⟨f, hf⟩
    exact ⟨⟨f, hf⟩⟩

private theorem atFinite (π : UCusp F n) (a : ℤ) (v : FinPlace F)
    (h : AllPlaces ι X (raw (π, a)) a) :
    FiniteMatch (world p F) ι (cusps F n) X π a v := by
  have := glossaryInput
  let R := (raw (π, a)).params.finite v
  have ht : π.params.finite v = R.twist (a/2) := by
    simp [R, RealCusp.params, raw, neg_div]
  have hu : (X.wd v).Unramified ↔ R.Unramified := by
    rw [← WD.unramified_map _ ι.toRingHom, ← WD.Class.unramified_cl, h.finite,
      Param.unramified_wd]
  have hi : (Isobar.of π).Unramified v ↔ (X.wd v).Unramified := by
    rw [IsobarSatake.iff_unramified, Isobar.params_of, ht, Param.unramified_twist, hu]
  have hs : (π.loc v).Spherical ↔ (X.wd v).Unramified :=
    (Isobar.unramified_of π v).symm.trans hi
  have key (α) := (satake (Carta.atlas F n) (π := π.rep) (v := v) (α := α)).trans
    ((Carta.haveDictionary F n).satake π (HilbRep.IsIso.refl _) v α)
  constructor
  · exact (Carta.spherical_iff F n v (π.loc v)).trans hs
  · intro u
    change (X.wd v).Unramified at u
    refine (key _).mpr ⟨hs.mpr u, ?_⟩
    have eq : R.eulerRoots = (X.wd v).eulerRoots.map ι := by
      rw [← Param.eulerRoots_wd, ← h.finite v, WD.Class.eulerRoots_cl,
        WD.eulerRoots_map]
      rfl
    change ((X.wd v).r.roots (WeilDegree.frob _)⁻¹).map (fun z => (v.q : ℂ)^(-(a : ℂ)/2) * ι z) = π.satake v
    rw [← Isobar.satake_of π v, IsobarSatake.satake _ _ (hi.mpr u), Isobar.params_of,
      ht, roots_finite_twist, ← (hu.mp u).eulerRoots_frob, eq, u.eulerRoots, Multiset.map_map, neg_div]
    rfl

private theorem atAngles (π : UCusp F n) (a : ℤ) {b : Charter.Beaker p}
    (hw : (Charter.library p F).Basics)
    (hu : ∀ v, Charter.Sound b ((Charter.library p F).view v))
    (hg : (Charter.library p F).Geometric X) (h : AllPlaces ι X (raw (π, a)) a)
    (v : InfinitePlace F) : Angles (world p F) ι (cusps F n) (periods b) X π a v := by
  intro e he
  let η := ι.symm.toRingHom.comp (e.comp (algebraMap F (Place.infinite v).Comp))
  refine ⟨X.ht η, ?_, ?_⟩
  · obtain ⟨u, hp, τ, eτ⟩ := hw.extend η
    obtain ⟨c, hc⟩ := (hu u).here hp
    let l : Sound.Lift p ((world p F).s u) := ⟨c.bar,c.isometry,c.gal,c.conjugate,c.f,c.size⟩
    refine ⟨u, hp, τ.val, l, τ.property, eτ, ?_⟩
    rw [← eτ, X.ht_local]
    exact hc.labels _ (hw.local_good hg u) τ
  · have ha := h.angles η
    have heq : ι.toRingHom.comp η = e.comp (algebraMap F (Place.infinite v).Comp) := by
      ext x
      exact ι.apply_symm_apply _
    rw [heq, archWeightsOf_comp _ v e he, Param.weights, archLabels] at ha
    exact ha

private theorem atSigns (π : UCusp F n) (a : ℤ) (h : AllPlaces ι X (raw (π, a)) a)
    (v : InfinitePlace F) (hv : v.IsReal) : Signs ι (cusps F n) X π a v := by
  have hr := (Carta.LanglandsCorrespondence.arch_degree v).1.mp hv
  let g := AbsGal.archConj (Place.infinite v).Comp
  refine ⟨(archAlgEquiv (Place.infinite v).Comp).toRingHom.comp (Place.infinite v).loc.bar, (Place.infinite v).loc.galMap g, ?_, ?_, ?_⟩
  · intro x
    change archAlgEquiv _ ((Place.infinite v).loc.bar (algebraMap F _ x)) = archEmb (Place.infinite v).Comp (algebraMap F _ x)
    rw [(Place.infinite v).loc.commutes, Place.loc_base, archAlgEquiv_algebraMap]
  · intro x
    change archAlgEquiv _ ((Place.infinite v).loc.bar ((Place.infinite v).loc.galMap g x)) = _
    rw [(Place.infinite v).loc.bar_galMap]
    exact AbsGal.archAlgEquiv_archConj hr _
  · refine (h.signs v hv).trans (congrArg _ ?_)
    have hχ := ((raw (π,a)).params.infinite v).char_arch_neg 1
    rw [map_one, one_mul, archLabels, Multiset.map_map] at hχ
    refine hχ.trans (congrArg Multiset.sum (Multiset.map_congr rfl ?_))
    intro z _
    cases z <;> simp [Function.comp, ArchBlock.twist, ArchBlock.jChar, ArchBlock.complexChar,
      ArchBlock.weightChar, ArchBlock.weights]

private theorem correspondence {b : Charter.Beaker p}
    (hw : (Charter.library p F).Basics)
    (hu : ∀ v, Charter.Sound b ((Charter.library p F).view v)) :
    Correspondence (world p F) ι φ (cusps F n) (periods b) := by
  have r := (coreResult.field F ι).normalized n
  constructor
  · intro X h
    obtain ⟨⟨π, a⟩, ha, hu⟩ := r.forward ((irred X).mp h)
    refine ⟨(π, a), (matched ι X π a).mpr ha, ?_⟩
    rintro ⟨τ, b⟩ ht
    exact hu (τ,b) ((matched ι X τ b).mp ht)
  · intro π a h
    obtain ⟨X, hg, hm⟩ := r.backward ((integral π a).mp h)
    exact ⟨X, (irred X).mpr hg, (matched ι X π a).mpr hm⟩
  · intro X Y π a hx hy h k
    exact r.unique ((irred X).mp hx) ((irred Y).mp hy)
      ((matched ι X π a).mp h) ((matched ι Y π a).mp k)
  · intro X π a hx h
    exact (integral π a).mpr (r.all_places ((irred X).mp hx) ((matched ι X π a).mp h)).1
  · intro X π a hx h v hp hu
    exact atGood ι X π a ((irred X).mp hx) ((matched ι X π a).mp h) v
      ⟨hp, (Charter.unramified X v).mp hu⟩
  · intro X π a hx h v
    exact atFinite ι X π a v (r.all_places ((irred X).mp hx) ((matched ι X π a).mp h)).2
  · intro X π a hx h v
    exact atAngles ι X π a hw hu hx.2.1 (r.all_places ((irred X).mp hx) ((matched ι X π a).mp h)).2 v
  · intro X π a hx h v hv
    exact atSigns ι X π a (r.all_places ((irred X).mp hx) ((matched ι X π a).mp h)).2 v hv
  · intro X Y π τ a hx hy h k v
    exact atLocal ι X Y π τ a v
      (r.all_places ((irred X).mp hx) ((matched ι X π a).mp h)).2
      (r.all_places ((irred Y).mp hy) ((matched ι Y τ a).mp k)).2

end Concrete

/-- Global Galois reciprocity for GL(n) over every number field. Matching almost
everywhere gives a bijection up to isomorphism, with exact unramified Weil–Deligne
matching, comparison of finite local classes, Hodge–Tate weights and real signs. -/
theorem galoisReciprocity :
    ∃ _ : Closures, ∀ (p : ℕ) [Fact p.Prime], ∃ b : Beaker p, Standard b ∧
      Nonempty (Coeff p ≃+* ℂ) ∧
      ∀ (F : Type) [Field F] [NumberField F],
        ∃ (w : World p F) (φ : ∀ v, (w.s v).W) (C : Completions F),
          w.SoundAt b ∧ (∀ v, (w.s v).deg (φ v) = 1) ∧
          ∀ n : ℕ, n ≠ 0 → ∃ (A : Atlas C n) (B : Cusps A), A.Sound ∧ Nonempty B.P ∧
            ∀ ι : Coeff p ≃+* ℂ, Correspondence w ι φ B b := by
  refine ⟨Concrete.closures, ?_⟩
  intro p _
  obtain ⟨_, b, hb, h⟩ := Charter.reliable p
  refine ⟨Concrete.periods b, Concrete.standard hb, exists_padic_complex_equiv p, ?_⟩
  intro F _ _
  refine ⟨Concrete.world p F, Concrete.φ, completions F,
    Concrete.sound (h F).1 (h F).2, fun v => (Charter.places v).2.2.2.2.1.choose_spec.1, ?_⟩
  intro n hn
  let : NeZero n := ⟨hn⟩
  have d := Carta.haveDictionary F n
  obtain ⟨π, hc⟩ := (Carta.autRH F).exists_cusp n
  obtain ⟨τ, _⟩ := (d.cusp π).mp hc
  exact ⟨atlas (Carta.atlas F n), Concrete.cusps F n, Bridge.sound _ d.charter, ⟨τ⟩,
    fun ι => Concrete.correspondence ι (h F).1 (h F).2⟩

end GaloisTheory

end OAI.NumberTheory.Langlands.Challenges
