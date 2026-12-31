module

public import Mathlib
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.ZetaFunctions
import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Identify
import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.WD.WDEuler
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineClosure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.MerUnits.Local
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spine
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall.EtaleClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Assembly
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location
import OAI.AlgebraicGeometry.Langlands.Betti.AssemblyClosure

@[expose] public noncomputable section

set_option autoImplicit false


namespace OAI.NumberTheory.Langlands.Challenges.Hasse

open _root_.CategoryTheory _root_.NumberField AG Space Filter Function
open scoped _root_.Topology

section
variable {k : Type} [CommRing k] {X Y : Space k}

def onPoints (f : X ⟶ Y) : X.Pt → Y.Pt :=
  Pt.lift (fun x => point (f.app x)) (by
    intro A B φ x p
    rw [f.naturality]
    exact (Quot.sound (r := PointRep.Rel (X := Y)) ⟨φ, rfl, rfl⟩).symm)

def Chart {A} (x : X A) : Prop :=
  let f := ofPoint x
  Mono f ∧ IsOpen (Set.range (onPoints f)) ∧
    ∀ ⦃B⦄ (y : X B), (∀ p, point y p ∈ Set.range (onPoints f)) → ∃ z, f.app z = y

/-- Zariski sheaves admitting an affine open cover. -/
def Scheme (X : Space k) : Prop :=
  Zariski X ∧ Small.{0} X.Pt ∧
    ∀ p : X.Pt, ∃ A, ∃ x : X A, Chart x ∧ p ∈ Set.range (point x)

def diagonalMap (f : X ⟶ Y) : X ⟶ pb f f where
  app x := ⟨(x,x), rfl⟩
  naturality _ _ := rfl

/-- Smooth and proper, tested after all affine base changes. -/
structure SmoothProper (f : X ⟶ Y) : Prop where
  scheme : Relative (fun {_ U} _ => Scheme U) f
  smooth : Relative (fun {A U} g => ∀ ⦃B⦄ (x : U B), Chart x →
    RingHom.Smooth (show A ⟶ B from g.app x).hom.toRingHom) f
  compact : QuasiCompact f
  separated : ClosedImm (diagonalMap f)
  closed : Relative (fun g => IsClosedMap (onPoints g)) f

end

abbrev base (R : Type) [CommRing R] : Space ℤ := Spec (.of ℤ R)

structure Variety (R : Type) [CommRing R] where
  obj : Over (base R)
  ok : SmoothProper obj.hom

variable {R S : Type} [CommRing R] [CommRing S]

abbrev induced (f : R →+* S) : base S ⟶ base R :=
  Spec.map (CommAlgCat.ofHom f.toIntAlgHom)

def change (Y : Variety R) (f : R →+* S) : Over (base S) :=
  Over.mk (pb.snd Y.obj.hom (induced f))

variable {F : Type} [Field F] [NumberField F]

/-- The completion at v and an algebraic closure of its residue field. -/
structure LocalField (v : FinPlace F) where
  K : Type
  [field : NontriviallyNormedField K]
  [complete : CompleteSpace K]
  [ultra : IsUltrametricDist K]
  emb : F →+* K
  dense : DenseRange emb
  norm : ∃ (b : NNReal) (hb : 1 < b), ∀ x : F, ‖emb x‖ = v.adicAbv hb x
  [finite : Finite (resField K)]
  Ω : Type
  [fieldΩ : Field Ω]
  [alg : Algebra (resField K) Ω]
  [closed : IsAlgClosed Ω]
  [algebraic : Algebra.IsAlgebraic (resField K) Ω]

attribute [instance] LocalField.field LocalField.complete LocalField.ultra LocalField.finite
  LocalField.fieldΩ LocalField.alg LocalField.closed LocalField.algebraic

variable {v : FinPlace F} (D : LocalField v) (X : Variety F) (T : Variety (integers D.K))

def Model : Prop :=
  let Y := change T (algebraMap _ D.K)
  ∃ i, IsPullback i Y.hom X.obj.hom (induced D.emb)

abbrev SpecialPoint :=
  Over.mk (induced (algebraMap (resField D.K) D.Ω)) ⟶
    change T (IsLocalRing.residue (integers D.K))

def frobenius (x : SpecialPoint D T) : SpecialPoint D T :=
  letI := Fintype.ofFinite (resField D.K)
  let σ := (FiniteField.frobeniusAlgEquivOfAlgebraic (resField D.K) D.Ω)⁻¹
  Over.homMk (induced (σ : D.Ω →+* D.Ω) ≫ x.left) (by
    erw [Category.assoc, Over.w]
    change induced ((σ : D.Ω →+* D.Ω).comp (algebraMap (resField D.K) D.Ω)) = _
    rw [show (σ : D.Ω →+* D.Ω).comp (algebraMap (resField D.K) D.Ω) =
      algebraMap (resField D.K) D.Ω from RingHom.ext σ.commutes]
    rfl)

/-- Closed points of the special fiber as finite Frobenius orbits. -/
abbrev ClosedPoint :=
  {s : Set (SpecialPoint D T) // ∃ x, 0 < minimalPeriod (frobenius D T) x ∧
    s = Set.range fun n => (frobenius D T)^[n] x}

def degree (c : ClosedPoint D T) : ℕ := minimalPeriod (frobenius D T) c.2.choose

/-- At a good place, the alternating product gives the zeta function of
the special fiber, coefficient by coefficient. -/
def LocalZeta (d : ℕ) (P : ℕ → Polynomial ℂ) : Prop :=
  ∀ n : ℕ, ∀ᶠ S : Finset (ClosedPoint D T) in atTop,
    PowerSeries.coeff n (∏ c ∈ S, ((1 - Polynomial.X ^ degree D T c : Polynomial ℂ) :
      PowerSeries ℂ)⁻¹) =
    PowerSeries.coeff n (∏ i ∈ Finset.range (2*d+1),
      if Even i then (P i : PowerSeries ℂ)⁻¹ else (P i : PowerSeries ℂ))

def polynomial (α : Multiset ℂ) : Polynomial ℂ :=
  (α.map (1 - Polynomial.C · * Polynomial.X)).prod

def factor (P : FinPlace F → Polynomial ℂ) (s : ℂ) (v : FinPlace F) : ℂ :=
  ((P v).eval ((v.q : ℂ)^(-s)))⁻¹

/-- Analytic continuation, completion, functional equation and Riemann hypothesis
for the degree-m factor. Orders are negative at poles. -/
def AnalyticLaw (m : ℕ) (P : FinPlace F → Polynomial ℂ) : Prop :=
  ∃ (L Λ : ℂ → ℂ) (C : ℝ) (μ : Multiset ℂ) (ε : ℂ) (t : ℕ),
    Meromorphic L ∧ Meromorphic Λ ∧ 0 < C ∧
    (∀ a ∈ μ, a.im = 0 ∧ -(m : ℝ)/2 ≤ a.re) ∧
    (∀ s : ℂ, 1 + (m : ℝ)/2 < s.re →
      meromorphicOrderAt L s = 0 ∧ Summable (fun v => ‖factor P s v - 1‖) ∧
      HasProd (factor P s) (L s) ∧
      Λ s = Complex.exp ((Real.log C : ℂ)/2 * (s + -(((m : ℂ)+1)/2))) *
        (μ.map fun a => Complex.Gammaℝ (s + a)).prod * L s) ∧
    (ε = 1 ∨ ε = -1) ∧ (∀ s, Λ s = ε * Λ ((m : ℂ)+1-s)) ∧
    (∀ s, meromorphicOrderAt L s < 0 → s = (m : ℂ)/2+1) ∧
    (Odd m → t = 0) ∧
    meromorphicOrderAt Λ ((m : ℂ)/2) = ↑(-(t : ℤ)) ∧
    meromorphicOrderAt Λ ((m : ℂ)/2+1) = ↑(-(t : ℤ)) ∧
    (∀ s, meromorphicOrderAt Λ s < 0 → s = (m : ℂ)/2 ∨ s = (m : ℂ)/2+1) ∧
    (∀ s, 0 < meromorphicOrderAt Λ s → s.re = ((m : ℝ)+1)/2)

open AlgebraicGeometry.Langlands EtaleTheory GaloisReciprocity.Hasse
open scoped Period.Canonical LocalWD.Canonical
attribute [local instance] etaleCohomology Actual.finiteDimensionality
  decomposition deRhamHodgeTrace concrete Spine.affineSpreadLaw Spine.spreadProper

set_option maxHeartbeats 2300000

private def asVar (Y : Variety R) : Var R := by
  have rep : Representable Y.obj.hom := by
    intro A U i h j sq
    obtain ⟨z, sm, e⟩ := Y.ok.scheme sq
    refine ⟨sm, ?_⟩
    intro t
    obtain ⟨B, x, ⟨u, o, p⟩, ht⟩ := e t
    exact ⟨B, x, ⟨u, o, fun {_} y => p y⟩, ht⟩
  have smooth : AG.Smooth Y.obj.hom := by
    refine ⟨rep, ?_⟩
    intro A U i h j sq B x hx
    exact Y.ok.smooth sq x ⟨hx.mono, hx.isOpen, fun _ y => hx.exists_lift_point y⟩
  refine ⟨Y.obj, smooth, ⟨⟨⟨rep, ?_⟩, Y.ok.compact⟩, ⟨Y.ok.separated⟩, Y.ok.closed⟩⟩
  intro A U i h j sq B x hx
  let f := (show A ⟶ B from h.app x).hom.toRingHom
  let := f.toAlgebra
  let : Algebra.FinitePresentation A B := (smooth.charts sq x hx).finitePresentation
  exact inferInstanceAs (Algebra.FiniteType A B)

private abbrev localData (v : FinPlace F) : LocalField v where
  K := v.Comp
  emb := algebraMap F v.Comp
  dense := v.toPlace.denseRange
  norm := ⟨v.scale, v.one_lt_scale, v.toPlace.norm_algebraMap⟩
  Ω := resField (AlgClosure v.Comp)

private theorem gates : Gates where
  diag h := h.etale_diag
  probe z := by
    obtain ⟨p,rfl⟩ := Site.loc_surjective etale _ z
    obtain ⟨t⟩ := (Site.probe_point p.probe).1
    exact ⟨p.probe, p.x, _, (p.loc_eq t).symm⟩

attribute [local instance] gates

private theorem models :
    ∀ᶠ v in cofinite, ∃ T, Model (localData v) X T := by
  filter_upwards [one_aligned (Constant.datum (asVar X))] with v hv
  obtain ⟨Q, f, e, _⟩ := hv
  let T := Q.X
  have ok : SmoothProper T.obj.hom := by
    refine ⟨?_, ?_, T.proper.finiteType.quasiCompact, T.proper.separated.diagonal,
      T.proper.universallyClosed⟩
    · intro A U i h j sq
      have hs := T.smooth.representable sq
      refine ⟨hs.toZariski, hs.small, ?_⟩
      intro t
      obtain ⟨B,x,hx,ht⟩ := hs.exists_chart t
      exact ⟨B, x, ⟨hx.mono, hx.isOpen, fun _ y => hx.exists_lift_point y⟩, ht⟩
    · intro A U i h j sq B x hx
      exact T.smooth.charts sq x ⟨hx.1, hx.2.1, fun {_} y => hx.2.2 y⟩
  let g := algebraMap F v.Comp
  let Y := (asVar X).change g
  let Z := T.change (algebraMap _ v.Comp)
  have sq : IsPullback (inv f.left) Z.obj.hom Y.obj.hom (𝟙 _) := by
    apply IsPullback.of_horiz_isIso
    constructor
    change inv f.left ≫ _ = _
    apply (cancel_epi f.left).mp
    erw [IsIso.hom_inv_id_assoc]
    exact (Over.w f).symm
  exact ⟨⟨T.obj, ok⟩, _, sq.paste_horiz ((asVar X).changeOver g).sq⟩

variable (ι : QpBar 2 ≃+* ℂ)

private abbrev family := (Constant.coeff (asVar X)).system
private abbrev roots (m : ℕ) := ((family X).data Constant.inc m ι).roots

private lemma poly_eq (m : ℕ) (v : FinPlace F) :
    polynomial (roots X ι m v) = (family X).poly Constant.inc m ι v := by
  let W := ((family X).rep Constant.inc m ι).wd v
  change polynomial (W.eulerRoots.map ι) = W.euler.map ι.toRingHom
  rw [W.euler_eq, Polynomial.map_multiset_prod]
  simp [polynomial, Multiset.map_map]

private lemma localZeta (d : ℕ) (hd : PureDim X.obj.left d)
    (v : FinPlace F) (T : Variety (integers (localData v).K)) (h : Model (localData v) X T) :
    LocalZeta (localData v) T d (fun m => polynomial (roots X ι m v)) := by
  classical
  obtain ⟨i,hi⟩ := h
  obtain ⟨M,r⟩ := Constant.good_local (asVar X) v (asVar T) ⟨i,hi⟩
  have hz := (zeta _ _ d (Constant.pure (asVar X) hd) ι).1.good M
  have hp := Constant.formal_local (asVar X) v (asVar T) M r hz
  let k := resField v.Comp
  let Ω := resField (AlgClosure v.Comp)
  let := Fintype.ofFinite k
  have eh : finiteFrob k Ω = FiniteField.frobeniusAlgEquivOfAlgebraic k Ω := by
    ext a
    rw [finiteFrob_apply, Nat.card_eq_fintype_card]
    rfl
  let U := (asVar T).change (IsLocalRing.residue (integers v.Comp))
  have eq : Special.frob (Ω := Ω) (X := U) = frobenius (localData v) T := by
    funext x
    unfold Special.frob
    rw [eh]
    rfl
  dsimp only at hp
  rw [eq] at hp
  intro n
  obtain ⟨s, hs⟩ := eventually_atTop.1 (hp n)
  let e : ClosedPoint (localData v) T ↪ Σ _ : Unit, ClosedPoint (localData v) T :=
    ⟨fun c => ⟨(),c⟩, fun _ _ eq => congrArg (fun p => p.2) eq⟩
  filter_upwards [eventually_ge_atTop (s.image fun c => c.2)] with t ht
  have ht' : s ⊆ t.map e := by
    intro c hc
    exact Finset.mem_map.mpr ⟨c.2, ht (Finset.mem_image_of_mem _ hc), rfl⟩
  have u := hs (t.map e) ht'
  erw [Finset.prod_map] at u
  simp only [poly_eq]
  exact u

private theorem goodWeight (d : ℕ) (hd : PureDim X.obj.left d)
    (m : ℕ) (v : FinPlace F) (T : Variety (integers (localData v).K))
    (h : Model (localData v) X T) :
    ∀ z ∈ roots X ι m v, ‖z‖ = (v.q : ℝ) ^ ((m : ℝ)/2) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨M,_⟩ := Constant.good_local (asVar X) v (asVar T) ⟨i,hi⟩
  -- Choose a coefficient prime different from the residue characteristic at v.
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (v.p.val+1)
  have away : v.p.val ≠ q := Nat.ne_of_lt hq
  have : Fact q.Prime := ⟨hp⟩
  obtain ⟨κ⟩ := exists_padic_complex_equiv q
  have hz := zeta (Constant.coeff (asVar X)) Constant.inc d (Constant.pure (asVar X) hd) κ
  have hg := (hasseTheorem (family X) Constant.inc m κ).realization.geometric
  have hv : ((family X).rep Constant.inc m κ).Good v := ⟨away, hz.1.unramified m M away⟩
  unfold roots
  rw [((hasseTheorem (family X) Constant.inc m ι).compatible κ).data]
  intro z hz'
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz'
  rw [(hg.wd_unramified hv).eulerRoots, hg.wd_roots_frob_inv hv] at hx
  exact hz.2.norm m M away x hx

private theorem analytic (m : ℕ) :
    AnalyticLaw m (fun v => polynomial (roots X ι m v)) := by
  simp only [poly_eq]
  let L := family X
  let D := L.data Constant.inc m ι
  let Λ := L.completion Constant.inc m ι
  have h := (hasseTheorem L Constant.inc m ι).toHasseWeil
  have sd := Constant.selfDual (asVar X)
  obtain ⟨ε, _, fe, sign⟩ := h.fe
  rw [← h.selfDual sd] at fe
  refine ⟨D.L, Λ, D.conductor, D.shifts, ε, (L.rep Constant.inc m ι).tateRank m, D.L.meromorphic, Λ.meromorphic,
    D.conductor_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h.arch
  · intro s hs
    obtain ⟨ho, sm, prod⟩ := h.product s hs
    have ne := (D.L.ord_eq_zero_iff s).mp ho
    refine ⟨by rw [MerUnits.meromorphicOrderAt_eq, ho, WithTop.coe_zero], sm, prod, ?_⟩
    change (D.conductorFactor.translate _ * D.archFactor * D.L) s = _
    rw [MerUnits.mul_apply_right _ ne, MerUnits.mul_apply_left]
    · simp only [EulerData.archFactor, MerUnits.ofShifts_apply, EulerData.conductorFactor,
        MerUnits.translate_apply, MerUnits.expLinear_apply, Int.cast_natCast]
    · exact Complex.exp_ne_zero _
  · rcases sign sd with e|e <;> simp [e]
  · intro s
    change L.completion Constant.inc m ι s = _
    rw [fe, MerUnits.const_mul_apply, MerUnits.reflect_apply]
  · intro s hs
    simpa using h.poles_L (s := s) (by simpa [Λ, System.completion] using hs)
  · intro hm
    have hne : ¬ Even (m : ℤ) := by exact_mod_cast (Nat.not_even_iff_odd.mpr hm)
    exact ite_eq_right hne
  · rw [MerUnits.meromorphicOrderAt_eq]
    apply congrArg (WithTop.some : ℤ → WithTop ℤ)
    simpa [Λ, System.completion] using h.left
  · rw [MerUnits.meromorphicOrderAt_eq]
    apply congrArg (WithTop.some : ℤ → WithTop ℤ)
    simpa [Λ, System.completion] using h.right
  · intro s hs
    simpa using h.poles (s := s) (by simpa [Λ, System.completion] using hs)
  · intro s hs
    simpa using h.zeros (s := s) (by simpa [Λ, System.completion] using hs)


/-- Hasse–Weil for smooth proper varieties of pure dimension over number fields.
At every place of good reduction the weight separates the cohomological factors
of the local zeta function. At bad places the theorem supplies the factors.
The completed L-function has no poles in odd degree. -/
theorem hasseWeil (F : Type) [Field F] [NumberField F] :
    ∃ D : ∀ v : FinPlace F, LocalField v, ∀ (X : Variety F) (d : ℕ),
      PureDim X.obj.left d →
      ∃ α : ℕ → FinPlace F → Multiset ℂ,
        (∀ᶠ v in cofinite, ∃ T, Model (D v) X T) ∧
        (∀ v T, Model (D v) X T → LocalZeta (D v) T d (fun m => polynomial (α m v))) ∧
        ∀ m, (∀ v T, Model (D v) X T → ∀ z ∈ α m v, ‖z‖ = (v.q : ℝ) ^ ((m : ℝ)/2)) ∧
          (∀ v, 0 ∉ α m v) ∧
          (∀ v, ∀ z ∈ α m v, ‖z‖ ≤ (v.q : ℝ) ^ ((m : ℝ)/2)) ∧
          (∀ v i, (polynomial (α m v)).coeff i ∈ (algebraMap ℚ ℂ).range) ∧
          AnalyticLaw m (fun v => polynomial (α m v)) := by
  obtain ⟨ι⟩ := exists_padic_complex_equiv 2
  refine ⟨localData, ?_⟩
  intro X d hd
  refine ⟨roots X ι, models X, localZeta X ι d hd, ?_⟩
  intro m
  have h := hasseTheorem (family X) Constant.inc m ι
  refine ⟨goodWeight X ι d hd m, ?_, ?_, ?_, analytic X ι m⟩
  · intro v hz
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.mp hz
    exact (((family X).rep Constant.inc m ι).wd v).zero_notMem_eulerRoots
      ((map_eq_zero_iff ι ι.injective).mp e ▸ hx)
  · simpa [roots] using h.growth.norm_le
  · intro v i
    rw [poly_eq]
    exact h.realization.rational v i

end OAI.NumberTheory.Langlands.Challenges.Hasse
