module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapSob

/-!
# Galerkin balls

In K, for talking about the Hartree problem of ADS, we can use Galerkin
cutoffs above the bandwidth of interest. The cutoff is a bound on the
oscillator level. It is invariant under unitary frame changes.
It also works well with the one-step recurrence that adds a Sobolev
order, because lowering a projected state is the same as projecting
a lowered state at a slightly smaller cutoff.

Here we collect the interface and specify compactness results.
The balls, and also balls prescribing Lipschitz dependence on a circle
variable, are compact in the representation sense (`CompactZ`);
for example when nonempty any liftable scalar attains its maximum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

/-! ## Spaces of liftable maps

For stating compactness about sets of functions we use a bundled type.
When talking about a single function or constructing a particular
family it can be easier to stay with the unbundled function. -/

set_option genSizeOf false in
set_option genInjectivity false in
/-- Space of liftable maps. The representation is by joint modeling
(as opposed to the pointwise representation of an ordinary function type). -/
structure MapZ (A B : Type) {R S : Type} [Reps A R] [Reps B S] where
  val : A → B
  lifts : Lifts val

namespace MapZ

variable {A R B S C T : Type} [Reps A R] [Reps B S] [Reps C T]

instance : CoeFun (MapZ A B) fun _ => A → B := ⟨val⟩

@[ext] theorem ext {f g : MapZ A B} (h : ∀ a, f a = g a) : f = g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  obtain rfl : f = g := funext h
  rfl

instance : Reps (MapZ A B) (R → S) where
  Reads f g := Models f g
  exists_reads f := f.lifts
  unique h k := ext (fun _ => h.uniq k (Set.mem_univ _))
  congr h e := h.congr_raw e

theorem eval : Lifts (fun z : MapZ A B × A => z.1 z.2) :=
  ⟨fun z => z.1 z.2, fun _ _ _ hz => hz.1 (Set.mem_univ _) hz.2⟩

variable {s : Set C}

theorem unbundle {f : C → MapZ A B} (h : LiftsOn f s) :
    LiftsOn (fun z : C × A => f z.1 z.2) (s ×ˢ Set.univ) :=
  ((h.comp LiftsOn.id.fst (fun _ hz => hz.1)).pair LiftsOn.id.snd).post eval

theorem liftsOn_iff {f : C → MapZ A B} :
    LiftsOn f s ↔ LiftsOn (fun z : C × A => f z.1 z.2) (s ×ˢ Set.univ) :=
  ⟨unbundle, fun ⟨g, hg⟩ =>
    ⟨fun x y => g (x, y), fun _ hx _ hr _ hy _ hr' => hg ⟨hx, hy⟩ (hr.pair hr')⟩⟩

theorem apply {f : C → MapZ A B} {g : C → A} (h : LiftsOn f s) (h' : LiftsOn g s) :
    LiftsOn (fun z => f z (g z)) s :=
  (h.pair h').post eval

variable [Nonempty B]

open Classical in
/-- Bundle a map, or use a default if it's not liftable. -/
def bundle (f : A → B) : MapZ A B :=
  if h : Lifts f then ⟨f, h⟩ else ⟨_, .const (Classical.arbitrary _)⟩

theorem bundle_val {f : A → B} (h : Lifts f) : (bundle f).val = f := by
  rw [bundle, dite_eq_left h]

theorem bundle_liftsOn {f : C → A → B}
    (h : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ)) :
    LiftsOn (fun z => bundle (f z)) s := by
  refine liftsOn_iff.mpr (h.congr ?_)
  rintro ⟨z, a⟩ ⟨hz, _⟩
  have hl : Lifts (f z) :=
    h.comp ((LiftsOn.const z).pair .id) (fun _ ha => ⟨hz, ha⟩)
  exact congrFun (bundle_val hl).symm a

end MapZ

section

variable [Zoom]

/-- Spectral cutoff at level r. -/
structure Gal (r : K) (u : Y → KC) : Prop where
  soft : SoftZ u
  proj : kProj r u = u

theorem gal_iff [ModeTheory] [RotateTheory] {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U.conjTranspose * U = 1) (r : K) {u : Y → KC} (hu : SoftZ u) :
    Gal r u ↔ ∀ m, kCoeff U u m ≠ 0 → kDeg m ≤ r := by
  rw [← kProj_eq_self_iff hU r hu]
  exact ⟨Gal.proj, fun h => ⟨hu, h⟩⟩

/-- The cutoff as a linear map; linearity holds even on functions outside
the soft space due to the algebraic convention on integral extension. -/
def galMap (r : K) : (Y → KC) →ₗ[KC] Y → KC where
  toFun := kProj r
  map_add' u v := by
    unfold kProj kSymbolOp
    rw [kCoeff_add, mul_add, kSynth_add]
  map_smul' c u := by
    unfold kProj kSymbolOp
    rw [kCoeff_smul, mul_smul_comm, kSynth_smul]
    rfl

@[simp] theorem galMap_apply (r : K) (u : Y → KC) :
    galMap r u = kProj r u := rfl

namespace Gal

variable {u v : Y → KC} {r : K}

theorem kProj [ModeTheory] [RotateTheory] (r : K) (hu : SoftZ u) :
    Gal r (kProj r u) :=
  ⟨softZ_kProj r hu, kProj_idem r hu⟩

theorem band [ModeTheory] [RotateTheory] (hu : Gal r u) {p : ℝ} (hp : 0 ≤ p)
    (hr : Price (-2 * p) r) : Band p u := by
  rw [← hu.proj]
  exact band_kProj_of_price hu.soft hp hr

theorem mono [ModeTheory] [RotateTheory] (hu : Gal r u) {s : K} (h : r ≤ s) :
    Gal s u :=
  (gal_iff unitary_one s hu.soft).mpr fun m hm =>
    ((gal_iff unitary_one r hu.soft).mp hu m hm).trans h

theorem kAnnih [ModeTheory] [RotateTheory] (hu : Gal r u) (i : Fin 2) :
    Gal (r - 1) (kAnnih 1 i u) :=
  ⟨softZ_kAnnih 1 i hu.soft, by rw [← kAnnih_kProj unitary_one i r hu.soft, hu.proj]⟩

theorem zero (r : K) : Gal r 0 :=
  ⟨SoftZ.zero, by rw [← galMap_apply, map_zero]⟩

theorem add (hu : Gal r u) (hv : Gal r v) : Gal r (u + v) :=
  ⟨hu.soft.add hv.soft, by
    rw [← galMap_apply, map_add, galMap_apply, galMap_apply, hu.proj, hv.proj]⟩

theorem neg (hu : Gal r u) : Gal r (-u) :=
  ⟨hu.soft.neg, by rw [← galMap_apply, map_neg, galMap_apply, hu.proj]⟩

theorem sub (hu : Gal r u) (hv : Gal r v) : Gal r (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

theorem smul (hu : Gal r u) (c : KC) : Gal r (c • u) :=
  ⟨hu.soft.const_smul c, by rw [← galMap_apply, map_smul, galMap_apply, hu.proj]⟩

theorem smulK (hu : Gal r u) (c : K) : Gal r (c • u) :=
  ⟨hu.soft.const_smul c, by rw [← galMap_apply, LinearMap.map_smul_of_tower, galMap_apply, hu.proj]⟩

end Gal

end

class GalTheory : Prop where
  compact_gal : ∀ [Zoom] (r A : K) (j : ℕ),
    CompactZ {u : MapZ Y KC | Gal r u ∧ sob j u ≤ A}

  compact_gal_sphere : ∀ [Zoom] (r A : K) (j : ℕ),
    CompactZ {u : MapZ Y KC | Gal r u ∧ sob j u = A}

  /-- Sphere with a constraint P. It suffices to have some liftable way F
  of projecting to the constraint (we can normalize again after this). -/
  compact_gal_sphere_proj : ∀ [Zoom] (r A : K) (j : ℕ) {P : (Y → KC) → Prop}
    (F : (Y → KC) → Y → KC),
    LiftsOn (fun z : MapZ Y KC × Y => F z.1 z.2) {z | Gal r z.1} →
    (∀ u, Gal r u → Gal r (F u) ∧ P (F u)) →
    (∀ u, Gal r u → P u → F u = u) →
    (∀ u, Gal r u → P u → ∀ c : K, P (c • u)) →
    CompactZ {u : MapZ Y KC | Gal r u ∧ sob j u = A ∧ P u}

  /-- Bounded Lipschitz curves of states with oscillator cutoff. -/
  compact_curve : ∀ [Zoom] (r A L : K) (j : ℕ),
    CompactZ {f : MapZ (K × Y) KC |
      let u := Function.curry f
      PeriodicAngle u ∧ (∀ t, Gal r (u t)) ∧
      (∀ t, sob j (u t) ≤ A) ∧
      (∀ t s, sob j (u t - u s) ≤ L * |t - s|)}

  compact_scalar_curve : ∀ [Zoom] (A L : K),
    CompactZ {f : MapZ K K |
      PeriodicAngle f ∧
      (∀ t, |f t| ≤ A) ∧
      (∀ t s, |f t - f s| ≤ L * |t - s|)}

  -- Symmetries
  kProj_qRot : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ r θ,
    kProj r (qRot θ u) = qRot θ (kProj r u)

  kProj_orth : ∀ [Zoom] {u : Y → KC} {e : Y → Y}, SoftZ u → KOrth e → ∀ r,
    kProj r (fun y => u (e y)) = fun y => kProj r u (e y)

  kProj_conj : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ r,
    kProj r (fun y => conj (u y)) = fun y => conj (kProj r u y)

export GalTheory (
  compact_gal compact_gal_sphere compact_gal_sphere_proj compact_curve compact_scalar_curve
  kProj_qRot kProj_orth kProj_conj)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
