module

public import OAI.NumberTheory.Langlands.AG.QC.Abelian
public import OAI.NumberTheory.Langlands.AG.Locally
public import OAI.NumberTheory.Langlands.AG.FlatDefs
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import OAI.NumberTheory.Langlands.IsBCExact

/-!
# Exactness and flat points

Exactness of modules on a point is preserved along flat ring maps, and
reflected along families of flat maps jointly surjective on spectra. Hence
if it holds on enough flat points to cover, it holds on all flat points.
In particular flat pullback between schemes is exact.
-/

public section
open CategoryTheory Limits

namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

lemma Flat.ofPoint {f : X ⟶ Y} (h : Flat f) {x : X A}
    (hx : Flat (Space.ofPoint x)) : Flat (Space.ofPoint (f.app x)) :=
  ofPoint_comp x f ▸ hx.comp h

lemma IsChart.flat {x : X A} (hx : IsChart x) : Flat (ofPoint x) := hx.locally _

/-- Two flat points meeting have a common flat refinement at the given primes. -/
lemma common_flat {x : X A} {y : X B}
    (hx : Flat (ofPoint x)) (hy : Flat (ofPoint y)) {p q}
    (e : point x p = point y q) :
    ∃ (C : _) (a : A ⟶ C) (b : B ⟶ C) (r : PrimeSpectrum C),
      X.map a x = X.map b y ∧ primeMap a r = p ∧ primeMap b r = q ∧
      a.hom.toRingHom.Flat ∧ b.hom.toRingHom.Flat := by
  obtain ⟨t, u, v⟩ := (pb.isPullback (ofPoint x) (ofPoint y)).exists_pt
    ((ptSpec A).symm p) ((ptSpec B).symm q)
    (by simpa only [ptMap_ofPoint, Homeomorph.apply_symm_apply] using e)
  have := (hx.pb_snd (ofPoint y)).representable.scheme
  obtain ⟨C, z, hz, r, rfl⟩ := IsScheme.exists_chart t
  exact ⟨_, _, _, r, z.property,
    (congrArg (ptSpec A) u).trans ((ptSpec A).apply_symm_apply p),
    (congrArg (ptSpec B) v).trans ((ptSpec B).apply_symm_apply q),
    (hy.pb_fst _).onCharts z hz, (hx.pb_snd _).onCharts z hz⟩

namespace QC

variable {L M N : QC X} {f : L ⟶ M} {g : M ⟶ N}

lemma exact_flat_map {x : X A} (ex : Function.Exact (f.app x) (g.app x))
    (φ : A ⟶ B) (h : φ.hom.toRingHom.Flat) :
    Function.Exact (f.app (X.map φ x)) (g.app (X.map φ x)) :=
  IsBC.preserves_exact (f := f.appL x) (g := g.appL x)
    (f' := f.appL _) (g' := g.appL _)
    (L.isBC φ rfl) (M.isBC φ rfl) (N.isBC φ rfl)
    (fun _ => (f.naturality ..).symm) (fun _ => (g.naturality ..).symm) ex (.inl h)

lemma exact_of_flat_local (x : X A)
    (h : ∀ p : PrimeSpectrum A, ∃ (B : _) (φ : A ⟶ B) (q : PrimeSpectrum B),
      primeMap φ q = p ∧ φ.hom.toRingHom.Flat ∧
      Function.Exact (f.app (X.map φ x)) (g.app (X.map φ x)))
    : Function.Exact (f.app x) (g.app x) := by
  intro m
  constructor
  · intro hm
    change m ∈ (f.appL x).range
    refine mem_of_near fun p => ?_
    obtain ⟨B, φ, q, rfl, hφ, ex⟩ := h p
    apply (M.isBC φ rfl).nearMem hφ q
    apply (L.isBC φ rfl).range_le_spanMap (j := f.appL _) (f.naturality φ rfl)
    exact (ex (M.map φ rfl m)).mp (by rw [g.naturality, hm, map_zero'])
  · rintro ⟨l, rfl⟩
    refine eq_zero_of_near (A := A) fun p => ?_
    obtain ⟨B, φ, q, rfl, hφ, ex⟩ := h p
    apply (N.isBC φ rfl).nearZero hφ
    apply NearZero.of_eq_zero
    rw [mapL_apply, ← g.naturality, ← f.naturality]
    exact (ex _).mpr ⟨_, rfl⟩

lemma exact_of_flat_cover
    (cover : ∀ t : X.Pt, ∃ (B : _) (y : X B), Flat (ofPoint y) ∧
      t ∈ Set.range (point y) ∧ Function.Exact (f.app y) (g.app y))
    {x : X A} (hx : Flat (ofPoint x)) : Function.Exact (f.app x) (g.app x) := by
  refine exact_of_flat_local x fun p => ?_
  obtain ⟨B, y, hy, ⟨q, e⟩, ex⟩ := cover (point x p)
  obtain ⟨C, a, b, r, w, ha, _, fa, fb⟩ := common_flat hx hy e.symm
  exact ⟨C, a, r, ha, fa, w.symm ▸ exact_flat_map ex b fb⟩

lemma injective_of_flat_cover
    (cover : ∀ t : X.Pt, ∃ (B : _) (y : X B), Flat (ofPoint y) ∧
      t ∈ Set.range (point y) ∧ Function.Injective (f.app y))
    {x : X A} (hx : Flat (ofPoint x)) : Function.Injective (f.app x) := by
  have iff (C) (y : X C) :
      Function.Exact ((0 : L ⟶ L).app y) (f.app y) ↔ Function.Injective (f.app y) := by
    change _ ↔ Function.Injective (f.appL y)
    rw [injective_iff_map_eq_zero]
    refine ⟨fun h m e => let ⟨_, r⟩ := (h m).mp e; r.symm,
      fun h m => ⟨fun e => ⟨0, (h m e).symm⟩, ?_⟩⟩
    rintro ⟨_, rfl⟩
    exact f.app_zero _
  refine (iff _ x).mp (exact_of_flat_cover (fun t => ?_) hx)
  obtain ⟨B, y, hy, q, inj⟩ := cover t
  exact ⟨_, _, hy, q, (iff _ y).mpr inj⟩

lemma exact_flat [IsScheme X] {s : ShortComplex (QC X)} (h : s.Exact)
    {x : X A} (hx : Flat (ofPoint x)) :
    Function.Exact (s.f.app x) (s.g.app x) :=
  exact_of_flat_cover (fun t =>
    let ⟨_, y, hy, e⟩ := IsScheme.exists_chart t
    ⟨_, _, hy.flat, e, (exact_iff_chart s).mp h y hy⟩) hx

lemma ev_leftExact_flat [IsScheme X] {x : X A} (hx : Flat (ofPoint x)) :
    PreservesFiniteLimits (ev x) := by
  let e := (ev x).exact_tfae.out 2 4
  exact (e.mp fun _ h =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
      (exact_flat h hx)).1

end QC

lemma Locally.leftExact [IsScheme Y] {f : X ⟶ Y} (h : Flat f) :
    PreservesFiniteLimits (QC.pull f) := by
  let := h.representable.scheme
  let t := (QC.pull f).exact_tfae.out 2 4
  exact (t.mp fun _ e =>
    (QC.exact_iff_chart _).mpr fun _ _ hx => QC.exact_flat e (Flat.ofPoint h hx.flat)).1

end OAI.NumberTheory.Langlands.AG
