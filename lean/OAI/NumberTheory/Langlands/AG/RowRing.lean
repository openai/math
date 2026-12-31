module
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.NormalChartedAPI
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.QC.Line.Framing

public import OAI.NumberTheory.Langlands.AG.Perfect
import OAI.NumberTheory.Langlands.AG.PerfectionFlat
import OAI.NumberTheory.Langlands.AG.Denominator.Denominator

/-! # Test-ring condition for rows -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [Field k]

/-- Height-one divisibility criteria. -/
structure RowRing (A : CommAlgCat.{0} k) : Prop where
  domain : IsDomain A
  relate {d a : A} (hd : d ≠ 0) (ha : a ≠ 0) (m : PrimeSpectrum A)
    (hm : Minimal (fun q => d ∈ q.asIdeal) m) :
    ∃ n l : ℕ, 0 < n ∧ ∃ b ∉ m.asIdeal, ∃ c ∉ m.asIdeal, a ^ n * b = d ^ l * c
  obstruction {d a : A} (hd : d ≠ 0) (ha : ¬ d ∣ a) :
    ∃ p : PrimeSpectrum A, Minimal (fun q => d ∈ q.asIdeal) p ∧
      ∃ b ∈ p.asIdeal, ∃ c ∉ p.asIdeal, a * b = d * c

namespace RowRing

variable {A B : CommAlgCat.{0} k} {p : ℕ} [Fact p.Prime] [ZeroCast k p]
  {φ : A ⟶ B}

private lemma bij (h : PerfectEquiv p (Spec.map φ)) :
    Function.Surjective (primeMap φ) ∧ ∀ m q, primeMap φ m ≤ primeMap φ q ↔ m ≤ q := by
  have hh : IsHomeomorph (primeMap φ) := by
    have e : primeMap φ = ptSpec A ∘ ptMap (Spec.map φ) ∘ (ptSpec B).symm := by
      ext q; simp [ptSpec_ptMap]
    rw [e]
    exact (ptSpec A).isHomeomorph.comp (h.isHomeomorph.comp (ptSpec B).symm.isHomeomorph)
  refine ⟨hh.surjective, fun m q => ?_⟩
  rw [PrimeSpectrum.le_iff_specializes, PrimeSpectrum.le_iff_specializes]
  exact hh.isInducing.specializes_iff

lemma perfect (h : PerfectEquiv p (Spec.map φ))
    [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A] [PerfectRing B p] :
    RowRing B := by
  obtain ⟨_, -⟩ := h.domain_data
  have := ZeroCast.charP B p
  obtain ⟨sur, le⟩ := bij h
  have lift (x y : B) : ∃ (j : A →+* B) (x' y' : A), j x' = x ∧ j y' = y ∧
      ∀ (m : PrimeSpectrum B) (z : A), j z ∈ m.asIdeal ↔ z ∈ (primeMap φ m).asIdeal := by
    obtain ⟨n, ⟨x', hx⟩, y', hy⟩ := ((h.lift_power x).and (h.lift_power y)).exists
    let e := iterateFrobeniusEquiv B p n
    refine ⟨e.symm.toRingHom.comp φ.hom.toRingHom, x', y',
      e.symm_apply_eq.mpr hx, e.symm_apply_eq.mpr hy, fun m z => ?_⟩
    rw [← m.isPrime.pow_mem_iff_mem (p^n) (pow_pos (Fact.out : p.Prime).pos n)]
    change e (e.symm (φ.hom z)) ∈ _ ↔ _
    rw [e.apply_symm_apply]
    rfl
  constructor
  · infer_instance
  · intro d a hd ha m hm
    obtain ⟨j, d, a, rfl, rfl, mem⟩ := lift d a
    have hm' : Minimal (fun q => d ∈ q.asIdeal) (primeMap φ m) := by
      refine ⟨(mem _ _).mp hm.1, fun r hr hle => ?_⟩
      obtain ⟨r, rfl⟩ := sur r
      exact (le ..).mpr (hm.2 ((mem ..).mpr hr) ((le ..).mp hle))
    have ha' : a ≠ 0 := by rintro rfl; exact ha (map_zero _)
    obtain ⟨n, l, hn, b, hb, c, hc, e⟩ := Denominator.relate (by rintro rfl; exact hd (map_zero _)) ha' _ hm'
    exact ⟨_, _, hn, _, (mem ..).not.mpr hb, _, (mem ..).not.mpr hc,
      by rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, e]⟩
  · intro d a hd ha
    obtain ⟨j, d, a, rfl, rfl, mem⟩ := lift d a
    have hd' : d ≠ 0 := by rintro rfl; exact hd (map_zero _)
    obtain ⟨m, hm, b, hb, c, hc, e⟩ := Denominator.obstruction hd' (mt (map_dvd j) ha)
    obtain ⟨m, rfl⟩ := sur m
    refine ⟨m, ⟨(mem ..).mpr hm.1, ?_⟩, _, (mem ..).mpr hb, _, (mem ..).not.mpr hc,
      by rw [← map_mul, ← map_mul, e]⟩
    exact fun r hr hle => (le ..).mp (hm.2 ((mem ..).mp hr) ((le ..).mpr hle))

end RowRing

open QC

variable [ChartedAPI k] {X : Space k}

/-- Framed chart. -/
lemma Charted.framed_chart (hx : Charted X) (L : Line X) (q : X.Pt) :
    ∃ (A : CommAlgCat.{0} k) (x : X A), PQPChart (ofPoint x) ∧
      q ∈ Set.range (point x) ∧ Nonempty (L.Frame x) := by
  obtain ⟨U, f, hf, hs⟩ := hx.atlas
  have := hf.domain.qcSepScheme
  obtain ⟨r, rfl⟩ := hs q
  obtain ⟨A, u, hu, p, rfl⟩ := IsScheme.exists_chart r
  obtain ⟨s, hs, he⟩ := (L.locallyNonempty_frames (f.app u) p).exists_away
  refine ⟨_, f.app (U.map (toAway s) u), ?_, ?_, by rw [f.naturality]; exact he⟩
  · rw [← ofPoint_comp]
    have ha : OpenImm _ := hu.away s
    exact ⟨hf.domain.openImm ha, ha.etale.comp hf.etale⟩
  · obtain ⟨q, hq⟩ := exists_primeMap_toAway hs
    exact ⟨q, by rw [← ptMap_point, point_map, hq]⟩

variable [ChartedNormalizationAPI k]

omit [ChartedAPI k] in
private lemma row_of_pqp (hx : PerfectQP X) (hn : NormalP X) (q : X.Pt) :
    ∃ (A : CommAlgCat.{0} k) (a : Spec A ⟶ X), OpenImm a ∧
      q ∈ Set.range (ptMap a) ∧ RowRing A := by
  obtain ⟨p, _, _, _, -⟩ := id hx
  obtain ⟨M, hq, hm, ⟨e⟩⟩ := hx.exists_model_normal p hn
  have : IsNoetherianRing (baseAlg k) := inferInstanceAs (IsNoetherianRing k)
  have := ((QP.finiteType M).comp (.of_isIso (ptIso k).hom)).noetherian
  obtain ⟨A, x, hx', _, _, hx⟩ := hm.exists_chart (ptMap (perfection.proj p M) (ptMap e.hom q))
  have := hx'.isNoetherianRing
  change OpenImm (ofPoint x) at hx'
  let f := (ofPoint x).perfection p
  obtain ⟨r, hr⟩ : ptMap e.hom q ∈ Set.range (ptMap f) :=
    (hx'.cartesian p).range_ptMap.ge ((range_ptMap_ofPoint _).ge hx)
  obtain ⟨B, ⟨i⟩⟩ := (show IsAffine (Spec A) from ⟨_, ⟨Iso.refl _⟩⟩).perfection p
  let g := i.hom ≫ perfection.proj p (Spec A)
  let φ := g.app (𝟙 B)
  have h : PerfectEquiv p (Spec.map φ) :=
    (show Spec.map φ = g from ofPoint_app_id g).symm ▸
      ((PerfectEquiv.of_isIso p _).comp (PerfectEquiv.proj p _))
  have : PerfectRing B p := (isPerfect_spec ..).mp ((OpenImm.of_isIso i.hom).isPerfect p)
  exact ⟨B, i.hom ≫ f ≫ e.inv, (OpenImm.of_isIso _).comp
    ((hx'.perfection p).comp (.of_isIso _)), ⟨ptMap i.inv r, by
      rw [← ptMap_comp, i.inv_hom_id_assoc, ptMap_comp, hr, ← ptMap_comp, e.hom_inv_id, ptMap_id]⟩,
    .perfect h⟩

lemma Charted.row_ring (hx : Charted X) (hn : NormalP X) (L : Line X) (q : X.Pt) :
    ∃ (A : CommAlgCat.{0} k) (x : X A), PQPChart (ofPoint x) ∧
      q ∈ Set.range (point x) ∧ Nonempty (L.Frame x) ∧ RowRing A := by
  obtain ⟨A, x, hx, hq, ⟨e⟩⟩ := hx.framed_chart L q
  rw [← range_ptMap_ofPoint] at hq
  obtain ⟨q, rfl⟩ := hq
  obtain ⟨B, a, ha, ⟨r, rfl⟩, hr⟩ := row_of_pqp hx.domain (hn.etale hx.etale) q
  let φ := a.app (𝟙 B)
  refine ⟨_, X.map φ x, ?_, ?_, ⟨e.map φ rfl⟩, hr⟩
  · erw [ofPoint_map, show Spec.map φ = a from ofPoint_app_id a]
    exact ⟨hx.domain.openImm ha, ha.etale.comp hx.etale⟩
  · erw [← range_ptMap_ofPoint, ofPoint_map, show Spec.map φ = a from ofPoint_app_id a]
    exact ⟨_, ptMap_comp ..⟩

end OAI.NumberTheory.Langlands.AG
