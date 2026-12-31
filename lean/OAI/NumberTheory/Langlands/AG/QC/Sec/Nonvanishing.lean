module

public import OAI.NumberTheory.Langlands.AG.QC.Sec
public import OAI.NumberTheory.Langlands.AG.QC.Line.Basic
public import OAI.NumberTheory.Langlands.AG.OpenDefs
import OAI.NumberTheory.Langlands.IsBCLinearMap
import OAI.NumberTheory.Langlands.HasRankExact

/-!
# Nonvanishing locus of a bundle section

Defined by witnesses in the dual module; this makes openness and base change
for bundle sections easy consequences of base change for the dual.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.QC.Sec

open Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k} {M N : QC X}
  (s : M.Sec)

/-- Nonvanishing locus. Here used only for vector bundles. -/
def nonvanishing : Set X.Pt :=
  {p | ∃ (A : CommAlgCat.{0} k) (x : X A) (q : PrimeSpectrum A), point x q = p ∧
    ∃ t : M.obj x →ₗ[A] A, t (s.eval x) ∉ q.asIdeal}

/-- The corresponding subspace. -/
def away : Subsp X := X.onSet s.nonvanishing

@[no_expose] private def Vanish (x : X A) (p : PrimeSpectrum A) : Prop :=
  ∀ t : M.obj x →ₗ[A] A, t (s.eval x) ∈ p.asIdeal

private lemma vanish_map (h : M.IsBundle) (φ : A ⟶ B) (x : X A) (p : PrimeSpectrum B) :
    s.Vanish (X.map φ x) p = s.Vanish x (primeMap φ p) := by
  have hb := M.isBC (x := x) φ rfl
  let σ := φ.hom.toRingHom
  let d := hb.mapHom σ.toSemilinearMap
  have hd : IsBC d := hb.linearMap (.ringHom _) (h x)
  have eq t : d t (s.eval (X.map φ x)) = φ (t (s.eval x)) := by
    rw [← s.naturality (x := x) φ rfl]
    exact hb.mapHom_apply _ t _
  apply propext
  constructor
  · intro v t
    rw [mem_primeMap, ← eq]
    exact v _
  · intro v t
    induction t using hd.inductionOn with
    | mem t => rw [eq, ← mem_primeMap]; exact v _
    | add _ _ ha hb => exact p.asIdeal.add_mem ha hb
    | smul _ _ ha => exact p.asIdeal.smul_mem _ ha

lemma point_mem_nonvanishing (h : M.IsBundle) (x : X A) (p : PrimeSpectrum A) :
    point x p ∈ s.nonvanishing ↔ ∃ t : M.obj x →ₗ[A] A, t (s.eval x) ∉ p.asIdeal := by
  constructor
  · rintro ⟨B, y, q, he, t, ht⟩
    by_contra! v
    let V : X.Pt → Prop := Pt.lift (s.Vanish) (s.vanish_map h)
    have : V (point y q) := he.symm ▸ (show V (point x p) from v)
    exact ht (this t)
  · exact fun h ↦ ⟨A, x, p, rfl, h⟩

lemma isOpen_nonvanishing (h : M.IsBundle) : IsOpen s.nonvanishing := by
  rw [pt_isOpen]
  intro A x
  rw [show point x ⁻¹' s.nonvanishing =
      ⋃ t : M.obj x →ₗ[A] A, (PrimeSpectrum.basicOpen (t (s.eval x)) : Set _) by
    ext p; rw [Set.mem_iUnion]; exact s.point_mem_nonvanishing h x p]
  exact isOpen_iUnion fun _ ↦ (PrimeSpectrum.basicOpen _).isOpen

lemma nonvanishing_pull (h : M.IsBundle) (f : Y ⟶ X) :
    (s.pull f).nonvanishing = ptMap f ⁻¹' s.nonvanishing := by
  ext p
  cases p with
  | point A y p =>
    rw [Set.mem_preimage, ptMap_point, point_mem_nonvanishing _ (h.pull f),
      point_mem_nonvanishing _ h]
    rfl

lemma away_pull (h : M.IsBundle) (f : Y ⟶ X) :
    (s.pull f).away = s.away.preimage f := by
  rw [away, nonvanishing_pull s h]; rfl

lemma nonvanishing_map_subset (f : M ⟶ N) : (s.map f).nonvanishing ⊆ s.nonvanishing := by
  rintro p ⟨A, x, q, he, t, ht⟩
  exact ⟨A, x, q, he, t.comp (f.appL x), ht⟩

lemma nonvanishing_map_iso (e : M ≅ N) :
    (s.map e.hom).nonvanishing = s.nonvanishing := by
  refine Set.Subset.antisymm (s.nonvanishing_map_subset _) ?_
  simpa only [← map_comp, e.hom_inv_id, map_id] using
    (s.map e.hom).nonvanishing_map_subset e.inv

lemma away_mem_iff (h : M.IsBundle) (x : X A) :
    s.away.mem x ↔ ∃ t : M.obj x →ₗ[A] A, t (s.eval x) = 1 := by
  constructor
  · intro hx
    let f : (M.obj x →ₗ[A] A) →ₗ[A] A := LinearMap.applyₗ (s.eval x)
    have : f.range = ⊤ := by
      by_contra hne
      obtain ⟨I, hm, le⟩ := Ideal.exists_le_maximal _ hne
      let p : PrimeSpectrum A := ⟨I, hm.isPrime⟩
      obtain ⟨t, ht⟩ := (s.point_mem_nonvanishing h x p).mp (hx p)
      exact ht (le ⟨t, rfl⟩)
    exact LinearMap.range_eq_top.mp this 1
  · rintro ⟨t, ht⟩ p
    rw [point_mem_nonvanishing s h]
    exact ⟨t, by rw [ht]; exact p.isPrime.one_notMem⟩

variable {L : Line X}

lemma point_mem_nonvanishing_frame (s : L.sheaf.Sec) {x : X A} (e : L.Frame x)
    (p : PrimeSpectrum A) :
    point x p ∈ s.nonvanishing ↔ e.coeff (s.eval x) ∉ p.asIdeal := by
  rw [point_mem_nonvanishing s L.isLine.isBundle]
  refine ⟨?_, fun h ↦ ⟨e.coeffL.toLinearMap, h⟩⟩
  rintro ⟨t, ht⟩ h
  apply ht
  rw [← e.coeff_smul_vec (s.eval x), map_smul]
  exact Ideal.mul_mem_right _ _ h

lemma away_mem_line (s : L.sheaf.Sec) (x : X A) :
    s.away.mem x ↔ ∃ e : L.Frame x, e.vec = s.eval x := by
  rw [away_mem_iff s L.isLine.isBundle]
  constructor
  · rintro ⟨t, ht⟩
    have hs : Function.Surjective t :=
      fun a ↦ ⟨a • s.eval x, by rw [map_smul, ht, smul_eq_mul, mul_one]⟩
    have hi := (L.isLine x).injective_of_surjective (HasRank.self A) hs
    let e : L.Frame x := ⟨.ofBijective t ⟨hi, hs⟩⟩
    exact ⟨e, hi (e.coeff_vec.trans ht.symm)⟩
  · rintro ⟨e, he⟩
    rw [← he]
    exact ⟨e.coeffL.toLinearMap, e.coeff_vec⟩

end OAI.NumberTheory.Langlands.AG.QC.Sec
