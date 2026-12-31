module

public import OAI.NumberTheory.Langlands.Place.OfEmb
public import OAI.NumberTheory.Langlands.OpenNumberField
import OAI.NumberTheory.Langlands.Place.Prolongation
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# Double cosets as places

For `f : K → L` of number fields and `g : K → k` to a local field, both
with maps on algebraic closures chosen, we parameterize embeddings
`L → k̄` over `K` by `z ∈ G_K`. For `g` dense the double cosets
`G_k \ G_K / G_L` then parameterize places extending the one from `g`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ClosureHom

variable {K L k : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [NontriviallyNormedField k]
  (f : ClosureHom K L) (g : ClosureHom K k)

/-- Extend `g∘z` over `f`. -/
def locBar (z : AbsGal K) : AlgClosure L →+* AlgClosure k :=
  (g.comp (auto z)).bar.comp (f.barEquiv f.finite).symm.toRingHom

lemma locBar_bar (z : AbsGal K) (x) :
    f.locBar g z (f.bar x) = g.bar (z x) := by
  unfold locBar
  change g.bar (z ((f.barEquiv f.finite).symm _)) = _
  rw [barEquiv_symm_bar]

/-- Embedding associated to `z`. -/
def locEmb (z : AbsGal K) : L →+* AlgClosure k :=
  (f.locBar g z).comp (algebraMap L _)

lemma locEmb_base (z : AbsGal K) (x) :
    f.locEmb g z (f.base x) = algebraMap k _ (g.base x) := by
  rw [locEmb, RingHom.comp_apply, ← f.commutes, locBar_bar, z.commutes, g.commutes]

lemma locEmb_apply (z : AbsGal K) (y) :
    f.locEmb g z y = g.bar (z (f.emb f.finite y)) := by
  rw [locEmb, RingHom.comp_apply, ← bar_emb f f.finite, locBar_bar]

lemma exists_locEmb (i : L →+* AlgClosure k)
    (hi : ∀ x, i (f.base x) = algebraMap k _ (g.base x)) :
    ∃ z, f.locEmb g z = i := by
  let := i.toAlgebra
  let j : AlgClosure L →ₐ[L] AlgClosure k := IsAlgClosed.lift
  let g' : ClosureHom K k :=
    ⟨g.base, j.toRingHom.comp f.bar, fun x => by
      rw [RingHom.comp_apply, f.commutes]
      exact (j.commutes _).trans (hi x)⟩
  obtain ⟨z, hz⟩ := g.exists_auto g' rfl
  exact ⟨z, RingHom.ext (fun y => by
    rw [locEmb_apply]
    change (g.comp (auto z)).bar _ = _
    rw [hz]
    change j (f.bar _) = _
    rw [bar_emb]
    exact j.commutes y)⟩

lemma locEmb_eq_iff {z z' : AbsGal K} :
    f.locEmb g z = f.locEmb g z' ↔ ∃ σ, z = z' * f.galMap σ := by
  rw [RingHom.ext_iff]
  simp only [locEmb_apply, g.bar.injective.eq_iff]
  have : (∃ σ, z = z' * f.galMap σ) ↔ z'⁻¹ * z ∈ f.range := by
    exact exists_congr fun _ => inv_mul_eq_iff_eq_mul.symm.trans eq_comm
  rw [this, f.mem_range_iff f.finite]
  simp [AlgEquiv.mul_apply, AlgEquiv.symm_apply_eq]

lemma locEmb_left (t : AbsGal k) (z : AbsGal K) (x) :
    f.locEmb g (g.galMap t * z) x = t (f.locEmb g z x) := by
  rw [locEmb_apply, locEmb_apply, AlgEquiv.mul_apply, bar_galMap]

lemma locEmb_right (z : AbsGal K) (σ : AbsGal L) :
    f.locEmb g (z * f.galMap σ) = f.locEmb g z :=
  (f.locEmb_eq_iff g).mpr ⟨σ, rfl⟩

variable [LocalFld k]

private lemma norm_gal (t : AbsGal k) (x : AlgClosure k) : ‖t x‖ = ‖x‖ :=
  (isometry_smul _ t).norm_map_of_map_zero (smul_zero t) x

/-- Place associated to a double coset. -/
def locPlace (z : AbsGal K) : Place L :=
  Place.ofEmb (f.locEmb g z)

lemma abv_locPlace (z : AbsGal K) (x : L) :
    (f.locPlace g z).abv x = ‖f.locEmb g z x‖ :=
  Place.abv_ofEmb ..

lemma restrict_locPlace (z : AbsGal K) :
    (f.locPlace g z).restrict f.base = Place.ofLocal g.base := by
  refine Place.ext fun x => ?_
  rw [Place.abv_restrict, Place.abv_ofLocal, abv_locPlace, locEmb_base, norm_algebraMap'']

lemma locPlace_congr {z z' : AbsGal K} {t : AbsGal k} {σ : AbsGal L}
    (h : g.galMap t * z = z' * f.galMap σ) :
    f.locPlace g z = f.locPlace g z' := by
  refine Place.ext fun x => ?_
  rw [abv_locPlace, abv_locPlace, ← norm_gal t, ← locEmb_left, h, locEmb_right]

lemma locPlace_eq_iff (hg : DenseRange g.base) {z z' : AbsGal K} :
    f.locPlace g z = f.locPlace g z' ↔
      ∃ t σ, g.galMap t * z = z' * f.galMap σ := by
  refine ⟨fun h => ?_, fun ⟨_, _, h⟩ => f.locPlace_congr g h⟩
  let a y := (NormedField.toAbsoluteValue _).comp (f.locBar g y).injective
  have ha (y) (x) : a y (algebraMap L _ x) = (f.locPlace g y).abv x :=
    (abv_locPlace ..).symm
  obtain ⟨σ, hσ⟩ := (f.locPlace g z).exists_gal_abv (a z) (a z') (ha z)
    (by rw [h]; exact ha z')
  let r := z' * f.galMap σ * z⁻¹
  have hr : r ∈ Set.range g.galMap := by
    rw [g.mem_range_galMap_iff_norm hg]
    intro x
    obtain ⟨x, rfl⟩ := z.surjective x
    have e := hσ (f.bar x)
    rw [← f.bar_galMap] at e
    change ‖f.locBar g z' (f.bar _)‖ = ‖f.locBar g z (f.bar _)‖ at e
    rw [locBar_bar, locBar_bar] at e
    simpa [r] using e
  obtain ⟨t, ht⟩ := hr
  exact ⟨t, σ, eq_mul_inv_iff_mul_eq.mp ht⟩

lemma exists_locPlace (hg : DenseRange g.base) (w : Place L)
    (hw : w.restrict f.base = Place.ofLocal g.base) :
    ∃ z, f.locPlace g z = w := by
  let := f.base.toAlgebra
  obtain ⟨i, hi, hn⟩ := realize_abs g.base hg w.abv fun x => by
    rw [← Place.abv_restrict, show algebraMap K L = f.base from rfl, hw, Place.abv_ofLocal]
  obtain ⟨z, rfl⟩ := exists_locEmb f g i hi
  exact ⟨z, Place.ext fun x => by rw [abv_locPlace, hn]⟩

lemma ofEmb_eq_iff (f : K →+* L) (g : K →+* k) (hg : DenseRange g)
    {i j : L →+* AlgClosure k} (hi : ∀ x, i (f x) = algebraMap k _ (g x))
    (hj : ∀ x, j (f x) = algebraMap k _ (g x)) :
    Place.ofEmb i = Place.ofEmb j ↔ ∃ t : AbsGal k, ∀ x, t (i x) = j x := by
  let F := of f
  let G := of g
  constructor
  · obtain ⟨z, rfl⟩ := exists_locEmb F G i hi
    obtain ⟨z', rfl⟩ := exists_locEmb F G j hj
    intro h
    obtain ⟨t, σ, he⟩ := (F.locPlace_eq_iff G hg).mp h
    exact ⟨t, fun x => by rw [← locEmb_left, he, locEmb_right]⟩
  · rintro ⟨t, ht⟩
    exact Place.ext fun x => by rw [Place.abv_ofEmb, Place.abv_ofEmb, ← ht, norm_gal]

end OAI.NumberTheory.Langlands.ClosureHom
