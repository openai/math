module

public import OAI.NumberTheory.Langlands.ClosureHom.Open
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Factoring through finite maps of fields with closures

Given `f : ClosureHom K L` finite and `g : ClosureHom K M`, `M` perfect, containment
`g.range ≤ f.range` is exactly the condition that `g` factors through `f`.
The factorization is unique and its base map realizes the embedding of `L` specified
by `f` and `g`.

Conversely, `ofEmb` constructs a `ClosureHom` with prescribed realization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ClosureHom

variable {K L M : Type} [Field K] [Field L] [Field M]

section Factor

variable (f : ClosureHom K L) (hf : f.base.Finite)

include hf in
lemma comp_right_cancel {a b : ClosureHom L M} (h : a.comp f = b.comp f) : a = b := by
  ext x
  obtain ⟨y, rfl⟩ := (f.bijective_bar hf).surjective x
  exact congrArg (fun i => i.bar y) h

lemma range_comp (a : ClosureHom L M) :
    (a.comp f).range = a.range.map f.galMap.toMonoidHom := by
  have : (a.comp f).galMap.toMonoidHom =
      f.galMap.toMonoidHom.comp a.galMap.toMonoidHom :=
    MonoidHom.ext (a.comp_galMap_apply f)
  unfold range
  rw [this, MonoidHom.range_comp]

lemma range_comp_le (a : ClosureHom L M) : (a.comp f).range ≤ f.range := by
  rintro _ ⟨σ, rfl⟩
  exact ⟨_, (a.comp_galMap_apply f σ).symm⟩

variable (g : ClosureHom K M)

lemma bar_emb_of_comp (a : ClosureHom L M) (h : a.comp f = g) (x) :
    g.bar (f.emb hf x) = algebraMap M _ (a.base x) := by
  rw [← h, comp_bar, RingHom.comp_apply, bar_emb, commutes]

lemma emb_of_comp (hg : g.base.Finite) (a : ClosureHom L M)
    (h : a.comp f = g) (x) :
    g.emb hg (a.base x) = f.emb hf x := by
  apply g.bar.injective
  rw [bar_emb, f.bar_emb_of_comp hf g a h]

include hf in
lemma exists_factor [PerfectField M] (h : g.range ≤ f.range) :
    ∃ a : ClosureHom L M, a.comp f = g := by
  have hx (x : L) : g.bar (f.emb hf x) ∈ Set.range (algebraMap M (AlgClosure M)) := by
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    rw [← g.bar_galMap]
    have hσ : g.galMap σ ∈ f.range := h ⟨σ, rfl⟩
    rw [(f.mem_range_iff hf).mp hσ]
  choose a ha using hx
  have hi := (algebraMap M (AlgClosure M)).injective
  let i : L →+* M := {
    toFun := a
    map_zero' := hi <| by rw [ha]; simp
    map_one' := hi <| by rw [ha]; simp
    map_add' := fun _ _ => hi <| by simp only [map_add, ha]
    map_mul' := fun _ _ => hi <| by simp only [map_mul, ha] }
  refine ⟨⟨i, g.bar.comp (f.barEquiv hf).symm.toRingHom, fun x => (ha x).symm⟩, ?_⟩
  ext x
  change g.bar ((f.barEquiv hf).symm (f.bar x)) = _
  rw [barEquiv_symm_bar]

include hf in
lemma range_le_iff_factor [PerfectField M] :
    g.range ≤ f.range ↔ ∃ a : ClosureHom L M, a.comp f = g :=
  ⟨f.exists_factor hf g, by rintro ⟨a, rfl⟩; exact f.range_comp_le a⟩

/-- The unique factor through `f`. -/
def factor (f : ClosureHom K L) (hf : f.base.Finite) (g : ClosureHom K M) [PerfectField M]
    (h : g.range ≤ f.range) : ClosureHom L M :=
  (f.exists_factor hf g h).choose

@[simp] lemma factor_comp [PerfectField M] (h : g.range ≤ f.range) :
    (f.factor hf g h).comp f = g :=
  (f.exists_factor hf g h).choose_spec

end Factor

section OfEmb

variable (u : K →+* L) (j : L →+* AlgClosure K)
  (hj : ∀ x, j (u x) = algebraMap K _ x)

include hj in
lemma exists_bar_of_emb :
    ∃ b : AlgClosure K →+* AlgClosure L, ∀ x, b (j x) = algebraMap L _ x := by
  let := u.toAlgebra
  let := j.toAlgebra
  have : IsScalarTower K L (AlgClosure K) :=
    .of_algebraMap_eq (fun x => (hj x).symm)
  have : IsAlgClosure L (AlgClosure K) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) L⟩
  let a := IsAlgClosure.equiv L (AlgClosure K) (AlgClosure L)
  exact ⟨a.toAlgHom.toRingHom, a.commutes⟩

/-- Extend `u` to the closures compatibly with `j`. -/
def ofEmb : ClosureHom K L where
  base := u
  bar := (exists_bar_of_emb u j hj).choose
  commutes x := by rw [← hj]; exact (exists_bar_of_emb u j hj).choose_spec _

@[simp] lemma ofEmb_base : (ofEmb u j hj).base = u := rfl

lemma ofEmb_bar (x) : (ofEmb u j hj).bar (j x) = algebraMap L _ x :=
  (exists_bar_of_emb u j hj).choose_spec _

@[simp] lemma ofEmb_emb (h : (ofEmb u j hj).base.Finite) : (ofEmb u j hj).emb h = j := by
  ext x
  apply (ofEmb u j hj).bar.injective
  rw [bar_emb, ofEmb_bar]

end OfEmb

end OAI.NumberTheory.Langlands.ClosureHom
