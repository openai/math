module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRegular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRFil

/-!
# Extracting periods, span lemmas

For an admissible representation V, we can go back from ambient periods
to D(V) using a fixed linear splitting of the coefficient field in B_dR.
Functorial in V. Thus surjective maps are still surjective on D.
Our splitting kills Fil^1; we'll later deduce that for D_dR this
retraction is filtered.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open Module Function CategoryTheory

variable {p : Nat.Primes} {K : Base p} {k : Kind}
  {V W : CRep ℚ_[p] (GalAbs K)}

attribute [local instance] D.moduleFinite

namespace IsAdm
variable (h : IsAdm k K V)
include h

private lemma exists_capture :
    ∃ f : Periods p V →ₗ[k.coeff K] D k K V, ∀ (c : BDR p) (x : D k K V),
      f (c • x.val) = (k.coeff K).constant c • x := by
  have := h.finite
  let b := finBasis (k.coeff K) (D k K V)
  let a := h.comparison b
  refine ⟨∑ i, ((k.coeff K).constant.comp
    ((a.coord i).restrictScalars (k.coeff K))).smulRight (b i), fun c x => ?_⟩
  rw [LinearMap.sum_apply]
  conv_rhs => rw [← b.sum_repr x, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smulRight_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    map_smul, Basis.coord_apply, comparison_repr, smul_eq_mul, mul_comm, ← Algebra.smul_def,
    map_smul, smul_eq_mul, mul_comm, mul_smul]

def capture : Periods p V →ₗ[k.coeff K] D k K V :=
  h.exists_capture.choose

lemma capture_smul (c : BDR p) (x : D k K V) :
    h.capture (c • x.val) = (k.coeff K).constant c • x :=
  h.exists_capture.choose_spec c x

lemma capture_val (x : D k K V) : h.capture x.val = x := by
  simpa only [Embedded.constant_one, one_smul] using h.capture_smul 1 x

lemma repr_capture {ι : Type*} (b : Basis ι (k.coeff K) (D k K V))
    (x : Periods p V) (i : ι) :
    b.repr (h.capture x) i = (k.coeff K).constant ((h.comparison b).repr x i) := by
  classical
  have := h.finite
  have := b.linearIndependent.finite
  let := Fintype.ofFinite ι
  conv_lhs => rw [← (h.comparison b).sum_repr x]
  simp [comparison_apply, capture_smul, Finsupp.single_apply]

lemma capture_map (h' : IsAdm k K W) (f : V ⟶ W) (x : Periods p V) :
    h'.capture (Periods.map p f.hom x) = D.map k K f (h.capture x) := by
  have := h.finite
  let b := finBasis (k.coeff K) (D k K V)
  rw [← (h.comparison b).sum_repr x]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, comparison_apply, ← D.val_map, capture_smul, capture_smul, map_smul]

lemma surjective_map {f : V ⟶ W} (hf : Surjective f.hom) :
    Surjective (D.map k K f) := by
  have h' := h.surj f hf
  obtain ⟨s,hs⟩ := f.hom.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  intro x
  exact ⟨h.capture (Periods.map p s x.val), by
    rw [← h.capture_map h', ← Periods.map_comp, hs, Periods.map_id, capture_val]⟩

end IsAdm

namespace D

/-- Additive span of terms c • x with c ∈ C, x ∈ S. -/
def gen (C : Submodule ℚ_[p] (BDR p)) (S : Submodule (k.coeff K) (D k K V)) :
    Submodule ℚ_[p] (Periods p V) :=
  Submodule.span _ {y | ∃ c ∈ C, ∃ x ∈ S, c • x.val = y}

variable {C C' : Submodule ℚ_[p] (BDR p)} {S S' : Submodule (k.coeff K) (D k K V)}

lemma mem_gen {c} (hc : c ∈ C) {x} (hx : x ∈ S) : c • x.val ∈ gen C S :=
  Submodule.subset_span ⟨c,hc,x,hx,rfl⟩

@[elab_as_elim] lemma gen_induction {P : Periods p V → Prop} (y : Periods p V) (hy : y ∈ gen C S)
    (add : ∀ a b, P a → P b → P (a+b))
    (term : ∀ c ∈ C, ∀ x ∈ S, P (c • x.val)) :
    P y := by
  suffices ∀ u : ℚ_[p], P (u • y) by simpa using this 1
  induction hy using Submodule.span_induction with
  | zero =>
    intro _
    rw [smul_zero]
    simpa using term 0 C.zero_mem 0 S.zero_mem
  | add a b _ _ ha hb =>
    intro u
    rw [smul_add]
    exact add _ _ (ha u) (hb u)
  | smul r a _ h =>
    intro u
    rw [← mul_smul]
    exact h _
  | mem z hz =>
    obtain ⟨c,hc,x,hx,rfl⟩ := hz
    intro u
    rw [← smul_assoc]
    exact term _ (C.smul_mem _ hc) _ hx

lemma gen_le (h : C ≤ C') (h' : S ≤ S') : gen C S ≤ gen C' S' :=
  fun y hy => gen_induction y hy (fun _ _ => (gen C' S').add_mem)
    (fun _ hc _ hx => mem_gen (h hc) (h' hx))

lemma smul_gen (a : BDR p) (h : ∀ c ∈ C, a*c ∈ C')
    {y} (hy : y ∈ gen C S) : a • y ∈ gen C' S := by
  refine gen_induction y hy ?_ ?_
  · intro x z hx hz
    rw [smul_add]
    exact (gen C' S).add_mem hx hz
  · intro c hc x hx
    rw [← mul_smul]
    exact mem_gen (h c hc) hx

lemma map_gen (f : V ⟶ W) {T : Submodule (k.coeff K) (D k K W)}
    (h : ∀ x ∈ S, map k K f x ∈ T) {y} (hy : y ∈ gen C S) :
    Periods.map p f.hom y ∈ gen C T := by
  refine gen_induction y hy ?_ ?_
  · intro a b ha hb
    rw [_root_.map_add]
    exact (gen C T).add_mem ha hb
  · intro c hc x hx
    rw [_root_.map_smul]
    exact mem_gen hc (h x hx)

variable (k K V) in
lemma span_eq_gen : span k K V = gen (k.ring p).toSubmodule
    (⊤ : Submodule (k.coeff K) (D k K V)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,b,hb,rfl⟩
    exact mem_gen (x := ⟨x,hx⟩) hb trivial
  · apply Submodule.span_le.mpr
    rintro _ ⟨c,hc,x,_,rfl⟩
    exact smul_mem_span _ _ _ x.property hc

lemma gen_le_span (h : C ≤ (k.ring p).toSubmodule) : gen C S ≤ span k K V := by
  rw [span_eq_gen]
  exact gen_le h le_top

lemma of_gen [Module.Finite ℚ_[p] V] (h : C ≤ (k.ring p).toSubmodule)
    (hs : ∀ v, Periods.pure p V v ∈ gen C S) : IsAdm k K V :=
  ⟨inferInstance, fun v => gen_le_span h (hs v)⟩

lemma gen_of_pure [Module.Finite ℚ_[p] V]
    (h : ∀ v, Periods.pure p V v ∈ gen C S)
    {y : Periods p V} (hy : ∀ l, ∀ c ∈ C, y l * c ∈ C') :
    y ∈ gen C' S :=
  Periods.induction_on (fun a => ∀ c ∈ C, a*c ∈ C') y hy
    (fun _ _ => (gen C' S).add_mem)
    (fun a v ha => smul_gen a ha (h v))

@[elab_as_elim] lemma span_induction {P : Periods p V → Prop} (y : Periods p V) (hy : y ∈ span k K V)
    (add : ∀ a b, P a → P b → P (a+b))
    (term : ∀ c ∈ k.ring p, ∀ x : D k K V, P (c • x.val)) :
    P y := by
  rw [span_eq_gen] at hy
  exact gen_induction y hy add (fun c hc x _ => term c hc x)

lemma smul_span {a} (ha : a ∈ k.ring p) {y} (hy : y ∈ span k K V) : a • y ∈ span k K V := by
  rw [span_eq_gen] at hy ⊢
  exact smul_gen _ (fun _ => (k.ring p).mul_mem ha) hy

lemma map_span (f : V ⟶ W) {y} (hy : y ∈ span k K V) :
    Periods.map p f.hom y ∈ span k K W := by
  rw [span_eq_gen] at hy ⊢
  exact map_gen f (T := ⊤) (fun _ _ => trivial) hy

end D

namespace IsAdm

variable (h : IsAdm k K V)
    {C : Submodule ℚ_[p] (BDR p)} {S : Submodule (k.coeff K) (D k K V)}
include h

lemma capture_mem_of_gen {y} (hy : y ∈ D.gen C S) : h.capture y ∈ S := by
  refine D.gen_induction y hy ?_ ?_
  · intro a b ha hb
    rw [map_add]
    exact S.add_mem ha hb
  · intro c _ x hx
    rw [capture_smul]
    exact S.smul_mem _ hx

lemma capture_zero_of_gen (hc : ∀ c ∈ C, c ∈ BDR.fil p 1)
    {y} (hy : y ∈ D.gen C S) : h.capture y = 0 := by
  refine D.gen_induction y hy ?_ ?_
  · intro a b ha hb
    rw [map_add,ha,hb,add_zero]
  · intro c hm x _
    rw [capture_smul, Embedded.constant_eq_zero _ (hc c hm), zero_smul]

lemma top_of_gen (hs : ∀ v, Periods.pure p V v ∈ D.gen C S) : S = ⊤ := by
  have := h.finite
  apply top_unique
  intro x _
  rw [← h.capture_val x]
  exact h.capture_mem_of_gen (C := ⊤) (D.gen_of_pure hs (fun _ _ _ => trivial))

lemma mem_span_iff (y : Periods p V) : y ∈ D.span k K V ↔ ∀ l, y l ∈ k.ring p := by
  have := h.finite
  constructor
  · intro hy l
    exact D.span_induction y hy (fun _ _ => (k.ring p).add_mem)
      (fun _ hc x => (k.ring p).mul_mem hc (x.property.2 l))
  · intro hy
    exact Periods.induction_on (· ∈ k.ring p) y hy (fun _ _ => (D.span k K V).add_mem)
      (fun _ v hc => D.smul_span hc (h.spans v))

end IsAdm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
