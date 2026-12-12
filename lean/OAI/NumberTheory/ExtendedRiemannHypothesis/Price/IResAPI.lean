module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.IRes
public import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions

/-!
# Integral restrictions

Analogous to unrestricted `Layout.Res`. Adapting in particular
the transitivity proof of `OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions`.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S X Y Z K : Type} [CommRing K] {R : Subring K}
  {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
  {T : X → K} {U : Y → K} {V : Z → K}

theorem ires_iff [Fintype X] :
    L.IRes R T M U ↔ ∃ f : X × Y → R,
      (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x, y) := by
  simp only [IRes, finsum_eq_sum_of_fintype]

theorem IRes.trans [Finite X] [Finite Y]
    (h : L.IRes R T M U) (k : M.IRes R U N V) : L.IRes R T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [ires_iff] at h k ⊢
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨g, hg, e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1, h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2, h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem IRes.res (h : L.IRes R T M U) : L.Res T M U := by
  obtain ⟨_, hf, e⟩ := h
  exact ⟨_, hf.hom R.subtype, e⟩

theorem ires_top : L.IRes ⊤ T M U ↔ L.Res T M U := by
  refine ⟨IRes.res, ?_⟩
  rintro ⟨_, hf, e⟩
  let i : K →+* (⊤ : Subring K) := (RingHom.id K).codRestrict ⊤ (by simp)
  exact ⟨_, hf.hom i, e⟩

theorem IRes.map {S' : Type} (h : L.IRes R T M U) (p : S → S') :
    (L.map p).IRes R T (M.map p) U := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨f, by rw [← map_prod]; exact hf.map p, e⟩

theorem IRes.pull [Finite X] (R : Subring K) (T : X → K)
    {f : Y → X} (hf : M.Local L f) : L.IRes R T M (fun y => T (f y)) := by
  classical
  let := Fintype.ofFinite X
  refine ires_iff.mpr ⟨_, pure_eq (L.local_fst M) (hf.comp (L.local_snd M)), fun y => ?_⟩
  simp [apply_ite (fun x : R => (x : K))]

end OAI.NumberTheory.Transcendence.Tensor.Layout
