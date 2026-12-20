module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GabberTheorem.Mo
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GabberTheorem.Convolution

/-!
# Backend: patching a cyclic family

Let A be bundles of rank r>0 indexed cyclically, A₀ trivial,
Aⱼ⊗Aₖ ≅ r copies of Aⱼ₊ₖ. Call a scalar d good if it factors
(as in Cycles) for some positive multiple of A through trivial bundles.
If a, b good, the cyclic trick shows **all** scalars in (aⁿ,bⁿ) are good,
hence some power of a+b is good. So if good scalars span 1 then
some multiple of A is trivial.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry Scheme TB Matrix
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
variable {X : Scheme.{0}}
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

variable {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

variable {n : ℕ} [NeZero n]

structure Fusion (A : ZMod n → X.TB i) : Prop where
  zero : mo (A 0) = free X i
  tensor (a b : ZMod n) : mo (A a) * mo (A b) = free X i * mo (A (a+b))

variable {A : ZMod n → X.TB i}

lemma Fusion.mo_mix (h : Fusion A) (d k : ZMod n) :
    mo (mix (fun a => (A (a*d)).copies p) (fun b => (A (b*d)).copies q) k) =
      free X (ZMod n × p × q × i) * mo (A (k*d)) := by
  trans mo (dsum fun _ : ZMod n => (A (k*d)).copies (p × q × i))
  · refine mo_eq.mpr (isomorphic_dsum (fun a => mo_eq.mp ?_))
    rw [mo_tensor,mo_copies,mo_copies,mo_copies,mul_mul_mul_comm,h.tensor,
      ← add_mul,add_sub_cancel,free_prod,free_prod]
    simp only [mul_assoc]
  · simp only [mo_dsum_const,mo_copies,free_prod,mul_assoc]

def GoodScalar (A : ZMod n → X.TB i) (a : Γ(X,⊤)) :=
  ∃ (p : Type) (_ : Fintype p) (_ : DecidableEq p) (_ : Nonempty p),
    ∀ d, Factor ((A d).copies p) (1 : X.TB (p × i)) (X.gammaR0 a)

omit [NeZero n] in
lemma GoodScalar.mul {a} (ha : GoodScalar A a) (c) :
    GoodScalar A (c*a) := by
  obtain ⟨p,_,_,_,h⟩ := ha
  exact ⟨p,_,_,inferInstance,fun d => by rw [map_mul]; exact (h d).mul (X.v_gammaR0 c)⟩

variable [Nonempty i]

lemma Fusion.merge (h : Fusion A) {a b} (ha : GoodScalar A a) (hb : GoodScalar A b) (u v) :
    GoodScalar A (u*a^n - v*b^n) := by
  obtain ⟨p,_,_,_,ha⟩ := ha
  obtain ⟨q,_,_,_,hb⟩ := hb
  refine ⟨ZMod n × p × q × i, inferInstance,inferInstance,inferInstance,fun d => ?_⟩
  have fac := Flows.mix_factor
    ((flows_of_factor (fun k : ZMod n => ha (k*d))).mul (X.v_gammaR0 u))
    ((flows_of_factor (fun k : ZMod n => hb (k*d))).mul (X.v_gammaR0 v)) 0
  rw [map_sub,map_mul,map_mul,map_pow,map_pow]
  refine (fac.trans (mo_eq.mp ?_)).symm.trans (mo_eq.mp ?_)
  · rw [h.mo_mix,zero_add,one_mul,mo_copies]
  · rw [h.mo_mix,zero_mul,h.zero,← free_prod]

def Fusion.ideal (h : Fusion A) : Ideal Γ(X,⊤) where
  carrier := {a | ∃ m : ℕ, GoodScalar A (a^m)}
  zero_mem' := by
    refine ⟨1,Unit,inferInstance,inferInstance,inferInstance,fun d => ?_⟩
    rw [pow_one,map_zero]
    exact ⟨0,0,hom_zero ..,hom_zero ..,by simp,by simp⟩
  add_mem' := by
    rintro a b ⟨r,ha⟩ ⟨s,hb⟩
    let I := Ideal.span {(a^r)^n,(b^s)^n}
    have ia : a ∈ I.radical := ⟨r*n, by rw [pow_mul]; exact Ideal.subset_span (by simp)⟩
    have ib : b ∈ I.radical := ⟨s*n, by rw [pow_mul]; exact Ideal.subset_span (by simp)⟩
    obtain ⟨m,hm⟩ := I.radical.add_mem ia ib
    obtain ⟨u,v,e⟩ := Ideal.mem_span_pair.mp hm
    refine ⟨m,?_⟩
    rw [←e]
    simpa using h.merge ha hb u (-v)
  smul_mem' := by
    rintro c a ⟨m,h⟩
    exact ⟨m,by rw [smul_eq_mul,mul_pow]; exact h.mul _⟩

lemma Fusion.multiple (h : Fusion A)
    (loc : ∀ P : PrimeSpectrum Γ(X,⊤), ∀ d, ∃ r ∉ P.asIdeal,
      Factor (A d) (1 : X.TB i) (X.gammaR0 r)) :
    ∃ (p : Type) (_ : Fintype p) (_ : DecidableEq p) (_ : Nonempty p),
      ∀ d, free X p * mo (A d) = free X p * free X i := by
  have top : h.ideal = ⊤ := by
    by_contra proper
    obtain ⟨P,hP,le⟩ := h.ideal.exists_le_maximal proper
    choose r ne fac using loc ⟨P,inferInstance⟩
    refine P.primeCompl.prod_mem (t := Finset.univ) (fun d _ => ne d) (le ?_)
    refine ⟨1,Unit,inferInstance,inferInstance,inferInstance,fun d => ?_⟩
    rw [pow_one,← Finset.prod_erase_mul _ _ (Finset.mem_univ d),map_mul]
    refine Factor.mul ?_ (X.v_gammaR0 _)
    refine ((fac d).symm.trans (one_tensor _).symm).symm.trans ?_
    rw [← tensor_one_one]
    exact (one_tensor _).symm
  obtain ⟨_,p,_,_,_,f⟩ := (Ideal.eq_top_iff_one _).mp top
  simp only [one_pow,map_one] at f
  exact ⟨p,inferInstance,inferInstance,inferInstance,fun d => by
    rw [← free_prod,← mo_copies]
    exact mo_eq.mpr (f d).one⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
