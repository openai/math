module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Markings

/-! Stamp Native. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory Sites PrimeSpectrum

variable {k : Type} [Field k] {D E : Display k}

theorem Deco.Family.same_dec {U V : Deco.Family D} (h : ∀ X, U.dec X = V.dec X) :
    U = V := by
  cases U; cases V; cases funext h; rfl

namespace Markings

variable (M : Markings D)

/-- The opens after deleting finitely many retained loci. -/
inductive Omission : D.Patch → Prop
  | one (i) : Omission (M i)
  | top : Omission ⊤
  | inf {U V} : Omission U → Omission V → Omission (U ⊓ V)

/-- All deletion opens are principal on tests. -/
def Principal : Prop :=
  ∀ i (X : D.Test), ∃ g : X.base.unop, (M i).on X = basicOpen g

def nativeDen : Denominators D where
  den X := {
    carrier := {x | ∃ V, Omission M V ∧ V.on X ≤ basicOpen x}
    mul_mem' := by
      rintro x y ⟨V,v,e⟩ ⟨W,w,f⟩
      exact ⟨_,v.inf w,by rw [basicOpen_mul]; exact inf_le_inf e f⟩
    one_mem' := ⟨_,.top,by simp⟩
  }
  saturated := by
    rintro _ x _ ⟨r,rfl⟩ ⟨V,v,e⟩
    exact ⟨_,v,e.trans (basicOpen_mul_le_left ..)⟩
  map := by
    rintro _ _ f x ⟨V,v,e⟩
    refine ⟨_,v,?_⟩
    rw [← V.map f]
    exact fun p hp => e hp

/-- Intrinsic decoration; denominators by finite deletion. -/
abbrev native (b : Prop) :=
  M.approvals.family M.nativeDen b

variable {M}

lemma nativeDen_iff (X : D.Test) (x : X.base.unop) :
    x ∈ M.nativeDen.den X ↔ ∃ V, Omission M V ∧ V.on X ≤ basicOpen x := Iff.rfl

lemma Omission.principal (h : M.Principal) {U} (o : Omission M U)
    (X : D.Test) : ∃ g : X.base.unop, U.on X = basicOpen g := by
  induction o with
  | top => exact ⟨1,by simp⟩
  | one i => exact h i X
  | inf _ _ a b =>
    obtain ⟨x,e⟩ := a
    obtain ⟨y,f⟩ := b
    exact ⟨x*y, by rw [basicOpen_mul, ← e, ← f]; rfl⟩

lemma Principal.denExact (h : M.Principal) : M.nativeDen.Exact := by
  rintro X Y f x ⟨V,o,e⟩
  obtain ⟨g,r⟩ := o.principal h Y
  rw [← V.map f, r, preimage_basicOpen, basicOpen_le_basicOpen_iff,
      Ideal.mem_radical_iff] at e
  obtain ⟨n,l⟩ := e
  rw [Ideal.mem_span_singleton, ← map_pow] at l
  exact ⟨_,(M.nativeDen.den Y).pow_mem ⟨_,o,r.le⟩ n,l⟩

lemma Principal.exact (h : M.Principal) (b : Prop) : (M.native b).Exact :=
  Approvals.family_exact _ _ _ h.denExact

lemma principal_of {X : D.Test} (hit : ∀ Y, Nonempty (Y ⟶ X))
    (gates : ∀ i, ∃ g, (M i).on X = basicOpen g) : M.Principal := by
  intro i Y
  obtain ⟨g,e⟩ := gates i
  rw [← (M i).map (hit Y).some,e]
  exact ⟨_,preimage_basicOpen ..⟩

variable (M) (N : Markings E)

/-- Restrict markings along an arrow, letting some entries go. -/
structure Selects (f : DisplayMap D E) : Prop where
  down (j) : Omission M ((N j).restrict f)
  up : ∃ e : ℕ ↪ ℕ, ∀ i, (N (e i)).restrict f = M i

variable {M N} {f : DisplayMap D E}

lemma Selects.omission (h : Selects M N f) {U} (o : Omission N U) :
    Omission M (U.restrict f) := by
  induction o with
  | top => exact .top
  | one i => exact h.down i
  | inf _ _ a b => exact .inf a b

lemma Selects.ofEquiv (e : Equiv.Perm ℕ) (h : ∀ i, (N (e i)).restrict f = M i) :
    Selects M N f := by
  refine ⟨fun j => ?_,e.toEmbedding,h⟩
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [h]; exact .one i

variable [HaveComponent k]

lemma Selects.mapping (h : Selects M N f) {b c : Prop} (hb : b → c) :
    (N.native c).Mapping (M.native b) f := by
  obtain ⟨e,l⟩ := h.up
  refine Markings.mapping f e (fun i => (l i).le) ?_ hb
  rintro X x ⟨U,o,k⟩
  exact ⟨_,h.omission o,k⟩

lemma native_eq {M' : Markings D}
    (e : Equiv.Perm ℕ) (h : ∀ i, M (e i) = M' i)
    (b : Prop) : M.native b = M'.native b := by
  have a : Selects M' M (.id _) := .ofEquiv e h
  have d : Selects M M' (.id _) := .ofEquiv e.symm fun i =>
    (h (e.symm i)).symm.trans (congrArg M (e.apply_symm_apply i))
  exact Deco.Family.same_dec fun X =>
    Deco.Hom.antisymm (a.mapping id X) (d.mapping id X)

omit [HaveComponent k]

variable {R : Type} [Ring R] [Algebra k R]

lemma Omission.gated {X : D.Test} (f : X.base.unop →ₐ[k] R)
    (h : ∀ i, ∃ g, (M i).on X = basicOpen g ∧ IsUnit (f g))
    {U} (o : Omission M U) : ∃ g, U.on X = basicOpen g ∧ IsUnit (f g) := by
  induction o with
  | top => exact ⟨1,by simp⟩
  | one i => exact h i
  | inf _ _ a b =>
    obtain ⟨x,e,u⟩ := a
    obtain ⟨y,l,v⟩ := b
    exact ⟨x*y, by rw [basicOpen_mul, ← e, ← l]; rfl, by rw [map_mul]; exact u.mul v⟩

lemma den_unit {X : D.Test} (f : X.base.unop →ₐ[k] R)
    (h : ∀ i, ∃ g, (M i).on X = basicOpen g ∧ IsUnit (f g)) :
    ∀ x ∈ M.nativeDen.den X, IsUnit (f x) := by
  rintro x ⟨V,o,e⟩
  obtain ⟨g,r,u⟩ := o.gated f h
  rw [r, basicOpen_le_basicOpen_iff, Ideal.mem_radical_iff] at e
  obtain ⟨n,d⟩ := e
  obtain ⟨y,l⟩ := Ideal.mem_span_singleton.mp d
  refine ((((Commute.all x y).map f).isUnit_mul_iff.mp ?_)).1
  rw [← map_mul, ← l, map_pow]; exact u.pow n

end Markings
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms

