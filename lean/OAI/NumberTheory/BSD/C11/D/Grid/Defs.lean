module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.C11
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

/-- Ring of functions acting on an object. -/
@[ext] structure Grid (k I : Type) [Field k] {C : Stage} (X : C.Obj) where
  act : (I → k) →+* (X ⟶ₒ X)

/-- Family of linear codes, uniformly finitely detected. -/
@[ext] structure Code (k I T : Type) [Field k] where
  fiber : I → Submodule k (T → k)
  detect : ∃ J : Finset T, ∀ i s, s ∈ fiber i → (∀ t ∈ J, s t = 0) → s = 0

variable {k I T : Type} [Field k] {C : Stage} {X : C.Obj}

instance : CoeFun (Code k I T) (fun _ => I → Submodule k (T → k)) := ⟨Code.fiber⟩

namespace Code

/-- Uniform detection set. -/
def Detects (L : Code k I T) (J : Finset T) : Prop :=
  ∀ i s, s ∈ L i → (∀ t ∈ J, s t = 0) → s = 0

def restr (L : Code k I T) (J : Finset T) (i : I) : L i →ₗ[k] (J → k) where
  toFun s j := s.val j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restr_apply (L : Code k I T) (J i) (s : L i) (j) : L.restr J i s j = s.val j := rfl

lemma Detects.injective {L : Code k I T} {J} (h : L.Detects J) (i) :
    Function.Injective (L.restr J i) := by
  rw [injective_iff_map_eq_zero]
  exact fun s hs => Subtype.ext <| h i _ s.property (fun t ht => congrFun hs ⟨t,ht⟩)

instance finite (L : Code k I T) (i) : Module.Finite k (L.fiber i) := by
  obtain ⟨J, hJ⟩ := L.detect
  exact Module.Finite.of_injective _ (Detects.injective hJ i)

/-- A section of a code is a choice of codeword for each parameter value. -/
abbrev Sec (L : Code k I T) := ∀ i, (L i)

def coeff (L : Code k I T) (s : L.Sec) (t : T) (i : I) : k := (s i).val t

/-- A reconstruction formula. -/
structure Interp (L : Code k I T) (J : Finset T) where
  col : J → L.Sec
  sum (i : I) (s : L i) : ∑ j : J, (s.val j.val) • col j i = s

theorem Detects.interpolation {L : Code k I T} {J} (h : L.Detects J) :
    Nonempty (Interp L J) := by
  classical
  choose inv hi using fun i =>
    LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr (h.injective i))
  refine ⟨fun j i => inv i (Pi.single j 1), fun i s => ?_⟩
  have e (j : J) : s.val j • Pi.single (M := fun _ : J => k) j 1
      = Pi.single j (L.restr J i s j) := by
    ext t
    by_cases e : t = j
    · subst t; simp [restr_apply]
    · simp [e]
  simp_rw [← map_smul, e]
  rw [← map_sum, Finset.univ_sum_single]
  exact DFunLike.congr_fun (hi i) s

theorem interp (L : Code k I T) : ∃ J, Nonempty (Interp L J) :=
  let ⟨_, h⟩ := L.detect
  ⟨_, Detects.interpolation h⟩

def reindex (L : Code k I T) {I' : Type} (f : I' → I) : Code k I' T where
  fiber i := L (f i)
  detect := let ⟨_, h⟩ := L.detect; ⟨_, fun i => h (f i)⟩

@[simp] theorem fiber_reindex (L : Code k I T) {I' : Type} (f : I' → I) (i) :
    L.reindex f i = L (f i) := rfl

def sub (L : Code k I T) (S : I → Submodule k (T → k))
    (h : ∀ i, S i ≤ L i) : Code k I T where
  fiber := S
  detect := let ⟨_, h'⟩ := L.detect; ⟨_, fun i s hs => h' i s (h i hs)⟩

end Code

namespace Grid
variable (g : Grid k I X)

def subgrid {J : Type} (f : I → J) : Grid k J X :=
  ⟨g.act.comp (RingHom.pi fun i => Pi.evalRingHom _ (f i))⟩

lemma act_subgrid {J : Type} (f : I → J) (a : J → k) :
    (g.subgrid f).act a = g.act (a ∘ f) := rfl

def proj (S : Set I) : X ⟶ₒ X := g.act (S.indicator 1)
def weight (S : Set I) : ℝ := len (g.proj S).range

/-- A pure column acting on the coefficients. -/
def column (L : Code k I T) (s : L.Sec) (x : X) (t : T) : X :=
  g.act (L.coeff s t) x

/-- The vector-valued sections. -/
@[no_expose] def vec (L : Code k I T) : AddSubgroup (T → X) :=
  AddSubgroup.closure {v | ∃ s x, g.column L s x = v}

variable (L : Code k I T)

lemma column_mem (s : L.Sec) (x : X) : g.column L s x ∈ g.vec L :=
  AddSubgroup.subset_closure ⟨s, x, rfl⟩

variable {g L}

@[elab_as_elim] lemma vec_induction {v} (hv : v ∈ g.vec L) {P : (T → X) → Prop}
    (col : ∀ s x, P (g.column L s x))
    (add : ∀ u v, u ∈ g.vec L → v ∈ g.vec L → P u → P v → P (u + v)) :
    P v := by
  suffices P v ∧ P (-v) from this.1
  induction hv using AddSubgroup.closure_induction with
  | mem v h =>
    obtain ⟨s,x,rfl⟩ := h
    have e : -g.column L s x = g.column L s (-x) := by ext; simp [column]
    rw [e]
    exact ⟨col _ _, col _ _⟩
  | zero =>
    have e : g.column L 0 0 = 0 := by ext; simp [column]
    rw [neg_zero, ← e]
    exact ⟨col _ _, col _ _⟩
  | add u v hu hv a b =>
    rw [neg_add]
    exact ⟨add _ _ hu hv a.1 b.1, add _ _ (neg_mem hu) (neg_mem hv) a.2 b.2⟩
  | neg u _ a => rw [neg_neg]; exact a.symm

lemma vec_interp {v} (hv : v ∈ g.vec L) {J} (r : L.Interp J) (t : T) :
    ∑ j : J, g.act (L.coeff (r.col j) t) (v j) = v t := by
  refine vec_induction hv ?_ ?_
  · intro s x
    have e : ∑ j : J, L.coeff (r.col j) t * L.coeff s j = L.coeff s t := by
      funext i
      simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
        Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Code.coeff, mul_comm] using
        congrArg (fun u : L i => u.val t) (r.sum i (s i))
    simp only [column, ← Hom.mul_apply, ← map_mul, ← Hom.sum_apply, ← map_sum, e]
  · intro u v _ _ hu hv
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, hu, hv]

lemma vec_detect {v} (hv : v ∈ g.vec L) {J} (hJ : L.Detects J)
    (h : ∀ t ∈ J, v t = 0) : v = 0 := by
  obtain ⟨r⟩ := hJ.interpolation
  ext t
  rw [← vec_interp hv r]
  exact Finset.sum_eq_zero fun j _ => by rw [h _ j.property, map_zero]

end Grid
end OAI.NumberTheory.BSD.C11
