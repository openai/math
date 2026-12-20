module

public import OAI.NumberTheory.BSD.RADCOM.Hub.GoodUF
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
public import Mathlib.Logic.Small.Basic

/-!
# The ultrafilter and diagonal selector for comparison isomorphisms

Applications: in C13 certain sequences of relations have negligibly small
defects in rank. We will choose limits of these relations that give actual
isomorphisms *in the same system* when given a suitably good ultrafilter
in the last unrestricted limit construction. This file: choice of ultrafilter
and formulation of diagonalization as another filter.

* `OAI.NumberTheory.BSD.RADCOM.IsGoodUl`: a largeness requirement for the last ultrafilter.
* `OAI.NumberTheory.BSD.RADCOM.exists_goodUl`: supplies an appropriate ultrafilter on `OAI.NumberTheory.BSD.RADCOM.GoodSize`.
* `OAI.NumberTheory.BSD.RADCOM.IsGoodUl.fubiniUl`: outer ultrafilter suffices for largeness.
* `OAI.NumberTheory.BSD.RADCOM.diagonalFilter`: filter of diagonals preserving small families of tests.
-/

@[expose] public section

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM

variable {I J K : Type*}

/-- A `Type 1` admitting injections from all small types. -/
def GoodSize : Type 1 := Σ α : Type, α

/-- Largeness requirement on our final ultrafilter. -/
def IsGoodUl (U : Ultrafilter I) : Prop := GoodUF U GoodSize

namespace GoodSize

def incl (α : Type) : α ↪ GoodSize :=
  ⟨fun x => ⟨α, x⟩, fun _ _ e => eq_of_heq (Sigma.mk.inj e).2⟩

instance : Infinite GoodSize := Infinite.of_injective _ (incl ℕ).injective

end GoodSize

theorem exists_goodUl : ∃ U : Ultrafilter GoodSize, IsGoodUl U :=
  exists_goodUF _

variable {U : Ultrafilter I}

theorem IsGoodUl.goodUF (h : IsGoodUl U) (α : Type*) [Small.{0} α] :
    GoodUF U α :=
  let e := (equivShrink.{0} α).toEmbedding.trans (GoodSize.incl _)
  GoodUF.mono h e e.injective

theorem IsGoodUl.free (h : IsGoodUl U) : FreeUl U := by
  obtain ⟨f, hf⟩ := GoodUF.incomplete h
  exact ⟨f, hf⟩

theorem GoodUF.fubiniUl (h : GoodUF U K) (V : I → Ultrafilter J) :
    GoodUF (fubiniUl U V) K := by
  intro P hP hf
  let P' s := {i | ∀ᶠ j in V i, (i, j) ∈ P s}
  have hP' : Antitone P' :=
    fun _ _ hst _ hi => hi.mono fun _ hij => hP hst hij
  obtain ⟨r, hr, hp⟩ := h P' hP' hf
  exact ⟨fun ij => r ij.1, fun k => fubiniUl.tendsto_fst.eventually (hr k), hp⟩

theorem IsGoodUl.fubiniUl (h : IsGoodUl U) (V : I → Ultrafilter J) :
    IsGoodUl (fubiniUl U V) :=
  GoodUF.fubiniUl h V

/-- A filter on diagonals through an iterated limit.

A test is a set in the iterated filter (outer `J`, inner `I`). A diagonal is
good for that test if substituting for the outer index leaves us with a set in
the inner filter. We can also require simultaneously good for a *small*
family of tests. These sets of diagonals form a filter base (possibly
degenerate for general input filters). -/
def diagonalFilter (l : Filter I) (m : Filter J) : Filter (I → J) where
  sets := {s | ∃ (A : Type) (p : A → I → J → Prop),
           (∀ a, ∀ᶠ j in m, ∀ᶠ i in l, p a i j) ∧
           ∀ f, (∀ a, ∀ᶠ i in l, p a i (f i)) → f ∈ s}
  univ_sets := ⟨Empty, Empty.elim, fun e => e.elim, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨A, p, h, h'⟩ he
    exact ⟨A, p, h, fun f hf => he (h' f hf)⟩
  inter_sets := by
    rintro _ _ ⟨A, p, h, h'⟩ ⟨B, q, g, g'⟩
    exact ⟨A ⊕ B, Sum.elim p q, Sum.rec h g, fun f hf =>
      ⟨h' f (fun a => hf (.inl a)), g' f (fun b => hf (.inr b))⟩⟩

variable {l : Filter I} {m : Filter J}

theorem IsGoodUl.neBot_diagonalFilter (h : IsGoodUl U) (m : Filter J) [m.NeBot] :
    (diagonalFilter (U : Filter I) m).NeBot := by
  rw [neBot_iff, ne_eq, ← empty_mem_iff_bot]
  rintro ⟨A, p, hp, hf⟩
  obtain ⟨f, hf'⟩ := (h.goodUF A).diag (Ultrafilter.of m) (fun a j i => p a i j)
    (fun a => (hp a).filter_mono (Ultrafilter.of_le _))
  exact hf f hf'

namespace diagonalFilter

/-- The defining property for one test. -/
theorem single {p : I → J → Prop} (h : ∀ᶠ j in m, ∀ᶠ i in l, p i j) :
    ∀ᶠ f in diagonalFilter l m, ∀ᶠ i in l, p i (f i) :=
  ⟨Unit, fun _ => p, fun _ => h, fun _ h => h ()⟩

theorem all_small {K : Type*} [Small.{0} K] {p : K → (I → J) → Prop}
    (h : ∀ k, ∀ᶠ f in diagonalFilter l m, p k f) :
    ∀ᶠ f in diagonalFilter l m, ∀ k, p k f := by
  change ∀ k, ∃ (A : Type) (q : A → I → J → Prop),
    (∀ a, ∀ᶠ j in m, ∀ᶠ i in l, q a i j) ∧
     ∀ f, (∀ a, ∀ᶠ i in l, q a i (f i)) → p k f at h
  choose A q hmem hall using h
  let e := equivShrink.{0} K
  refine ⟨(i : Shrink.{0} K) × A (e.symm i), fun x => q _ x.2, fun x => hmem _ _, ?_⟩
  intro f hf k
  obtain ⟨i, rfl⟩ := e.symm.surjective k
  exact hall _ f (fun a => hf ⟨i, a⟩)

/-- Diagonal transfer of convergence to a (small-type) target. -/
theorem tendsto_small {X : Type*} [Small.{0} (Set X)]
    {x : I → J → X} {z : Filter X}
    (h : ∀ s ∈ z, ∀ᶠ j in m, ∀ᶠ i in l, x i j ∈ s) :
    ∀ᶠ f in diagonalFilter l m, Tendsto (fun i => x i (f i)) l z := by
  simp only [tendsto_iff_forall_eventually_mem]
  exact all_small fun s => eventually_all.mpr fun hs => single (h s hs)

theorem tendsto_of_tendsto {X : Type*} [Small.{0} (Set X)] [TopologicalSpace X]
    {x : I → J → X} {y : J → X} {a : X}
    (hy : ∀ᶠ j in m, Tendsto (fun i => x i j) l (𝓝 (y j)))
    (ha : Tendsto y m (𝓝 a)) :
    ∀ᶠ f in diagonalFilter l m, Tendsto (fun i => x i (f i)) l (𝓝 a) := by
  apply tendsto_small
  intro s hs
  filter_upwards [hy, ha.eventually (eventually_eventually_nhds.2 hs)] with j hj hmem
  exact hj.eventually hmem

/-- A typical diagonal test: an observable `z` on data parameterized by
diagonals. We know how to compute `z f` as a limit along `f`. In a T₂
space, the limit of `z (const j)` exists and equals a prescribed value `a`
by hypothesis. Then `z` on *actual diagonals* agrees eventually with `a`.
Combined with `all_small` and nontriviality, this realizes any small family
of such tests as equalities on the same diagonal. -/
theorem observable [l.NeBot]
    {X : Type*} [Small.{0} (Set X)] [TopologicalSpace X] [T2Space X]
    (x : I → J → X) {z : (I → J) → X} {a : X}
    (hz : ∀ f, Tendsto (fun i => x i (f i)) l (𝓝 (z f)))
    (ha : Tendsto (fun j => z (fun _ => j)) m (𝓝 a)) :
    ∀ᶠ f in diagonalFilter l m, z f = a := by
  filter_upwards [tendsto_of_tendsto (x := x)
    (Eventually.of_forall (fun j => hz (fun _ => j))) ha] with f hf
  exact tendsto_nhds_unique (hz f) hf

end diagonalFilter
end OAI.NumberTheory.BSD.RADCOM
