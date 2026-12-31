module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX.Conduct
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local

/-!
# Single-column naturality

Use with `PlaysThrough`. Suppose a matrix acts, in particular
on ports for standard solutions (level slow). This can be
for example one column block in a packing.

* It respects reading solution components (`serves`).
* It also respects reading the prefix, assuming these readings
  compute as expected (`serves_prefix`, also gives matrix on
  output). Both thus also apply after taking temperature.
* `ties`: at temperature, this column respects ties.
  So e.g. if a mode has two cabin elements in the tie relation,
  the resulting packed cabin elements (for that insertion)
  are also in the tie relation. Here use distinct vertices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX

set_option autoImplicit false

open Studio Gait Palace
open scoped NNReal ENNReal

attribute [local instance] ACloud.real

/-- A formula for reading coordinates also tells us how to read
linear combinations. We don't need a separate tameness lemma for
the slice; for the real multiplication we can use the reading on
real multiples of the input. -/
private theorem mix_read
    {E : Point}
    {U V W : Type} [AddCommGroup U] [Module E.R U]
    [AddCommGroup V] [Module E.R V] [AddCommGroup W] [Module E.R W]
    {P : ACloud E U} {X : ACloud E V} {Y : ACloud E W}
    {I J : Type} [Fintype I]
    (slice : V →ₗ[E.R] W)
    (l : P.tame →ₗ[E.R] I → X.tame) (r : P.tame →ₗ[E.R] I → Y.tame)
    (ok : ∀ u i, (r u i).val = slice (l u i))
    (M : Matrix J I ℝ) (u) (j) :
    slice (mix M (l u) j).val = (mix M (r u) j).val := by
  rw [mix, mix, Submodule.coe_sum, map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let t := M j i
  have hl : l (P.act t u) i = M j i • l u i :=
    P.map_act X (LinearMap.proj i ∘ₗ l) t u
  have hr : r (P.act t u) i = M j i • r u i :=
    P.map_act Y (LinearMap.proj i ∘ₗ r) t u
  rw [← hl, ← hr, ok]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment}
  {B : Braid D dye} {T : TanShift D.E}
  {d : Desk K} {I J : Type} [Fintype I] [Fintype J]
  {r : Echo.Radar K I} {s : Echo.Radar K J} {M : Matrix J I ℝ}
  {x y : ℕ}

theorem serves_prefix {f} (hf : Tuning (notes B T d r .slow x) (notes B T d s .slow x) M f)
    {a : Pole K} {read read'}
    (h : d.ReadsPrefix B T r x a read)
    (h' : d.ReadsPrefix B T s x a read')
    {k} (hk : a ≤ d.run k) (u) :
    ACloud.piFinite _ (read' (f u)) =
      mix M (ACloud.piFinite _ (read u)) := by
  funext j
  let notesAt := LinearMap.proj k ∘ₗ notes B T d r .slow x
  let prefixAt := (ACloud.piFinite _).toLinearMap ∘ₗ read
  refine Subtype.ext (Eq.trans (h' k hk _ _) ?_)
  rw [← notes_apply, hf]
  exact mix_read (d.slicer (B.cut T) x a (d.run k)) notesAt prefixAt (h k hk) M u j

open Scale

variable {epochIndex : Unit} [epoch : Epoch epochIndex]
  (Ω : Zoom T.target) {A : Finset ℕ}

private theorem carry_tie {E : Point} {w : ℕ → ℝ≥0}
    {C D : Concerto E w} {U : Zoom E}
    {l : C.Edge x y} {m : D.Edge x y}
    {a b} (h : C.Tie U l a b)
    (f : ∀ x, (C.tune x).tame →ₗ[E.R] (D.tune x).tame)
    (trans : ∀ u v, C.Horizontal l u.val v.val →
      D.Horizontal m (f x u).val (f y v).val) :
    D.Tie U m ((C.tune x).tmap U _ (f x) a) ((C.tune y).tmap U _ (f y) b) := by
  obtain ⟨u,v,rfl,rfl,tied⟩ := h
  refine ⟨(C.tune x).wmap U _ (f x) u,(C.tune y).wmap U _ (f y) v,rfl,rfl,?_⟩
  filter_upwards [tied,(C.tune x).rep_wmap U (D.tune x) (f x) u,
      (C.tune y).rep_wmap U (D.tune y) (f y) v]
    with _ eqn ⟨_,ap⟩ ⟨_,bp⟩
  rw [ap,bp]
  exact trans _ _ eqn

theorem ties (h : PlaysThrough B T d r s M) (ne : x ≠ y)
    {g p} (hg : Tuning (notes B T d r .slow x) (notes B T d s .slow x) M g)
    (hp : Tuning (notes B T d r .slow y) (notes B T d s .slow y) M p)
    {e a b} (tie : (d.moor B T r A Ω).tie x y e a b) :
    (d.moor B T s A Ω).tie x y e
      ((port B T d r .slow x).tmap Ω (port B T d s .slow x) g a)
      ((port B T d r .slow y).tmap Ω (port B T d s .slow y) p b) := by
  refine (h.1 .slow).elim fun f hf => ?_
  rewrite [Tuning.unique (notes_injective ..) hg (hf.1 x),
    Tuning.unique (notes_injective ..) hp (hf.1 y)]
  obtain ⟨l,valid,label,tied⟩ := tie
  exact ⟨l,valid,label,carry_tie tied f (hf.2 trivial y x ne.symm l valid)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX
