module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Soft

/-!
# Test pairs obtained by dense pullbacks

Suppose pairs of representations of a group have matching
invariant dimensions, sufficient closure properties, and a lemma
matching constituent lines (`Transmits`). Taking algebraic
representations whose pullbacks form a pair gives test comparisons.
Therefore if the defining representations pull back to direct sums
of pairs we can recover the connected groups.

We also deduce the component reduction for Galois representations
after a finite extension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.P7.MON Filter Topology
open Function

variable {G : Type} [Group G]

/-- Closure of pairs by sums. -/
inductive Batch (P : Rho G → Rho G → Prop) : Rho G → Rho G → Prop
  | single {V W} : P V W → Batch P V W
  | split {V W A B A' B' : Rho G} :
      V.Iso (A.prod B) → W.Iso (A'.prod B') →
      Batch P A A' → Batch P B B' → Batch P V W

/-- Matching one-dimensional constituents as pairs. -/
def MatchLine (P : Rho G → Rho G → Prop) : Prop :=
  ∀ V W, P V W → ∀ χ, HasLine V χ → ∃ ψ, P (.line χ) (.line ψ) ∧ HasLine W ψ

structure Transmits (P : Rho G → Rho G → Prop) : Prop where
  triv : P (.triv G) (.triv G)
  tprod : ∀ {V W X Y}, P V W → P X Y → P (V.tprod X) (W.tprod Y)
  dual : ∀ {V W}, P V W → P V.dual W.dual
  wedge : ∀ {V W}, P V W → ∀ k, (V.wedge k).Semisimple → (W.wedge k).Semisimple →
    P (V.wedge k) (W.wedge k)
  dim : ∀ {V W}, P V W → V.dim = W.dim
  invDim : ∀ {V W}, P V W → V.invDim = W.invDim
  line : MatchLine P
  line' : MatchLine (swap P)

variable {n : Type} [Fintype n] [DecidableEq n]
variable {M N : Subgroup (GL n ℂ)}

def Both (P : Rho G → Rho G → Prop) (d : G →* M) (e : G →* N)
    (V : Rho M) (W : Rho N) : Prop :=
  V.Regular ∧ W.Regular ∧ P (V.pull d) (W.pull e)

lemma HasLine.pull {H : Type} [Group H] {V : Rho H} {χ : H →* ℂ}
    (h : HasLine V χ) (d : G →* H) : HasLine (V.pull d) (χ.comp d) := by
  obtain ⟨f, hf⟩ := h.get
  exact .of_injective (.mk f.toLinearMap (fun g => f.isIntertwining' (d g))) hf

lemma HasLine.regular {V : Rho M} {χ : M →* ℂ}
    (h : HasLine V χ) (hv : V.Regular) : (Rho.line χ).Regular := by
  obtain ⟨f, hf⟩ := h.get
  exact hv.of_injective f.toLinearMap hf (fun _ _ => f.comm ..)

variable {P : Rho G → Rho G → Prop} {d : G →* M} {e : G →* N}

lemma MatchLine.regular_pair (h : MatchLine P) (he : ZDense N (Set.range e))
    {V : Rho M} {W : Rho N}
    (hv : V.Regular) (hw : W.Regular) (hp : P (V.pull d) (W.pull e))
    {χ : M →* ℂ} (hl : HasLine V χ) :
    ∃ ψ, Both P d e (.line χ) (.line ψ) := by
  obtain ⟨η, hp', hη⟩ := h _ _ hp _ (hl.pull d)
  obtain ⟨ψ, rfl, hr, _⟩ := hη.lift he hw
  exact ⟨ψ, hl.regular hv, hr, hp'⟩

lemma Sees.prod {R : Rho M → Rho N → Prop} {A B : Rho M} {A' B' : Rho N}
    (ha : Sees R A A') (hb : Sees R B B')
    {V W} (hv : V.Iso (A.prod B)) (hw : W.Iso (A'.prod B')) :
    Sees R V W := by
  intro x y he
  rw [hv.roots_eq, hw.roots_eq]
  have a := ha x y he
  have b := hb x y he
  cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr, Rho.roots_prod] at * <;>
    rw [a, b]

namespace Transmits
variable (hp : Transmits P) (hd : ZDense M (Set.range d)) (he : ZDense N (Set.range e))
variable (hm : IsReductive M) (hn : IsReductive N)
include hp hd he hm hn

lemma sees_test {V : Rho M} {W : Rho N}
    (hv : V.Regular) (hw : W.Regular) (hq : P (V.pull d) (W.pull e)) :
    Sees (Both P d e) V W := by
  intro x y hr
  refine esymm_ext ?_ (fun k => ?_)
  · have hd' : V.dim = W.dim := hp.dim hq
    cases x <;> cases y <;> simp [hd']
  · have eq := hr (V.wedge k) (W.wedge k) ⟨hv.wedge k, hw.wedge k,
      hp.wedge hq k
        (((hv.wedge k).semisimple_pull_iff hd).mpr ((hv.wedge k).semisimple hm))
        (((hw.wedge k).semisimple_pull_iff he).mpr ((hw.wedge k).semisimple hn))⟩
    cases x <;> cases y <;> simpa only [Sum.elim_inl, Sum.elim_inr, Rho.char_wedge] using eq

lemma sees {V : Rho M} {W : Rho N}
    (hv : V.Regular) (hw : W.Regular) (hq : Batch P (V.pull d) (W.pull e)) :
    Sees (Both P d e) V W := by
  generalize hx : V.pull d = X, hy : W.pull e = Y at hq
  induction hq generalizing V W with
  | single p =>
    subst_vars
    exact hp.sees_test hd he hm hn hv hw p
  | split ix iy _ _ ih₁ ih₂ =>
    subst_vars
    obtain ⟨A, B, ha, hb, rfl, rfl⟩ := hv.exists_pull_prod hd ix.symm
    obtain ⟨A', B', ha', hb', rfl, rfl⟩ := hw.exists_pull_prod he iy.symm
    exact (ih₁ ha ha' rfl rfl).prod (ih₂ hb hb' rfl rfl)
      (hv.iso_of_pull (ha.prod hb) hd ix) (hw.iso_of_pull (ha'.prod hb') he iy)

/-- Pullback tests satisfy the criterion for recovering the groups. -/
lemma tests (hq : Batch P ((Rho.ofGL M.subtype).pull d) ((Rho.ofGL N.subtype).pull e)) :
    Tests (Both P d e) := by
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · exact ⟨Rho.regular_triv _, Rho.regular_triv _, hp.triv⟩
  · intro _ _ _ _ h k
    refine ⟨h.1.tprod k.1, h.2.1.tprod k.2.1, ?_⟩
    rw [Rho.pull_tprod, Rho.pull_tprod]
    exact hp.tprod h.2.2 k.2.2
  · intro _ _ h
    refine ⟨h.1.dual, h.2.1.dual, ?_⟩
    rw [Rho.pull_dual, Rho.pull_dual]
    exact hp.dual h.2.2
  · intro _ _ h
    rw [← h.1.invDim_eq hd, ← h.2.1.invDim_eq he]
    exact hp.invDim h.2.2
  · exact fun _ _ h _ => hp.line.regular_pair he h.1 h.2.1 h.2.2
  · intro _ _ h _ hl
    obtain ⟨ψ, hw, hv, hr⟩ := hp.line'.regular_pair hd h.2.1 h.1 h.2.2 hl
    exact ⟨ψ, hv, hw, hr⟩
  · exact hp.sees hd he hm hn (Rho.regular_ofGL M) (Rho.regular_ofGL N) hq

end Transmits

/-! ## To the identity component -/

section
open scoped BSDSpec.Abelian
variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    {ρ : G →* GL n ℂ} {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]

private lemma dense_component {J : Type} [Group J] (i : J →* G)
    (ho : IsOpen (i.range : Set G)) (hi : i.range ≤ (component (zcl ρ.range)).comap ρ) :
    ∃ d : J →* (component (zcl ρ.range)),
      ZDense _ (Set.range d) ∧
      (Rho.ofGL (component (zcl ρ.range)).subtype).pull d =
        (Rho.ofGL ρ).pull i := by
  refine ⟨(ρ.comp i).codRestrict _ (fun g => hi ⟨g, rfl⟩), zdense_range_iff.mpr ?_, rfl⟩
  have hc := cut_of_dense (M := zcl ρ.range) ρ (by rw [coe_zcl]; exact Set.Subset.rfl)
    i.range ho
  intro g hg
  refine zclosure_mono ?_ (mem_zcl.mp (hc.le hg))
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨x, rfl⟩

/-- Reduction. We can pull back by any homomorphism `i` with open image,
provided the image is small enough; to match the connected groups, just
find transmitting pairs over the new source such that the pulled back
representations give a batch of pairs. For Galois representations we'll take
`i` from restriction to a finite extension. -/
theorem shrink {ℓ' : Nat.Primes} [Algebra ℚ_[ℓ'] ℂ] {ρ' : G →* GL n ℂ}
    (hs : (Rho.ofGL ρ).Semisimple) (hw : Weak ℓ (Rho.ofGL ρ).char)
    (hs' : (Rho.ofGL ρ').Semisimple) (hw' : Weak ℓ' (Rho.ofGL ρ').char) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧
      ∀ {J : Type} [Group J] (i : J →* G), IsOpen (i.range : Set G) → i.range ≤ H →
      ∀ P, Transmits P → Batch P ((Rho.ofGL ρ).pull i) ((Rho.ofGL ρ').pull i) →
      Nonempty (Comparison (component (zcl ρ.range)) (component (zcl ρ'.range))) := by
  obtain ⟨ho, ⟨C⟩⟩ := open_and_capsule hs hw
  obtain ⟨ho', ⟨D⟩⟩ := open_and_capsule hs' hw'
  refine ⟨_ ⊓ _, ho.inter ho', ?_⟩
  intro J _ i oi hi P hp hb
  obtain ⟨d, hd, eq⟩ := dense_component i oi (hi.trans inf_le_left)
  obtain ⟨e, he, eq'⟩ := dense_component i oi (hi.trans inf_le_right)
  rw [← eq, ← eq'] at hb
  exact ⟨⟨C, D, _, hp.tests hd he C.reductive D.reductive hb⟩⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy
