module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BandBasic
public import Mathlib.Algebra.Order.Module.Basic

/-!
# Variable profiles

A `Layer` is a spectral-cut-stable family of nested subgroups, parameterized
by costs. It generalizes the `wire`s of a budget.

We extend from constant costs to variable costs (profiles indexed by frequency)
by *all* interval outer bounds. The useful regularity condition on a layer is
upper semicontinuity in constant costs: membership at a given cost can be
tested after enlarging the cost by ε times a fixed nonnegative element,
uniformly as ε tends to zero. We call such a layer closed.

For products at Lipschitz profiles see `Convolution`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R : Type} [CommRing R]

/-- Spectral subgroups indexed monotonically by a cost parameter. -/
structure Layer (A : Spectrum R) (U : Type) [Preorder U] where
  level : Band → U → AddSubgroup R
  le_part (I : Band) (p : U) : level I p ≤ A.part I
  mono {I J : Band} {p q : U} : I ≤ J → p ≤ q → level I p ≤ level J q
  slice_mem {I : Band} {p : U} {x : R} (J : Band) :
    x ∈ level I p → A.slice J x ∈ level J p

variable {A : Spectrum R} {U : Type}

namespace Layer

section

variable [Preorder U] (L : Layer A U)
variable {I J : Band} {d e : U} {p q : ℝ → U} {x : R}

theorem level_bot (h : I.lo = I.hi) (d : U) : L.level I d = ⊥ :=
  le_bot_iff.mp ((L.le_part I d).trans (A.part_bot h).le)

theorem disjoint (h : I.hi ≤ J.lo) (d e : U) : Disjoint (L.level I d) (L.level J e) :=
  (A.disjoint_part h).mono (L.le_part I d) (L.le_part J e)

theorem split {H : Band} (h : I.Split J H) (d : U) :
    L.level I d = L.level J d ⊔ L.level H d := by
  refine le_antisymm ?_ (sup_le (L.mono h.left le_rfl) (L.mono h.right le_rfl))
  intro x hx
  rw [← A.mem_part.mp (L.le_part _ _ hx), A.slice_split h]
  exact AddSubgroup.add_mem_sup (L.slice_mem _ hx) (L.slice_mem _ hx)

theorem slice_mem' (J : Band) (hx : x ∈ L.level I d) :
    A.slice J x ∈ L.level I d := by
  rcases A.slice_shrink (L.le_part _ _ hx) J with h|⟨K, hK, -, h⟩
  · rw [h]; exact AddSubgroup.zero_mem _
  rw [h]
  exact L.mono hK le_rfl (L.slice_mem _ hx)

theorem cut_mem (a : ℝ) (hx : x ∈ L.level I d) :
    A.cut a x ∈ L.level I d := by
  rcases le_or_gt a 0 with ha|ha
  · rw [A.cut_nonpos ha]; exact AddSubgroup.zero_mem _
  rw [← A.slice_upto a ha]
  exact L.slice_mem' _ hx

/-- Variable levels by outer interval tests. -/
def family (I : Band) (p : ℝ → U) : AddSubgroup R where
  carrier := {x | x ∈ A.part I ∧
    ∀ J ≤ I, ∀ d, (∀ r ∈ J.range, p r ≤ d) → A.slice J x ∈ L.level J d}
  zero_mem' := ⟨(A.part I).zero_mem, fun J _ d _ => by rw [map_zero]; exact (L.level J d).zero_mem⟩
  add_mem' := fun hx hy => ⟨(A.part I).add_mem hx.1 hy.1, fun J h d hd => by
    rw [map_add]
    exact (L.level J d).add_mem (hx.2 J h d hd) (hy.2 J h d hd)⟩
  neg_mem' := fun hx => ⟨(A.part I).neg_mem hx.1, fun J h d hd => by
    rw [map_neg]
    exact (L.level J d).neg_mem (hx.2 J h d hd)⟩

theorem mem_family : x ∈ L.family I p ↔ x ∈ A.part I ∧
    ∀ J ≤ I, ∀ d, (∀ r ∈ J.range, p r ≤ d) → A.slice J x ∈ L.level J d :=
  Iff.rfl

theorem family_le_part (I : Band) (p : ℝ → U) : L.family I p ≤ A.part I :=
  fun _ hx => hx.1

/-- Testing a slice only requires the bound on the overlap. -/
theorem test (hx : x ∈ L.family I p) (h : ∀ r ∈ I.range, r ∈ J.range → p r ≤ d) :
    A.slice J x ∈ L.level J d := by
  rcases A.slice_shrink hx.1 J with hx'|⟨K, hK, hK', heq⟩
  · rw [hx']; exact AddSubgroup.zero_mem _
  rw [heq]
  exact L.mono hK' le_rfl
    (hx.2 K hK d (fun r hr => h r (Band.range_mono hK hr) (Band.range_mono hK' hr)))

theorem family_mono (h : I ≤ J) (hp : ∀ r ∈ I.range, p r ≤ q r) :
    L.family I p ≤ L.family J q :=
  fun _ hx => ⟨A.part_mono h hx.1, fun _ _ _ hd =>
    L.test hx (fun r hr hr' => (hp r hr).trans (hd r hr'))⟩

theorem family_congr (hp : ∀ r ∈ I.range, p r = q r) : L.family I p = L.family I q :=
  le_antisymm (L.family_mono le_rfl fun r hr => (hp r hr).le)
    (L.family_mono le_rfl fun r hr => (hp r hr).ge)

theorem slice_mem_family_of_le (hx : x ∈ L.family I p)
    (hp : ∀ r ∈ I.range, r ∈ J.range → p r ≤ q r) :
    A.slice J x ∈ L.family J q := by
  refine ⟨A.slice_mem_part J x, fun K hK d hd => ?_⟩
  rw [A.slice_slice_left hK]
  exact L.test hx (fun r hr hr' => (hp r hr (Band.range_mono hK hr')).trans (hd r hr'))

theorem slice_mem_family (J : Band) (hx : x ∈ L.family I p) : A.slice J x ∈ L.family J p :=
  L.slice_mem_family_of_le hx (fun _ _ _ => le_rfl)

def variableLayer : Layer A (ℝ → U) where
  level := L.family
  le_part := L.family_le_part
  mono h hp := L.family_mono h (fun r _ => hp r)
  slice_mem := L.slice_mem_family

theorem family_split {H : Band} (h : I.Split J H) (p : ℝ → U) :
    L.family I p = L.family J p ⊔ L.family H p :=
  L.variableLayer.split h p

theorem cut_mem_family (a : ℝ) (hx : x ∈ L.family I p) : A.cut a x ∈ L.family I p :=
  L.variableLayer.cut_mem a hx

theorem family_le_level (hp : ∀ r ∈ I.range, p r ≤ d) : L.family I p ≤ L.level I d := by
  intro x hx
  rw [← A.mem_part.mp hx.1]
  exact hx.2 I le_rfl d hp

theorem level_le_family (hp : ∀ r ∈ I.range, d ≤ p r) : L.level I d ≤ L.family I p :=
  fun _ hx => ⟨L.le_part _ _ hx, fun J hJ _ he =>
    L.mono le_rfl ((hp _ (Band.range_mono hJ J.lo_mem)).trans (he _ J.lo_mem)) (L.slice_mem J hx)⟩

theorem family_const (I : Band) (d : U) : L.family I (fun _ => d) = L.level I d :=
  le_antisymm (L.family_le_level fun _ _ => le_rfl) (L.level_le_family fun _ _ => le_rfl)

end

section

variable [AddCommGroup U] [PartialOrder U] [Module ℝ U] (L : Layer A U)

/-- An affine profile. Argument order: slope, intercept. -/
abbrev ribbon (I : Band) (s d : U) : AddSubgroup R :=
  L.family I (fun r => r • s + d)

/-- Upper semicontinuity under outer perturbations of costs along any fixed ray. -/
def Closed : Prop :=
  ∀ ⦃I : Band⦄ ⦃d e : U⦄ ⦃x : R⦄, 0 ≤ e →
    (∀ ε : ℝ, 0 < ε → x ∈ L.level I (d + ε • e)) → x ∈ L.level I d

theorem Closed.family [IsOrderedAddMonoid U] {L : Layer A U} (h : L.Closed)
    {I : Band} {p : ℝ → U} {e : U} {x : R} (he : 0 ≤ e)
    (hx : ∀ ε : ℝ, 0 < ε → x ∈ L.family I (fun r => p r + ε • e)) :
    x ∈ L.family I p :=
  ⟨(hx 1 one_pos).1, fun J hJ _ hd =>
    h he (fun ε hε => (hx ε hε).2 J hJ _ (fun r hr => add_le_add_left (hd r hr) _))⟩

end

end Layer

namespace Budget

variable [AddCommGroup U] [Lattice U] (B : Budget R U)

/-- A budget as layer. -/
def layer : Layer B.toSpectrum U where
  level := B.wire
  le_part := B.wire_le_part
  mono := B.wire_mono
  slice_mem J hx := B.slice_mem_wire J hx.2

abbrev family (I : Band) (p : ℝ → U) : AddSubgroup R := B.layer.family I p

theorem mem_family {x : R} {I : Band} {p : ℝ → U} :
    x ∈ B.family I p ↔ x ∈ B.part I ∧
      ∀ J ≤ I, ∀ d, (∀ r ∈ J.range, p r ≤ d) → B.slice J x ∈ B.box d :=
  ⟨fun h => ⟨h.1, fun _ hJ _ hd => (h.2 _ hJ _ hd).2⟩,
   fun h => ⟨h.1, fun _ hJ _ hd => ⟨B.slice_mem_part _ _, h.2 _ hJ _ hd⟩⟩⟩

theorem family_const (I : Band) (d : U) : B.family I (fun _ => d) = B.wire I d :=
  B.layer.family_const I d

variable [Module ℝ U]

abbrev ribbon (I : Band) (s d : U) : AddSubgroup R := B.layer.ribbon I s d

/-- Upper semicontinuity (on bounded spectral parts). -/
abbrev Closed : Prop := B.layer.Closed

end Budget

end OAI.NumberTheory.Langlands.BlochKato.TP
