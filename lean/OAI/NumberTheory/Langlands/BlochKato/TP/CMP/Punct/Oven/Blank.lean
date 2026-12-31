module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Steps
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Pockets
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.UltraStone

/-!
# Transfer to the permanent frame

We transfer the mer spaces along a sufficiently capacious completion.
Thus even possibly unbounded mer submodules are now solid, and
we can use compactness.

`fog A d` is the eventual kernel at place v: pass to arbitrarily
deep pins at each axis of A (except z, whose pin has permanent
width). We prove reflection inwards under two types of transition:
unit activation, and a controlled twist increase.

`Twig A i c`: c can be used as a leaf at i when the other
active axes are A. Includes the uniform control needed to
fork (gives containment of fog in the denominator) and to reflect
(when shifting a twist).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Filter Function
open scoped Topology Classical

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}

abbrev target := F.T.target
abbrev raw := F.T.Obj (fun _ => F.F.A)
abbrev batch (p : ℕ → Submodule F.E.R F.F.A) : Submodule F.target.R F.raw :=
  F.T.submodule p

theorem raw_full : F.T.Full (fun _ => F.F.A) :=
  F.T.full (Eventually.of_forall fun _ => F.big)

instance : Loc F.target F.raw := Loc.of_stone F.raw_full.stone

theorem batch_solid (p) : Solid (F.batch p) :=
  solid_iff.mpr (F.raw_full.compact (Point.Transfer.submoduleStable p))

theorem batch_mono {p q : ℕ → Submodule F.E.R F.F.A} (h : ∀ᶠ n in F.lateFilter, p n ≤ q n) :
    F.batch p ≤ F.batch q :=
  F.T.submodule_mono h

theorem batch_congr {p q : ℕ → Submodule F.E.R F.F.A} (h : ∀ᶠ n in F.lateFilter, p n = q n) :
    F.batch p = F.batch q :=
  le_antisymm (F.batch_mono (h.mono fun _ => Eq.le)) (F.batch_mono (h.mono fun _ => Eq.ge))

theorem batch_sup (p q) :
    F.batch p ⊔ F.batch q = F.batch (fun n => p n ⊔ q n) :=
  (F.T.submodule_sup p q).symm

theorem batch_inf (p q) :
    F.batch p ⊓ F.batch q = F.batch (fun n => p n ⊓ q n) :=
  (F.T.submodule_inf p q).symm

def sheet (A : Finset ℕ) (d : ℕ → Paint K) :=
  F.batch fun n => F.V A (d n)

def pierce (A : Finset ℕ) (d : ℕ → Paint K) (B) (a) :=
  F.batch fun n => F.pocket A (d n) B a

def fog (A : Finset ℕ) (d : ℕ → Paint K) := ⨅ a, F.pierce A d A a

abbrev Below (d e : ℕ → Paint K) := d ≤ᶠ[F.lateFilter] e

theorem sheet_mono (p : A ⊆ B) (h : F.Below d e) : F.sheet A d ≤ F.sheet B e :=
  F.batch_mono (h.mono fun _ => F.V_mono p)

theorem pierce_mono {A' B'} (p : A ⊆ A') (h : F.Below d e) (q : B ⊆ B') (ab : a ≤ b) :
    F.pierce A d B b ≤ F.pierce A' e B' a :=
  F.batch_mono (h.mono fun _ de => F.pocket_mono p de q ab)

theorem fog_mono (p : A ⊆ B) (h : F.Below d e) :
    F.fog A d ≤ F.fog B e :=
  iInf_mono fun _ => F.pierce_mono p h p le_rfl

theorem fog_le (a) : F.fog A d ≤ F.pierce A d A a := iInf_le _ _

theorem pierce_le : F.pierce A d B a ≤ F.sheet A d :=
  F.batch_mono (.of_forall fun _ => F.pocket_le)

theorem fog_sub : F.fog A d ≤ F.sheet A d :=
  (F.fog_le 0).trans F.pierce_le

abbrev Moves (A d B e) := Reflects (F.sheet A d) (F.fog A d) (F.sheet B e) (F.fog B e)

theorem moves_of (p : A ⊆ B) (h : F.Below d e)
    (hmove : ∀ a, ∃ b, ∀ᶠ n in F.lateFilter,
      F.V A (d n) ⊓ F.pocket B (e n) B b ≤ F.pocket A (d n) A a) :
    F.Moves A d B e where
  up := F.sheet_mono p h
  inker := F.fog_mono p h
  back := by
    apply le_iInf
    intro a
    obtain ⟨b,hb⟩ := hmove a
    refine (inf_le_inf le_rfl (F.fog_le b)).trans ?_
    rw [sheet,pierce,batch_inf]
    exact F.batch_mono hb

theorem moves_activate (hi : i ∉ A) (hi' : i ∈ F.I)
    (h : ∀ᶠ n in F.lateFilter, F.Ready A (d n))
    (hw : ∃ b, ∀ᶠ n in F.lateFilter, F.w (d n) i ≤ F.depth b i) :
    F.Moves A d (insert i A) d := by
  apply F.moves_of (Finset.subset_insert ..) (EventuallyLE.refl ..)
  obtain ⟨b,hw⟩ := hw
  intro a
  use max a b
  filter_upwards [h, hw] with n hn hwn
  have m : F.depth b i ≤ F.depth (max a b) i := by
    unfold depth
    split
    · exact le_rfl
    exact max_le_max (le_max_right ..) le_rfl
  exact (F.tight hn hi hi' (hwn.trans m)).trans
    (F.pocket_mono le_rfl le_rfl le_rfl (le_max_left ..))

/-- Nonnegative shifts with full-active reflection. -/
structure Advance (c : ℕ → Paint K) : Prop where
  axes : ∀ᶠ n in F.lateFilter, (c n).axes ⊆ F.I
  nn : F.Below 0 c
  moves {d : ℕ → Paint K} : (∀ᶠ n in F.lateFilter, F.Ready F.I (d n)) →
    F.Moves F.I d F.I (d+c)

theorem Advance.add {F : Oven K} (hc : F.Advance c) (he : F.Advance e) :
    F.Advance (c+e) where
  axes := (hc.axes.and he.axes).mono fun _ h => Twist.axes_add_subset h.1 h.2
  nn := (hc.nn.and he.nn).mono fun _ h => add_nonneg h.1 h.2
  moves h := by
    rw [← add_assoc]
    exact (hc.moves h).trans (he.moves ((h.and hc.axes).mono fun _ p => p.1.plus p.2))

theorem advance_away (h : ∀ᶠ n in F.lateFilter, F.Away F.I (c n)) :
    F.Advance c where
  axes := h.mono fun _ hn => hn.axes
  nn := h.mono fun _ hn => hn.nonneg
  moves _ := F.moves_of le_rfl
    (h.mono fun _ hn => le_add_of_nonneg_right hn.nonneg)
    (fun a => ⟨a, h.mono fun _ hn =>
      inf_le_right.trans (F.den_away hn).le⟩)

theorem advance_zero : F.Advance 0 := F.advance_away (.of_forall fun _ => .zero)

structure Twig (A : Finset ℕ) (i : ℕ) (c : ℕ → Paint K) : Prop where
  ne : i ≠ F.z
  test (a : ℝ) : ∃ g, ∀ᶠ n in F.lateFilter, F.Prong A i (c n) a g

namespace Twig

variable {F} (h : F.Twig A i c)
include h

theorem leaf : ∀ᶠ n in F.lateFilter, Leaf A i (c n) :=
  (h.test 0).choose_spec.mono fun _ => Prong.leaf

theorem fresh : i ∉ A :=
  let ⟨_,l⟩ := h.leaf.exists; l.1

theorem axes : ∀ᶠ n in F.lateFilter, (c n).axes ⊆ insert i A :=
  h.leaf.mono fun _ => Leaf.axes

theorem nn : F.Below 0 c := h.leaf.mono fun _ => Leaf.nonneg

theorem widen (p : A ⊆ B) (hi : i ∉ B) : F.Twig B i c where
  ne := h.ne
  test a := by
    obtain ⟨g,hg⟩ := h.test a
    refine ⟨g,hg.mono fun n hn => ⟨?_,hn.nn,F.larger_guard hn.guard ?_⟩⟩
    · obtain ⟨-,j,hj,e,f,u⟩ := hn.leaf
      exact ⟨hi,j,hj,e,f,u.trans (Finset.insert_subset_insert _ p)⟩
    · exact Set.insert_subset_insert (Set.image_mono (Finset.coe_subset.mpr p))

theorem advance_here (he : insert i A = F.I) : F.Advance c where
  axes := he ▸ h.axes
  nn := h.nn
  moves := by
    intro d hv
    rw [← he] at hv ⊢
    apply F.moves_of le_rfl (h.nn.mono fun _ hn => le_add_of_nonneg_right hn)
    intro a
    obtain ⟨g,hg⟩ := h.test a
    refine ⟨max a (F.depth a i + g), ?_⟩
    filter_upwards [hg,hv] with n hn hv
    refine hn.reflect hv (le_max_left ..) ?_
    simp only [depth, ite_eq_right h.ne]

    exact (le_max_right ..).trans (le_max_left ..)

theorem advance (p : insert i A ⊆ F.I) : F.Advance c := by
  have hz : A ⊆ F.I.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem hj h.fresh,p (Finset.mem_insert_of_mem hj)⟩
  exact (h.widen hz (Finset.notMem_erase _ _)).advance_here
    (Finset.insert_erase (p (Finset.mem_insert_self ..)))

end Twig

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
