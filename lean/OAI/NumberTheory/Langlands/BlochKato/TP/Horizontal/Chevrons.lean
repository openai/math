module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Room
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI

/-!
# Pin arithmetic on an edge

Horizontal comparison core, TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio DC Function


lemma monic_add {R D : Type} [Ring R]
    [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
    {F : Fabric R D} {E} {a b}
    (h : F.Monic E a) (k : F.Monic E b) : F.Monic E (a+b) where
  nonneg := add_nonneg h.nonneg k.nonneg
  inj d := by
    have t : d - (a+b) ≤ d - a := sub_le_sub le_rfl (le_add_of_nonneg_right k.nonneg)
    intro x y e
    apply k.inj_of t (le_of_eq (by abel))
    apply h.inj d
    rw [F.up_up,F.up_up]
    exact e

open Fabric Scale Filter
open scoped Studio.RowGrowth

variable {I : ℕ → Type}
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {p : Panel K} {e : HS I K}
  {R : Type} [Ring R] {F : Fabric R (HD I K)}
  {x y : ℕ} {S : Finset (Place ℚ)}

lemma eventually_pico [∀ n, Nonempty (I n)] (x : HB I) : ∀ᶠ y in atTop, x ≪ₚ y := by
  have h : |x| ≪ₚ HB.natScale * |x| := by
    simpa using HB.one_pico_natScale.mul_right (abs_nonneg x)
  filter_upwards [eventually_ge_atTop _] with y hy
  exact (h.mono_left (le_abs_self x)).mono_right hy

variable {v w : Place ℚ} {A B : HB I}

lemma waive_pun (u : p.Use F) (ha : 0 ≤ A) (hb : 0 ≤ B) (hne : v ≠ w) :
    F.Waive {pun x v A} (pun x w B) := by
  classical
  apply (u.loom.covered _ _).waive
  simpa [HP.stamp] using HP.tag_inf_stamp (K:=K) (fun _ _ => w) {v}
    (Filter.Eventually.of_forall fun _ _ => by simpa using hne.symm) hb ha

lemma monic_badge (u : p.Use F) (hxy : x ≠ y)
    (he : e.Familiar p.P) (z) (h : 0 ≤ A) :
    F.Monic {seam x y e} (badge S z A) :=
  u.monic (.mark_seam hxy (HP.stamp_nonneg S h) he.nonneg he.short)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma guarded_fee {L M : HB I} (hn : 0 ≤ M) (ha : L + M ≤ A)
    (hb : 0 ≤ B)
    (spray : F.Guard (insert (badge S y B) {seam x y e}) (badge S x L)) :
    F.Guard (insert (badge S y B + badge S x M) {seam x y e}) (badge S x A) := by
  refine guard_mono (guard_add_same (badge_nonneg hb) (badge_nonneg hn) spray) ?_
  rw [← badge_add]
  exact badge_mono ha


lemma Branch.waive (U : p.Use F)
    {aux : Place ℚ → Place ℚ} (hne : v ≠ aux v)
    {D u} (l : Branch aux x y A B D v u)
    (ha : 1 ≤ A) (hb : 1 ≤ B)
    {E} (s : F.Guard (insert (pun x v A) E) (pun y v B)) (r) :
    F.Waive (insert (pun x v A) E) ((u+r)-(D+r)) := by
  obtain ⟨i,j,h,k,rfl⟩ := l
  have i0 := (sub_nonneg.mpr ha).trans h
  have j0 := (sub_nonneg.mpr hb).trans k
  have xw := waive_pun (x:=x) U (zero_le_one.trans ha) i0 hne
  have yw := waive_pun (x:=y) U (zero_le_one.trans hb) j0 hne
  rw [show D + pun x (aux v) i + pun y (aux v) j + r - (D+r) =
      pun x (aux v) i + pun y (aux v) j by abel]
  exact (xw.cut (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))).add
    ((yw.cut (Set.singleton_subset_iff.mpr (Set.mem_insert _ E))).restrict (guard_cover s))

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
