module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Rat.Encodable

/-!
# Closure and compact submodules

On any `X`, we have closure `sat` for the cost-zero preorder.
On modules, `close` closes submodules. On Stone modules,
the closure of a finite-length submodule is compact! And is thus
the least compact predicate containing the submodule.

## Use

For compact submodules of a Stone module `X`, use ordinary
`A : Submodule E.R X` with `E.Compact (A : Set X)`.
Meets and finite joins are ordinary meets and joins.
To take arbitrary joins on finite-length X, take `E.close`
of ordinary join. Length is a continuous valuation there.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open Set

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

section

variable (E : Point) {X Y : Type} [MulAction E.M X] [MulAction E.M Y]
variable {A B : Set X}

theorem cost_inter (S T : Set E.M) : E.cost (S ∩ T) ≤ E.cost S + E.cost T :=
  (E.valid.trans S T).trans
    (add_le_add le_rfl (iSup₂_le fun p _ => E.valid.residual p T))

/-- Set of elements for which imposing `A` costs zero. -/
def sat (A : Set X) : Set X :=
  {x | E.cost {m | m • x ∈ A} = 0}

theorem subset_sat_iff : A ⊆ E.sat B ↔ E.h A B = 0 := by
  constructor
  · exact fun h => le_antisymm (E.h_le.mpr fun _ ha => le_of_eq (h ha)) bot_le
  · exact fun h _ ha => le_antisymm ((E.le_h ha B).trans h.le) bot_le

theorem sat_mono (h : A ⊆ B) : E.sat A ⊆ E.sat B :=
  fun _ hx => le_antisymm (le_trans (E.valid.anti fun _ hm => h hm) (le_of_eq hx)) bot_le

theorem stable_sat (A : Set X) : E.Stable (E.sat A) := by
  intro m x hx
  change E.cost {p | p • m • x ∈ A} = 0
  apply le_antisymm _ bot_le
  rw [show {p : E.M | p • m • x ∈ A} = {p | p * m ∈ {r : E.M | r • x ∈ A}} by simp [mul_smul]]
  exact le_trans (E.valid.residual m _) (le_of_eq hx)

theorem sat_inter (A B : Set X) : E.sat (A ∩ B) = E.sat A ∩ E.sat B := by
  apply Subset.antisymm (subset_inter (E.sat_mono inter_subset_left)
    (E.sat_mono inter_subset_right))
  intro x hx
  exact le_antisymm ((E.cost_inter _ _).trans
    ((add_le_add (le_of_eq hx.1) (le_of_eq hx.2)).trans (zero_add _).le)) bot_le

variable {E}

theorem Stable.subset_sat (ha : E.Stable A) : A ⊆ E.sat A :=
  E.subset_sat_iff.mpr ha.h_self

theorem Stable.h_sat_left (ha : E.Stable A) (B : Set X) :
    E.h (E.sat A) B = E.h A B := by
  apply le_antisymm _ (E.h_mono ha.subset_sat Subset.rfl)
  simpa [E.subset_sat_iff.mp (Subset.rfl (s := E.sat A))] using
    (E.stable_sat A).h_triangle A B

theorem Stable.h_sat (ha : E.Stable A) (hb : E.Stable B) :
    E.h A (E.sat B) = E.h A B := by
  apply le_antisymm (E.h_mono Subset.rfl hb.subset_sat)
  simpa [E.subset_sat_iff.mp (Subset.rfl (s := E.sat B))] using ha.h_triangle (E.sat B) B

theorem Equivar.sat_preimage {f : X → Y} (hf : E.Equivar f) (A : Set Y) :
    E.sat (f ⁻¹' A) = f ⁻¹' E.sat A := by
  ext
  simp only [sat, mem_ofPred_eq, mem_preimage, hf _ _]

theorem Stone.sat_eq (x : E.Stone X) (ha : E.Compact A) : E.sat A = A :=
  Subset.antisymm (x.reflect ha (E.subset_sat_iff.mp Subset.rfl)) ha.stable.subset_sat

variable (E)

theorem sat_prod (A : Set X) (B : Set Y) :
    E.sat (A ×ˢ B) = E.sat A ×ˢ E.sat B := by
  change E.sat (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B) = _
  rw [E.sat_inter, equivar_fst.sat_preimage, equivar_snd.sat_preimage]
  rfl

@[simp] theorem sat_sat (A : Set X) : E.sat (E.sat A) = E.sat A := by
  apply Subset.antisymm (E.subset_sat_iff.mpr _) (E.stable_sat A).subset_sat
  rw [(E.stable_sat A).h_sat_left]
  exact E.subset_sat_iff.mp Subset.rfl

end

variable (E : Point) {X Y : Type}
variable [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
variable {A B : Submodule E.R X}

theorem compact_zero : E.Compact ({0} : Set X) :=
  compact_singleton fun m => smul_zero m

/-- Closure of a submodule for the cost-zero preorder. -/
def close (A : Submodule E.R X) : Submodule E.R X :=
  (E.stable_sat A).submodule ((E.stable_submodule A).subset_sat A.zero_mem) (by
    intro x hx y hy
    have h := E.sat_mono (show (A : Set X) ×ˢ A ⊆ (fun p => p.1 - p.2) ⁻¹' A
      from fun _ hp => A.sub_mem hp.1 hp.2)
    rw [E.sat_prod, equivar_sub.sat_preimage] at h
    exact @h (x, y) ⟨hx, hy⟩)

theorem coe_close (A : Submodule E.R X) : (E.close A : Set X) = E.sat A := rfl

theorem le_close (A : Submodule E.R X) : A ≤ E.close A :=
  (E.stable_submodule A).subset_sat

theorem close_mono (h : A ≤ B) : E.close A ≤ E.close B :=
  E.sat_mono h

@[simp] theorem close_close (A : Submodule E.R X) : E.close (E.close A) = E.close A :=
  SetLike.coe_injective (E.sat_sat (A : Set X))

theorem le_close_iff : A ≤ E.close B ↔ E.h (A : Set X) B = 0 :=
  E.subset_sat_iff

theorem length_close (A : Submodule E.R X) : E.length (E.close A) = E.length A := by
  rw [E.length_submodule, E.length_submodule, E.coe_close, (E.stable_submodule A).h_sat_left]

theorem close_inf (A B : Submodule E.R X) :
    E.close (A ⊓ B) = E.close A ⊓ E.close B :=
  SetLike.coe_injective (E.sat_inter (A : Set X) B)

theorem close_comap (A : Submodule E.R Y) (f : X →ₗ[E.R] Y) :
    E.close (A.comap f) = (E.close A).comap f :=
  SetLike.coe_injective ((E.equivar_linearMap f).sat_preimage A)

/-- Select countably many witnesses to a supremum. -/
theorem countable_iSup {ι : Type} [Nonempty ι] (f : ι → ℝ≥0∞) :
    ∃ g : ℚ → ι, (⨆ q, f (g q)) = ⨆ i, f i := by
  have h (q : ℚ) :
      ∃ i, (Real.toNNReal q : ℝ≥0∞) < (⨆ i, f i) → (Real.toNNReal q : ℝ≥0∞) < f i := by
    by_cases hq : (Real.toNNReal q : ℝ≥0∞) < (⨆ i, f i)
    · obtain ⟨i, hi⟩ := lt_iSup_iff.mp hq
      exact ⟨i, fun _ => hi⟩
    · exact ⟨Classical.ofNonempty, fun h => (hq h).elim⟩
  choose g hg using h
  refine ⟨g, le_antisymm (iSup_le fun q => le_iSup f _) (le_of_not_gt fun hn => ?_)⟩
  obtain ⟨q, -, hq, hq'⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hn
  exact (hq.trans (hg q hq')).not_ge (le_iSup (fun q => f (g q)) q)

/-- A finite-length submodule can be approximated in cost
by a countable family of orbits inside it. -/
theorem approx_orbit (hfin : E.length A ≠ ⊤) :
    ∃ g : ℚ → A, (⨅ q, E.h (A : Set X) (MulAction.orbit E.M (g q : X))) = 0 := by
  obtain ⟨g, hg⟩ := countable_iSup (fun a : A => E.h (MulAction.orbit E.M (a : X)) {0})
  have he : (⨆ q, E.h (MulAction.orbit E.M (g q : X)) {0}) = E.length A := by
    rw [hg, E.length_submodule]
    simp only [E.h_orbit, iSup_subtype]
    rfl
  refine ⟨g, le_antisymm ((ENNReal.add_le_add_iff_right hfin).mp ?_) bot_le⟩
  rw [zero_add]
  conv_lhs => rw [← he, ENNReal.add_iSup]
  refine iSup_le fun q => le_trans (add_le_add (iInf_le _ q) le_rfl) ?_
  exact (E.h_add_h A (stable_orbit _) ⟨_, MulAction.mem_orbit_self (g q : X)⟩
    ((E.stable_submodule A).orbit_subset (g q).property)).le

variable {E}

theorem Compact.map (ha : E.Compact (A : Set X)) (f : X →ₗ[E.R] Y) :
    E.Compact (A.map f : Set Y) := ha.image (E.equivar_linearMap f)

namespace Stone

variable (x : E.Stone X)
include x

theorem close_eq (ha : E.Compact (A : Set X)) : E.close A = A :=
  SetLike.coe_injective (x.sat_eq ha)

theorem close_min (hb : E.Compact (B : Set X)) (hab : A ≤ B) :
    E.close A ≤ B := (E.close_mono hab).trans (x.close_eq hb).le

theorem subsingleton_of_length_eq_zero (h : E.length X = 0) : Subsingleton X := by
  have hs := x.reflect (E.compact_zero (X := X)) h
  exact ⟨fun a b => (show a = 0 from hs trivial).trans (show b = 0 from hs trivial).symm⟩

theorem eq_of_length_le (ha : E.Compact (A : Set X)) (hfin : E.length A ≠ ⊤)
    (hab : A ≤ B) (hl : E.length B ≤ E.length A) : A = B := by
  apply le_antisymm hab
  apply x.reflect ha
  refine le_antisymm ((ENNReal.add_le_add_iff_right hfin).mp ?_) bot_le
  rwa [E.h_add_length hab, zero_add]

theorem submodule (ha : E.Compact (A : Set X)) : E.Stone A := x.subtype ha

theorem comap (y : E.Stone Y) {B : Submodule E.R Y} (hb : E.Compact (B : Set Y))
    (f : X →ₗ[E.R] Y) :
    E.Compact (B.comap f : Set X) :=
  x.preimage (f := f) y (E.equivar_linearMap f) hb

theorem ker (y : E.Stone Y) (f : X →ₗ[E.R] Y) :
    E.Compact (f.ker : Set X) :=
  x.preimage (f := f) y (E.equivar_linearMap f) E.compact_zero

theorem linear_range (f : X →ₗ[E.R] Y) :
    E.Compact (f.range : Set Y) :=
  x.range (E.equivar_linearMap f)

theorem sup (ha : E.Compact (A : Set X)) (hb : E.Compact (B : Set X)) :
    E.Compact ((A ⊔ B : Submodule E.R X) : Set X) := by
  rw [Submodule.sup_eq_range]
  exact ((x.submodule ha).prod (x.submodule hb)).linear_range _

theorem iInf {ι : Sort*} {A : ι → Submodule E.R X}
    (ha : ∀ i, E.Compact (A i : Set X)) :
    E.Compact ((⨅ i, A i : Submodule E.R X) : Set X) := by
  rw [Submodule.coe_iInf]
  exact x.iInter ha

theorem of_ker (f : X →ₗ[E.R] Y) (hf : Function.Surjective f)
    (hk : E.Compact (f.ker : Set X)) : E.Stone Y := by
  apply x.quotient (E.equivar_linearMap f) hf
  have he : {p : X × X | f p.1 = f p.2} = (fun p => p.1 - p.2) ⁻¹' f.ker := by
    ext; simp [sub_eq_zero]
  rw [he]
  exact (x.prod x).preimage x equivar_sub hk

theorem module_quotient (ha : E.Compact (A : Set X)) :
    E.Stone (X ⧸ A) :=
  x.of_ker A.mkQ A.mkQ_surjective (by rwa [A.ker_mkQ])

/-- Finite-length submodule closure is compact. -/
theorem compact_close (hfin : E.length A ≠ ⊤) :
    E.Compact (E.close A : Set X) := by
  obtain ⟨g, hg⟩ := E.approx_orbit hfin
  let K q := MulAction.orbit E.M (g q : X)
  have hk q : E.Compact (K q) := compact_orbit _
  have hka q : K q ⊆ A := (E.stable_submodule A).orbit_subset (g q).property
  suffices (E.close A : Set X) = E.hull (⋃ q, K q) from this.symm ▸ x.compact_hull _
  rw [E.coe_close]
  apply Subset.antisymm
  · apply x.reflect (x.compact_hull _)
    rw [(E.stable_submodule A).h_sat_left]
    refine le_antisymm (le_trans (le_iInf fun q => ?_) hg.le) bot_le
    exact E.h_mono Subset.rfl ((subset_iUnion K q).trans (E.subset_hull _))
  · refine E.subset_sat_iff.mpr (le_antisymm (le_trans (le_iInf fun q => ?_) hg.le) bot_le)
    refine (E.h_mono Subset.rfl (hka q)).trans ?_
    rw [x.h_hull_iUnion hk (hk q)]
    exact iSup_le fun q' => E.h_mono (hka q') Subset.rfl

theorem hull_submodule (hfin : E.length A ≠ ⊤) :
    E.hull (A : Set X) = E.close A := by
  refine Subset.antisymm ((x.compact_close hfin).hull_min (E.le_close A)) ?_
  rw [E.coe_close]
  apply x.reflect (x.compact_hull _)
  rw [(E.stable_submodule A).h_sat_left]
  exact (E.stable_submodule A).h_subset (E.subset_hull _)

theorem map_close (y : E.Stone Y) (f : X →ₗ[E.R] Y) (hfin : E.length A ≠ ⊤) :
    (E.close A).map f = E.close (A.map f) := by
  apply SetLike.coe_injective
  change f '' (E.close A : Set X) = _
  rw [← x.hull_submodule hfin, x.image_hull y (E.equivar_linearMap f)]
  exact y.hull_submodule (ne_top_of_le_ne_top hfin (E.length_map_le A f))

theorem length_iInf {ι : Type} [Nonempty ι] (A : ι → Submodule E.R X)
    (hd : Directed (· ≥ ·) A) (ha : ∀ i, E.Compact (A i : Set X))
    (hab : ∀ i, A i ≤ B) (hfin : E.length B ≠ ⊤) :
    E.length ↥(⨅ i, A i) = ⨅ i, E.length (A i) := by
  apply le_antisymm (le_iInf fun i => E.length_mono (iInf_le A i))
  have hle : (⨅ i, A i) ≤ B :=
    (iInf_le A (Classical.ofNonempty : ι)).trans (hab _)
  have he := E.h_add_length hle
  rw [Submodule.coe_iInf, x.h_iInter (B := fun i => (A i : Set X)) hd ha] at he
  have hn : (⨆ i, E.h (B : Set X) (A i)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (le_self_add.trans he.le)
  apply (ENNReal.add_le_add_iff_left hn).mp
  rw [he, ENNReal.iSup_add]
  exact iSup_le fun i =>
    (add_le_add le_rfl (iInf_le _ i)).trans (E.h_add_length (hab i)).le

end Stone
end OAI.NumberTheory.Langlands.BlochKato.TP.Point
