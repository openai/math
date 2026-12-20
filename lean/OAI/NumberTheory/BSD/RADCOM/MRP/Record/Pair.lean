module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Test
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Length
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Pair rectangles

A basic locality criterion is `Good.le_pairRect`: to check containment
in a pair rectangle, within the site host, it suffices to check each
matched pair cylinder separately.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}

namespace Sheet.Weave

variable (V : C.Weave (J × Bool))

theorem pairSites_eq [DecidableEq J] (i j : J) :
    pairSites i j = {(i, false)} ∪ {(j, true)} := by
  ext
  simp [pairSites]

theorem disjoint_pair (i j : J) :
    Disjoint ({(i, false)} : Finset _) {(j, true)} := by simp

theorem pairwise_pairs (π : Equiv.Perm J) :
    Pairwise (fun i i' => Disjoint (pairSites i (π i)) (pairSites i' (π i'))) := by
  intro i i' h
  simp [pairSites]
  exact Ne.symm h

theorem paired_obj [DecidableEq J] (π : Equiv.Perm J) (s) :
    (V.paired π).obj s = V.obj (s.biUnion fun i => pairSites i (π i)) :=
  group_obj ..

@[wt] theorem paired_obj_singleton (π : Equiv.Perm J) (i) :
    (V.paired π).obj {i} = V.obj (pairSites i (π i)) :=
  group_obj_singleton ..

section
variable [Fintype J]

theorem pairs_univ [DecidableEq J] (π : Equiv.Perm J) :
    (univ.biUnion fun i => pairSites i (π i)) = univ := by
  ext ⟨j, b⟩
  cases b
  · simp [pairSites]
  · obtain ⟨i,rfl⟩ := π.surjective j
    simp [pairSites]

@[wt] theorem paired_obj_univ (π : Equiv.Perm J) :
    (V.paired π).obj univ = V.obj univ := by
  rw [paired_obj, pairs_univ]

theorem pairs_rest [DecidableEq J] (π : Equiv.Perm J) (i : J) :
    (({i}ᶜ : Finset _).biUnion fun j => pairSites j (π j)) =
      (pairSites i (π i))ᶜ := by
  ext s
  rw [mem_compl, mem_biUnion]
  constructor
  · rintro ⟨j,hj,hs⟩
    exact disjoint_left.mp (pairwise_pairs π (by simpa using hj : j ≠ i)) hs
  · intro h
    have h' := mem_univ s
    rw [← pairs_univ π, mem_biUnion] at h'
    obtain ⟨j,-,hs⟩ := h'
    refine ⟨j,?_,hs⟩
    rw [mem_compl, mem_singleton]
    rintro rfl
    exact h hs

theorem paired_obj_rest [DecidableEq J] (π : Equiv.Perm J) (i) :
    (V.paired π).obj {i}ᶜ = V.obj (pairSites i (π i))ᶜ := by
  rw [paired_obj, pairs_rest]

theorem paired_mul_rest [DecidableEq J] (π : Equiv.Perm J) (i) :
    (V.paired π).mul {i} {i}ᶜ =
      V.mul (pairSites i (π i)) (pairSites i (π i))ᶜ := by
  rw [paired, group_mul, singleton_biUnion, pairs_rest]

end

def pairCuts (π : Equiv.Perm J) (U : J → C.Cut) (i : J) : C.Cut :=
  (V.pairMul i (π i)).map (U i)

variable [C.Tensor]

theorem pairRect_eq [C.Rectangle] [Fintype J] (π : Equiv.Perm J) (U : J → C.Cut) :
    V.pairRect π U = (V.paired π).rect (V.pairCuts π U) univ := rfl

namespace Good
open Arr

variable {V} (h : V.Good)
include h

@[wt] theorem paired (π : Equiv.Perm J) : (V.paired π).Good :=
  h.group (pairwise_pairs π)

theorem pairMul_on (i j) :
    V.pairMul i j :ₒ V.pack.obj i j ⟶ V.obj (pairSites i j) := by
  rw [pairSites_eq]
  exact h.mul_on _ _

theorem pairMul_on_paired (π : Equiv.Perm J) (i) :
    V.pairMul i (π i) :ₒ V.pack.obj i (π i) ⟶ (V.paired π).obj {i} := by
  rw [paired_obj_singleton]
  exact h.pairMul_on ..

@[wt] theorem src_pairMul (i j) : (V.pairMul i j).src = V.pack.obj i j :=
  (h.pairMul_on i j).src

@[wt] theorem tgt_pairMul (i j) : (V.pairMul i j).tgt = V.obj (pairSites i j) :=
  (h.pairMul_on i j).tgt

@[wt] theorem pairMul_iso (i j) : (V.pairMul i j).Iso :=
  h.mul_iso (disjoint_pair i j)

@[wt] theorem pairCuts_le (π : Equiv.Perm J) (U : J → C.Cut) (i) :
    V.pairCuts π U i ≤ ((V.paired π).obj {i}).full := by
  rw [pairCuts, ← (h.pairMul_on_paired π i).tgt]
  exact map_le_full ..

theorem pairCuts_of_full {π : Equiv.Perm J} {U : J → C.Cut} {i}
    (e : U i = V.pack.full i (π i)) :
    V.pairCuts π U i = ((V.paired π).obj {i}).full := by
  rw [pairCuts, e, MRP.Pack.full, ← h.src_pairMul, ← (h.pairMul_on_paired π i).tgt]
  exact (h.pairMul_iso ..).epi.im

variable [C.Rectangle] [Fintype J] {π : Equiv.Perm J} {U W : J → C.Cut}

@[wt] theorem pairRect_le (π : Equiv.Perm J) (U : J → C.Cut) :
    V.pairRect π U ≤ (V.obj univ).full := by
  rw [pairRect_eq, ← paired_obj_univ V π]
  exact (h.paired π).rect_le_full ..

theorem pairRect_mono (hu : U ≤ W) :
    V.pairRect π U ≤ V.pairRect π W :=
  (h.paired π).rect_mono (fun i _ => map_mono _ (hu i)) (fun i _ => h.pairCuts_le π W i)

theorem pairRect_of_full (he : ∀ i, U i = V.pack.full i (π i)) :
    V.pairRect π U = (V.obj univ).full := by
  rw [pairRect_eq, ← paired_obj_univ V π]
  exact (h.paired π).rect_full_of fun i _ => h.pairCuts_of_full (he i)

theorem pairRect_inf [C.PureRects] (π : Equiv.Perm J) (U W) :
    V.pairRect π (U ⊓ W) = V.pairRect π U ⊓ V.pairRect π W := by
  rw [pairRect_eq, pairRect_eq, pairRect_eq, ← (h.paired π).rect_inf
    (fun i _ => h.pairCuts_le π U i) (fun i _ => h.pairCuts_le π W i)]
  apply (h.paired π).rect_congr (fun i _ => h.pairCuts_le ..)
  intro i _
  exact (h.pairMul_iso ..).mono.map_inf ..

theorem pairRect_rest [DecidableEq J] (π : Equiv.Perm J) (U : J → C.Cut) (i : J) :
    V.pairRect π U = (V.mul (pairSites i (π i)) (pairSites i (π i))ᶜ).map
      (V.pairCuts π U i * (V.paired π).rect (V.pairCuts π U) {i}ᶜ) := by
  rw [pairRect_eq, ← union_compl ({i} : Finset _),
      ((h.paired π).isRect _).mul disjoint_compl_right, paired_mul_rest,
      (h.paired π).rect_singleton _ (h.pairCuts_le ..)]

theorem pairRect_single (i : J)
    (hu : ∀ j, j ≠ i → U j = V.pack.full j (π j)) :
    V.pairRect π U = V.pairCyl i (π i) (U i) := by
  rw [h.pairRect_rest π U i, (h.paired π).rect_full_of _, paired_obj_rest]
  · rfl
  · exact fun j hj => h.pairCuts_of_full (hu j (by simpa using hj))

theorem pairRect_le_pairCyl (π : Equiv.Perm J) (U : J → C.Cut) (i : J) :
    V.pairRect π U ≤ V.pairCyl i (π i) (U i) := by
  rw [h.pairRect_rest π U i, pairCyl, ← paired_obj_rest]
  exact map_mono _ (mul_le_mul' le_rfl ((h.paired π).rect_le_full ..))

theorem le_pairRect [C.PureRects] {X} :
    X ≤ V.pairRect π U ↔
      X ≤ (V.obj univ).full ∧ ∀ i, X ≤ V.pairCyl i (π i) (U i) := by
  refine ⟨fun g => ⟨g.trans (h.pairRect_le ..), fun _ => g.trans (h.pairRect_le_pairCyl ..)⟩, ?_⟩
  rintro ⟨g, e⟩
  let u (s : Finset J) (j) := if j ∈ s then U j else V.pack.full j (π j)
  suffices ∀ s, X ≤ V.pairRect π (u s) by simpa [u] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [h.pairRect_of_full (by simp [u])]
    exact g
  | @insert i s _ ih =>
    have a : X ≤ V.pairRect π (u {i}) := by
      rw [h.pairRect_single i (by intro j hj; simp [u,hj])]
      simpa [u] using e i
    refine (le_inf ih a).trans ?_
    rw [← h.pairRect_inf]
    apply h.pairRect_mono
    intro j
    by_cases he : j = i
    · exact inf_le_right.trans (by simp [u,he])
    · exact inf_le_left.trans (by simp [u,he])

theorem pairRect_bot_of {i} (hi : U i = ⊥) : V.pairRect π U = ⊥ :=
  le_bot_iff.mp ((h.pairRect_le_pairCyl π U i).trans (by simp [pairCyl,hi]))

theorem pairRect_local (π : Equiv.Perm J) {L : J × Bool → C.Cut}
    (hl : ∀ s, L s ≤ (V.obj {s}).full) :
    V.pairRect π (fun i => L (i,false) * L (π i,true)) = V.rect L univ := by
  rw [pairRect_eq, ← pairs_univ π]
  symm
  apply ((h.isRect L).group (pairwise_pairs π)).eq_rect (h.paired π)
  intro i _
  rw [singleton_biUnion, pairSites_eq, (h.isRect L).mul (disjoint_pair ..),
    h.rect_singleton _ (hl _), h.rect_singleton _ (hl _)]
  rfl

variable [C.Length] [C.ProductLength]

theorem len_pairRect (hu : ∀ i, U i ≤ V.pack.full i (π i)) :
    len (V.pairRect π U) = ∏ i, len (U i) := by
  rw [pairRect_eq, (h.paired π).len_rect fun i _ => h.pairCuts_le π U i]
  refine prod_congr rfl fun i _ => (h.pairMul_iso ..).mono.len_map ?_
  rw [h.src_pairMul]
  exact hu i

theorem rk_total (π : Equiv.Perm J) :
    (V.obj univ).rk = ∏ i, (V.pack.obj i (π i)).rk := by
  rw [← paired_obj_univ V π, (h.paired π).rk_obj]
  refine prod_congr rfl fun i _ => ?_
  rw [← (h.pairMul_on_paired π i).tgt, ← (h.pairMul_iso ..).rk_eq, h.src_pairMul]

theorem rk_total_pos (hv : V.pack.Live) : 0 < (V.obj univ).rk := by
  rw [h.rk_obj]
  apply prod_pos
  rintro ⟨i,b⟩ -
  cases b
  · exact hv.l i
  · exact hv.r i

end Good
end Sheet.Weave
end OAI.NumberTheory.BSD.RADCOM
