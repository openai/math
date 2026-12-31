module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc.Mix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EqJet

/-!
# Finite Mc testing property

The diagonal fourth variations are measured on an auxiliary family of perturbations
(of raw input metrics, with the return measurements pulled back by vacuum retraction).
Their use is to get high partition rank. All the variants use just the mixed fourth
coefficient, not an exact description of any resonant response at nonzero parameter.

We need two measurements, one at linear order and one at quadratic order in the
center variable. The quadratic test includes approximate vanishing of the linear test;
both include approximate vanishing of a mark functional.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false

noncomputable section
open SmoothBranching

@[expose] public section

/-!
## Mixed derivative notation

For the Mc quartic variations. We work with true mixed derivatives of parameterized
families, either normed space valued or taking values in spaces specified by gauges.
The slots are indexed by labels (typically the four legs). We care about the squarefree
jets, so just use finite sets to request a coefficient.
-/

section

open scoped ContDiff Topology SmoothBranching.FastInstances

variable {α P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace Stabilization

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An enumeration; the choice doesn't matter at sufficient differentiability. -/
def indices (s : Finset α) : Fin s.card ≃ s :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

/-- Mixed derivative at `x`, testing along the list of directions indexed by `s`.
In particular there's no factorial, and at the empty set this yields the value. -/
def mixD (v : α → P) (f : P → F) (x : P) (s : Finset α) : F :=
  iteratedFDeriv ℝ s.card f x (fun i => v (indices s i))

/-- Taylor coefficient map; we use this normalization when summing over *all*
orderings of each partition. -/
def coefD (f : P → F) (x : P) (n : ℕ) : P [×n]→L[ℝ] F :=
  ((n.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ n f x

variable {X Y : Type*}

/-- Pointwise mixed derivative for a field-valued function. -/
def mixMap (v : α → P) (f : P → X → F) (x : P) (s : Finset α) : X → F :=
  fun z => mixD v (f · z) x s

/-- Two-argument variant, e.g. for `Ground`. -/
def mixMap₂ (v : α → P) (f : P → X → Y → F) (x : P) (s : Finset α) : X → Y → F :=
  fun t z => mixD v (f · t z) x s

end Stabilization

namespace SmoothBranching.Gauge

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {p : Gauge F}

/-- A Banach gauge. -/
structure Strong (p : Gauge F) : Prop where
  valid : p.Valid
  sep : p.Separated
  complete : p.Complete

abbrev Strong.normed (h : p.Strong) : NormedAddCommGroup h.valid.Space :=
  h.valid.normed h.sep

/-- Lift with junk value outside the space. -/
def Valid.up (h : p.Valid) (x : F) : h.Space :=
  open scoped Classical in if hx : p.mem x then ⟨x, hx⟩ else 0

/-- Local parameter regularity with values in a fixed Banach gauge space. -/
structure CdAt (p : Gauge F) (n : ℕ) (f : P → F) (x : P) : Prop where
  strong : p.Strong
  around : ∀ᶠ t in 𝓝 x, p.mem (f t)
  cd : letI := strong.normed; ContDiffAt ℝ n (strong.valid.up ∘ f) x

/-- Mixed derivative interpreted in the gauge. -/
def mixG (p : Gauge F) (v : α → P) (f : P → F) (x : P) (s : Finset α) : F :=
  open scoped Classical in
  if h : p.Strong then
    letI := h.normed
    (Stabilization.mixD v (h.valid.up ∘ f) x s).val
  else 0

end SmoothBranching.Gauge
end

/-! ## Testing -/

section
namespace Stabilization.Trial

open scoped SmoothBranching.FastInstances

/-- Four blocks of coordinates, one per leg; replication index within each block. -/
abbrev Space (m : ℕ) := Fin 4 → Fin m → ℝ

variable {m d : ℕ}

def dirs (j : Fin 4 → Fin m) (i : Fin 4) : Space m :=
  Pi.single i (Pi.single (j i) 1)

/-- Tensor which is 1 on the diagonal and 0 elsewhere. -/
def diag (j : Fin 4 → Fin m) : ℝ :=
  if (∀ i, j i = j 3) then 1 else 0

/-- Extract a mixed fourth derivative. -/
def fourth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 4 → Fin m) (f : Space m → F) : F :=
  mixD (dirs j) f 0 Finset.univ

variable {G : Type*}

/-- Diagonal approximation test for readings `Y` on center and adjoint reading
vector `Z`. The nuisance scale is allowed to depend on the last index.
`second` selects linear or quadratic return. -/
structure Measures
    (mark : G → ℝ) (D₁ D₂ : G → V d → V d)
    (Y : V d → ℝ) (Z : V d) (tests : Fin d × Fin d → V d)
    (ε : ℝ) (second : Bool)
    (probe : Space m → G) (scale : Fin m → ℝ) : Prop where
  small (j : Fin 4 → Fin m) :
    ‖scale (j 3) • fourth j (fun t => mark (probe t))‖ < ε
  first (j : Fin 4 → Fin m) (i : Fin d × Fin d) :
    ‖scale (j 3) • fourth j (fun t => D₁ (probe t) (tests i)) -
      (if second then 0 else (diag j * Y (tests i)) • Z)‖ < ε
  second_test (h : second = true) (j : Fin 4 → Fin m) (i : Fin d × Fin d) :
    ‖scale (j 3) • fourth j (fun t => D₂ (probe t) (tests i)) -
      (diag j * Y (tests i)^2) • Z‖ < ε

def Wins [AddCommGroup G] [Module ℝ G]
    (m : ℕ) (p : Gauge G) (g : G)
    (mark : G → ℝ) (D₁ D₂ : G → V d → V d)
    (Y : V d → ℝ) (Z : V d) : Prop :=
  ∀ tests ε, 0 < ε → ∀ second, ∃ probe : Space m → G, ∃ scale,
    probe 0 = g ∧ p.CdAt 4 probe 0 ∧
    Measures mark D₁ D₂ Y Z tests ε second probe scale

end Stabilization.Trial
end

/-!
## Basic rules for mixed derivatives

The main bridge is `mixD_eq_coeff`. In particular, under differentiability,
one can choose any order (`mixD_eq`).
-/

namespace Stabilization

open Filter SmoothBranching.Taylor
open scoped ContDiff Topology SmoothBranching.FastInstances

variable {α P F G : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {v : α → P} {f f' : P → F} {x : P} {s : Finset α}

@[simp]
lemma mixD_empty : mixD v f x ∅ = f x :=
  iteratedFDeriv_zero_apply _

@[simp]
lemma mixD_singleton (i : α) : mixD v f x {i} = fderiv ℝ f x (v i) := by
  change iteratedFDeriv ℝ 1 _ _ _ = _
  erw [iteratedFDeriv_one_apply]
  exact congrArg _ (congrArg v (Finset.mem_singleton.mp (indices {i} (0 : Fin 1)).property))

lemma mixD_congr (e : f =ᶠ[𝓝 x] f') : mixD v f x s = mixD v f' x s := by
  rw [mixD, mixD, (e.iteratedFDeriv ℝ _).self_of_nhds]

lemma mixD_add (hf : ContDiffAt ℝ s.card f x) (hg : ContDiffAt ℝ s.card f' x) :
    mixD v (fun y => f y + f' y) x s = mixD v f x s + mixD v f' x s := by
  change mixD v (f + f') x s = _
  rw [mixD, iteratedFDeriv_add_apply hf hg]
  rfl

lemma mixD_sub (hf : ContDiffAt ℝ s.card f x) (hg : ContDiffAt ℝ s.card f' x) :
    mixD v (fun y => f y - f' y) x s = mixD v f x s - mixD v f' x s := by
  change mixD v (f - f') x s = _
  rw [mixD, iteratedFDeriv_sub_apply hf hg]
  rfl

lemma mixD_clm (L : F →L[ℝ] G) (hf : ContDiffAt ℝ s.card f x) :
    mixD v (fun y => L (f y)) x s = L (mixD v f x s) := by
  change mixD v (L ∘ f) x s = _
  rw [mixD, L.iteratedFDeriv_comp_left hf le_rfl]
  rfl

lemma iter_clm_right (L : G →L[ℝ] P) {y : G} (hf : ContDiffAt ℝ n f (L y)) (u : Fin n → G) :
    iteratedFDeriv ℝ n (f ∘ L) y u = iteratedFDeriv ℝ n f (L y) (fun i => L (u i)) := by
  obtain ⟨s, hs, ho, hy⟩ := mem_nhds_iff.mp (hf.eventually (by simp))
  have h : ContDiffOn ℝ n f s := fun z hz => (show ContDiffAt ℝ n f z from hs hz).contDiffWithinAt
  have ho' := ho.preimage L.continuous
  have e := L.iteratedFDerivWithin_comp_right h ho.uniqueDiffOn ho'.uniqueDiffOn hy le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ ho' (show y ∈ L ⁻¹' s from hy),
      iteratedFDerivWithin_of_isOpen _ ho hy] at e
  rw [e]
  rfl

lemma mixD_pre (L : G →L[ℝ] P) {y : G} (hf : ContDiffAt ℝ s.card f (L y)) (u : α → G) :
    mixD u (fun t => f (L t)) y s = mixD (fun i => L (u i)) f (L y) s :=
  iter_clm_right L hf _

lemma mixD_translate (t : P) :
    mixD v (fun z => f (t + z)) x s = mixD v f (t + x) s := by
  rw [mixD, mixD, iteratedFDeriv_comp_add_left]

lemma indices_coe :
    (List.ofFn (fun i => (indices s i : α)) : Multiset α) = s.val := by
  refine (Multiset.Nodup.ext ?_ s.nodup).mpr ?_
  · exact List.nodup_ofFn.mpr (Subtype.val_injective.comp (indices s).injective)
  · intro i
    simp
    constructor
    · rintro ⟨j, rfl⟩
      exact (indices s j).property
    · exact fun h => ⟨(indices s).symm ⟨i, h⟩, by simp⟩

variable [Fintype α]

/-- The linear map sending coordinate directions to requested directions. -/
def frame (v : α → P) : (α → ℝ) →L[ℝ] P :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (v i)

lemma frame_apply (t : α → ℝ) : frame v t = ∑ i, t i • v i := by
  simp [frame]

@[simp]
lemma frame_single [DecidableEq α] (i : α) (r : ℝ) :
    frame v (Pi.single i r) = r • v i := by
  simp [frame_apply, Pi.single_apply]

lemma cd_frame (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun t => f (x + frame v t)) 0 :=
  ContDiffAt.comp (g := f) _ (by simpa using hf)
    (contDiffAt_const.add (frame v).contDiff.contDiffAt)

lemma coeff_frame [DecidableEq α] (hf : ContDiffAt ℝ n f x) (i : Fin n → α) :
    coeff (fun t => f (x + frame v t)) (List.ofFn i) =
      iteratedFDeriv ℝ n f x (fun j => v (i j)) := by
  have h := cd_frame (v := v) hf
  have h' : ContDiffAt ℝ n (fun y => f (x + y)) (frame v 0) :=
    ContDiffAt.comp (g := f) _ (by simpa using hf) (contDiffAt_const.add contDiffAt_id)
  rw [coeff_coe (by simpa using h), pds_ofFn h]
  refine (iter_clm_right (frame v) h' _).trans ?_
  rw [iteratedFDeriv_comp_add_left]
  simp

lemma mixD_eq_coeff [DecidableEq α] (hf : ContDiffAt ℝ s.card f x) :
    mixD v f x s = coeff (fun t => f (x + frame v t)) s.val := by
  rw [← indices_coe, coeff_frame hf]
  rfl

lemma mixD_eq {i : Fin n → α} (hf : ContDiffAt ℝ s.card f x)
    (hi : (List.ofFn i : Multiset α) = s.val) :
    mixD v f x s = iteratedFDeriv ℝ n f x (fun j => v (i j)) := by
  classical
  have hn : n = s.card := by simpa using congrArg Multiset.card hi
  subst n
  rw [mixD_eq_coeff hf, ← hi, coeff_frame hf]

lemma mixD_univ {v : Fin n → P} (hf : ContDiffAt ℝ n f x) :
    mixD v f x Finset.univ = iteratedFDeriv ℝ n f x v := by
  apply mixD_eq (i := id) (by simpa using hf)
  refine (Multiset.Nodup.ext ?_ Finset.univ.nodup).mpr ?_
  · exact List.nodup_ofFn.mpr Function.injective_id
  · simp

lemma mixD_const_of_nonempty (h : s.Nonempty) (c : F) :
    mixD v (fun _ => c) x s = 0 := by
  classical
  rw [mixD_eq_coeff contDiffAt_const, coeff_const]
  simp [h.ne_empty]

end Stabilization
end

/-!
## Ordered partition chain rule for squarefree jets

We use *all* orderings of each partition, with coefficient maps including
factorials. This matches `Cc.parts` directly.

Proof: compute in Taylor polynomials in the coordinate variables for the
labels. Factor the inner polynomial through the vector of unnormalized
positive-degree monomials and expand the outer polynomial there (so no
Banach-space Taylor remainder estimates are needed). A squarefree coefficient
then extracts exactly those products for which the degrees form a partition.
-/

section
namespace Stabilization

open Filter SmoothBranching.Taylor
open scoped ContDiff Topology SmoothBranching.FastInstances

variable {α P F G : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {v : α → P} {f f' : P → F} {x : P} {s : Finset α}

open Finset

variable [Fintype α]

section Polynomial

variable [DecidableEq α]

-- Positive-degree monomials.

private def terms (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :=
  (through α n).erase 0

private def monomials (n : ℕ) (t : α → ℝ) (u : terms α n) : ℝ :=
  powMon u.val t

private lemma monomials_zero :
    monomials n (0 : α → ℝ) = 0 := by
  funext u
  have h := (mem_erase.mp u.property).1
  change powMon u.val (fun _ => 0) = 0
  simp [powMon_const, h]

private lemma cd_monomials :
    ContDiffAt ℝ n (monomials (α := α) n) 0 :=
  contDiffAt_pi.mpr fun _ => (contDiff_powMon _).contDiffAt

private def divided (f : (α → ℝ) → F) (u : Multiset α) : F :=
  (fact u : ℝ)⁻¹ • coeff f u

private lemma cut_jet {h : (α → ℝ) → F} (hh : ContDiffAt ℝ n h 0) :
    EqJet n h (cut n h) 0 := by
  apply EqJet.of_coeff_eq hh isPoly_cut.contDiffAt
  intro u hu
  simp [coeff_cut, hu]

private def table (n : ℕ) (h : (α → ℝ) → F) (u : terms α n) : F :=
  divided h u.val

private lemma cut_factor (h : (α → ℝ) → F) (t : α → ℝ) :
    cut n h t = h 0 + frame (table n h) (monomials n t) := by
  rw [cut_apply, ← add_sum_erase _ _ (show 0 ∈ through α n by simp),
    mon_empty, one_smul, coeff_empty, frame_apply]
  congr 1
  change ∑ u ∈ terms α n, mon u t • coeff h u = _
  rw [← sum_attach]
  refine sum_congr (by simp) fun u _ => ?_
  rw [table, divided, monomials, ← mul_smul, mon, mul_comm]

private lemma piece_frame (hf : ContDiffAt ℝ n f x) (t : α → ℝ) :
    piece n (fun y => f (x + frame v y)) t =
      ∑ i : Fin n → α, (∏ j, t (i j)) • coefD f x n (fun j => v (i j)) := by
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [← inv_smul_smul₀ hn (piece ..), factorial_piece (cd_frame hf), smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_frame hf, smul_comm]
  rfl

private def total {m : ℕ} (i : Fin m → terms α n) : Multiset α :=
  ∑ j, (i j).val

private lemma prod_monomials {m : ℕ} (i : Fin m → terms α n) (t : α → ℝ) :
    (∏ j, monomials n t (i j)) = powMon (total i) t := by
  unfold total
  generalize (univ : Finset (Fin m)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s h ih => rw [prod_insert h, sum_insert h, ih, powMon_add]; rfl

private lemma subst_jet {h : (α → ℝ) → F} {g : F → G}
    (hh : ContDiffAt ℝ n h 0) (hg : ContDiffAt ℝ n g (h 0)) :
    EqJet n (g ∘ h)
      (fun t => ∑ k ∈ range (n+1), ∑ i : Fin k → terms α n,
        powMon (total i) t • coefD g (h 0) k (fun j => divided h (i j).val))
      0 := by
  refine ((cut_jet hh).post hg).trans ?_
  have ho := cut_jet (cd_frame (v := table n h) hg)
  have e := ho.comp_of_eq (.refl cd_monomials) monomials_zero
  have el : (fun y => g (cut n h y)) =
      (fun y => g (h 0 + frame (table n h) y)) ∘ monomials n := by
    funext t
    exact congrArg _ (cut_factor h t)
  rw [el]
  refine e.congr_right (.of_forall fun t => Eq.symm ?_)
  dsimp only
  rw [cut_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [piece_frame (hg.of_le (by exact_mod_cast hk'))]
  refine sum_congr rfl fun i _ => ?_
  rw [prod_monomials]
  rfl

private lemma fact_squarefree (s : Finset α) : fact s.val = 1 := by
  simpa [fact] using Multiset.nodup_iff_count_le_one.mp s.nodup

public lemma coeff_squarefree (u : Multiset α) (c : F) :
    coeff (fun t => powMon u t • c) s.val = if u = s.val then c else 0 := by
  have e : (fun t => powMon u t • c) =
      (fun t => mon u t • ((fact u : ℝ) • c)) := by
    funext t; rw [powMon_eq, mul_comm, mul_smul]
  rw [e, coeff_mon_smul]
  by_cases h : u = s.val
  · simp [h, fact_squarefree]
  · simp [h, Ne.symm h]

omit [NormedSpace ℝ F] in
private lemma sum_parts (f : (Fin n → Multiset α) → F) :
    (∑ i : Fin n → terms α s.card,
        if total i = s.val then f (fun j => (i j).val) else 0) =
      ∑ b ∈ Cc.parts s n, f (fun j => (b j).val) := by
  let I : Finset (Fin n → terms α s.card) := univ.filter (total · = s.val)
  have nd {i} (hi : i ∈ I) (j : Fin n) : (i j).val.Nodup := by
    apply Multiset.nodup_of_le _ s.nodup
    rw [← (mem_filter.mp hi).2]
    exact single_le_sum (f := fun j => (i j).val) (fun _ _ => zero_le) (mem_univ _)
  rw [← sum_filter]
  refine sum_bij (s := I) (fun i hi j => (⟨(i j).val, nd hi j⟩ : Finset α)) ?_ ?_ ?_ ?_
  · intro i hi
    refine Cc.mem_parts.mpr ⟨(mem_filter.mp hi).2, fun j => card_pos.mp ?_⟩
    exact Multiset.card_pos.mpr (mem_erase.mp (i j).property).1
  · intro i hi i' hi' e
    exact funext fun j => Subtype.ext (congrArg Finset.val (congrFun e j))
  · intro b hb
    have h := Cc.mem_parts.mp hb
    have m j : (b j).val ∈ terms α s.card :=
      mem_erase.mpr ⟨Multiset.card_pos.mp (h.nonempty j).card_pos,
        mem_through.mpr (card_le_card (h.subset j))⟩
    exact ⟨(fun j => ⟨_, m j⟩), mem_filter.mpr ⟨mem_univ _, h.total⟩, rfl⟩
  · intro i hi
    rfl

private lemma subst_coeff {h : (α → ℝ) → F} {g : F → G}
    (hh : ContDiffAt ℝ s.card h 0) (hg : ContDiffAt ℝ s.card g (h 0)) :
    coeff (g ∘ h) s.val =
      ∑ k ∈ range (s.card+1), ∑ b ∈ Cc.parts s k,
        coefD g (h 0) k (fun j => coeff h (b j).val) := by
  rw [(subst_jet hh hg).coeff_eq le_rfl, coeff_sum]
  swap
  · intro k hk
    exact ContDiffAt.sum fun i _ =>
      (contDiff_powMon (total i)).contDiffAt.smul contDiffAt_const
  refine sum_congr rfl fun k hk => ?_
  rw [coeff_sum]
  swap
  · intro i _
    exact (contDiff_powMon (total i)).contDiffAt.smul contDiffAt_const
  simp_rw [coeff_squarefree]
  refine (sum_parts (fun u : Fin k → Multiset α =>
      coefD g (h 0) k (fun j => divided h (u j)))).trans ?_
  simp [divided, fact_squarefree]

end Polynomial

variable {g : F → G}

public theorem mixD_comp (hf : ContDiffAt ℝ s.card f x)
    (hg : ContDiffAt ℝ s.card g (f x)) (hs : s.Nonempty) :
    mixD v (fun y => g (f y)) x s =
      ∑ n ∈ Icc 1 s.card, ∑ b ∈ Cc.parts s n,
        coefD g (f x) n (fun i => mixD v f x (b i)) := by
  classical
  refine (mixD_eq_coeff (hg.comp x hf)).trans ?_
  have h := subst_coeff (s := s) (cd_frame (v := v) hf) (g := g)
    (by simpa using hg)
  refine h.trans ?_
  rw [← add_sum_erase _ _ (show 0 ∈ range (s.card + 1) by simp)]
  have he : Cc.parts s 0 = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun b hb => ?_
    simpa [hs.ne_empty] using (Cc.mem_parts.mp hb).total.symm
  rw [he, sum_empty, zero_add]
  refine sum_congr (by ext; simp; omega) fun n _ =>
    sum_congr rfl fun b hb => ?_
  simp only [map_zero, add_zero]
  congr 1
  funext i
  have hi := card_le_card ((Cc.mem_parts.mp hb).subset i)
  exact (mixD_eq_coeff (hf.of_le (by exact_mod_cast hi))).symm

public lemma parts_one (hs : s.Nonempty) : Cc.parts s 1 = {fun _ => s} := by
  ext b
  rw [Cc.mem_parts, mem_singleton]
  constructor
  · intro hb
    funext i
    have : i = 0 := Subsingleton.elim ..
    rw [this]
    exact Finset.val_injective (by simpa using hb.total)
  · rintro rfl
    exact ⟨by simp, fun _ => hs⟩

public lemma coefD_one (u : Fin 1 → P) :
    coefD f x 1 u = fderiv ℝ f x (u 0) := by
  simp [coefD]

public theorem mixD_comp' (hf : ContDiffAt ℝ s.card f x)
    (hg : ContDiffAt ℝ s.card g (f x)) (hs : s.Nonempty) :
    mixD v (fun y => g (f y)) x s =
      fderiv ℝ g (f x) (mixD v f x s) +
      ∑ n ∈ Icc 2 s.card, ∑ b ∈ Cc.parts s n,
        coefD g (f x) n (fun i => mixD v f x (b i)) := by
  have hp : 1 ∈ Icc 1 s.card := mem_Icc.mpr ⟨le_rfl, hs.card_pos⟩
  rw [mixD_comp hf hg hs, ← add_sum_erase _ _ hp, parts_one hs, sum_singleton, coefD_one,
    show (Icc 1 s.card).erase 1 = Icc 2 s.card by ext; simp; omega]

end Stabilization
end

@[expose] public section

/-!
## Bundling coefficients into a probe

For overlapping rectangular faces of the probe parameter space, realize prescribed
mixed derivatives agreeing on intersections. This is to provide many probe copies
without requiring the nonlinear input to be linear in all the parameters: the pair,
triple, and fourth mixed corrections are included in the input.
-/

namespace Stabilization.Trial

open Finset SmoothBranching.Taylor
open scoped ContDiff SmoothBranching.FastInstances

variable {m : ℕ} {E : Type*}

def SameSlots (c : (Fin 4 → Fin m) → Finset (Fin 4) → E) : Prop :=
  ∀ j j' s, (∀ i ∈ s, j i = j' i) → c j s = c j' s

def withDefault (j₀ : Fin 4 → Fin m) (s : Finset (Fin 4)) :=
  univ.filter (fun j : Fin 4 → Fin m => ∀ i ∉ s, j i = j₀ i)

section

variable [AddCommGroup E] [Module ℝ E]

/-- Squarefree polynomial family with coefficients prescribed on rectangular faces.
The index `j₀` sets unused coordinates when querying coefficients. -/
def bundle (j₀ : Fin 4 → Fin m) (c : (Fin 4 → Fin m) → Finset (Fin 4) → E)
    (a : Space m) : E :=
  ∑ s, ∑ j ∈ withDefault j₀ s, (∏ i ∈ s, a i (j i)) • c j s

variable {c : (Fin 4 → Fin m) → Finset (Fin 4) → E}

@[simp] lemma bundle_zero (j₀ : Fin 4 → Fin m) : bundle j₀ c 0 = c j₀ ∅ := by
  unfold bundle
  rw [sum_eq_single ∅]
  · simp [withDefault, ← funext_iff, sum_filter]
  · intro s _ hs; simp [hs]
  · simp

lemma frame_dirs (j : Fin 4 → Fin m) (t : Fin 4 → ℝ) (i : Fin 4) (k : Fin m) :
    frame (dirs j) t i k = if k = j i then t i else 0 := by
  simp [frame_apply, dirs, Pi.single_apply, ite_apply]

lemma bundle_frame (j₀ j : Fin 4 → Fin m) (h : SameSlots c) (t : Fin 4 → ℝ) :
    bundle j₀ c (frame (dirs j) t) =
      ∑ s, powMon s.val t • c j s := by
  unfold bundle
  refine sum_congr rfl fun s _ => ?_
  let j' := fun i => if i ∈ s then j i else j₀ i
  have hj' : j' ∈ withDefault j₀ s :=
    mem_filter.mpr ⟨mem_univ _, fun i hi => ite_eq_right hi⟩
  rw [sum_eq_single_of_mem j' hj']
  · rw [h j' j s (fun i hi => ite_eq_left hi)]
    exact congrArg (· • c j s) (prod_congr rfl (fun i hi => by simp [frame_dirs, j', hi]))
  · intro k hk hne
    have : ∃ i ∈ s, k i ≠ j i := by
      by_contra! hn
      exact hne (funext fun i => by
        unfold j'; split
        · exact hn i ‹_›
        · exact (mem_filter.mp hk).2 i ‹_›)
    obtain ⟨i, hi, hn⟩ := this
    rw [prod_eq_zero hi (by simp [frame_dirs, hn]), zero_smul]

lemma withDefault_empty (j₀ : Fin 4 → Fin m) : withDefault j₀ ∅ = {j₀} := by
  ext; simp [withDefault, ← funext_iff]

lemma sum_withDefault_singleton (j₀ : Fin 4 → Fin m) (i : Fin 4) (a : Space m) :
    (∑ j ∈ withDefault j₀ {i}, (∏ i' ∈ ({i} : Finset _), a i' (j i')) • c j {i}) =
      ∑ k, a i k • c (Function.update j₀ i k) {i} := by
  symm
  refine sum_bij (fun k _ => Function.update j₀ i k) ?_ ?_ ?_ ?_
  · simp +contextual [withDefault]
  · intro k _ k' _ e
    simpa using congrFun e i
  · intro j hj
    refine ⟨j i, mem_univ _, ?_⟩
    ext ii
    by_cases hi : ii = i
    · simp [hi]
    · have := (mem_filter.mp hj).2 ii (by simpa using hi)
      simp [hi, this]
  · simp

lemma bundle_parts (j₀ : Fin 4 → Fin m) (a : Space m) :
    bundle j₀ c a = c j₀ ∅ +
      (∑ i, ∑ k, a i k • c (Function.update j₀ i k) {i}) +
      ∑ s : Finset (Fin 4) with 2 ≤ s.card, ∑ j ∈ withDefault j₀ s,
        (∏ i ∈ s, a i (j i)) • c j s := by
  unfold bundle
  rw [← sum_filter_add_sum_filter_not _ (fun s => ¬2 ≤ s.card)]
  simp only [not_not]
  congr 1
  rw [← add_sum_erase _ _ (show ∅ ∈ _ by simp), withDefault_empty]
  congr 1
  · simp
  symm
  refine sum_bij (fun i _ => ({i} : Finset _)) ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro s hs
    have hpos := (nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1).card_pos
    have := (mem_filter.mp (mem_erase.mp hs).2).2
    obtain ⟨i, rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
    exact ⟨i, mem_univ _, rfl⟩
  · exact fun _ _ => (sum_withDefault_singleton ..).symm

lemma bundle_map {F : Type*} [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F)
    (j₀ : Fin 4 → Fin m) (a : Space m) :
    L (bundle j₀ c a) = bundle j₀ (fun j s => L (c j s)) a := by
  simp [bundle]

end

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : (Fin 4 → Fin m) → Finset (Fin 4) → E} {n : ℕ∞ω}

lemma cd_bundle (j₀ : Fin 4 → Fin m) :
    ContDiff ℝ n (bundle j₀ c) := by
  unfold bundle
  fun_prop

lemma mixD_bundle (j₀ j : Fin 4 → Fin m) (h : SameSlots c)
    (s : Finset (Fin 4)) :
    mixD (dirs j) (bundle j₀ c) 0 s = c j s := by
  rw [mixD_eq_coeff (cd_bundle _).contDiffAt]
  simp_rw [zero_add, bundle_frame _ _ h]
  rw [coeff_sum]
  · simp [coeff_squarefree]
  · exact fun _ _ => (contDiff_powMon _).contDiffAt.smul contDiffAt_const

end Stabilization.Trial

end
end

end OAI.MathematicalPhysics.VacuumCollapse
