module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Output
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.ApproxDefs
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Patches
import OAI.MathematicalPhysics.NewtonianGravity.Two.Calculus

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

open Set Metric

variable {d : ℕ}

section
open Symp Filter
variable {K : Set (PC d)}

/-- Smooth symplectic image of a convex compact patch.
The embedding is defined on an open neighborhood of that patch. -/
def IsPatch (K : Set (PC d)) : Prop :=
  ∃ (D : Set (PC d)) (f : PC d → PC d),
    PatchEmb (std d) D f ∧ K = f '' D

theorem IsPatch.compact (h : IsPatch K) : IsCompact K := by
  obtain ⟨_, _, hf, rfl⟩ := h
  exact hf.compact_image

theorem IsPatch.convex (hc : IsCompact K) (hv : Convex ℝ K) : IsPatch K :=
  ⟨K, id, patchEmb_id _ hc hv, (image_id _).symm⟩

theorem IsPatch.word_image (h : IsPatch K) (w : Word d) : IsPatch (w.equiv '' K) := by
  obtain ⟨D, f, hf, rfl⟩ := h
  refine ⟨_, _, hf.post ?_ w.equiv.injective.injOn ?_, (image_comp ..).symm⟩
  · exact Eventually.of_forall fun _ => (w.contDiff_act.of_le le_top).contDiffAt
  · exact Eventually.of_forall w.preserves

theorem IsPatch.preconnected (h : IsPatch K) : IsPreconnected K := by
  obtain ⟨_, _, hf, rfl⟩ := h
  exact hf.convex.isPreconnected.image _ hf.continuousOn

end

/-! ## Problem -/

/-- Choice of expansion axis for links.
`uniform` for ordinary links. `q` (resp. `p`) stretches q (resp. p)
and shrinks more in the conjugate direction. -/
inductive Zoom
  | uniform
  | q
  | p
  deriving DecidableEq

/-- Exchange q and p. -/
def Zoom.flip : Zoom → Zoom
  | .uniform => .uniform
  | .q => .p
  | .p => .q

/-- Link factor in the q coordinate. -/
def Zoom.factor (z : Zoom) (M : ℝ) : ℝ :=
  match z with
  | .uniform => M⁻¹
  | .q => M
  | .p => M⁻¹ ^ 3

/-- A pair of sending and receiving boxes, and choice of link.
`spanQ`, `spanP` are the extents in **local** coordinates. -/
structure Door (d : ℕ) where
  center : Bool → PC d
  spanQ : Set (Rn d)
  spanP : Set (Rn d)
  mode : Zoom

namespace Door

variable (a : Door d)

def box (b : Bool) : Set (PC d) :=
  {x | x - a.center b ∈ a.spanQ ×ˢ a.spanP}

def axis (b : Bool) : Set (PC d) :=
  match a.mode with
  | .uniform => {a.center b}
  | .q => {x ∈ a.box b | x.2 = (a.center b).2}
  | .p => {x ∈ a.box b | x.1 = (a.center b).1}

def band (M : ℝ) (b : Bool) : Set (PC d) :=
  {x |
    (if a.mode = .q then M • (x - a.center b).1 else (x - a.center b).1) ∈ a.spanQ ∧
    (if a.mode = .p then M • (x - a.center b).2 else (x - a.center b).2) ∈ a.spanP}

def model (M : ℝ) (b : Bool) : PC d ≃ PC d :=
  (Equiv.addRight (a.center b)).symm.trans <|
    (Equiv.prodCongr (dil (a.mode.factor M)) (dil (a.mode.flip.factor M))).trans <|
    Equiv.addRight (a.center b)

structure Neighborhood (s : Set (Rn d)) : Prop where
  compact : IsCompact s
  convex : Convex ℝ s
  zero : 0 ∈ interior s

structure Valid : Prop where
  spanQ : Neighborhood a.spanQ
  spanP : Neighborhood a.spanP
  center (b : Bool) : DyadPoint (a.center b)

end Door

structure Problem (d : ℕ) where
  q : Request d
  patch : Set (PC d) → Prop
  doors : Set (Door d)

namespace Problem

variable (p : Problem d)

def holes : Set (PC d) := {x | ∃ a ∈ p.doors, ∃ b, x ∈ a.box b}

def axes (b : Bool) : Set (PC d) := {x | ∃ a ∈ p.doors, x ∈ a.axis b}

structure Valid : Prop extends p.q.Valid p.patch p.holes p.axes where
  convex {K : Set (PC d)} : IsCompact K → Convex ℝ K → p.patch K
  patch {K : Set (PC d)} : IsCompact K → p.patch K → IsPatch K
  finite : p.doors.Finite
  nonempty : p.doors.Nonempty
  door (a) : a ∈ p.doors → a.Valid
  disjoint (b) : p.doors.PairwiseDisjoint (fun a => a.box b)
  room : p.holes ⊆ p.q.hole

end Problem

/-! ## Elementarity

Although we support whole dyadic **words** as externally requested branches
(as long as each slot has a common commuting direction), the enlargement preserves
elementarity as in the manuscript: each slot is either simple
(translations or individual shear kicks of one kind), or some external slot enlarged
with translations (thus elementary if the external slots are elementary).
-/

/-- Only the mixed interactions from the first pair are needed. -/
def SimpleGen : Gen d → Prop
  | .mix i j => i.val = 0 ∧ 0 < j.val
  | _ => True

def Translation (v : Version d) : Prop :=
  ∃ u : PC d, DyadPoint u ∧ ∀ z, v.G z = z + u

def SimpleSlot (S : Slot d) : Prop :=
  ∃ g : Gen d, SimpleGen g ∧ ∀ v ∈ S, Translation v ∨
    ∃ c t, DyadPoint c ∧ IsDyad t ∧ ∀ z, v.G z = c + g.step t (z - c)

def CleanSlot (q : Request d) (S : Slot d) : Prop :=
  SimpleSlot S ∨ ∃ S₀ ∈ q.slots, S₀ ⊆ S ∧ ∀ v ∈ S \ S₀, Translation v

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

/-!
## Geometry of the links

`band` at a door is parametrized in scaled narrow units for the stretches.
Both the band and its nominal image are in the box; images are concentrated
near the reserved axis.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

theorem Zoom.factor_ne (z : Zoom) {M : ℝ} (hM : M ≠ 0) : z.factor M ≠ 0 := by
  cases z <;> simp [Zoom.factor, hM]

namespace Door

open Set Metric Filter
open scoped Topology

variable {d : ℕ}
variable (a : Door d)

theorem box_add (b : Bool) (x : PC d) :
    a.center b + x ∈ a.box b ↔ x.1 ∈ a.spanQ ∧ x.2 ∈ a.spanP := by
  rw [box, mem_ofPred, add_sub_cancel_left]
  rfl

theorem band_add (M : ℝ) (b : Bool) (x : PC d) :
    a.center b + x ∈ a.band M b ↔
      (if a.mode = .q then M • x.1 else x.1) ∈ a.spanQ ∧
      (if a.mode = .p then M • x.2 else x.2) ∈ a.spanP := by
  rw [band, mem_ofPred, add_sub_cancel_left]

theorem model_add {M : ℝ} (hM : M ≠ 0) (b : Bool) (x : PC d) :
    a.model M b (a.center b + x) = a.center b +
      (a.mode.factor M • x.1, a.mode.flip.factor M • x.2) := by
  let c := a.center b
  change Equiv.prodCongr _ _ (c + x + -c) + c = _
  rw [← sub_eq_add_neg, add_sub_cancel_left, add_comm _ c]
  congr 1
  exact Prod.ext (dil_apply (Zoom.factor_ne _ hM) _) (dil_apply (Zoom.factor_ne _ hM) _)

/-- In the scaled coordinates `x` (ranging over a fixed product), write
the band using inverse radix `r`. -/
def entrance (r : ℝ) (b : Bool) (x : PC d) :=
  a.center b + (if a.mode = .q then r • x.1 else x.1, if a.mode = .p then r • x.2 else x.2)

/-- Likewise the image of the link. -/
def landing (r : ℝ) (b : Bool) (x : PC d) :=
  a.center b + match a.mode with
    | .uniform => r • x
    | .q => (x.1, r^3 • x.2)
    | .p => (r^3 • x.1, x.2)

theorem band_image {M : ℝ} (hM : M ≠ 0) (b : Bool) :
    a.band M b = a.entrance M⁻¹ b '' (a.spanQ ×ˢ a.spanP) := by
  refine Subset.antisymm (fun y => ?_) ?_
  · obtain ⟨x, rfl⟩ := (Equiv.addLeft (a.center b)).surjective y
    change a.center b + x ∈ _ → _
    rw [band_add]
    intro h
    refine ⟨(if a.mode = .q then M • x.1 else x.1,
      if a.mode = .p then M • x.2 else x.2), h, ?_⟩
    unfold entrance
    cases a.mode <;> simp [inv_smul_smul₀ hM]
  · rintro _ ⟨x, h, rfl⟩
    rw [entrance, band_add]
    cases a.mode <;> simpa [smul_inv_smul₀ hM] using h

theorem model_entrance {M : ℝ} (hM : M ≠ 0) (b : Bool) (x : PC d) :
    a.model M b (a.entrance M⁻¹ b x) = a.landing M⁻¹ b x := by
  rw [entrance, model_add _ hM, landing]
  cases a.mode
  · rfl
  · simp [Zoom.factor, Zoom.flip, smul_inv_smul₀ hM]
  · simp [Zoom.factor, Zoom.flip, smul_inv_smul₀ hM]

theorem Neighborhood.smul {s : Set (Rn d)} (hs : Neighborhood s)
    {r : ℝ} (hr : r ∈ Icc 0 1) {x} (hx : x ∈ s) : r • x ∈ s :=
  hs.convex.smul_mem_of_zero_mem (interior_subset hs.zero) hx hr

namespace Valid

variable {a} (ha : a.Valid)
include ha

theorem compact (b : Bool) : IsCompact (a.box b) :=
  (Homeomorph.subRight (a.center b)).isCompact_preimage.mpr
    (ha.spanQ.compact.prod ha.spanP.compact)

theorem convex (b : Bool) : Convex ℝ (a.box b) := by
  simp only [box, sub_eq_add_neg]
  exact (ha.spanQ.convex.prod ha.spanP.convex).translate_preimage_left _

theorem center_mem (b : Bool) : a.center b ∈ interior (a.box b) := by
  change _ ∈ interior (Homeomorph.subRight (a.center b) ⁻¹' _)
  rw [← Homeomorph.preimage_interior, mem_preimage]
  change a.center b - a.center b ∈ interior (a.spanQ ×ˢ a.spanP)
  rw [sub_self, interior_prod_eq]
  exact ⟨ha.spanQ.zero, ha.spanP.zero⟩

theorem axis_subset (b : Bool) : a.axis b ⊆ a.box b := by
  rw [axis]
  split
  · exact singleton_subset_iff.mpr (interior_subset (ha.center_mem b))
  · exact fun _ hx => hx.1
  · exact fun _ hx => hx.1

theorem axis_center (b : Bool) : a.center b ∈ a.axis b := by
  rw [axis]
  split
  · exact rfl
  · exact ⟨interior_subset (ha.center_mem b), rfl⟩
  · exact ⟨interior_subset (ha.center_mem b), rfl⟩

theorem axis_compact (b : Bool) : IsCompact (a.axis b) := by
  rw [axis]
  split
  · exact isCompact_singleton
  · exact (ha.compact b).inter_right (isClosed_eq continuous_snd continuous_const)
  · exact (ha.compact b).inter_right (isClosed_eq continuous_fst continuous_const)

theorem axis_convex (b : Bool) : Convex ℝ (a.axis b) := by
  rw [axis]
  split
  · exact convex_singleton _
  · exact (ha.convex b).inter ((convex_singleton _).linear_preimage (LinearMap.snd ℝ _ _))
  · exact (ha.convex b).inter ((convex_singleton _).linear_preimage (LinearMap.fst ℝ _ _))

theorem band_compact {M : ℝ} (hM : 0 < M) (b : Bool) : IsCompact (a.band M b) := by
  rw [a.band_image hM.ne']
  refine (ha.spanQ.compact.prod ha.spanP.compact).image (continuous_const.add ?_)
  split_ifs <;> fun_prop

theorem band_box {M : ℝ} (hM : 1 ≤ M) (b : Bool) :
    a.band M b ⊆ a.box b := by
  have hp := lt_of_lt_of_le zero_lt_one hM
  rw [a.band_image hp.ne']
  rintro _ ⟨x, h, rfl⟩
  rw [entrance, box_add]
  have hi : M⁻¹ ∈ Icc 0 1 := ⟨(inv_pos.mpr hp).le, inv_le_one_of_one_le₀ hM⟩
  cases a.mode
  · exact h
  · exact ⟨ha.spanQ.smul hi h.1, h.2⟩
  · exact ⟨h.1, ha.spanP.smul hi h.2⟩

theorem landing_box {r : ℝ} (hr : r ∈ Icc 0 1) (b : Bool) :
    MapsTo (a.landing r b) (a.spanQ ×ˢ a.spanP) (a.box b) := by
  intro x hx
  rw [landing, box_add]
  have hp : r^3 ∈ Icc 0 1 := ⟨pow_nonneg hr.1 _, pow_le_one₀ hr.1 hr.2⟩
  split
  · exact ⟨ha.spanQ.smul hr hx.1, ha.spanP.smul hr hx.2⟩
  · exact ⟨hx.1, ha.spanP.smul hp hx.2⟩
  · exact ⟨ha.spanQ.smul hp hx.1, hx.2⟩

theorem model_box {M : ℝ} (hM : 1 ≤ M) (b : Bool) :
    MapsTo (a.model M b) (a.band M b) (a.box b) := by
  have hp := lt_of_lt_of_le zero_lt_one hM
  rw [a.band_image hp.ne']
  rintro _ ⟨x, h, rfl⟩
  rw [model_entrance _ hp.ne']
  exact ha.landing_box ⟨(inv_pos.mpr hp).le, inv_le_one_of_one_le₀ hM⟩ _ h

theorem model_thin (U : Bool → Set (PC d)) (hU : ∀ b, U b ∈ 𝓝ˢ (a.axis b)) :
    ∀ᶠ M in atTop, ∀ b, MapsTo (a.model M b) (a.band M b) (U b) := by
  refine eventually_all.mpr fun b => ?_
  have hc : Continuous (fun z : ℝ × PC d => a.landing z.1 b z.2) := by
    unfold landing
    cases a.mode <;> fun_prop
  have h : ∀ᶠ r in 𝓝 0, ∀ x ∈ a.spanQ ×ˢ a.spanP, a.landing r b x ∈ U b := by
    apply (ha.spanQ.compact.prod ha.spanP.compact).eventually_forall_of_forall_eventually
    intro x hx
    apply hc.continuousAt
    apply mem_nhdsSet_iff_forall.mp (hU b)
    dsimp only
    rw [axis]
    have box := ha.landing_box ⟨le_rfl, zero_le_one⟩ b hx
    split
    · rename_i he
      simp [landing, he]
    · rename_i he
      refine ⟨box, ?_⟩
      simp [landing, he]
    · rename_i he
      refine ⟨box, ?_⟩
      simp [landing, he]
  filter_upwards [eventually_gt_atTop 0, tendsto_inv_atTop_zero.eventually h] with M hp h
  rw [a.band_image hp.ne']
  rintro _ ⟨x, hx, rfl⟩
  rw [a.model_entrance hp.ne']
  exact h _ hx

end Valid
end Door

/-! ## Extra boxes -/

open Metric

variable {d : ℕ}

lemma nonzeroQ (i : Fin d) : eQ i ≠ 0 := fun h =>
  one_ne_zero (by simpa [eQ] using congrArg (fun z => z.1 i) h : (1 : ℝ) = 0)

lemma nonzeroP (i : Fin d) : eP i ≠ 0 := fun h =>
  one_ne_zero (by simpa [eP] using congrArg (fun z => z.2 i) h : (1 : ℝ) = 0)

lemma fresh_centers (k : Fin d) (ι : Type) [Finite ι] {W R : ℝ} (hW : W ≤ R) :
    ∃ hub : ι → PC d, (∀ i, DyadPoint (hub i)) ∧
      Pairwise (fun i j => Disjoint (closedBall (hub i) W) (closedBall (hub j) W)) ∧
      ∀ i, Disjoint (closedBall 0 R) (closedBall (hub i) W) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((R + R) / ‖eQ k‖)
  let v := (n:ℝ) • eQ k
  have hv : R + R < ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact (div_lt_iff₀ (norm_pos_iff.mpr (nonzeroQ k))).mp hn
  let vault (i : ℕ) := closedBall ((i:ℝ) • v) R
  have dlt {i j} (h : i < j) : Disjoint (vault j) (vault i) := by
    apply closedBall_disjoint_closedBall
    rw [dist_eq_norm_sub, ← sub_smul, norm_smul]
    refine hv.trans_le (le_mul_of_one_le_left (norm_nonneg _) ?_)
    rw [Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast h
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let pos i := (e i).val + 1
  let hub i := (pos i : ℝ) • v
  have sub i : closedBall (hub i) W ⊆ vault (pos i) := closedBall_subset_closedBall hW
  have far i : Disjoint (closedBall 0 R) (closedBall (hub i) W) := by
    have h := (dlt (i := 0) (Nat.succ_pos _)).symm.mono_right (sub i)
    simpa only [vault, Nat.cast_zero, zero_smul] using h
  refine ⟨hub, ?_, ?_, far⟩
  · exact fun _ => .smul (.natCast _) (.smul (.natCast _) (.eQ _))
  · intro i j hij
    have ne : pos i ≠ pos j := fun h => hij (e.injective (Fin.ext (Nat.succ_injective h)))
    rcases lt_or_gt_of_ne ne with h | h
    · exact (dlt h).symm.mono (sub _) (sub _)
    · exact (dlt h).mono (sub _) (sub _)

open Set

/-- Keep side b; choose a mate on the other side centered at z.
The `box`, `band`, `model` on side b are unchanged. -/
def Door.pairWith (a : Door d) (b : Bool) (z : PC d) : Door d :=
  { a with center := fun p => if p = b then a.center p else z }

/-- Completeness of the matched-door convention.

Given one-sided boxes reserved on either side (use e.g. the same center on both
sides in `a`; only `side` matters), choose mates keeping all disjointness
requirements, adding the fresh boxes clear even of additional compact obstacles
such as the patches of the distinguished slot and its neighbors.
-/
theorem pair_doors (k : Fin d) {ι : Type} [Finite ι] (a : ι → Door d)
    (side : ι → Bool) (ha : ∀ i, (a i).Valid)
    (hd : Pairwise fun i j => side i = side j →
      Disjoint ((a i).box (side i)) ((a j).box (side j)))
    {K : Set (PC d)} (hc : IsCompact K) :
    ∃ z : ι → PC d,
      let doors := range fun i => (a i).pairWith (side i) (z i)
      (∀ d ∈ doors, d.Valid) ∧
      (∀ b, doors.PairwiseDisjoint (fun d => d.box b)) ∧
      ∀ i b, b ≠ side i → Disjoint K (((a i).pairWith (side i) (z i)).box b) := by
  obtain ⟨R, hr⟩ := (hc.union (isCompact_iUnion fun i =>
    ((ha i).compact (side i)).union ((ha i).spanQ.compact.prod
      (ha i).spanP.compact))).isBounded.subset_closedBall 0
  rw [union_subset_iff, iUnion_subset_iff] at hr
  obtain ⟨z, hz, pair, far⟩ := fresh_centers k ι (le_refl R)
  let door i := (a i).pairWith (side i) (z i)
  have same i {b} (h : b = side i) : (door i).box b = (a i).box (side i) := by
    simp [Door.box, door, Door.pairWith, h]
  have fresh i {b} (hb : b ≠ side i) : (door i).box b ⊆ closedBall (z i) R := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm, ← mem_closedBall_zero_iff]
    exact hr.2 i (.inr (by simpa [Door.box, door, Door.pairWith, hb] using hx))
  have old i : (a i).box (side i) ⊆ closedBall 0 R :=
    fun _ h => hr.2 i (.inl h)
  refine ⟨z, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    refine ⟨(ha i).spanQ, (ha i).spanP, fun b => ?_⟩
    dsimp only [Door.pairWith]
    split
    · exact (ha i).center b
    · exact hz i
  · rintro b _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have ne : i ≠ j := fun h => hij (congrArg door h)
    change Disjoint ((door i).box b) ((door j).box b)
    by_cases hi : b = side i <;> by_cases hj : b = side j
    · rw [same i hi, same j hj]
      exact hd ne (hi.symm.trans hj)
    · rw [same i hi]
      exact (far j).mono (old i) (fresh j hj)
    · rw [same j hj]
      exact (far i).symm.mono (fresh i hi) (old j)
    · exact (pair ne).mono (fresh i hi) (fresh j hj)
  · exact fun i _ hb => (far i).mono hr.1 (fresh i hb)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
