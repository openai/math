module

public import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.Langlands.CenterDefs
public import OAI.NumberTheory.Langlands.ConeDefs
import OAI.NumberTheory.Langlands.ConeSumMap
import Mathlib.Tactic.Linarith

/-!
# Frame support, energy and recovery

Cone geometry for P7 *constituents* "comparison of frames" and similar
arguments. A frame is a finite collection of points in a CAT(0) cone.
It will often come with a *support inequality* against every test point z.
This allows us to bypass some of the orthogonalization and variance
arguments: it bounds the energy of the sum directly, and gives rigidity
in the equality case.

`F` usually denotes a "full" flag, `N` its negative. When working with two
sides we use `C` (low), `D` (high) for the scaled barycentres/sums.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands

open NumberTheory.Langlands

variable {X Y ι κ : Type*} [MetricSpace X] [Zero X] [Fintype ι] [Fintype κ]

/-- Scaled barycentre; frame may be empty. -/
def frameSum (x : ι → X) : X :=
  coneWeightedSum Finset.univ (fun _ => 1) x

/-- Support inequality of frame with auxiliary point. -/
def FrameSupport (x : ι → X) (L : X) : Prop :=
  ∀ z : X, ∑ i, pairing (x i) z ≤ -pairing L z

/-- Bounds asked of a frame sum. Low frames use `FrameBound C N a`,
high frames `FrameBound D F b`. -/
structure FrameBound (C F : X) (a : ℝ) : Prop where
  energy : pairing C C ≤ a
  lower : a ≤ pairing C F

/-- Saturation situation. This will imply translation recovers either
frame sum from the other. -/
structure FrameRecovery (C D F N : X) (a b : ℝ) : Prop where
  opp : ConeOpposite F N
  budget : pairing F F = a + b
  low : FrameBound C N a
  high : FrameBound D F b
  cross : 0 ≤ pairing C D

variable {x : ι → X} {y : κ → X} {C D F N L : X} {a b : ℝ}

theorem FrameRecovery.symm [CAT0Cone X] (h : FrameRecovery C D F N a b) :
    FrameRecovery D C N F b a :=
  ⟨h.opp.symm, h.opp.pairing_self_eq.symm.trans (h.budget.trans (add_comm ..)),
    h.high, h.low, pairing_comm C D ▸ h.cross⟩

variable [CAT0Cone X]

section
variable [CompleteSpace X]

theorem is_frameSum (x : ι → X) :
    IsConeWeightedSum Finset.univ (fun _ => 1) x (frameSum x) :=
  isConeWeightedSum_coneWeightedSum (by simp) x

theorem frameSum_pairing_le (x : ι → X) (z : X) :
    ∑ i, pairing (x i) z ≤ pairing (frameSum x) z := by
  simpa only [one_mul] using (is_frameSum x).pairing_le z

theorem frameSum_pairing_eq (x : ι → X) :
    ∑ i, pairing (x i) (frameSum x) = pairing (frameSum x) (frameSum x) := by
  simpa only [one_mul] using (is_frameSum x).eq

theorem frameSum_nonneg {z : X} (h : ∀ i, 0 ≤ pairing (x i) z) :
    0 ≤ pairing (frameSum x) z :=
  (Finset.sum_nonneg (fun i _ => h i)).trans (frameSum_pairing_le x z)

theorem frameSum_cross (h : ∀ i j, 0 ≤ pairing (x i) (y j)) :
    0 ≤ pairing (frameSum x) (frameSum y) :=
  frameSum_nonneg (fun i => by
    rw [pairing_comm]
    exact frameSum_nonneg (fun j => by rw [pairing_comm]; exact h i j))

namespace FrameSupport

theorem gap (h : FrameSupport x L) :
    pairing (frameSum x) (frameSum x) + dist (coneAdd (frameSum x) L) 0 ^ 2 ≤ pairing L L := by
  have hs := h (frameSum x)
  rw [frameSum_pairing_eq, pairing_comm L] at hs
  rw [← pairing_self, pairing_coneAdd_self]
  linarith

theorem energy (h : FrameSupport x L) :
    pairing (frameSum x) (frameSum x) ≤ pairing L L :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans h.gap

theorem bound (h : FrameSupport x L) (hL : pairing L L ≤ a)
    (hx : a ≤ ∑ i, pairing (x i) F) :
    FrameBound (frameSum x) F a :=
  ⟨h.energy.trans hL, hx.trans (frameSum_pairing_le ..)⟩

theorem bound_parallel (h : FrameSupport x L) (hL : pairing L L ≤ a)
    (hp : ∀ i, ConeParallel F N (x i)) (hx : a ≤ pairing L N) :
    FrameBound (frameSum x) F a := by
  apply h.bound hL
  have e (i) : pairing (x i) F = -pairing (x i) N := by linarith [(hp i).eq]
  simp only [e, Finset.sum_neg_distrib]
  linarith [h N]

theorem opposite (h : FrameSupport x L) (he : pairing L L ≤ pairing (frameSum x) (frameSum x)) :
    ConeOpposite (frameSum x) L := by
  rw [ConeOpposite, ← dist_eq_zero, ← sq_eq_zero_iff]
  exact le_antisymm (by linarith [h.gap]) (sq_nonneg _)

end FrameSupport
end

/-- Derive support from the staircase-pairing inequality. -/
theorem frameSupport_of_stair [Nonempty ι] {A B : X}
    (hL : coneAdd B L = A)
    (h : ∀ z, ∑ i, pairing (coneAdd (x i) A) z ≤
      pairing (coneAdd (dilate (Fintype.card ι - 1) A) B) z) :
    FrameSupport x L := by
  let n : ℝ := Fintype.card ι
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := ι)
  have hn' := sub_nonneg.mpr hn
  have h₁ : coneAdd (dilate (n - 1) A) B = sector B L n (n - 1) := by
    rw [← hL, dilate_coneAdd _ _ hn']
    simpa [sector] using coneAdd_sector B L hn' hn' zero_le_one (le_refl 0)
  have h₂ : coneAdd (sector B L n (n - 1)) L = dilate n A := by
    rw [← hL, dilate_coneAdd _ _ (zero_le_one.trans hn)]
    simpa [sector] using coneAdd_sector B L (zero_le_one.trans hn) hn' (le_refl 0) zero_le_one
  intro z
  have hi := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    pairing_coneAdd_ge (x i) A z).trans (h z)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h₁] at hi
  have he := pairing_coneAdd_ge (sector B L n (n - 1)) L z
  rw [h₂, pairing_dilate _ _ (zero_le_one.trans hn)] at he
  linarith

private theorem raw_gap (C D F : X) :
    dist (coneAdd C F) D ^ 2 ≤
      pairing C C + pairing D D + pairing F F + 2 * pairing C F -
        2 * pairing D F - 2 * pairing C D := by
  have h := dist_coneAdd_sq_le C F D
  rw [dist_comm D C, dist_comm D, dist_sq_eq C D,
    ← pairing_self, ← pairing_self, ← pairing_self] at h
  linarith

/-- Includes the dimension bound `a+b ≤ ‖F‖²` when pairing is nonnegative. -/
theorem FrameBound.compare (hc : FrameBound C N a) (hd : FrameBound D F b)
    (opp : ConeOpposite F N) :
    dist (coneAdd C F) D ^ 2 + 2 * pairing C D ≤ pairing F F - (a + b) := by
  linarith [raw_gap C D F, hc.energy, hd.energy, hc.lower, hd.lower, opp.sum_le C]

namespace FrameRecovery
variable (h : FrameRecovery C D F N a b)
include h

theorem add : coneAdd C F = D := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  exact le_antisymm (by linarith [h.low.compare h.high h.opp, h.budget, h.cross]) (sq_nonneg _)

theorem cross_eq : pairing C D = 0 := by
  have he := h.low.compare h.high h.opp
  rw [h.add, dist_self] at he
  linarith [h.budget, h.cross]

theorem pair_CF : pairing C F = -a := by
  have he := raw_gap C D F
  rw [h.add, dist_self] at he
  linarith [h.low.energy, h.high.energy, h.budget, h.high.lower, h.cross,
    h.low.lower, h.opp.sum_le C]

theorem pair_CN : pairing C N = a := by
  linarith [h.low.lower, h.opp.sum_le C, h.pair_CF]

theorem energy : pairing C C = a := by
  have hp := h.cross_eq
  rw [pairing_comm, ← h.add, pairing_coneAdd_left, h.pair_CF] at hp
  linarith

theorem parallel : ConeParallel F N C :=
  ⟨h.opp, by rw [h.pair_CF, h.pair_CN, neg_add_cancel]⟩

/-- Bridge between oppositions across recovered sums. -/
theorem bridge {J : X} (hd : ConeOpposite D J)
    (hJ : 0 ≤ pairing J L) (hF : a ≤ pairing F L) (hL : pairing L L ≤ a) :
    ConeOpposite C L := by
  rw [ConeOpposite, ← dist_eq_zero, ← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  rw [← pairing_self, pairing_coneAdd_self, h.energy]
  have hp := hd.sum_le L
  rw [pairing_comm L, pairing_comm L, ← h.add] at hp
  linarith [pairing_coneAdd_ge C F L]

theorem pair_L {z : X} (hz : 0 ≤ pairing D z) (op : ConeOpposite C L) :
    pairing L z + pairing N z ≤ 0 := by
  have hp := op.sum_le z
  rw [pairing_comm z, pairing_comm z, ← h.symm.add] at hp
  linarith [pairing_coneAdd_ge D N z]

theorem parallel_low {z : X} (op : ConeOpposite C L)
    (hz : 0 ≤ pairing D z) (he : 0 ≤ pairing z L + pairing z N) :
    ConeParallel C L z := by
  refine ⟨op, le_antisymm (op.sum_le z) ?_⟩
  rw [pairing_comm, ← h.symm.add]
  linarith [pairing_comm z N, pairing_coneAdd_ge D N z]

end FrameRecovery

section
variable [CompleteSpace X]

theorem FrameRecovery.opposite (h : FrameRecovery (frameSum x) D F N a b)
    (s : FrameSupport x L) (hL : pairing L L ≤ a) :
    ConeOpposite (frameSum x) L :=
  s.opposite (hL.trans h.energy.ge)

theorem frame_transverse {z : X} (op : ConeOpposite (frameSum x) L)
    (h : ∀ i, 0 ≤ pairing (x i) z) (hL : 0 ≤ pairing L z) :
    ConeTransverse (frameSum x) L z := by
  have h₁ := frameSum_nonneg h
  rw [pairing_comm] at h₁ hL
  exact ⟨op, by linarith [op.sum_le z], by linarith [op.sum_le z]⟩

end

variable [MetricSpace Y] [Zero Y] [CAT0Cone Y] {f : X → Y}

theorem FrameBound.map (h : FrameBound C F a)
    (hf : ConeContraction f) (hF : dist (f F) 0 = dist F 0) :
    FrameBound (f C) (f F) a where
  energy := by
    refine le_trans ?_ h.energy
    rw [pairing_self, pairing_self]
    exact pow_le_pow_left₀ dist_nonneg (hf.radius_le C) _
  lower := h.lower.trans (hf.pairing_le hF _)

theorem FrameRecovery.map (h : FrameRecovery C D F N a b)
    (hf : ConeContraction f) (hr : ∀ z, dist (f z) 0 = dist z 0)
    (ho : ConeOpposite (f F) (f N)) :
    FrameRecovery (f C) (f D) (f F) (f N) a b where
  opp := ho
  budget := by rw [pairing_self, hr, ← pairing_self, h.budget]
  low := h.low.map hf (hr N)
  high := h.high.map hf (hr F)
  cross := h.cross.trans (hf.pairing_le (hr D) _)

section
variable [CompleteSpace X] [CompleteSpace Y]

/-- To transport a frame sum it suffices to check a support bound on
the image frame with no budget beyond the original energy. -/
theorem map_frameSum (hf : ConeContraction f)
    (hr : ∀ i, dist (f (x i)) 0 = dist (x i) 0)
    (he : pairing (frameSum (f ∘ x)) (frameSum (f ∘ x)) ≤
      pairing (frameSum x) (frameSum x)) :
    f (frameSum x) = frameSum (f ∘ x) := by
  have hg := hf.coneSum_gap (fun _ _ => hr _) (is_frameSum x) (is_frameSum (f ∘ x))
  rw [pairing_self, pairing_self] at he
  rw [eq_comm, ← dist_eq_zero, ← sq_eq_zero_iff]
  exact le_antisymm (by linarith) (sq_nonneg _)

theorem FrameSupport.carries {L' : Y} (s : FrameSupport (f ∘ x) L')
    (hf : ConeContraction f) (hr : ∀ z, dist (f z) 0 = dist z 0)
    (he : pairing L' L' ≤ pairing (frameSum x) (frameSum x)) :
    f (frameSum x) = frameSum (f ∘ x) ∧ ConeOpposite (f (frameSum x)) L' := by
  have eq := map_frameSum hf (fun _ => hr _) (s.energy.trans he)
  refine ⟨eq, eq.symm ▸ s.opposite ?_⟩
  rw [← eq, pairing_self (f _), hr, ← pairing_self]
  exact he

theorem frameSum_fixed {g : X → X} (hg : ConeContraction g)
    (h : ∀ i, g (x i) = x i) : g (frameSum x) = frameSum x := by
  have he : g ∘ x = x := funext h
  rw [map_frameSum hg (fun i => by rw [h]) (by rw [he]), he]

theorem frameSum_mem {S : Set X} (hs : IsGeoCone S) (hc : IsClosed S)
    (hx : ∀ i, x i ∈ S) : frameSum x ∈ S := by
  rw [← frameSum_fixed (hs.projection hc.isComplete) (fun i => geoProj_of_mem (hx i))]
  exact (hs.geoConvex.isGeoProj hc.isComplete ⟨_, hs.zero_mem⟩ _).mem

theorem frameSum_parallel {U V : X} (h : ConeOpposite U V)
    (hx : ∀ i, ConeParallel U V (x i)) :
    ConeParallel U V (frameSum x) :=
  frameSum_mem h.parallel_cone (isClosed_parallel ..) hx

theorem frameSum_transverse {U V : X} (h : ConeOpposite U V)
    (hx : ∀ i, ConeTransverse U V (x i)) :
    ConeTransverse U V (frameSum x) :=
  frameSum_mem h.transverse_cone (isClosed_transverse ..) hx

omit [CAT0Cone Y] [CompleteSpace Y] in
theorem frameSum_isometry (hf : Isometry f) (h0 : f 0 = 0) (hs : Function.Surjective f)
    (x : ι → X) : f (frameSum x) = frameSum (f ∘ x) := by
  apply IsConeWeightedSum.eq_sum
  refine ⟨by simp, fun z => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := hs z
    simpa only [Function.comp_apply, hf.pairing h0, one_mul] using frameSum_pairing_le x z
  · simp only [Function.comp_apply, hf.pairing h0, one_mul, frameSum_pairing_eq]

end

namespace FrameRecovery

theorem low_unique (h : FrameRecovery C D F N a b) {C' : X}
    (h' : FrameBound C' N a) (hc : 0 ≤ pairing C' D) : C' = C := by
  have h₂ : FrameRecovery C' D F N a b := ⟨h.opp, h.budget, h', h.high, hc⟩
  exact h₂.symm.add.symm.trans h.symm.add

/-- Additive criterion, e.g. splitting into two registers. The nonpositive
pairing can be obtained e.g. from `C₁` opposite `L₁` and
`0 ≤ pairing C₂ L₁`. -/
theorem add_low {C₁ C₂ : X} {a₁ a₂ : ℝ} (h : FrameRecovery C D F N a b)
    (ha : a = a₁ + a₂)
    (h₁ : FrameBound C₁ N a₁) (h₂ : FrameBound C₂ N a₂)
    (hx₁ : 0 ≤ pairing C₁ D) (hx₂ : 0 ≤ pairing C₂ D)
    (hp : pairing C₁ C₂ ≤ 0) :
    coneAdd C₁ C₂ = C ∧ pairing C₁ C₂ = 0 := by
  subst a
  have he : coneAdd C₁ C₂ = C := by
    refine h.low_unique ⟨?_, (add_le_add h₁.lower h₂.lower).trans (pairing_coneAdd_ge ..)⟩
      ((add_nonneg hx₁ hx₂).trans (pairing_coneAdd_ge ..))
    rw [pairing_coneAdd_self]
    linarith [h₁.energy, h₂.energy]
  refine ⟨he, ?_⟩
  have E := h.energy
  rw [← he, pairing_coneAdd_self] at E
  linarith [h₁.energy, h₂.energy]

end FrameRecovery

theorem FrameBound.enlarge (h : FrameBound C F a) {F' : X} (hp : 0 ≤ pairing C F') :
    FrameBound C (coneAdd F F') a :=
  ⟨h.energy, by
    rw [pairing_comm]
    refine le_trans ?_ (pairing_coneAdd_ge ..)
    rw [pairing_comm F, pairing_comm F']
    linarith [h.lower]⟩

theorem frame_translate {C₁ C₂ L₁ L₂ : X}
    (op : ConeOpposite C L) (hc : coneAdd C₁ C₂ = C)
    (hl : coneAdd L₁ L₂ = L)
    (op₁ : ConeOpposite C₁ L₁)
    (hp : 0 ≤ pairing C₁ C₂) (hq : 0 ≤ pairing C₁ L₂) (hr : 0 ≤ pairing L₁ L₂) :
    ConeParallel C L C₁ ∧ coneAdd C₁ L = L₂ := by
  subst C L
  constructor
  · refine ⟨op, le_antisymm (op.sum_le C₁) ?_⟩
    rw [pairing_comm C₁, pairing_comm C₁, pairing_coneAdd_left]
    linarith [op₁.pairing_eq, pairing_comm C₁ L₂, pairing_comm C₁ L₁,
      pairing_coneAdd_ge L₁ L₂ C₁]
  · have h : ConeParallel L₁ C₁ L₂ := by
      refine ⟨op₁.symm, le_antisymm (op₁.symm.sum_le L₂) ?_⟩
      rw [pairing_comm L₂, pairing_comm L₂]
      exact add_nonneg hr hq
    rw [coneAdd_comm C₁, coneAdd_comm L₁, h.cancel]

end OAI.Geometry.Langlands
