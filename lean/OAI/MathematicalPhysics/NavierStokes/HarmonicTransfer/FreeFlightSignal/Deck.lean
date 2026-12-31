module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuousThroughLayerCoordinate
import OAI.Analysis.AsymptoticField.StepCount
import OAI.Analysis.AsymptoticField.Integral

/-!
# Stack volume as a discrete sum

For the quiet observable of Paper II A6.7 we can sum observed values
on the physical stack outright. Our actual calculations with the
sum go via primitives, so in particular can reuse estimates for
whole-stack Euler–Maclaurin totals.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FreeFlightSignal

open Analysis.AsymptoticField Set
open scoped FastPack

variable [Scale]

/-- Sum the strips and cells, with pitch weight. -/
def pile (f : Block → Strip → 𝓡 → 𝓡) : 𝓡 :=
  ∑ b, isum 0 (b.len / eta - 1) (fun j => eta * ∑ s, f b s (eta * j))

/-- Total on the physical stack. Last two arguments are the virtual
cell height `y`, and strip coordinate `q`. -/
def deck (f : Block → Strip → 𝓡 → 𝓡 → 𝓡) : 𝓡 :=
  pile (fun b s y => intervalIntegral qBand.lo qBand.hi (f b s y))

/-! ## Billing a total by a primitive -/

namespace Pile

abbrev nCells (b : Block) := b.len / eta
abbrev raster (b) := irange 0 (nCells b)
abbrev cells (b) := irange 0 (nCells b - 1)

def pin (b : Block) (i : Strip) {j} (hj : j ∈ cells b) : StripGridPoint :=
  ⟨b, eta * j, i,
   by rw [mul_div_cancel_left₀ _ StripGridPoint.eta_pos.ne']; exact hj.1,
   mul_nonneg StripGridPoint.eta_pos.le hj.2.1,
   by simpa [mul_add] using (le_div_iff₀' StripGridPoint.eta_pos).mp (le_sub_iff_add_le.mp hj.2.2)⟩

variable {b : Block}

lemma grid {j} (hj : j ∈ raster b) : eta * j ∈ yBand.dom :=
  yBand.ordConnected.out zero_mem_yBand b.len_mem
    ⟨mul_nonneg StripGridPoint.eta_pos.le hj.2.1, (le_div_iff₀' StripGridPoint.eta_pos).mp hj.2.2⟩

lemma here {j} (hj : j ∈ cells b) : j ∈ raster b :=
  ⟨hj.1, hj.2.1, hj.2.2.trans (sub_le_self _ zero_le_one)⟩

lemma there {j} (hj : j ∈ cells b) : j + 1 ∈ raster b :=
  ⟨add_mem hj.1 cInt.one_mem, add_nonneg hj.2.1 zero_le_one, le_sub_iff_add_le.mp hj.2.2⟩

lemma nonneg (b) : 0 ≤ nCells b :=
  div_nonneg (StripGridPoint.eta_pos.le.trans (StripGridPoint.eta_len b)) StripGridPoint.eta_pos.le

lemma span_length (b) : eta * nCells b = b.len :=
  mul_div_cancel₀ _ StripGridPoint.eta_pos.ne'

abbrev Charges := Block → Strip → 𝓡 → 𝓡

/-- A cell primitive corresponding to strip charges gives a total `z`.
Use cell-height coordinates (step `eta`, cell starting height `eta*j`).
The step identity is only required at true cells. -/
def Pays (f : Charges) (z : 𝓡) : Prop :=
  ∃ F : Block → 𝓡 → 𝓡,
    (∀ b, NearlyInternalOn (F b) yBand.dom) ∧
    (∀ b, ∀ j ∈ cells b,
      F b (eta * j + eta) - F b (eta * j) = eta * ∑ i, f b i (eta * j)) ∧
    ∑ b, (F b b.len - F b 0) = z

lemma on_grid {F : 𝓡 → 𝓡} (h : NearlyInternalOn F yBand.dom) :
    NearlyInternalOn (fun j => F (eta * j)) (raster b) :=
  h.comp ((NearlyInternalOn.const _).mul .id) (fun _ => grid)

variable {f g : Charges} {z w : 𝓡}

namespace Pays

lemma total (h : Pays f z) : pile f = z := by
  obtain ⟨F, ni, step, rfl⟩ := h
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [isum_half_open_of_primitive cInt.zero_mem (StripGridPoint.eta_divides_len b) (nonneg b)
    (on_grid (ni b))]
  · rw [span_length, mul_zero]
  · intro j hj
    rw [mul_add, mul_one, step b j hj]

lemma sub (h : Pays f z) (h' : Pays g w) : Pays (f - g) (z - w) := by
  obtain ⟨F, ni, step, rfl⟩ := h
  obtain ⟨G, ni', step', rfl⟩ := h'
  refine ⟨fun b y => F b y - G b y, fun b => (ni b).sub (ni' b), fun b j hj => ?_, ?_⟩
  · rw [sub_sub_sub_comm, step b j hj, step' b j hj, ← mul_sub, ← Finset.sum_sub_distrib]
    rfl
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => sub_sub_sub_comm ..

lemma scale (h : Pays f z) (c : 𝓡)
    (hfg : ∀ b i, ∀ y ∈ yBand.dom, g b i y = c * f b i y) :
    Pays g (c * z) := by
  obtain ⟨F, ni, step, rfl⟩ := h
  refine ⟨fun b y => c * F b y, fun b => (NearlyInternalOn.const c).mul (ni b), fun b j hj => ?_, ?_⟩
  · rw [← mul_sub, step b j hj, mul_left_comm, Finset.mul_sum _ _ c]
    simp_rw [fun i => hfg b i _ (grid (here hj))]
  · simp only [← mul_sub, Finset.mul_sum]

lemma bound (h : Pays f z) {A : ℝ} (ha : 0 ≤ A)
    (hf : ∀ b i, ∀ y ∈ yBand.dom, ‖f b i y‖ ≤ A) :
    ‖z‖ ≤ A := by
  rw [← h.total]
  obtain ⟨F, ni, step, -⟩ := h
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ha fun b _ => ?_
  suffices hn : NearlyInternalOn (fun j => eta * ∑ i, f b i (eta * j)) (cells b) by
    have c j (hj : j ∈ cells b) : ‖eta * ∑ i, f b i (eta * j)‖ ≤ ‖eta‖ * A :=
      norm_mul_le_of_le le_rfl (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ha
        fun i _ => hf b i _ (grid (here hj)))
    refine (norm_isum_bound hn c).trans ?_
    rw [isize_zero (StripGridPoint.eta_divides_len b) (nonneg b), ← mul_assoc, mul_comm _ ‖eta‖,
      ← norm_mul, span_length]
    exact mul_le_of_le_one_left ha (yBand.norm_le b.len_mem)
  have bn := on_grid (b := b) (ni b)
  refine ((bn.comp (NearlyInternalOn.id.add (.const 1)) (fun _ => there)).sub
    (bn.mono (fun _ => here))).congr
    (fun j hj => ?_)
  dsimp only
  rw [mul_add, mul_one, step b j hj]

end Pays

/-- One reserve strip. -/
def spot (z : 𝓡) : Charges := fun b i _ =>
  if b = .reserve ∧ i = .ld then z else 0

lemma pays_spot (z) : Pays (spot z) z := by
  refine ⟨fun b y => y * (if b = .reserve then z else 0),
    fun _ => NearlyInternalOn.id.mul (.const _), fun b j _ => ?_, ?_⟩
  · dsimp only
    rw [add_mul, add_sub_cancel_left]
    by_cases hb : b = .reserve <;> simp [spot, hb]
  simp [Block.len]

end Pile

/-! ## Physical interpretation via single stack coordinate -/

namespace Deck

private theorem block_sum (F : 𝓡 → 𝓡) :
    ∑ b : Block, (F (b.offset + b.len) - F b.offset) =
      F (eta + 4 + eta) - F 0 := by
  rw [show Finset.univ = ({.inner, .core, .spin, .cap, .reserve, .outer} : Finset Block)
    from rfl]
  repeat' rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Block.offset, Block.len]
  ring_nf

private theorem strip_sum (F : 𝓡 → 𝓡) :
    ∑ s : Strip, (F (s.rank + 1) - F s.rank) = F 9 - F 0 := by
  rw [show Finset.univ =
    ({.lf, .fall, .lc, .ld, .lo, .rc, .rise, .pad, .rf} : Finset Strip) from rfl]
  repeat' rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  norm_num [Strip.rank]

variable {f : Block → Strip → 𝓡 → 𝓡 → 𝓡} {g : 𝓡 → 𝓡}

lemma strip (hg : NearlyInternal g) (p : StripGridPoint) :
    eta * intervalIntegral qBand.lo qBand.hi (fun q => g (p.coord q)) =
      intervalIntegral p.offset (p.offset + StripGridPoint.width) g := by
  let d := eta * p.strip.sgn
  let c := p.offset - d * p.strip.start
  have e q : p.coord q = c + q * d := by rw [StripGridPoint.coord]; dsimp [c, d]; ring
  rw [← p.coord_exit, p.coord_entry.symm]
  simp_rw [e]
  rw [← intervalIntegral_affine (hg.mono (subset_univ _)), smul_eq_mul]
  unfold d Strip.start Strip.stop Strip.sgn
  split
  · rw [intervalIntegral_symm (a := qBand.lo)]
    · ring
    · exact hg.comp ((NearlyInternalOn.const c).add (NearlyInternalOn.id.mul (.const _)))
        (mapsTo_univ ..)
  · rw [mul_one]

/-- Primitive in block-height coordinate: take cumulative integral
in stack coordinate up to cell start. -/
lemma global
    (hg : NearlyInternal g)
    (h : ∀ p : StripGridPoint, ∀ q ∈ Icc qBand.lo qBand.hi,
      g (p.coord q) = f p.block p.strip p.y q) :
    deck f = intervalIntegral wide.lo wide.hi g := by
  let C := fun z => intervalIntegral 0 z g
  let F z := C (9 * z * qBand.len)
  refine Pile.Pays.total ⟨fun b y => F (b.offset + y), fun b => NearlyInternalOn.ci
    (hg.comp (.snd .id) (mapsTo_univ ..)) (.const _) (.mul (.mul (.const _)
      (.add (.const _) .id)) (.const _)), fun b j hj => ?_, ?_⟩
  · let x := 9 * (b.offset + eta * j) * qBand.len
    let A r := C (x + r * StripGridPoint.width)
    have step i :
        eta * intervalIntegral qBand.lo qBand.hi (f b i (eta * j)) = A (i.rank + 1) - A i.rank := by
      let p := Pile.pin b i hj
      have e : p.offset = x + i.rank * StripGridPoint.width := by
        rw [StripGridPoint.offset, StripGridPoint.rank]
        dsimp [p, Pile.pin, x, StripGridPoint.width]
        field_simp [StripGridPoint.eta_pos.ne']
      have each : EqOn (f b i (eta * j)) (fun q => g (p.coord q)) (uIcc qBand.lo qBand.hi) :=
        fun _ hq => (h p _ (by rwa [uIcc_of_le qBand.lo_le] at hq)).symm
      rw [intervalIntegral_congr each, strip hg]
      unfold A C
      rw [add_mul, one_mul, ← add_assoc, ← e]
      exact (eq_sub_iff_add_eq').mpr (intervalIntegral_add_adjacent (hg.mono (subset_univ _))
        (hg.mono (subset_univ _)))
    rw [Finset.mul_sum]
    simp_rw [step]
    rw [strip_sum A]
    unfold A
    rw [zero_mul, add_zero, show x + 9 * StripGridPoint.width = 9 * (b.offset + (eta * j + eta)) * qBand.len by
      unfold x StripGridPoint.width
      ring]
  · simp only [add_zero]
    rw [block_sum]
    unfold F C
    rw [show 9 * (eta + 4 + eta) * qBand.len = wide.hi by
          change _ = (eta + 2) * 18 * qBand.len
          ring, mul_zero, zero_mul, intervalIntegral_same, sub_zero]
    rfl

end Deck

/-- For compatible observations, the integral in a single stack
coordinate equals `deck`. -/
theorem intervalIntegral_eq_deck {f : Block → Strip → 𝓡 → 𝓡 → 𝓡} {g : 𝓡 → 𝓡}
    (hg : NearlyInternalOn g (Icc wide.lo wide.hi))
    (h : ∀ p : StripGridPoint, ∀ q ∈ Icc qBand.lo qBand.hi,
      g (p.coord q) = f p.block p.strip p.y q) :
    intervalIntegral wide.lo wide.hi g = deck f := by
  have n : NearlyInternal (fun w => g (StripGridPoint.clip w)) :=
    hg.comp StripGridPoint.ni_clip (fun _ _ => StripGridPoint.clip_mem _)
  rw [Deck.global n]
  · exact intervalIntegral_congr (fun _ hw => congrArg g
      (StripGridPoint.clip_eq_self (by rwa [uIcc_of_le wide.lo_le] at hw)).symm)
  · intro p q hq
    rw [StripGridPoint.clip_eq_self (p.coord_core hq)]
    exact h p q hq

end HarmonicTransfer.FreeFlightSignal

end

end OAI.MathematicalPhysics.NavierStokes
