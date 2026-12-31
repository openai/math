module

public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.NumberTheory.Real.Irrational
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Params
public import OAI.Analysis.AsymptoticField.Representatives
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# A fixed countable set of carrier labels

Paper II, "Labels" and "Separation of labels". Using a universal alphabet
instead of the free group on the *active* lines decouples the carrier estimates
from all choices of desired controls. We encode the fixed-order axial shifts
in a particularly simple way: a rational shift plus an irrational multiple
of the angular mode.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

/-- Multiplicities on K-lines. -/
abbrev KLabel := ℕ →₀ ℤ

/-- Temporal label: counts on lines; plate count. -/
abbrev TL := KLabel × ℤ

/-- Broad label: temporal label; angular mode. -/
abbrev BL := TL × ℤ

/-- Full (pure) label: broad label; shift index. -/
abbrev Label := BL × ℚ

namespace TL

/-- Countably many K-lines, freely generating frequencies via their (a, b)
coefficients at the K and D scales. Individual lines realize a dense set of
coefficient pairs; we need separation between slopes of integer combinations too. -/
structure Alphabet where
  a : KLabel →+ ℝ
  b : KLabel →+ ℝ
  dense : DenseRange (fun i => (a (.single i 1), b (.single i 1)))
  inj : Function.Injective a
  separate : ∀ i j, a i * b j = a j * b i → ∀ k, a i * j k = a j * i k

section
open Set Filter Topology

/-- Choose a sequence in prescribed open sets avoiding countably many
linear equations (those which are genuinely nontrivial). -/
private lemma choose_seq (U : ℕ → Set ℝ) (ho : ∀ k, IsOpen (U k))
    (hne : ∀ k, (U k).Nonempty) (c : KLabel → ℝ) :
    ∃ a : KLabel →+ ℝ, (∀ k, a (.single k 1) ∈ U k) ∧
      ∀ i j, c i * a j = c j * a i → ∀ k, c i * j k = c j * i k := by
  have : ∀ k, PolishSpace (U k) := fun k => (ho k).polishSpace
  have : ∀ k, Nonempty (U k) := fun k => (hne k).to_subtype
  let L (x : (k : ℕ) → U k) := Finsupp.linearCombination ℤ (fun k => (x k).val)
  have hL (i : KLabel) : Continuous (fun x => L x i) := by
    simp only [L, Finsupp.linearCombination_apply, Finsupp.sum]
    fun_prop
  let ι := {p : KLabel × KLabel // ∃ k, c p.1 * p.2 k ≠ c p.2 * p.1 k}
  let S (p : ι) := {x | c p.val.1 * L x p.val.2 ≠ c p.val.2 * L x p.val.1}
  have hS (p : ι) : IsOpen (S p) := isOpen_ne_fun (continuous_const.mul (hL _))
    (continuous_const.mul (hL _))
  have hd (p : ι) : Dense (S p) := by
    rcases p with ⟨⟨i, j⟩, k, hk⟩
    intro x
    rw [mem_closure_iff]
    intro V hV hx
    -- If necessary, perturb one coordinate within the test open set.
    by_cases e : c i * L x j = c j * L x i
    swap
    · exact ⟨x, hx, e⟩
    let W := (Subtype.val '' ((Function.update x k) ⁻¹' V))
    have hW : W ∈ 𝓝 (x k).val := by
      apply IsOpen.mem_nhds
      · exact (ho k).isOpenMap_subtype_val _ (hV.preimage
          ((continuous_update k).comp (continuous_const.prodMk continuous_id)))
      · exact ⟨x k, by simpa using hx, rfl⟩
    obtain ⟨_, hne, y, hy, rfl⟩ :=
      (Eventually.and (eventually_mem_set.mpr self_mem_nhdsWithin) (mem_nhdsWithin_of_mem_nhds hW) :
        ∀ᶠ r in 𝓝[≠] (x k).val, r ∈ {(x k).val}ᶜ ∧ r ∈ W).exists
    refine ⟨Function.update x k y, hy, ?_⟩
    have upd (l : KLabel) : L (Function.update x k y) l =
        L x l + l k * (y.val - (x k).val) := by
      have hy' (m : ℕ) : (Function.update x k y m).val =
          (x m).val + if m = k then y.val - (x k).val else 0 := by
        by_cases h : m = k
        · subst m; simp
        · simp [h]
      simp only [L, Finsupp.linearCombination_apply, hy', zsmul_eq_mul, mul_add,
        mul_ite, mul_zero, Finsupp.sum_add, Finsupp.sum_ite_eq']
      by_cases h : l k = 0 <;> simp [h]
    change c i * L _ j ≠ c j * L _ i
    rw [upd, upd, mul_add, mul_add, e, ← mul_assoc, ← mul_assoc,
      Ne, add_right_inj, mul_left_inj' (sub_ne_zero.mpr hne)]
    exact hk
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen hS hd).nonempty
  refine ⟨(L x).toAddMonoidHom, ?_, ?_⟩
  · intro k
    simp [L, Finsupp.linearCombination_single]
  · intro i j e k
    by_contra h
    exact mem_iInter.mp hx ⟨(i, j), k, h⟩ e

open TopologicalSpace

/-- Use Baire twice. Choose a point in each of a countable collection of boxes,
fine and dense enough to give density. First pick x-coordinates avoiding all
rational linear dependencies; then y-coordinates, with slopes between independent
combinations distinct by avoidance of linear equations with real coefficients. -/
theorem alphabet_nonempty : Nonempty Alphabet := by
  let f := denseSeq ((ℝ × ℝ) × Ioi (0 : ℝ))
  obtain ⟨a, ha, ha'⟩ := choose_seq (fun k => Metric.ball (f k).1.1 (f k).2)
    (fun _ => Metric.isOpen_ball) (fun k => ⟨_, Metric.mem_ball_self (f k).2.property⟩) (fun _ => 1)
  obtain ⟨b, hb, hb'⟩ := choose_seq (fun k => Metric.ball (f k).1.2 (f k).2)
    (fun _ => Metric.isOpen_ball) (fun k => ⟨_, Metric.mem_ball_self (f k).2.property⟩) a
  refine ⟨a, b, Metric.denseRange_iff.mpr ?_, ?_, hb'⟩
  · intro x r hr
    have hf : DenseRange f := denseRange_denseSeq _
    obtain ⟨k, hk⟩ := hf.exists_dist_lt (x, ⟨r / 3, by show 0 < r / 3; positivity⟩)
      (show 0 < r / 3 by positivity)
    rw [Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Real.dist_eq, abs_lt] at hk
    refine ⟨k, (dist_triangle x (f k).1 _).trans_lt ?_⟩
    have hr' : ((f k).2 : ℝ) < 2 * (r / 3) := by
      have : -(r / 3) < r / 3 - ((f k).2 : ℝ) := hk.2.1
      linarith
    refine lt_of_lt_of_eq (add_lt_add hk.1 ((show _ < ((f k).2 : ℝ) from ?_).trans hr')) (by ring)
    rw [dist_comm, Prod.dist_eq, max_lt_iff]
    exact ⟨ha k, hb k⟩
  · intro i j h
    ext k
    simpa using ha' j i (by rw [h]) k

end

def alphabet : Alphabet := Classical.choice alphabet_nonempty

def line (i : ℕ) : TL := (Finsupp.single i 1, 0)
def plate : TL := (0, 1)

def a : TL →+ ℝ := alphabet.a.comp (AddMonoidHom.fst ..)
def b : TL →+ ℝ := alphabet.b.comp (AddMonoidHom.fst ..)
/-- Sum of K-line counts. -/
def charge : TL →+ ℤ :=
  (Finsupp.liftAddHom (fun _ => AddMonoidHom.id _)).comp (AddMonoidHom.fst ..)

def isK (l : TL) : Prop := l.1 ≠ 0
def isD (l : TL) : Prop := l.1 = 0 ∧ l.2 ≠ 0

theorem dense : DenseRange (fun i => (a (line i), b (line i))) := alphabet.dense

end TL

namespace Label

/-- Angular mode. -/
def m : Label →+ ℤ := (AddMonoidHom.snd ..).comp (AddMonoidHom.fst ..)

/-- Axial shift. -/
def h : Label →+ ℝ where
  toFun l := l.2 + Real.sqrt 2 * m l
  map_add' := by intros; simp; ring
  map_zero' := by simp

/-- Temporal label. -/
def tl : Label →+ TL := (AddMonoidHom.fst ..).comp (AddMonoidHom.fst ..)

end Label

open Analysis.AsymptoticField

/-! ## Carriers -/

namespace TL

variable [Scale]

/-- Temporal frequency. -/
def ω : TL →+ 𝓡 where
  toFun l := K * fixed (a l) + 2 * l.2 * kd
  map_zero' := by simp
  map_add' l l' := by simp [fixed_add]; ring

lemma ω_apply (l : TL) : ω l = K * fixed (a l) + 2 * l.2 * kd := rfl

/-- Main part of axial frequency. -/
def k0 : TL →+ 𝓡 where
  toFun l := K * fixed (a l) + D * fixed (b l) + l.2 * kd
  map_zero' := by simp
  map_add' l l' := by simp [fixed_add]; ring

lemma k0_apply (l : TL) : k0 l = K * fixed (a l) + D * fixed (b l) + l.2 * kd := rfl

end TL

namespace Label

/-- K-class: a nonzero multiplicity on some K-line. -/
def isK (l : Label) : Prop := TL.isK (tl l)

/-- Plate class. -/
def isD (l : Label) : Prop := TL.isD (tl l)

/-- Pure shift (including zero). -/
def low (l : Label) : Prop := tl l = 0

def idx : Label →+ KLabel := (AddMonoidHom.fst ..).comp tl
def j : Label →+ ℤ := (AddMonoidHom.snd ..).comp tl
def a : Label →+ ℝ := TL.a.comp tl
def b : Label →+ ℝ := TL.b.comp tl

/-- Sum of K-line counts. -/
def charge : Label →+ ℤ := TL.charge.comp tl

def ofTL : TL →+ Label where
  toFun l := ((l, 0), 0)
  map_zero' := rfl
  map_add' _ _ := by simp

def plate : Label := ofTL TL.plate

def shift (m : ℤ) (r : ℚ) : Label := ((0, m), r)

variable [Scale]

/-- Temporal frequency. -/
def ω : Label →+ 𝓡 := TL.ω.comp tl

lemma ω_apply (l : Label) : ω l = K * fixed (a l) + 2 * j l * kd := rfl

/-- Full axial frequency. -/
def k : Label →+ 𝓡 :=
  TL.k0.comp tl + fixedHom.toAddMonoidHom.comp h

lemma k_apply (l : Label) :
    k l = K * fixed (a l) + D * fixed (b l) + j l * kd + fixed (h l) := rfl

end Label

/-!
## Widths

Nominal (narrow) and perturbative (wide) packets. The wide envelopes have
larger bandwidth; no attempt to resolve the finite shifts spatially, but
still record them as labels to avoid a destructive projection.
-/

inductive Width where
  | narrow
  | wide
  deriving DecidableEq

variable [Scale]

abbrev Ex.Ph : ℝ := Ex.P + 5e15
abbrev Ph : 𝓡 := cpowN Ex.Ph

namespace Width

/-- Spatial carrier: wide envelopes absorb the shift. -/
def κ : Width → Label →+ 𝓡
  | narrow => Label.k
  | wide => TL.k0.comp Label.tl

/-- Temporal bandwidth. -/
def tRate : Width → ℝ
  | narrow => ‖sig‖
  | wide => ‖Om‖

theorem sig_le_tRate (w : Width) : ‖sig‖ ≤ w.tRate := by
  cases w with
  | narrow => exact le_rfl
  | wide =>
    rw [tRate, sig, Om, norm_cpowN, norm_cpowN, Real.exp_le_exp]
    norm_num [Ex.sig, Ex.g, Ex.Om]

def zMax : Width → ℝ
  | narrow => ‖rho‖
  | wide => 1

def zNum : Width → 𝓡 → ℝ
  | narrow, _ => ‖B‖
  | wide, z => if z < 0 then ‖B‖ else ‖emissionTimescale‖

def zFar : Width → ℝ
  | narrow => ‖Ph‖
  | wide => ‖P‖

end Width

/-- Axial symbol rate for envelopes. Wide packets allow unit modulations,
and in the downstream wake we don't use conormal gain up to distance T. -/
def zRate (w : Width) (z : 𝓡) : ℝ :=
  min w.zMax (w.zNum z / min w.zFar (max 1 ‖z‖))

def ZNear (w : Width) (z z' : 𝓡) : Prop := ‖z' - z‖ ≤ (zRate w z)⁻¹

/-- Earlier era of the grating, requiring stronger axial gain. -/
def Era (t : 𝓡) : Prop := ∃ s, ‖s‖ < ‖emissionTimescale‖ ∧ t ≤ -6 * emissionTimescale + s

abbrev Ex.eraR : ℝ := -0.14 - Ex.b * 0.4
abbrev eraR : 𝓡 := cpowN Ex.eraR

open Classical in
def eraRate (w : Width) (t : 𝓡) : ℝ :=
  if w = .narrow ∧ Era t then ‖eraR‖ else w.zMax

/-- Axial bandwidth, including the extra gain for narrow packets in the early era. -/
def eRate (w : Width) (t z : 𝓡) : ℝ := min (zRate w z) (eraRate w t)

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
