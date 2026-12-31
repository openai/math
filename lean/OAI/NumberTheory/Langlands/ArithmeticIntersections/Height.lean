module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochTheory.EpochAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Energization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire.Zoom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EnergyProfile
import OAI.NumberTheory.Langlands.Profile.ZoomBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Height law of epochs

Energize a stage containing good wires (possibly all rescalings of a
single wire). The height law applies in fact to **all** good wires,
via zoom and a single insertion in place of one wire. The unmodified
wires, of unbounded width, uniquely determine the energy on signals
from profiles.

We zero-pad the height law outside high widths; this then gives an
exact all-width formula on wires.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped ENNReal NNReal Topology
open Filter TimeGroup Profile Packet

variable {R : Arith} {P : PrimePlaces R}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

@[expose] public section

structure PrimeMotion.WireLaw (m : PrimeMotion P G)
    (h : ℝ → Profile G → ℝ≥0∞) (E : (TimeGroup G → ℝ) → ℝ≥0∞) : Prop
    extends HasHeightLaw h E where
  small {w} {f : Profile G} : w ≤ f.mass → h w f = 0
  slot {Q : EpochWire R G} {w} : Q.Good m w → ∀ f,
    ENNReal.ofReal w * Q.bundle.height (Q.slot f) = ENNReal.ofReal Q.bundle.rank * h w f

end

variable {E : (TimeGroup G → ℝ) → ℝ≥0∞}

def capped (E : (TimeGroup G → ℝ) → ℝ≥0∞) (w : ℝ) (f : Profile G) :=
  if f.mass < w then energyHeight E w f else 0

lemma HasHeightLaw.topless {h} (hh : HasHeightLaw h E) :
    HasHeightLaw (capped E) E := by
  have eq {w} {f : Profile G} (hw : f.mass < w) : capped E w f = h w f := by
    rw [capped,ite_eq_left hw,hh.affine _ _ hw]
  refine ⟨?_,?_,fun f w hw => ite_eq_left hw,hh.semienergy,hh.isEnergy⟩
  · intro w f b hb
    by_cases hw : f.mass < w
    · rw [eq hw] at hb
      filter_upwards [(continuous_mass.tendsto f).eventually (gt_mem_nhds hw),
        hh.lsc w f _ hb] with g hg bg
      rwa [eq hg]
    · rw [capped,ite_eq_right hw] at hb
      exact (not_lt_bot hb).elim
  · intro w f hw hn
    rw [eq hw] at hn
    obtain ⟨B,p,le,bd,j,lim,cost,_⟩ := hh.recover w f hw hn
    refine ⟨B,p,le,bd,j,lim,?_,fun _ => trivial⟩
    rw [eq hw]
    refine cost.congr' ?_
    filter_upwards [((continuous_mass.tendsto f).comp lim).eventually (gt_mem_nhds hw)]
      with n hn using (eq hn).symm

lemma signal_zoom_cost (he : Semienergy E) (z : TimeGroup G) (f : Profile G) :
    E (f.zoom z).signal = ENNReal.ofReal (scale z)⁻¹ * E f.signal := by
  rw [signal_zoom, he.profile_smul,he.profile_left]
  congr 1
  rw [scale,← Real.exp_neg]
  change ENNReal.ofReal _ ^ 2 = _
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le,sq,← Real.exp_add]
  congr 2
  ring

lemma cap_zoom (he : Semienergy E) (z : TimeGroup G) (w : ℝ) (f : Profile G) :
    capped E (w * scale z) (f.zoom z⁻¹) = ENNReal.ofReal (scale z) * capped E w f := by
  have pos := scale_pos z
  simp only [capped,mass_zoom,scale_inv,div_inv_eq_mul,mul_lt_mul_iff_of_pos_right pos]
  split
  · rw [energyHeight,mass_zoom,moment_zoom,signal_zoom_cost he,scale_inv,div_inv_eq_mul,inv_inv,
      energyHeight,mul_add,← ENNReal.ofReal_mul pos.le]
    congr 2
    ring
  · rw [mul_zero]

def Billed (E : (TimeGroup G → ℝ) → ℝ≥0∞) (Q : EpochWire R G) (w : ℝ) :=
  ∀ f : Profile G,
    ENNReal.ofReal w * Q.bundle.height (Q.slot f) = ENNReal.ofReal Q.bundle.rank * capped E w f

lemma Billed.of_zoom (he : Semienergy E) {Q : EpochWire R G} {z : TimeGroup G} {w : ℝ}
    (b : Billed E (Q.zoom z) (w * scale z)) :
    Billed E Q w := by
  intro f
  have eq := b (f.zoom z⁻¹)
  rw [EpochWire.slot_zoom,zoom_zoom,mul_inv_cancel,zoom_one,cap_zoom he, mul_comm w,
    ENNReal.ofReal_mul (scale_pos _).le,mul_assoc] at eq
  rw [mul_left_comm (ENNReal.ofReal (Q.zoom z).bundle.rank)] at eq
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr (scale_pos z))
    ENNReal.ofReal_ne_top).mp eq

variable {m : PrimeMotion P G} {Q : EpochWire R G}

lemma Billed.unique {w} (g : Q.Good m w) {D} (b : Billed E Q w) (b' : Billed D Q w)
    {f : Profile G} (fit : f.mass < w) : E f.signal = D f.signal := by
  have eq := (b f).symm.trans (b' f)
  rw [ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr g.rank_pos)
    ENNReal.ofReal_ne_top, capped,capped,ite_eq_left fit,ite_eq_left fit,
    energyHeight,energyHeight, ENNReal.add_right_inj ENNReal.ofReal_ne_top] at eq
  exact eq

lemma Billed.congr {w} {D} (b : Billed E Q w)
    (e : ∀ f : Profile G, E f.signal = D f.signal) :
    Billed D Q w := by
  intro f
  rw [b f]
  simp only [capped,energyHeight,e]

lemma slot_small {w} (g : Q.Good m w) {f : Profile G} (hw : w ≤ f.mass) :
    Q.bundle.height (Q.slot f) = 0 := by
  have top : Q.slot f = ⊤ := by
    refine eq_of_le_of_rk_ge le_top ?_
    have r := g.slot_rank f
    rw [min_eq_left ((one_le_div g.width_pos).mpr hw),mul_one] at r
    exact ((Sb.rk_top Q.bundle.gen).trans r.symm).le
  rw [top,Arith.Bundle.height,Arith.Bundle.d_top,g.neutral.deg]
  simp

variable [T2Space G] [SecondCountableTopology G]
variable [Arith.Ambient R] [EpochTheory] [Packet.Energization]

lemma family_energy (hv : m.Valid) (hh : m.Horizon)
    (F : ℕ → EpochWire R G) (good : ∀ n, (F n).Good m (levelWidth n)) :
    ∃ E, HasHeightLaw (capped E) E ∧ ∀ n, Billed E (F n) (levelWidth n) := by
  obtain ⟨S,T,ind,price⟩ := EpochTheory.stage hv hh F good
  obtain ⟨h,E,law⟩ := Energization.exists_energized T ind
  refine ⟨E,law.toHasHeightLaw.topless, fun n f => ?_⟩
  rw [capped]
  split
  · rename_i fit
    let p : Pack := ⟨n,default⟩
    rw [←law.affine _ _ fit]
    change ENNReal.ofReal p.size * (F p.level).bundle.height _ = _ * h p.size f
    rw [price p f, ←law.slot_eq 0 p, mul_left_comm]
  · rename_i hw
    rw [slot_small (good n) (le_of_not_gt hw),mul_zero,mul_zero]

public theorem PrimeMotion.Valid.existsWireLaw (hv : m.Valid) (hh : m.Horizon)
    {w : ℝ} (hq : Q.Good m w) :
    ∃ h E, m.WireLaw h E := by
  let F (n) := Q.resize (levelWidth n / w)
  have good n : (F n).Good m (levelWidth n) :=
    hq.resize_div (by exact_mod_cast levelWidth_pos n)
  obtain ⟨E,law,b⟩ := family_energy hv hh F good
  refine ⟨_, E, law, fun hw => ite_eq_right (not_lt_of_ge hw), ?_⟩
  intro U v g
  change Billed E U v
  let z : TimeGroup G := (Multiplicative.ofAdd (Real.log v⁻¹),1)
  have eq : v * scale z = levelWidth 0 := by
    change v * Real.exp (Real.log v⁻¹) = (1:ℕ)
    rw [Real.exp_log (inv_pos.mpr g.width_pos), mul_inv_cancel₀ g.width_pos.ne', Nat.cast_one]
  let H := Function.update F 0 (U.zoom z)
  have valid n : (H n).Good m (levelWidth n) := by
    by_cases hz : n = 0
    · rw [hz,←eq]
      simpa [H] using g.zoom z
    · simpa [H,hz] using good n
  obtain ⟨D,_,b'⟩ := family_energy hv hh H valid
  have bz := b' 0
  rw [show H 0 = U.zoom z by simp [H], ←eq] at bz
  refine Billed.of_zoom law.semienergy (bz.congr fun f => ?_)
  obtain ⟨n,nfit⟩ := exists_nat_gt f.mass
  have bp := b' (n+1)
  rw [show H (n+1) = F (n+1) by simp [H]] at bp
  exact Billed.unique (good _) bp (b _) (by simp [levelWidth]; linarith)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
