module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.CommonTheorem.Community
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Uniform
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Script
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Hues
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Palate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Printer

/-!
# Price-independent purchases of requests
-/


noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Vertical Oscillator OC
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L]
variable {s : Scale} {f : Frame s}
local notation "D" => FixedScene f p N

open Page

variable [Engine] [Nontrivial N] [UniformAtlasAPI] [DigitLaws]

section
variable [VerticalSystem] [VerticalSystem.Law] [TestAPI]

def Stationary (a : Apt N) (t : ℝ) : Prop :=
  ∀ (d : Patch), Tinted d.cell → ∀ h k i r b,
    Common (fun c : D => VerticalSystem.upgrade c.toLocalScene
      (program p L d.chart h k i) a t r b)

variable {a : Apt N} {t : ℝ}
variable (H : Stationary (p:=p) (L:=L) (f:=f) a t)
include H

omit [UniformAtlasAPI] in
lemma common_patch {r : Reading p L} (hr : r.Valid) (d : Patch) :
    Common (fun c : D => c.toLocalScene.test a t r d.depth) := by
  refine common_tints hr (fun d hd => ?_) d
  obtain ⟨_,_,k,y,he⟩ := hr.model' d.b
  simp_rw [test_model _ _ _ _ hr k y (he _ le_rfl)]
  refine Common.sup (Common.record _ _) (Common.all fun i => ?_)
  obtain ⟨h,hk⟩ := (ready p (k i) d.b).exists
  obtain ⟨z,hz⟩ := exists_close h (k i) (y i)
  simp_rw [test_eq_stage _ _ _ _ hk hz,stage]
  exact Common.sup (Common.record _ _) (Common.all fun j => H d hd _ _ _ _ _)
end

variable (e : Script) [@VerticalSystem.Law e.system] [@TestAPI e.system]

omit [Engine] [UniformAtlasAPI] [DigitLaws] in
lemma stretch {σ : ℝ} {c} (hd : BandCell σ c) {r : ℝ} (hr : 0 < r) :
    BandCell σ (c.dilate r) := by
  obtain ⟨l,u,hl,hlu,h⟩ := hd
  refine ⟨r*l,r*u,mul_pos hr hl,mul_lt_mul_of_pos_left hlu hr,fun q hq => ?_⟩
  have g := h _ (Cell.mem_dilate.mp hq)
  rwa [Complex.smul_im,smul_eq_mul,mul_left_comm,Set.mem_Ioo,
    lt_inv_mul_iff₀ hr,inv_mul_lt_iff₀ hr] at g

omit [DigitLaws] [@TestAPI e.system] in
lemma stationary (a : Apt N) (t : ℝ) :
    letI := e.system
    Stationary (p:=p) (L:=L) (f:=f) a t := by
  let := e.system
  rintro d ⟨σ,hs,hd⟩ h k i z b
  let P := program p L d.chart h k i
  obtain ⟨A,hA⟩ := UniformAtlasAPI.capture p a P.bit (cut := P.cut) hs
    (fun j => stretch hd (rate_pos p h j.1))
  let pr : Printer P a := ⟨A⟩
  have hc := common_printer (f:=f) pr t z b hA
  simp_rw [Printer.eq_upgrade e] at hc
  exact hc

public theorem common_theorem : @CommonTheorem e.system := by
  let := e.system
  constructor
  intro p _ N L I J _ _ _ R h s f
  refine Common.approx fun ε he => ?_
  obtain ⟨T,hT⟩ := h.approx _ (ENNReal.ofReal_pos.mpr he).ne'
  refine ⟨fun c => R.rough c.toLocalScene T, ?_, fun _ => R.rough_le _ h.toValid _, fun _ => hT _⟩
  exact Common.sup (Common.all (fun _ => Common.record _ _))
    (Common.finite T fun z => common_patch (stationary e _ _) (h.read _) z.val.2)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
