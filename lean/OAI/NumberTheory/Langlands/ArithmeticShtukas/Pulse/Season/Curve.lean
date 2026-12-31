module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.District
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Season
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Bounds
import OAI.NumberTheory.Langlands.ProductFormula

/-! Clamped dates and links in a suitable district. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Season

open ArithmeticIntersections LatticeModifications Compression Spool Filter

variable {E : GField} {J ι κ : Type}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype J]
variable {B : Base} {N : Sky finiteKit B.R} {M : Lab finiteKit}
variable {D : BandData ι κ J E} {S} {P : PlaceTower} {mtr : Meter B N}
    {hor : Region N} {w : ℝ} {z : Msg ι Unit M}
variable (m : Season D S P mtr hor w z)
variable {G : Type} (step : G → IdeleClass E) (beat : G → ℝ)
variable (time : ∀ a, ct (step a) = beat a)
variable [DecidableEq J] (j : J)

def ticketAt (s : J → G) (a : G) := m.ticket (step ∘ Function.update s j a)
def date (s : J → G) (a : G) := m.scene (step ∘ Function.update s j a)

include time
private lemma pages (s : J → G) {a} (ha : 0 ≤ beat a) :
    classes (m.ticketAt step j s a) =
      Function.update (clamp ∘ step ∘ s) j (step a) := by
  rw [ticketAt, ticket_rep]
  funext k
  by_cases e : k = j
  · simp [e,clamp,time,ha]
  · simp [e]

omit time [Fintype J] [DecidableEq J] in
private lemma ticks (x : J → Idele E) : clocks x = ct ∘ classes x := by
  funext k
  rw [clocks, ← IdeleClass.time_mk]
  rfl

lemma on_time (s : J → G) :
    ∀ᶠ a in comap beat atTop,
      (m.date step j s a).Before (D.bands.size + beat a) := by
  have t : Tendsto beat (comap beat atTop) atTop := tendsto_comap
  have w (k) := t.eventually (eventually_ge_atTop (ct ((clamp ∘ step ∘ s) k)))
  filter_upwards [t.eventually (eventually_ge_atTop 0), eventually_all.mpr w] with a ha hw
  refine D.before ha (m.ticketAt step j s a) ?_
  intro k
  rw [ticks, pages m step beat time j s ha, Function.comp_apply]
  by_cases e : k = j
  · simp [e,time]
  · simpa [e] using hw k

omit time in
private lemma zone {δ : ℝ} (hd : 0 < δ) (hz : D.Suited S) :
    ∃ V, IsOpen V ∧ (veil E S : Set (IdeleClass E)) ⊆ V ∧
      ∀ z ∈ V, Pi.mulSingle j z ∈ D.small δ := by
  let V := Pi.mulSingle j ⁻¹' interior (D.small δ)
  refine ⟨V, isOpen_interior.preimage (continuous_mulSingle (A := fun _ => IdeleClass E) j), ?_, fun _ h => interior_subset h⟩
  intro z h
  have v (k : J) : (Pi.mulSingle j z : J → IdeleClass E) k ∈ veil E S := by
    rw [Pi.mulSingle_apply]; split
    · exact h
    · exact one_mem _
  choose u hu he using fun k => mem_veil.mp (v k)
  change Pi.mulSingle j z ∈ interior (D.small δ)
  rw [← show classes u = _ from funext he]
  exact mem_interior_iff_mem_nhds.mpr (hz.nhds_small hu hd)

lemma voucher {δ r : ℝ} (hd : 0 < δ) (hr : 0 < r) :
    ∃ c : District E S, ∀ (s : J → G) (b a : G),
      (c.request step beat).low b → 2 ≤ beat a →
      ∀ (i : Cell E) (H : ℝ), c.Claim step beat b a i H →
      period i ≤ (D.bands.size + beat a)^2 ∧
        (m.date step j s b).Link (m.date step j s a) i.2 (H / r) δ := by
  obtain ⟨V,ho,hv,hsmall⟩ := zone j hd m.suited
  let c : District E S :=
    ⟨D.bands.size,D.bands.size_nonneg,min δ 1,by positivity,min_le_right ..,V,ho,hv,
     r * Real.exp (-1-D.bands.size), by positivity⟩
  refine ⟨c,fun s b a hb ha i H h => ?_⟩
  have hd' : c.jitter ≤ δ := min_le_left ..
  have pb := c.base.trans hb
  have pa : 0 ≤ beat a := by linarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h.near.trans c.slight)
  constructor
  · apply le_trans (by linarith : period i ≤ beat a + 1)
    nlinarith [D.bands.size_nonneg]
  have tick : clocks (m.ticketAt step j s b) j = beat b := by
    rw [ticks, pages m step beat time j s pb, Function.comp_apply,
      Function.update_self, time]
  refine m.suited.link h.good i.2 h.split (m.ticketAt step j s b) (m.ticketAt step j s a)
    j (tick.symm ▸ hb) hd.le ?_ ?_ ?_

  · rw [tick]
    apply (div_le_iff₀ hr).mpr
    apply h.small.trans
    change r * Real.exp _ * Real.exp _ * period i ≤ period i * _ * _
    have p : 0 < period i := Digit.logP_pos _
    rw [mul_assoc r, ← Real.exp_add,
      show period i * Real.exp (beat b-D.bands.size) * r = r * Real.exp _ * period i by ring]
    gcongr
    linarith
  · intro k
    rw [ticks,ticks,pages m step beat time j s pa,pages m step beat time j s pb]
    by_cases e : k = j
    · simpa only [e, Function.comp_apply, Function.update_self, time, ite_true] using
        h.near.trans hd'
    · simpa [e] using hd.le
  · rw [map_div, map_mul, pages m step beat time j s pa, pages m step beat time j s pb]
    convert hsmall _ h.close using 1
    funext k
    have cc (x : J → Idele E) : classes x k = IdeleClass.mk E (x k) := rfl
    rw [Pi.div_apply, Pi.mul_apply, cc, shift]
    by_cases e : k = j
    · simp [e,pin]
    · simp [e]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Season
