module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PhaseKit
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase.FinancingPolarPhasePlan
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Integer
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Paying both phase plans

Verification of the angle-response criterion (`Fund`) on
the concrete E and P phase rosters. P-only and combined plans.

* P: test with the polar direction (1, 1, 0) or (0, 1, 0).
  Within a slot two angles either separate by direction
  or have responses many powers apart, beyond the angular rate.
* E: test radially except on the tilt. There is no problem with
  responses of *different* slots: key-key and main-main pairs are
  separated by wavelength, and key-main are separated even more.
* Angular period descent holds throughout because each azimuthal
  coefficient is an integer multiple of the denominator used
  when rounding the wavelength.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.PolarPhase

open Analysis.AsymptoticField Set Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale] [p : Params]

open Polar NonlinearStack Plan

omit p in
lemma wavelength_pass {u a : 𝓡} (ha : a ≠ 0) (w)
    (hu : u / a ∈ cInt) : 2 * cpi / wavelength a w * u ∈ cInt := by
  convert mul_mem (cceil_mem (a * cpowN w)) hu using 1
  rw [wavelength]
  field_simp [cpi_ne_zero, ha]

omit p in
lemma dot_bound {u v : AsymptoticVector3} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖u ⬝ᵥ v‖ ≤ 1 :=
  (norm_dotProduct_le ..).trans (by trop [hu, hv])

lemma spatial_box {lo mid hi : ℚ} (j : Fin 3)
    (a : pr lo ≤ pr mid) (b : pr mid ≤ pr hi) :
    ‖spatial lo mid j‖ ∈ Icc (pr lo) (pr hi) := by
  rw [norm_spatial]
  split
  · exact ⟨a, b⟩
  · exact ⟨le_rfl, a.trans b⟩

lemma spatial_pos (h z j) : 0 < spatial h z j := by fin_cases j <;> exact cpowN_pos _

namespace P

/-- Channel of the polar tester. -/
def side : KP → Bool
  | .tilt | .base | .mixed => true
  | _ => false

def wand (s : Bool) : AsymptoticVector3 :=
    if s then asymptoticUnitVec 1 else asymptoticUnitVec 0 + asymptoticUnitVec 1
def test (k : KP) := wand (side k)

/-- High power on a probe. -/
def high : KP → Bool
  | .main _ | .base => true
  | _ => false

abbrev rich := Real.exp (2.56 * p.B 360)

abbrev pw (k) := ‖wave k ⬝ᵥ test k‖
abbrev en (k) := pw k / ‖ell (slot k).castSucc‖

omit p in
lemma test_two (k) : test k 2 = 0 := by unfold test wand; split <;> simp [asymptoticUnitVec]

omit p in
lemma test_bound (k) : ‖test k‖ ≤ 1 := by
  unfold test wand; split <;> trop
    [norm_asymptoticUnitVec (d := 3) 0, norm_asymptoticUnitVec (d := 3) 1]

lemma testX (k) :
    wave k ⬝ᵥ (asymptoticUnitVec 0 + asymptoticUnitVec 1) =
    match k with
    | .main i => if i = 1 ∨ i = 5 then 1 else -α
    | .keyI | .key => -(Δ * α)
    | _ => 0 := by
  cases k <;> simp [wave, dotProduct_add, asymptoticUnitVec, k₀, Z, β]
  split_ifs <;> simp

lemma testY (k) :
    wave k ⬝ᵥ asymptoticUnitVec 1 =
    match k with
    | .main i => if i = 3 then -α else 0
    | .keyI | .key => 0
    | .tilt => α
    | .base => 1
    | .mixed => Δ * α := by
  cases k <;> simp [wave, asymptoticUnitVec, k₀, Z, β]
  split_ifs <;> simp_all

lemma passes (k) :
    2 * cpi / ell (slot k).castSucc * wave k 1 ∈ cInt := by
  have n := B_pos.ne'
  refine wavelength_pass (inv_ne_zero (pow_ne_zero _ n)) _ ?_
  have a : α * B ^ 4 = B := by unfold α; field_simp
  rw [show wave k 1 = wave k ⬝ᵥ asymptoticUnitVec 1 by simp [asymptoticUnitVec], testY]
  split <;> simp [mul_assoc, a, B_int, Δ_int, pow_mem B_int]
  split <;> simp [B_int]

variable [Separated p]

lemma wave_bound (k) : ‖wave k‖ ≤ 1 := by
  have x := norm_asymptoticUnitVec (d := 3) 0
  have z : ‖Z‖ = 1 := norm_asymptoticUnitVec _
  have k₀ : ‖k₀‖ ≤ 1 := by rw [P.k₀]; trop [x, z, norm_B]
  have β : ‖β‖ ≤ 1 := by rw [P.β]; trop [x, norm_asymptoticUnitVec (d := 3) 1]
  unfold wave
  split
  · split
    · exact x.le
    · split
      · trop [k₀, β, norm_B]
      · exact k₀
  all_goals trop [k₀, β, norm_B, norm_Δ]

omit [Separated p] in
/-- Wrapper for diagonal response read off in probe slots vs other slots. -/
lemma price (k) :
    pw k =
      if slot k = 1 ∨ slot k = 5 then (if high k then 1 else ‖Δ * α‖) else ‖α‖ := by
  cases k <;> dsimp [pw, test, side, slot, high, wand] <;>
    simp only [testX, testY] <;> simp
  split <;> simp

omit [Separated p] in
lemma off (k) (h : slot k ≠ 3) :
    wave k ⬝ᵥ wand (!(side k)) = 0 := by
  cases k <;> dsimp [wand, side] <;> simp only [testX, testY]
  exact ite_eq_right h

lemma power (k) : (pr 360.5)⁻¹ ≤ pw k := by
  rw [price]
  split_ifs <;> trop [norm_B, norm_Δ]

/-- Single-slot triangularity. Same channel forces probe high/low,
paid by response separation; opposite channel has zero cross-response. -/
lemma in_slot {k l} (eq : slot l = slot k) (n : l ≠ k) (h : pw l ≤ pw k) :
    rich * ‖wave l ⬝ᵥ test k‖ < pw k := by
  have classify : ∀ a b, slot b = slot a → b ≠ a →
      slot b ≠ 3 ∧ (side a = side b → (slot a = 1 ∨ slot a = 5) ∧ high a ≠ high b) := by
    decide
  obtain ⟨ns, hp⟩ := classify k l eq n
  have neg : ∀ a b : Bool, a ≠ b → a = !b := by decide
  by_cases s : side k = side l
  · rw [show test k = test l from congrArg wand s]
    change rich * pw l < pw k
    obtain ⟨probe, opp⟩ := hp s
    rw [price, price, eq, ite_eq_left probe, ite_eq_left probe, neg _ _ opp] at h ⊢
    cases a : high l <;> simp [a] at h ⊢ <;> trop [h, norm_B, norm_Δ]
  · rw [test, neg _ _ s, off l ns]
    trop [power k]

lemma pair {k l} (n : l ≠ k) (h : en l ≤ en k) :
    rich * ‖wave l ⬝ᵥ test k‖ / ‖ell (slot l).castSucc‖ < en k := by
  have L := norm_ell (slot l).castSucc
  have K := norm_ell (slot k).castSucc
  rcases lt_trichotomy (slot l) (slot k) with lt | eq | gt
  · trop [power k, dot_bound (wave_bound l) (test_bound k), L, K,
      step (Fin.castSucc_lt_castSucc_iff.mpr lt)]
  · unfold en at *
    rw [eq] at h ⊢
    have a := in_slot eq n (by trop [h, K])
    trop [a, K]
  · trop [h, power l, dot_bound (wave_bound k) (test_bound k), L, K,
      step (Fin.castSucc_lt_castSucc_iff.mpr gt)]

/-! ## Fund P-only -/

abbrev fund : Fund KP 5 where
  H := pr 479
  minH := pr 435
  maxDa := pr 361
  overhead := p.B 362
  crew _ := localCost
  rich _ := rich
  wand := test

lemma funded : plan.Funded fund where
  terms := terms_ok
  ell_pos := ell_pos
  dx_pos := spatial_pos _ _
  da_pos _ := cpowN_pos _
  dx j := spatial_box j (by trop []) (by trop [])
  wave := wave_bound
  bounds := by refine ⟨?_, ?_, ?_⟩ <;> trop []
  crew i := by
    simp only [plan, terms]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> trop []
  rate k := by
    simp only [plan]
    refine ⟨?_, ?_, ?_⟩ <;> trop []
  window i := by
    simp only [plan, terms]
    refine ⟨?_, ?_, ?_⟩ <;> trop [rungs i, norm_ell i]
  spacing {i j} h := by
    simp only [plan, terms]
    trop [step (Fin.castSucc_lt_castSucc_iff.mpr h), rungs j.castSucc,
      norm_ell i.castSucc, norm_ell j.castSucc]
  integral := passes
  horizontal := test_two
  wand := test_bound
  power k := le_trans (by trop []) (power k)
  pair := pair

variable {b : Banner KP 5} (hb : Surface plan b)
include hb

lemma stablePitch (i) (m) (hi : ∀ k, m k ∈ cInt)
    (hr : ∀ k, ‖m k‖ ≤ rich)
    (hs : ∀ k, i < slot k → m k = 0)
    (ha : ∃ k, slot k = i ∧ m k ≠ 0) :
    StablePitch b i m where
  high x hx := by
    obtain ⟨k, e, n⟩ := ha
    have t : pw k ≤ _ := funded.high hb (hb.annulus.zone hx) hi hr e n
    trop [t, power k]
  axial := by
    refine ⟨b.ell i.castSucc * ∑ k, m k * plan.slope k 2, fun x _ => ?_⟩
    simp [LayerMatching.pitch, Funded.axial hb, Finset.sum_apply]
  jet x hx := (funded.jet_pitch hb hr hs (hb.annulus.zone hx)).mono (by trop [])
  lip x hx y hy :=
    (Funded.zone_lip (funded.reg_pitch hb i m)
      (fun _ => funded.jet_pitch hb hr hs) (hb.annulus.zone hx) (hb.annulus.zone hy)).trans
      (by trop [])

lemma ticket (stable : b.Stable (pr 443)⁻¹) : VorticityClearance.Ticket b where
  ok := funded.ok hb
  region := hb.annulus.region
  thick := hb.annulus.thick
  long i := by
    simp only [VorticityClearance.length, hb.uses.ell, plan, terms]
    trop [rungs i.castSucc, norm_ell i.castSucc]
  short i := by
    simp only [VorticityClearance.length, hb.uses.ell, plan, terms]
    trop [rungs i.castSucc, norm_ell i.castSucc]
  gap {i j} h := by
    simp only [VorticityClearance.length, hb.uses.ell, plan, terms]
    trop [step (Fin.castSucc_lt_castSucc_iff.mpr h),
      norm_ell i.castSucc, norm_ell j.castSucc]
  stable hx := stable hx
  chart _ := funded.chart hb
  axial k := ⟨_, fun x _ => Funded.axial hb k x⟩
  pitch k x hx := by
    rw [VorticityClearance.length]
    have sub : VorticityClearance.Ticket.pitchDirs ⊆ elbow :=
      Metric.closedBall_subset_closedBall (by trop [])
    exact (((funded.quote hb).grad k x hx).mono_set sub).mono (by trop [])
  triangular := funded.triangular hb (fun k => le_trans (by trop []) (power k)) (fun _ => le_rfl)

lemma facts : Facts b where
  toQuote := funded.quote hb
  signalP := signalP hb
  pitch := stablePitch hb
  rx := ticket hb
  warrant hd hg hv := by
    refine funded.warrant hb (by rw [KP.card]; decide) (by decide) hd hg hv ?_
    intro i _ _ m _ _ supp ne
    obtain ⟨k, hk⟩ := Function.ne_iff.mp ne
    rw [hb.uses.slot] at supp
    exact ⟨k, not_ne_iff.mp (mt (supp k) hk), hk, le_trans (by trop []) (power k)⟩

end P

/-! ## E -/

namespace E

def test : KE → AsymptoticVector3
  | .tilt => asymptoticUnitVec 1
  | _ => asymptoticUnitVec 0

abbrev rich (i : ES) := pr (row i).da

abbrev pw (k) := ‖wave k ⬝ᵥ test k‖
abbrev en (k) := pw k / ‖ell (slot k)‖

omit p in
lemma test_two (k) : test k 2 = 0 := by cases k <;> simp [test, asymptoticUnitVec]

omit p in
lemma test_bound (k) : ‖test k‖ ≤ 1 := by cases k <;> simp [test, norm_asymptoticUnitVec]

lemma passes (k) :
    2 * cpi / ell (slot k) * wave k 1 ∈ cInt := by
  have n : α ≠ 0 := inv_ne_zero (cpowN_pos _).ne'
  refine wavelength_pass n _ ?_
  cases k <;> simp [wave, Z, asymptoticUnitVec, n]

lemma main (i) : pw (.main i) = 1 := by simp [pw, wave, test, asymptoticUnitVec]
lemma key (j) : pw (.key j) = (pr 329.5)⁻¹ / pr 401 := by
  simp only [pw, wave, test, smul_dotProduct]
  simp [Z, asymptoticUnitVec]
  trop [norm_meshInv]
lemma tilt : pw .tilt = (pr 365)⁻¹ := by simp [pw, wave, test, α, asymptoticUnitVec]

variable [Separated p]

lemma wave_bound (k) : ‖wave k‖ ≤ 1 := by
  have b := norm_asymptoticUnitVec (d := 3)
  have z : ‖Z‖ = 1 := b 2
  cases k <;> simp only [wave] <;> trop [b 0, b 1, z, norm_meshInv]

lemma power (k) : (pr 401.5)⁻¹ ≤ pw k := by
  cases k <;> simp only [main, key, tilt] <;> trop []

lemma pos (k) : 0 < en k := by trop [power k, norm_ell (slot k)]

/-- Separation paying angular rates. -/
lemma space {i j} (lt : i < j) : rich i * ‖ell j‖ < ‖ell i‖ := by
  trop [step lt, rungs i, rungs j, norm_ell i, norm_ell j]

lemma same {k l} (h : en l ≤ en k) (n : slot l ≠ slot k) (e : pw l = pw k) :
    rich (slot l) * pw l / ‖ell (slot l)‖ < en k := by
  rcases n.lt_or_gt with lt | gt
  · trop [space lt, e, pos l, pos k]
  · trop [h, space gt, e, pos l, pos k, rungs (slot k)]

/-- Even the fastest key, paying its angular rate, loses to
every main angle. -/
lemma key_low (i j) :
    rich j.succ * pw (.key j) / ‖ell j.succ‖ < en (.main i) := by
  rw [key, en, main, slot]
  trop [rungs j.succ, rungs i, norm_ell i, norm_ell j.succ]

lemma pair {k l} (n : l ≠ k) (h : en l ≤ en k) :
    rich (slot l) * ‖wave l ⬝ᵥ test k‖ / ‖ell (slot l)‖ < en k := by
  cases k <;> cases l
  case main.main => exact same h (by simpa [slot] using n) (by rw [main, main])
  case key.key => exact same h (by simpa [slot] using n) (by rw [key, key])
  case main.key => exact key_low _ _
  case key.main j i =>
    exfalso
    change en (.main i) ≤ pw (.key j) / ‖ell j.succ‖ at h
    trop [h, key_low i j, rungs j.succ]
  case tilt.tilt => exact False.elim (n rfl)
  all_goals
    refine lt_of_eq_of_lt ?_ (pos _)
    simp [wave, test, Z, asymptoticUnitVec]

end E

/-! ## Combine -/

namespace EP

variable [Separated p]

lemma cross (l k) {v} (hv : ‖v‖ ≤ 1) :
    E.rich (E.slot l) * ‖E.wave l ⬝ᵥ v‖ / ‖E.ell (E.slot l)‖ < P.en k := by
  trop [E.norm_ell (E.slot l), E.rungs (E.slot l), dot_bound (E.wave_bound l) hv, P.power k,
    P.norm_ell (P.slot k).castSucc, P.rungs (P.slot k).castSucc]

abbrev fund : Fund K 16 where
  H := pr 429
  minH := pr 407
  maxDa := pr 400
  overhead := p.B 400
  crew := localCost
  rich := Sum.elim (E.rich ∘ E.slot) (fun _ => P.rich)
  wand := Sum.elim E.test P.test

lemma pair {k l} (n : l ≠ k) (h : plan.energy fund l ≤ plan.energy fund k) :
    fund.rich l * ‖plan.wave l ⬝ᵥ fund.wand k‖ / ‖plan.waveLength l‖ <
      plan.energy fund k := by
  cases k <;> cases l <;> simp only [energy, len_E, len_P] at h ⊢
  · exact E.pair (by simpa using n) h
  · rename_i k l
    exfalso
    change P.en l ≤ E.en k at h
    trop [h, cross k l (E.test_bound k), E.rungs (E.slot k)]
  · exact cross _ _ (P.test_bound _)
  · exact P.pair (by simpa using n) h

omit [Scale] [Separated p] in
lemma crew_E (i : ES) : localCost (embE i) = p.B (E.row i).crew := by simp [localCost]
omit [Scale] [Separated p] in
lemma crew_P (i : PS) : localCost (embP i) = P.localCost := by simp [localCost]

lemma spacing {i j : Slot 16} (h : i < j) :
    ‖terms.ell j.castSucc‖ * Real.exp (localCost i + terms.a j.castSucc) ≤
      ‖terms.ell i.castSucc‖ := by
  induction i using cases <;> induction j using cases
  · rename_i i j
    rw [ell_E, ell_E, crew_E, a_E]
    trop [E.norm_ell i, E.norm_ell j, E.step (show i < j from h), E.rungs i, E.rungs j]
  · rename_i i j
    rw [ell_E, node_embP, ell_P, crew_E, a_P]
    trop [E.norm_ell i, P.norm_ell j.castSucc, E.rungs i, P.rungs j.castSucc]
  · simp [embE, embP, Fin.lt_def] at h; omega
  · rename_i i j
    rw [node_embP, node_embP, ell_P, ell_P, crew_P, a_P]
    have e : i < j := Nat.lt_of_add_lt_add_left (show 11 + i.val < 11 + j.val from h)
    trop [P.norm_ell i.castSucc, P.norm_ell j.castSucc,
      P.step (Fin.castSucc_lt_castSucc_iff.mpr e), P.rungs j.castSucc]

lemma funded : plan.Funded fund where
  terms := terms_ok
  ell_pos := ell_pos
  dx_pos := spatial_pos _ _
  da_pos k := by cases k <;> exact cpowN_pos _
  dx j := spatial_box j (by trop []) (by trop [])
  wave k := by cases k; exact E.wave_bound _; exact P.wave_bound _
  bounds := ⟨le_rfl, by trop [], le_rfl⟩
  crew i := by
    simp only [plan]
    induction i using cases with
    | e i =>
      rw [crew_E, p_E]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> trop [E.rungs i]
    | p =>
      rw [crew_P, p_P]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> trop []
  rate k := by
    cases k with
    | inl k =>
      simp only [plan, slot, Sum.elim_inl, Function.comp_apply, crew_E]
      refine ⟨?_, ?_, ?_⟩ <;> trop [E.rungs (E.slot k)]
    | inr k =>
      simp only [plan, slot, Sum.elim_inr, crew_P]
      exact P.funded.rate k
  window i := by
    simp only [plan]
    refine ⟨?_, ?_, ?_⟩ <;> trop [norm_ell i, rungs i]
  spacing := spacing
  integral k := by
    cases k
    · rw [len_E]; exact E.passes _
    · rw [len_P]; exact P.passes _
  horizontal k := by cases k; exact E.test_two _; exact P.test_two _
  wand k := by cases k; exact E.test_bound _; exact P.test_bound _
  power k := by cases k; exact E.power _; exact P.funded.power _
  pair := pair

lemma facts {b : Banner K 16} (hb : Surface plan b) : Facts b where
  toQuote := funded.quote hb
  signalE := signalE hb
  signalP := signalP hb
  warrant hd hg hv license := by
    have card : Fintype.card K ≤ 128 := by simp [KE.card, KP.card]
    refine funded.warrant hb card (by decide) hd hg hv ?_
    intro i
    induction i using cases with
    | e i =>
      intro x θ m hx gate supp ne
      refine ⟨.inl (.main i), rfl, license _ _ _ _ hx gate supp ne, ?_⟩
      change Real.exp (-localCost _) * pr 291 ≤ E.pw (.main i)
      rw [crew_E, E.main]
      trop [E.rungs i]
    | p i =>
      intro x θ m hx gate supp ne
      obtain ⟨k, hk⟩ := Function.ne_iff.mp ne
      rw [hb.uses.slot] at supp
      have e := not_ne_iff.mp (mt (supp k) hk)
      refine ⟨k, e, hk, ?_⟩
      cases k with
      | inl k =>
        have g : (E.slot k).val = 11 + i.val := congrArg Fin.val e
        omega
      | inr k =>
        change Real.exp (-localCost _) * pr 291 ≤ P.pw k
        rw [crew_P]
        trop [P.power k]

end EP

omit [Scale] p

public theorem kit : Kit where
  axes := Polar.axes
  ep := EP.facts
  rp := P.facts

end PressureFeedback.PolarPhase

end

end OAI.MathematicalPhysics.NavierStokes
