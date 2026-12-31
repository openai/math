module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Helm.Roster
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Rudder.Helmsman
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.LeafOps
import OAI.Analysis.NormEstimates.Absorption

/-!
# Pressure estimates for rough leaves

Take both watches:
* Cast and RF comparison, with or without actuator and stress.
* Obtain full rough control via RR.
* Pressure bootstrap: absorb the velocity error.

This proves `Rated` (all campaign calls) and `Twin` (coercivity).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Relay

open Analysis.AsymptoticField Set Filter PressureFeedback LocalProgram PressureLaw
open scoped FastCol

/-! ## Pulse removal on the short watch -/

section
open scoped Matrix Matrix.Norms.Elementwise

variable [Scale] {g : Deck}

namespace Deck

lemma Costs.at {f : Pt → AsymptoticVector3} {C : ℝ} (h : g.Costs f C)
    {t x} (ht : t ∈ g.span) (hx : x ∈ g.W) (small : g.delta (t, x) ≤ 1) (θ) :
    ‖f (t, x, θ)‖ ≤ C := by
  let v := intervalIntegral 0 1 (cycle f (t, x, θ))
  obtain ⟨ha, hb⟩ := h t ht x hx θ
  have hd : ‖f (t, x, θ) - v‖ ≤ C :=
    hb.trans (mul_le_of_le_one_left ((norm_nonneg _).trans ha) small)
  rw [← sub_add_cancel (f (t, x, θ)) v]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hd ha)

end Deck

variable [param : Params] {e : Ship} {p : Post} {l : Leaf} {b h : ℝ}

lemma cycle_defect_ni (c : Candidate g b h p l) (pos : e.Pose g b)
    {t x} (ht : t ∈ g.span) (hx : x ∈ g.W) (θ) :
    NearlyInternal (Deck.cycle (l.defect g 0) (t, x, θ)) := by
  have hpt : NearlyInternal (fun ξ => Deck.roll (t, x, θ) ξ) :=
    Deck.regular_roll.ni.after ((NearlyInternalOn.const _).prod .id)
  have hni := hpt.snd
  have mem : MapsTo (Deck.roll (t, x, θ)) univ (g.labels b) :=
    fun _ _ => ⟨g.span_subset_sea b ht, hx, trivial⟩
  unfold NearlyInternal Deck.cycle Leaf.defect
  refine ((c.k.reg.ni.comp hpt mem).add
    ((pos.B.reg.ni.comp hpt mem).mulVec ?_)).sub (.const _)
  refine NearlyInternalOn.intervalIntegral_const ?_
  exact c.a.reg.ni.comp
    (.prod NearlyInternalOn.id.snd (hni.comp NearlyInternalOn.id.fst (mapsTo_univ ..)))
    (fun q hq => ⟨g.span_subset_sea b
      (Icc_subset_Icc_right ht.2 ((uIcc_of_le ht.1) ▸ hq.2)), hx, trivial⟩)

lemma Candidate.remove (c : Candidate g b h p l) (growth : e.Grows g) (pos : e.Pose g b)
    {pulse : Pt → AsymptoticVector3} {ε d : ℝ}
    (nud : ∀ t ∈ g.span, ∀ x ∈ g.W, ∀ θ, ‖pulse (t, x, θ)‖ ≤ ε)
    (paid : g.Costs (l.defect g pulse) d) :
    (g.skim e.early).Costs (l.defect (g.skim e.early) 0) (max d ε) := by
  intro t ht x hx θ
  have ht' := Deck.skim_span growth.early ht
  have hs : g.delta (t, x) ≤ 1 := by
    rw [growth.delta, growth.low x t ht.2, Real.exp_le_one_iff]
    exact sub_nonpos_of_le (half_pos (param.B_pos _)).le
  have bound (a : Ang) : ‖l.defect g 0 (t, x, a)‖ ≤ max d ε := by
    have hsum : l.defect g 0 (t, x, a) = l.defect g pulse (t, x, a) + pulse (t, x, a) := by
      rw [Leaf.defect, Pi.zero_apply, sub_zero, Leaf.defect, sub_add_cancel]
    rw [hsum]
    trop [paid.at ht' hx hs a, nud t ht' x hx a]
  have hav : ‖intervalIntegral 0 1 (Deck.cycle (l.defect g 0) (t, x, θ))‖ ≤ max d ε :=
    norm_intervalIntegral_le_unit
      ((cycle_defect_ni c pos ht' hx θ).mono (subset_univ _)) (fun _ _ => bound _)
  refine ⟨hav, ?_⟩
  change _ ≤ 1 * max d ε
  rw [one_mul, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (bound _) (by rw [norm_neg]; exact hav))

end

/-! ## Running both trials -/

open Helm

section
variable [Scale] [Params] [Helm]

abbrev brief := deck.skim tailI

/-- Both watches at one time collar and frequency cutoff. -/
structure Issued [Panelist] (b h : ℝ) : Prop where
  high : High deck (fun x => ship.focus (x 2)) h
  whole {β d} : Play β d → Nudge deck (dial β d) ∧ Rough deck b h here (dial β d)
  short : Rough brief b h here (Call.hush skim)
  peel {m ε p l δ} : (∀ t ∈ deck.span, ∀ x ∈ deck.W, ∀ θ, ‖m (t, x, θ)‖ ≤ ε) →
    Candidate deck b h p l → deck.Costs (l.defect deck m) δ →
    Candidate brief b h p l ∧ brief.Costs (l.defect brief 0) (max δ ε)

def Tried [Panelist] : Prop := ∀ᶠ b in atTop, ∀ᶠ h in atTop, Issued b h

end

section
open SymbolAlgebra Vertical

wvariable Sailing Checked Accepted Fitted
  HarmonicTransfer.FarApart RRTheory
variable [NearlyInternal.ColKernelTheory]

/-- Rough read and high certificate. Voyage can use any Echo play
matched to the call; on the skim it requires no supplied play. -/
theorem run : Tried := by
  obtain ⟨_, _, m⟩ := Sailing.manifest
  have r := Sailing.ready
  filter_upwards [Rudder.watches r Sailing.depot m, Sailing.paint] with b v paint
  obtain ⟨turn, path⟩ := Checked.path
  have ay := RRTheory.ayes (FinalInsertion.score true) r path b v.clearance paint
  obtain ⟨_, _, _, cast, go⟩ := v.whole
  obtain ⟨u, high⟩ := ay.full cast
  have stop : tailI = ship.early := Fitted.early.symm
  filter_upwards [eventually_ge_atTop vert] with h hh
  refine ⟨high h hh, ?_, ?_, ?_⟩
  · intro β d play
    have k := Accepted.admits b _ ⟨r.start.le.trans r.early, le_rfl⟩ cast
    obtain ⟨_, offer⟩ := Accepted.answers b play cast
    have price : 0 ≤ (dial β d).price := mul_nonneg (Real.exp_pos _).le play.nonneg
    obtain ⟨small, low⟩ := go ⟨u.weak, u.solo, k⟩ _ _ offer price
    exact ⟨small, u.rough (Accepted.vertically play) low h hh⟩
  · obtain ⟨_, _, _, cast, go⟩ := v.short
    have k := Accepted.admits b _ ⟨r.start.le, r.early⟩ cast
    have u := ay.skim cast
    have low := go ⟨u.weak, u.solo, k⟩
    unfold brief skim
    rw [stop]
    exact u.rough ⟨b, 0, Deck.Symbol.const _, fun _ _ => rfl⟩ low h hh
  · intro m ε p l δ small c paid
    unfold brief
    rw [stop]
    exact ⟨c.skim r.early, c.remove r.toGrows v.clearance.toPose small paid⟩

end

/-! ## Pressure cap absorption -/

section
variable [Scale]
variable [e : Params] [HarmonicTransfer.FarApart]

abbrev penalty := cost 879 / cost 846

omit [Scale] in
theorem err_le {d δ : ℝ} (hδ : 0 ≤ δ) :
    cost 813 * (Real.exp (-e.B 815) * max (cost 813 * d) (penalty * δ)) ≤
      max ((cost 814)⁻¹ * d) (cost 879 * δ) := by
  trop [hδ]

/-- Combine a rough read with pressure cap estimates (same stress law).
The cleared velocity improves its own bound: at a cost B covering
defect and inputs, its equation error is cheap enough to improve B
through the cap estimate. Absorb; both the leaf estimate and the
exterior and challenge bounds can now use this threshold.
-/
theorem lock {g : Deck} {c : Call} {Y b h k β p l Want} {d δ : ℝ}
    (caps : Caps g.toDesk Y k β d c.law) (hd : 0 ≤ d) (price : c.price ≤ cost 813 * d)
    (read : Rough g b h Y c)
    (hc : Candidate g b h p l) (hδ : 0 ≤ δ) (paid : g.Costs (l.defect g c.pulse) δ)
    (challenge : Challenge g.toDesk Y p d k β Want) :
    l.Costs g (cost 846 * max (cost 813 * d) (penalty * δ)) ∧
    ∀ extra : ℝ, (cost 814)⁻¹ * d ⊔ cost 879 * δ ≤ extra →
      Exterior g.toDesk Y p (cost 813 * d ⊔ extra) ∧ Want extra := by
  let X := max (cost 813 * d) (penalty * δ)
  have base : cost 813 * d ≤ X := le_max_left ..
  have cutoff : cost 878 * δ ≤ X := le_max_of_le_right (by trop [hδ])
  have pos : 0 ≤ X := (mul_nonneg (Real.exp_pos _).le hd).trans base
  obtain ⟨u, hu, bounds⟩ := read hc hδ paid
  have settled : g.Le u.v X := by
    obtain ⟨C, j⟩ := hu.v.jet
    have init : g.Le u.v C := fun z hz => (j z (g.zone_subset_area b hz)).norm
    have test : AbsorptionTest (g.Le u.v) := .boundsOn _ _
    apply test.absorb_max (q := cost 813 * Real.exp (-e.B 815)) pos _ ⟨C, init⟩
    · intro B hlt hv
      have hB := hlt.le
      have err := (bounds B ((price.trans base).trans hB) (cutoff.trans hB) hv).1
      have next := (caps hu challenge (mul_nonneg (Real.exp_pos _).le (pos.trans hB))
        err le_rfl).1
      rw [mul_assoc]
      exact fun z hz => (next z hz).trans (max_le_max base le_rfl)
    · trop []
  obtain ⟨err, fees⟩ := bounds X (price.trans base) cutoff settled
  exact ⟨fees, fun extra high =>
    (caps hu challenge (mul_nonneg (Real.exp_pos _).le pos) err
      ((err_le hδ).trans high)).2⟩

variable [Helm] [Clock] [Panelist] [CapsLaw] (trial : Tried)
include trial

theorem fullCall {β d} (play : Play β d) :
    Campaign across full β d (pulse β) 0 := by
  filter_upwards [trial] with b hb
  filter_upwards [hb] with h u p l δ Want hc hδ paid challenge extra high
  exact (lock (CapsLaw.full play) play.nonneg le_rfl (u.whole play).2 hc hδ paid challenge).2
    extra ((le_max_left ..).trans high)

theorem shortCall {d : ℝ} (hd : 0 ≤ d) {m ε}
    (small : ∀ {b h}, Issued b h →
      ∀ t ∈ deck.span, ∀ x ∈ deck.W, ∀ θ, ‖m (t, x, θ)‖ ≤ ε) :
    Campaign skim (.early Clock.weight) 0 d m ε := by
  filter_upwards [trial] with b hb
  filter_upwards [hb] with h u p l δ Want hc hδ paid challenge extra high
  obtain ⟨c, paid⟩ := u.peel (small u) hc paid
  have price : 0 ≤ cost 813 * d := mul_nonneg (Real.exp_pos _).le hd
  refine (lock (CapsLaw.short hd) hd price u.short c (le_max_of_le_left hδ) paid challenge).2
    extra ?_
  rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, ← max_assoc]
  exact high

variable [KnobLaw]

theorem rating : Rated where
  blank hd := pulse_zero ▸ fullCall trial (Play.zero hd)
  call := fullCall trial
  wash hd := shortCall trial hd (fun _ _ _ _ _ _ => (norm_zero (E := AsymptoticVector3)).le)
  quiet play := shortCall trial le_rfl fun u => by
    unfold cost
    rw [← Real.exp_neg]
    apply (u.whole play).1
    show cost 813 * cost 548 ≤ cost 814
    trop []

theorem twin : Twin where
  high := by
    obtain ⟨_, t⟩ := trial.exists
    exact t.mono fun _ h => h.high
  bare := by
    have play := Play.zero (le_refl 0)
    filter_upwards [trial] with b hb
    filter_upwards [hb] with h u p l hc blank δ hδ paid
    rw [← pulse_zero] at paid
    have fees := (lock (CapsLaw.full play) le_rfl le_rfl (u.whole play).2 hc hδ paid
      (.general (shelter_zero _ _ blank))).1
    have nonneg : 0 ≤ penalty * δ := by unfold penalty cost; positivity
    rw [mul_zero, max_eq_right nonneg, ← mul_assoc] at fees
    unfold penalty at fees
    rw [mul_div_cancel₀ _ (Real.exp_ne_zero _)] at fees
    exact fees

end

public theorem closeTrial [NearlyInternal.ColKernelTheory] :
    WStep (HarmonicTransfer.FarApart Sailing Checked Accepted Fitted
      Vertical.RRTheory CapsLaw KnobLaw)
      (Twin : Rated) := by
  filter_upwards
  intros
  exact ⟨twin run, rating run⟩

end PressureFeedback.Relay

end

end OAI.MathematicalPhysics.NavierStokes
