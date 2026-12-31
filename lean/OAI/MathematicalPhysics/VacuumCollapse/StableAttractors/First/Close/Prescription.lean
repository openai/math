module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Ultra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Macro
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Here
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Field
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Body
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPSymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.MusicAPI

/-!
# Prescription with high-frequency patch

`patch` improves off-kernel positivity in the energy comparison.
It is an order −2 correction to the right multiplier;
in particular `Here.prescribe_g` is still the same order −1 estimate.
Also here: the modified multiplier is linear on regular inputs, and
continuous on the iteration domain. Finally we transfer needed symbol
estimates from the macro score, at standard (slow-symbol) orders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

public section
noncomputable section

open scoped Dominance StableAttractors.Price

attribute [local instance] Run.curr

open Solve
open scoped Matrix.Norms.Elementwise
open Torus (br)

variable [Cut] [Run] {η : ℝ} {u : ℋ (X 4)}

/-! ## Patch symbol -/

omit [Cut] [Run] in
/-- Upper frequency cutoff. -/
theorem ultra_symbol (r : DSS.Regime) {p : ℋ ℝ}
    (hp : Ev (1 ≤ p)) {t : ℝ} (ht : 0 ≤ t) :
    r.S t (p ^ (-t)) (fun z : Loc => ultra p z.2) := by
  apply ((r.high hp ht).clm Complex.reCLM).congr
  evt []
  intro z _
  simp [ultra, DSS.lowSym]

namespace Here

private theorem patch_reality (hu : Here u) (η : ℝ) :
    Ev (Reality per (patchSymbol η u)) := by
  evt [hu.unc_order.reality] with h
  let c (ξ : X 4) := powN (8*η) * ultra (U/2) ξ / br ξ ^ 4
  have eq : patchSymbol η u = fun z => (c z.2 : ℂ) • unc u z := by
    funext z
    rw [Complex.coe_smul]
    rfl
  rw [eq]
  apply h.weight (c := fun z => c z.2)
  refine ⟨?_, fun ξ x => rfl⟩
  intro x _ ξ
  simp [c, ultra, Torus.br_neg]

private theorem patch_order (hu : Here u) (η : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    MatOrder (-2+t) (powN (8*η - t)) (patchSymbol η u) := by
  refine ⟨?_, hu.patch_reality η⟩
  have hp : Ev (1 ≤ U/2) := by dominance only [U_facts, beta_info]
  have c : rapid.S 0 (powN (8*η)) (fun _ : Loc => powN (8*η)) :=
    .const .refl
  have h := (((c.mul (ultra_symbol rapid hp ht)).mul
    (rapid.br_rpow (-4))).smul hu.unc_order.sym)
  apply (h.mono priced (by dominance only [U_facts, beta_info, ht, N_facts])).congr
  evt []
  intro z _
  simp [patchSymbol, unc, Real.rpow_neg (Torus.br_nonneg _), div_eq_mul_inv]

theorem patch_high (hu : Here u) (η : ℝ) :
    MatOrder (-2) (powN (8*η)) (patchSymbol η u) := by
  simpa only [add_zero, sub_zero] using hu.patch_order η (t := 0) le_rfl

theorem patch_low (hu : Here u) (hη : Tiny η) :
    MatOrder (-1) (powN (-100*η)) (patchSymbol η u) :=
  (hu.patch_order η (t := 1) zero_le_one).weaken priced
    (powN_dom (by price only [hη, beta_info]))

theorem patch_mid (hu : Here u) (hη : Tiny η) :
    MatOrder (-1+slack-1) (powN (-100*η)) (patchSymbol η u) :=
  (hu.patch_order η (t := slack) (by price only [beta_info])).weaken
    priced (powN_dom (by price only [hη]))

variable {f g : ℋ Met} {t j : ℝ} {r : ℋ ℝ}

theorem patch_far (hu : Here u) (η : ℝ)
    (hr : Ev (Gear.Has per 30 f)) (hf : H t f r) :
    H (t+2) (patch η u f) (r * powN (8*η)) :=
  (hu.patch_high η).bound (by unfold DSS.Ready; price) hr (hf.lower priced)

theorem patch_near (hu : Here u) (hη : Tiny η)
    (hr : Ev (Gear.Has per 30 f)) (hf : H t f r) :
    H (t+1) (patch η u f) (r * powN (-100*η)) :=
  (hu.patch_low hη).bound (by unfold DSS.Ready; price) hr (hf.lower priced)

theorem patch_symm (hu : Here u) (η : ℝ) (hf : Ev (f.Symm)) :
    Ev ((patch η u f).Symm) := by
  evt [hu.temporal, hf] with hg hf
  apply op_symm _ hf
  intro z hz i j
  rw [patchSymbol, Matrix.smul_apply, Matrix.smul_apply,
    principal_commutes _ (hg _ hz) i j]

theorem patch_has (hu : Here u) (η : ℝ)
    (hr : Ev (Has per 30 f)) :
    Ev (Has per 30 (patch η u f)) := by
  have hf := hr.mono fun h => h.2
  have h := hu.patch_far η hf (t := 30) ⟨hf, .refl⟩
  exact (hu.patch_symm η (hr.mono fun h => h.1)).and
    ((h.lower (priced : (30 : ℝ) ≤ 30+2)).has)

/-! ## Corrected prescription -/

theorem prescribe_ticket (hu : Here u) (η : ℝ)
    (hr : Ev (Has per 30 f)) :
    Ev (Ticket (prescribe η u f)) := by
  evt [hu.seat, hr, hu.patch_has η hr] with h hf hg
  have m := h.M hf
  exact m.replace ⟨m.metric.1.add hg.1, m.metric.2.add hg.2⟩

theorem prescribe_allowed (hu : Here u) (η : ℝ) (hf : Ev (Has per 30 f)) :
    Ev ((prescribe η u f).Allowed false Red.lip) :=
  (hu.prescribe_ticket η hf).mono fun h => h.allowed

theorem prescribe_g (hu : Here u) (hη : Tiny η)
    (ht : t ∈ levels) (hr : Ev (Has per 30 f))
    (hf : H t f r) :
    H (t+1) (prescribe η u f).g r :=
  (hu.M_g ht hr hf).add ((hu.patch_near hη (hr.mono fun h => h.2) hf).mono
    (by dominance only [hη, N_facts]))

theorem prescribe_F (hu : Here u) (hη : Tiny η)
    (hj : Level j) (hr : Ev (Has per 30 f))
    (hf : F j 0 f r) :
    F j 1 (prescribe η u f).g r :=
  ⟨hu.prescribe_g hη levels_half hr (hf.lo.lower priced),
    hu.prescribe_g hη hj.mem hr (hf.hi.lower priced)⟩

theorem prescribe_sub (hu : Here u) (η : ℝ)
    (hf : Ev (Has per 30 f)) (hg : Ev (Has per 30 g)) :
    Ev (prescribe η u (f-g) = prescribe η u f - prescribe η u g) := by
  have p : Ev (patch η u (f-g) = patch η u f - patch η u g) :=
    (hu.patch_high η).op_sub (by unfold DSS.Ready; price)
      (hf.mono fun h => h.2) (hg.mono fun h => h.2)
  evt [p]
  unfold prescribe
  rw [map_sub, p]
  exact Prod.ext (sub_add_sub_comm ..) rfl

end Here

omit [Run] in
theorem prescribe_smul [Trial] (η : ℝ) (u : X 4) (c : ℝ) (f : Met) :
    prescribe η u (c • f) = c • prescribe η u f := by
  unfold prescribe patch
  rw [map_smul, op_smul]
  exact Prod.ext (smul_add ..).symm rfl

theorem Here.prescribe_fd (hu : Here u) (η : ℝ) {f g : ℋ Met}
    (hf : Ev (Has per 30 f)) (hg : Ev (Has per 30 g)) (d : ℋ ℝ) :
    Ev (prescribe η u (fd d f g) = fd d (prescribe η u f) (prescribe η u g)) := by
  evt [hu.prescribe_sub η hf hg] with h
  unfold fd
  rw [prescribe_smul, h]

open Filter in
theorem prescribe_cont (hη : Tiny η) :
    Ev (ContinuousOn (fun v => (prescribe η v.1 v.2.1).g) (floorSet η)) := by
  have g : Ev (∀ u ∈ cube, GridBd (-1) 1 (patchSymbol η u)) := by
    refine Ev.forall_imp.mpr fun u hu => ?_
    obtain ⟨C, hc, h⟩ := (Here.patch_low hu hη).grid_cost
    have e : Ev (C ≤ 1) := by dominance only [hc, hη, N_facts]
    exact (h.and e).mono fun ⟨k, e⟩ => k.mono le_rfl e
  evt [desk, g] with d g
  apply ContinuousOn.mono _ hη.floor_subset
  have := d.broad_small.firstCountable
  obtain ⟨_, k⟩ := d.metric
  have p := broad_f.lower (t := 10) roomy
  obtain ⟨_, b⟩ := p.box
  apply (d.music_band.cont priced).add
    (show ContinuousOn (fun v => patch η v.1 v.2.1) Broad from ?_)
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Solve.op_tendsto _ per_pos (by unfold DSS.Ready; price) _
    (p.cont.domRestrict.continuousAt)
    (.of_forall fun y => g _ y.property.1)
    (.of_forall fun y => b _ y.property)
  intro z hz
  have hb := ((d.data.fst.comp continuousOn_fst broad_map).cont
    roomy).domRestrict.continuousAt (x := x)
  have h := (principal_smooth _ (k _ x.property.1 z.1 hz).1).continuousAt.tendsto.comp
    ((tendsto_pi_nhds.mp hb z.1).prodMk_nhds (tendsto_const_nhds (x := z.2)))
  exact h.const_smul _

/-! ## Music symbols -/

omit [Cut] in
theorem bank_cost : N.g.Dom bank 1 := by dominance only [N_bank]

namespace Here
open DSS (standard realSym echoSym)

variable {t : ℝ}

theorem b_standard (hu : Here u) :
    (standard N.g).S (-1) 1 (music u).b :=
  Slow.transfer tall bank_cost (hu.plays.mono fun h => h.b_slow)

theorem S_standard (hu : Here u) (ht : t ∈ levels) :
    (standard N.g).S (2*t) 1 ((music u).S t) :=
  Slow.transfer tall bank_cost (hu.plays.mono fun h => h.S_slow _ ht)

theorem left_standard (hu : Here u) (ht : t ∈ levels) :
    (standard N.g).S (2*t) 1 (leftSymbol t u) :=
  (hu.S_standard ht).clm Complex.ofRealCLM

theorem ia_standard (hu : Here u) :
    (standard N.g).S (-1) 1 (music u).ia := by
  have h := (((standard N.g).radial 0).mul hu.b_standard).clm Complex.ofRealCLM
  exact ((DSS.Regime.S.fixed Complex.I).mul h).mono priced (by dominance only)

theorem left_reality (hu : Here u) (ht : t ∈ levels) :
    Ev (realSym (leftSymbol t u) ∧ echoSym per (leftSymbol t u)) := by
  evt [hu.plays] with h
  constructor
  · intro x hx ξ
    unfold leftSymbol
    rw [Complex.conj_ofReal, h.S_even t ht x ξ hx]
  · intro ξ x
    exact congrArg Complex.ofReal ((h.S_slow t ht).per ξ x)

theorem ia_reality (hu : Here u) :
    Ev (realSym (music u).ia ∧ echoSym per (music u).ia) := by
  evt [hu.plays] with h
  constructor
  · intro x hx ξ
    simp only [Score.ia, h.b_odd x ξ hx, mul_neg, Complex.ofReal_neg, map_mul,
      Complex.conj_I, Complex.conj_ofReal, neg_mul]
  · intro ξ x
    have e : (music u).b ((2:ℝ)^per • x, ξ) = (music u).b (x, ξ) := h.b_slow.per ξ x
    have hp : 0 < (2:ℝ)^per := by positivity
    dsimp only [Score.ia]
    rw [e, len_smul, abs_of_pos hp, Pi.smul_apply, smul_eq_mul,
      mul_div_mul_left _ _ hp.ne']

end Here

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
