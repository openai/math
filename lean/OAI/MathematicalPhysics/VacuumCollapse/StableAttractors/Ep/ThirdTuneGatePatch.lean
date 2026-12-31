module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTuneGatePatchSpec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTapeDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneGateBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneCalm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.SecondFoundryGateResults

-- internal

/-!
# Proof of conformal gate accuracy
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section

-- begin internal

open Sill
open scoped Accelerate

namespace GateBase
open scoped Dominance VDom

variable {s : ℋ Sill} {G : ℋ (X 4 → Mat 4)} {x : ℋ (X 4)}

lemma model_sym (hs : Solid s G) (hx : Near x s.x) :
    ordinary.Sym ⊤ s.model x 1 1 := by
  simpa using! ((hs.omega hx).pow 2).smul
    ((Gauge.Sym.fixed (mink 3)).pull (sym_jac (hs.coords hx).drift))

variable [Epoch] (h : GateBase s G)
include h

lemma limit : ∃ t : Gate.Data gateD, Cv (tape gateD G s.x) t ∧ Temporal t.value := by
  have v := h.low (x := s.x) (by vdom)
  have v' := v.lower (show (gateD : ℕ∞) ≤ ↑(gateD + 5) by
    exact_mod_cast Nat.le_add_right gateD 5)
  have u := v'.tape_dom
  obtain ⟨t, ct⟩ := u.exists_cv
  obtain ⟨g₀, _, fr, cg, _⟩ := h.solid.limit_frame
  have a : Cv (G s.x) t.value := cv_at ct ⟨[], by simp⟩
  exact ⟨t, ct, tendsto_nhds_unique cg a ▸ fr.temporal⟩

lemma germ : Ev (Gate.physical s.model s.x =ᶠ[nhds s.x]
    pullMetric (Gate.chart gateD G s.x) (fun _ => mink 3)) := by
  evt [h.make, h.solid.normal] with e n
  have v := make_model n.frame
  rw [e] at v
  filter_upwards [v] with y hy
  change s.model y = _ at hy
  rw [Gate.physical, hy, smul_smul, ← Real.exp_add]
  rw [show 2 * (s.x 0 - y 0) + 2 * (y 0 - s.x 0) = 0 by ring, Real.exp_zero, one_smul]

/-- At center: negligible readings + Ricci accuracy imply jet flatness in physical
geometry (`Gate.negl_chart`). Combine with the germ calculation and pass back to
the cylinder scale. -/
lemma core :
    K.g.Sym gateD (G - s.model) s.x 1 (K.val ^ (-10 : ℝ)) := by
  have d : K.g.Sym gateD (fun z : X 4 => 2 * (z 0 - s.x 0)) s.x 1 1 :=
    ((Gauge.Sym.fixed _).mul (Gauge.Drift.id.center.apply 0)).mono (by dominance only)
  have z : K.g.Sym gateD (fun z : X 4 => Real.exp (2 * (z 0 - s.x 0))) s.x 1 1 :=
    d.drift.exp (by simp only [sub_self, mul_zero, Real.exp_zero]; dominance only)
  have w : K.g.Sym gateD (fun z : X 4 => Real.exp (2 * (s.x 0 - z 0))) s.x 1 1 := by
    simpa [← mul_neg] using d.neg.drift.exp (s := 1)
      (by simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]; dominance only)
  have a : UCAt gateD (Gate.physical G s.x) s.x :=
    (w.smul (.of_ordinary ((h.low (x := s.x) (by vdom)).lower
      (by exact_mod_cast Nat.le_add_right gateD 5)))).uc
  have b : UCAt gateD (Gate.physical s.model s.x) s.x :=
    (w.smul (.of_ordinary ((model_sym h.solid .refl).lower le_top))).uc
  obtain ⟨t, ct, ht⟩ := h.limit
  have ne := Gate.negl_chart ((h.temporal (x := s.x) (by vdom)).mono fun w => w.of_le le_top)
    ct ht h.read h.ric
  have v : K.g.Sym gateD (Gate.physical G s.x - Gate.physical s.model s.x) s.x 1
      (K.val ^ (-10 : ℝ)) := by
    apply Gauge.Sym.of_tape_dom
      ((a.ev_nat.and b.ev_nat).mono fun h => h.1.sub h.2)
    apply (ne (-10)).dom.congr
    evt [a.ev_nat, b.ev_nat, h.germ] with a b e
    rw [← tape_congr e]; exact (tape_sub a b).symm
  apply ((z.smul v).mono (by dominance only)).congr
  apply Ev.all; intro
  filter_upwards with y
  rw [Pi.sub_apply, Pi.sub_apply, Gate.physical, Gate.physical, ← smul_sub, smul_smul,
    ← Real.exp_add, show 2 * (y 0 - s.x 0) + 2 * (s.x 0 - y 0) = 0 by ring,
    Real.exp_zero, one_smul]

local notation "priceFn" => fun _ : Fin 4 => H.val ^ (0.7 : ℝ)
local notation "sizeFn" => K.val ^ (-10 : ℝ)
local notation "residue" => G - Sill.model s

/-- At high derivative orders a cheap small-error estimate comes for free: the
actual frequency is much lower than the one we'll charge. -/
lemma edge (n : ℕ) (hn : gateD ≤ n) (hx : ¬ K.Lo 0 (x - s.x)) :
    K.g.TopBound n residue x (priceFn) sizeFn := by
  have near : Near x s.x := cv_zero_iff.mpr (by dominance only [hx])
  have v := h.high hx
  have u := (v.sub (.of_ordinary ((model_sym h.solid near).cost (fun _ => by dominance only))))
  refine ⟨u.uc n le_top, ?_⟩
  intro w hw
  have low : 20 ≤ a * w.length := by
    rw [hw]
    calc
      (20 : ℝ) ≤ a * gateD := by
        unfold gateD
        push_cast
        change 20 ≤ Epoch.tiny a_stage * (20 * Epoch.big a_stage)
        unfold Epoch.tiny
        rw [mul_comm 20, ← mul_assoc, inv_mul_cancel₀ (Epoch.big_pos _).ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (Epoch.tiny_pos _).le
  apply (u.bound w le_top).trans
  simp only [List.map_const', List.prod_replicate]
  dominance only [low]

/-- Thus Taylor moves core accuracy to a whole patch, and high orders fill in. -/
lemma error_near (hx : H.Bd (-0.7) (x - s.x)) :
    K.g.Sym ⊤ residue x (fun _ => H.val) sizeFn := by
  have v : K.g.Sym gateD residue s.x (priceFn) sizeFn :=
    h.core.cost fun _ => by dominance only
  have hx' : ¬ K.Lo 0 (x - s.x) := by dominance only [hx]
  have b : K.g.Box (priceFn) (x - s.x) 1 := by
    intro i
    have d : K.g.Dom (x - s.x) (H.val ^ (-0.7 : ℝ)) := by dominance only [hx]
    apply (Gauge.Dom.refl.mul (d.clm (Axes.coord i))).trans
    dominance only
  have m := v.move b (fun t ht => h.edge gateD le_rfl (by vdom [hx, ht]))
  simp only [add_sub_cancel] at m
  suffices K.g.Sym ⊤ residue x (priceFn) sizeFn from
    this.cost fun _ => by dominance only
  refine ⟨?_, ?_⟩
  · intro n _
    rcases le_total n gateD with w | w
    · exact m.uc n (by exact_mod_cast w)
    · exact (h.edge _ w hx').reg
  · intro w _ _
    rcases le_total w.length gateD with v | v
    · exact m.bound w (by exact_mod_cast v)
    · exact (h.edge _ v hx').bound w rfl

/-- Repackage in chart coordinates. The only small term needed is `G - s.model`
in cylinder coordinates: the model flattens exactly. -/
lemma flat {y : ℋ (X 4)} (hy : H.Bd (-0.7) y) :
    K.g.Sym ⊤ (fun z => s.localMetric G z - mink 3) y (fun _ => H.val) sizeFn := by
  -- Size of patch transferred.
  have ny : Near y 0 := cv_zero_iff.mpr (by vdom [hy])
  have cal : Calm s.inv 0 := fun _ => h.solid.inv.drift
  have e := h.solid.left Near.refl
  have z := h.solid.normal.mono fun n => n.center
  have v := cal.lip ny (r := ‖y‖) (by vdom)
  have hx : H.Bd (-0.7) (s.inv y - s.x) := by
    have a : Ev (s.inv 0 = s.x) := by evt [e, z] with e z; rw [← z, e]
    vdom [a, v, hy]
  have near : Near (s.inv y) s.x := cv_zero_iff.mpr (by dominance only [hx])
  -- Inverse map and conformal factor are harmless even at high frequency.
  have fit : K.g.Fits ⊤ s.inv y (fun _ => H.val) (fun _ => H.val) := by
    have b : K.g.Drift ⊤ s.inv y 1 1 := .of_ordinary (cal ny)
    have c := b.raise_unit (t := H.val) (by dominance only)
    exact c.fits fun _ => by dominance only
  have low := lower_cv (h.solid.factor_cv near) one_ne_zero
  have ne : Ev (s.omega (s.inv y) ^ 2 ≠ 0) := by dominance only [low]
  have os := h.solid.omega near
  have i := (os.pow 2).inv (by dominance only [low]) ne
  -- Compose through the inverse map, then contract with its Jacobian.
  have j := sym_jac (cal ny)
  have r := h.error_near hx
  have u := ((Gauge.Sym.of_ordinary (i.cost (fun _ => by dominance only))).smul r).comp fit
  apply ((u.pull (.of_ordinary (j.cost (fun _ => by dominance only)))).mono
    (by dominance only)).congr
  have germ : Ev (s.coords ∘ s.inv =ᶠ[nhds y] id) :=
    h.solid.regular.right_germ (ny.trans (.of_eq (z.mono Eq.symm)))
  evt [germ, ne, (cal ny).uc.ev_one le_top,
    (h.solid.coords near).uc.ev_one le_top, os.uc.ev_one le_top] with e ne hi hc ho
  filter_upwards [e.eventuallyEq_nhds, hi.ev_nat, hi.continuousAt hc.ev_nat,
    hi.continuousAt ((ho.continuousAt.pow 2).eventually_ne ne)] with p hp di dc nz
  have d := jac_congr hp
  rw [jac_comp (dc.diff le_rfl) (di.diff le_rfl), jac_id] at d
  simp only [localMetric, pullMetric, Pi.sub_apply, model, Function.comp_apply]
  change s.omega (s.inv p) ^ 2 ≠ 0 at nz
  rw [smul_sub, inv_smul_smul₀ nz, Mat.sub_pull, ← Mat.pull_mm, d, Mat.pull_one]

lemma patch : Patch s G :=
  ⟨h.solid, fun hx => (h.low (by dominance only [hx])).lower
    (by exact_mod_cast Nat.le_add_left 5 gateD),
    fun hx => h.temporal (by dominance only [hx]),
    h.error_near, h.flat⟩

end GateBase

-- end internal

public theorem gatePatches : Usually GatePatches := /-impl-/ by
  apply Usually.mono gateBases
  intro e h
  exact ⟨fun i ha => (GateBases.base i ha).patch, GateBases.ready⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
