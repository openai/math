module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.BoxDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Sym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Stable -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODERhythm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# Bounded coefficients: estimates and comparison

* `ob_flow`: bounded flow derivatives from bounded field derivatives.
* `compare_ivp`: ε-symbol comparison at bounded propagator, requiring
  field bounds just in an infinitesimal corridor around one trajectory.

Trick for comparison: interpolate the data and fields, treating the
extra parameter θ as having **derivative cost ε** throughout. Hence
one estimate (`unit_drift`, from the general moving-box result) already
provides all mixed derivative bounds with a gain of ε per θ derivative,
provided we know existence and propagator bounds along the interpolant.
The latter work just to infinitesimal accuracy and can therefore be
derived first (`transfer_tiny`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

open scoped Accelerate FastAdditive

public noncomputable section

set_option autoImplicit false

open scoped Dominance

open Function Set

variable {G : Gauge} {k : ℕ∞} {s t : ℋ ℝ}
  {P E ι J : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E J] [Fintype J]
  {p : ℋ P} {v : ℋ (P → ℝ → E → E)}

-- begin internal

open Gauge Filter

private theorem unit_drift {z : ℋ E} {c : ℋ (ι → ℝ)} (hk : 1 ≤ k)
    (hf : Ev (Flows (v p) s t z)) (ht : G.Dom (t - s) 1)
    (hp : PropSmall G (jacPath (v p) s z) s t)
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      G.Sym k (fun q : P × ℝ × E => v q.1 q.2.1 q.2.2)
        (p, r, flow (v p) s r z) (Sum.elim c (fun _ => 1)) 1) :
    G.Drift k (fun q : P × ℝ × ℝ × E => flow (v q.1) q.2.1 q.2.2.1 q.2.2.2)
      (p, s, t, z) (Sum.elim c (fun _ => 1)) 1 := by
  have hb : BoxField G k v p (fun r => flow (v p) s r z) s t c (fun _ _ => 1) (fun _ => 1) := by
    refine .of_drift (.one ht) (fun r hr => ⟨.refl, fun i => ?_⟩) hp.box
    have h := (h r hr).coord i
    simpa [Sum.elim_lam_const_lam_const] using! And.intro h.val h.drift
  refine .of_coord fun i => ?_
  simpa [Sum.elim_lam_const_lam_const] using! hb.drift_flow hk hf (.all (fun _ => one_ne_zero)) i

-- end internal

/-- Unit-symbol bound. Duration and Jacobian must be ordinarily bounded,
but symbol bounds can allow subpower losses. -/
theorem unit_flow {z : ℋ E} (hk : 1 ≤ k)
    (hf : Ev (Flows (v p) s t z)) (ht : ordinary.Dom (t - s) 1)
    (hz : G.Dom z 1)
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      G.Sym k (fun q : P × ℝ × E => v q.1 q.2.1 q.2.2)
        (p, r, flow (v p) s r z) (fun _ => 1) 1)
    (hj : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      ordinary.Dom (fderiv ℝ (v p r) (flow (v p) s r z)) 1) :
    G.Sym k (fun q : P × ℝ × ℝ × E => flow (v q.1) q.2.1 q.2.2.1 q.2.2.2)
      (p, s, t, z) (fun _ => 1) 1 := /-impl-/ by
  let : FiniteDimensional ℝ E := Axes.finiteDimensional
  have hp : PropSmall G (jacPath (v p) s z) s t :=
    (Mass.one ht).propSmall
      (jacPath_variation hf (fun r hr => (h r hr).curryR.uc.joint_one hk)).1 hj
  have ht : G.Dom (t - s) 1 := .of_ordinary ht
  refine Drift.sym ?_ ?_
  · simpa only [Sum.elim_lam_const_lam_const] using!
      unit_drift (c := fun _ => 1) hk hf ht hp
        (fun r hr => by simpa [Sum.elim_lam_const_lam_const] using h r hr)
  · have hm := (Mass.one ht).dom_integral (σ := 1)
      (f := fun r => v p r (flow (v p) s r z)) fun r hr => by simpa using (h r hr).val
    apply (hm.add hz).congr
    evt [hf]
    simp [hf.sol.integral_velocity]

/-- Ordinarily bounded duration, input and field through order k. -/
theorem ob_flow {x : ℋ E} (hk : 1 ≤ k)
    (hf : Ev (Flows (v p) s t x)) (ht : ordinary.Dom (t - s) 1)
    (hx : ordinary.Dom x 1)
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      ordinary.Sym k (fun q : P × ℝ × E => v q.1 q.2.1 q.2.2)
        (p, r, flow (v p) s r x) (fun _ => 1) 1) :
    ordinary.Sym k (fun q : P × ℝ × ℝ × E => flow (v q.1) q.2.1 q.2.2.1 q.2.2.2)
      (p, s, t, x) (fun _ => 1) 1 := /-impl-/ by
  refine unit_flow hk hf ht hx h (fun r hr => ?_)
  simpa only [mul_one] using!
    ((h r hr).curryR.curryR.drift.fderiv_iso (l := 0) hk).val

variable {x y : ℋ (P → E)}

-- begin internal

/-! Feather: lift the families with a finely priced parameter,
then lower (compare its endpoints) by the fixed-slices estimate. -/
namespace Feather

variable {θ ε : ℋ ℝ} {c : ℋ (ι → ℝ)}

private def mix (θ : ℝ) (x y : E) := x + θ • (y - x)

/-- Insert a θ-variable with derivative cost ε in the last slot. -/
private theorem feather_mul
    (hε : G.Dom ε 1) (hx : G.Sym k x p c ε) (hθ : G.Dom θ 1) :
    G.Sym k (fun q : P × ℝ => q.2 • x q.1)
      (p, θ) (Sum.elim c (fun _ => ε)) 1 := by
  let f : ℋ (P × ℝ → E) := fun q => q.2 • x q.1
  let g : ℋ (P × ℝ → E) := fun q => x q.1
  have hd : Tracks f g p θ :=
    .all (Eventually.of_forall fun q =>
      ((hasDerivAt_id' q.2).smul_const (g q)).congr_deriv (one_smul ..))
  have hg := (fly G k (p, θ) (Sum.elim c (fun _ => ε))).fst.postSym hx
  have hu : UCAt k f (p, θ) :=
    fun n hn => (hg.uc n hn).mono fun h => contDiffAt_snd.smul h
  have hs := slice (W := 1) le_self_add hu hd (hg.mono (by dominance only))
  have ht := ((Sym.const hθ).smul hg).mono (t := 1) (by dominance only [hε])
  simpa [f] using! hs.add ht

private theorem lower [CompleteSpace E] {f : ℋ (P × ℝ → E)}
    (h : ∀ θ : ℋ ℝ, Ev (θ ∈ uIcc 0 1) →
      G.Drift (k + 1) f (p, θ) (Sum.elim c (fun _ => ε)) 1) :
    G.Sym k (fun q => f (q, 1) - f (q, 0)) p c ε := by
  have h := sym_progress (s := 0) (t := 1) fun θ hθ =>
    And.intro (tracks_pd le_add_self (h θ hθ).uc)
      ((h θ hθ).pd (.inr ()) (l := k) le_rfl)
  simpa using! h

end Feather

open Feather

omit [NormedSpace ℝ E] in
private theorem of_dom {a : ℋ ℝ} {z : ℋ E}
    (ha : ¬ G.Dom (1 : ℋ ℝ) a) (hz : G.Dom z a) :
    OdeTiny G z := fun h => ha (h.trans hz.norm)

-- end internal

/-- Step one of the comparison: propagate infinitesimal rather than sharp
estimates. A mean value estimate shows that an infinitesimal
perturbation to position only affects the Jacobian infinitesimally.
Now apply Duhamel stability (`stable_path`). -/
theorem transfer_tiny {v w : ℋ (ℝ → E → E)} {x y : ℋ E} {ε : ℋ ℝ}
    (hε : ¬ G.Dom (1 : ℋ ℝ) ε) (ht : G.Dom (t - s) 1)
    (hf : Ev (Flows v s t x)) (hp : PropSmall G (jacPath v s x) s t)
    (hy : OdeTiny G (y - x))
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ z : ℋ E, OdeTiny G (z - flow v s r x) →
      G.Sym 2 (uncurry v) (r, z) (fun _ => 1) 1 ∧
      G.Sym 1 (fun q => w q.1 q.2 - v q.1 q.2) (r, z) (fun _ => 1) ε) :
    Ev (Flows w s t y) ∧ PropSmall G (jacPath w s y) s t ∧
      OdeTiny G (fderiv ℝ (flow w s t) y - fderiv ℝ (flow v s t) x) ∧
      ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → OdeTiny G (flow w s r y - flow v s r x) := /-impl-/ by
  let : FiniteDimensional ℝ E := Axes.finiteDimensional
  have h2 : (1 : ℕ∞) ≤ 2 := by decide
  have self {a : ℋ E} : OdeTiny G (a - a) := by simp only [sub_self]; dominance only
  obtain ⟨hA, ev⟩ := jacPath_variation hf fun r hr => (h r hr _ self).1.uc.joint_one h2
  have hw (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) (z : ℋ E)
      (hz : OdeTiny G (z - flow v s r x)) :
      Ev (Joint 1 w r z) ∧ OdeTiny G (fderiv ℝ (w r) z - jacPath v s x r) := by
    obtain ⟨hvr, hδ⟩ := h r hr z hz
    have huo : Ev (Joint 1 w r z) := by
      evt [hvr.uc 1 h2, hδ.uc 1 le_rfl] with hv hδ
      apply joint_of_contDiffAt
      have hu := hδ.add hv
      simpa [uncurry] using! hu
    have hm : OdeTiny G (fderiv ℝ (v r) z - jacPath v s x r) := by
      apply of_dom hz
      refine Dom.self_norm.one_segment (f := fderiv ℝ (v r)) fun a ha => ?_
      have ha := of_dom hz (Dom.self_norm.segment_left ha)
      simpa only [one_mul] using!
        ((h r hr a ha).1.curryR.drift.fderiv_iso (l := 1) le_rfl).drift
    have derr : G.Dom (fderiv ℝ (fun a => w r a - v r a) z) (ε * 1) :=
      (hδ.curryR.drift.fderiv_iso (l := 0) le_rfl).val
    have e : Ev ((fderiv ℝ (w r) z - jacPath v s x r) -
        (fderiv ℝ (v r) z - jacPath v s x r) = fderiv ℝ (fun a => w r a - v r a) z) := by
      evt [huo, hvr.uc.joint_one h2] with hw hv
      rw [fderiv_fun_sub hw.differentiableAt hv.differentiableAt, sub_sub_sub_cancel_right]
    exact ⟨huo, by dominance only [hm, hε, derr, e]⟩
  obtain ⟨hwf, close⟩ := stable_path (z := fun r => flow v s r x) (v := w)
    (g := fun r => v r (flow v s r x)) (x := y) ht hA hp
    (hf.mono fun h r hr => (h.sol r hr).2)
    (hf.mono fun h => h.sol.continuousOn_velocity)
    (by simpa using hy)
    (fun r hr => of_dom hε (h r hr _ self).2.val) hw
  have hj (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) := hw r hr _ (close r hr)
  obtain ⟨hB, ew⟩ := jacPath_variation hwf fun r hr => (hj r hr).1
  have gap := tiny_prop_sub_prop ht hA hp hB (fun r hr => (hj r hr).2)
  refine ⟨hwf, fun r hr u hu => ?_, ?_, close⟩
  · dominance only [gap r hr u hu, hp r hr u hu]
  · intro h
    refine gap t (.all right_mem_uIcc) s (.all left_mem_uIcc) (h.congr_right ?_)
    evt [ev, ew]
    rw [ev, ew]

/-- Comparison at precision ε (infinitesimal for G).
Hypotheses in the infinitesimal corridor around a reference trajectory only. -/
theorem compare_ivp {ε : ℋ ℝ} {v w : ℋ (ℝ → E → E)}
    (hε : ¬ G.Dom (1 : ℋ ℝ) ε) (hk : 1 ≤ k)
    (hf : Ev (Flows v s t (x p))) (ht : G.Dom (t - s) 1)
    (hx : G.Drift (k + 1) x p (fun _ => 1) 1)
    (hy : G.Sym (k + 1) (fun q => y q - x q) p (fun _ => 1) ε)
    (hp : PropSmall G (jacPath v s (x p)) s t)
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ z : ℋ E,
      OdeTiny G (z - flow v s r (x p)) →
      G.Sym (k + 1) (uncurry v) (r, z) (fun _ => 1) 1 ∧
      G.Sym (k + 1) (fun q => w q.1 q.2 - v q.1 q.2) (r, z) (fun _ => 1) ε) :
    Ev (Flows w s t (y p)) ∧
    (∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → OdeTiny G (flow w s r (y p) - flow v s r (x p))) ∧
    G.Sym k (fun q => flow w s q.1 (y q.2) - flow v s q.1 (x q.2))
      (t, p) (fun _ => 1) ε := /-impl-/ by
  let : FiniteDimensional ℝ E := Axes.finiteDimensional
  have hε' : G.Dom ε 1 := (Dom.total _ _).resolve_right hε
  -- Hybrid data with an extra parameter.
  let X : ℋ (P × ℝ → E) := fun q => mix q.2 (x q.1) (y q.1)
  let V : ℋ (ℝ → ℝ → E → E) := fun θ r z => mix θ (v r z) (w r z)
  let F : ℋ ((ℝ × P) × ℝ → E) := fun q => flow (V q.2) s q.1.1 (X (q.1.2, q.2))
  have blade (θ : ℋ ℝ) (hθ : Ev (θ ∈ uIcc 0 1)) :
      (Ev (Flows (V θ) s t (X (p, θ))) ∧ ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
        OdeTiny G (flow (V θ) s r (X (p, θ)) - flow v s r (x p))) ∧
      G.Drift (k + 1) F ((t, p), θ) (Sum.elim (fun _ => 1) (fun _ => ε)) 1 := by
    have k1 : 1 ≤ k + 1 := le_add_self
    have hθ : G.Dom θ 1 := by
      have d : G.Dom (1 - 0 : ℋ ℝ) 1 := by dominance only
      simpa using d.segment_left (by simpa only [segment_eq_uIcc] using hθ)
    have hxθ : OdeTiny G (mix θ (x p) (y p) - x p) := by
      simp only [mix, add_sub_cancel_left]
      dominance only [hε, hy.val, hθ]
    -- Thus existence and propagator bounds for the hybrid, by stability.
    have hstable := transfer_tiny (w := V θ) hε ht hf hp hxθ fun r hr z hz => by
      obtain ⟨hv, hw⟩ := h r hr z hz
      have h2 : 2 ≤ k + 1 := add_le_add_left hk 1
      refine ⟨hv.lower h2, ?_⟩
      have he := (Sym.const hθ).smul (hw.lower k1)
      simpa [V, mix] using! he
    obtain ⟨hF, hP, -, hd⟩ := hstable
    refine ⟨⟨hF, hd⟩, ?_⟩
    -- The field estimates with θ price ε now give drift at that price.
    have hV := unit_drift (c := fun _ => ε) k1 hF ht hP fun r hr => by
      let z : ℋ E := flow (V θ) s r (X (p, θ))
      obtain ⟨hv, hw⟩ := h r hr z (hd r hr)
      have R := fly G (k + 1) (θ, r, z) (Sum.elim (fun _ => ε) (fun _ => 1))
      exact (R.snd.postSym hv).add ((R.snd.prodMk R.fst).postSym (feather_mul hε' hw hθ))
    -- Reparametrize to start at X.
    have R := fly G (k + 1) ((t, p), θ)
      (Sum.elim (Sum.elim (fun _ => 1) (fun _ => 1)) (fun _ => ε))
    have I := R.fst.snd.prodMk R.snd
    have hX := (R.fst.snd.postDrift hx).add (I.postSym (feather_mul hε' hy hθ)).drift
    have J := (Fits.const (d := fun _ => 1) s).prodMk (R.fst.fst.prodMk hX.fits_one)
    have C := R.snd.prodMk J
    simp only [Sum.elim_lam_const_lam_const] at C
    exact C.postDrift hV
  rw [← and_assoc]
  constructor
  · simpa [V, X, mix] using (blade 1 (.all right_mem_uIcc)).1
  · simpa [F, V, X, mix] using! lower (fun θ h => (blade θ h).2)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode
