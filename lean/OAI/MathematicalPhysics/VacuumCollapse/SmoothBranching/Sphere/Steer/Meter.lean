module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.SteerMeter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.StageCharts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Regular

/-!
# Scaled meter readings at nearby points

Taylor expansion to evaluate the E readouts *throughout* the scaled
region from those at its center. Used in the scaled neck limit and in
evaluating optical data for trial surfaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Meter

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Cyl
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

@[expose] public section

variable (m : Meter) (g : V 4 → Mat 4 4) (θ : V 3)

/-- E entries at meter position `x`. -/
def entries (x : ℝ) : Trip :=
  (m.value g θ x, deriv (m.value g θ) x, m.drift g θ x)

/-- Like `scale`, taking spatial scale instead of amplitude. -/
def shrink (κ : ℝ) (d : Trip) : Trip :=
  (κ^2 * d.1, κ * d.2.1, κ • d.2.2)

/-- Extend scaled entries to scaled position `X`. -/
def advance (κ X : ℝ) (d : Trip) : Trip :=
  (dslope (dslope (m.value g θ) 0) 0 (κ * X) * X^2 + d.2.1 * X + d.1,
    d.2.1 + X * dslope (deriv (m.value g θ)) 0 (κ * X),
    d.2.2 + X • dslope (m.drift g θ) 0 (κ * X))

end

public lemma scale_eq (l : ℝ) (d : Trip) : scale l d = shrink (l^2) d := by
  rw [shrink, ← pow_mul]; rfl

lemma second_dslope {f : ℝ → ℝ} (hf : ContDiffAt ℝ 3 f 0) :
    dslope (dslope f 0) 0 0 = deriv (deriv f) 0 / 2 := by
  let d := dslope f 0
  have hf' : ContDiffAt ℝ (↑(2 : ℕ) + 1) (fun p : ℝ × ℝ => f p.2) (0, 0) :=
    hf.comp (0, 0) contDiffAt_snd
  have hd : ContDiffAt ℝ 2 d 0 := (dslope_smooth hf').comp 0
    ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)
  have diff := (hd.derivWithin (by decide)).differentiableAt_one
  have he : deriv f =ᶠ[𝓝 0] fun t => d t + t * deriv d t := by
    filter_upwards [hd.eventually (by decide)] with t ht
    have h :=
      ((hasDerivAt_id' t).fun_mul (ht.differentiableAt (by decide)).hasDerivAt).add_const (f 0)
    have e : (fun u => u * d u + f 0) = f :=
      funext fun u => (eq_sub_iff_add_eq.mp (smul_dslope f u))
    rw [e, one_mul] at h
    exact h.deriv
  rw [dslope_same, he.deriv_eq, ((hd.differentiableAt (by decide)).hasDerivAt.fun_add
    ((hasDerivAt_id' _).fun_mul diff.hasDerivAt)).deriv]
  change deriv d 0 = _
  ring

lemma taylor (f : ℝ → ℝ) (x : ℝ) :
    f x = dslope (dslope f 0) 0 x * x ^ 2 + deriv f 0 * x + f 0 := by
  have h := smul_dslope (dslope f 0) x
  rw [smul_eq_mul, dslope_same] at h
  have h' := smul_dslope f x
  rw [smul_eq_mul] at h'
  linear_combination -x * h - h'

variable {S : Stage} {g : V 4 → Mat 4 4} {θ : V 3}

public lemma read_eq : (meterE S).read g θ = (meterE S).entries g θ 0 := by
  rw [read, slope, show (meterE S).k = 0 from rfl, zero_mul, add_zero]
  rfl

public lemma advance_exact {κ : ℝ} {d : Trip} (X : ℝ)
    (h : (meterE S).read g θ = shrink κ d) :
    (meterE S).entries g θ (κ * X) = shrink κ ((meterE S).advance g θ κ X d) := by
  simp only [read_eq, entries, shrink, advance, Prod.mk.injEq] at *
  refine ⟨?_, ?_, ?_⟩
  · rw [taylor ((meterE S).value _ _) (κ * X), h.2.1, h.1]; ring
  · rw [mul_add, ← h.2.1, ← mul_assoc, ← smul_eq_mul (κ * X), smul_dslope, add_sub_cancel]
  · rw [smul_add, ← h.2.2, smul_smul, smul_dslope, add_sub_cancel]

public lemma advance_round {k : ℕ} (h : S.Valid k) (hθ : rad θ = 1)
    (X : ℝ) (d : Trip) :
    (meterE S).advance (ge S.g) θ 0 X d =
      (S.coef * X^2 + d.2.1 * X + d.1, d.2.1 + X * (2 * S.coef), d.2.2) := by
  have he : (meterE S).value (ge S.g) θ =ᶠ[𝓝 0] S.qE :=
    (round_nearE h).mono fun _ h => h.value hθ
  have hk : (3 : ℕ∞ω) ≤ (k + 2 : ℕ) := by
    have := h.order
    exact_mod_cast (show 3 ≤ k + 2 by omega)
  have hd := ((h.qE_cd (edgeE h.toDry)).of_le hk).congr_of_eventuallyEq he
  have hb : (meterE S).drift (ge S.g) θ =ᶠ[𝓝 0] 0 :=
    (round_nearE h).mono fun _ h => h.drift hθ
  rw [advance, zero_mul, second_dslope hd, dslope_same, dslope_same, he.deriv.deriv_eq,
    Stage.coef, hb.deriv_eq, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {p : P} {k : ℕ}

lemma dslope_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : P × ℝ → E} (h : ContDiffAt ℝ (k+1 : ℕ) f (p, 0)) :
    ContDiffAt ℝ k (fun z => dslope (fun t => f (z.1, t)) 0 z.2) (p, 0) :=
  dslope_smooth (by simpa using h)

public lemma ReadyAt.advance {m : P → Meter} {g : P → V 4 → Mat 4 4} {θ : P → V 3}
    {κ X : P → ℝ} {d : P → Trip}
    (h : ReadyAt (k+2) m p 0) (hg : ChamberAt (k+2) g p)
    (ht : ContDiffAt ℝ (k+2 : ℕ) θ p)
    (hk : ContDiffAt ℝ k κ p) (hz : κ p = 0)
    (hX : ContDiffAt ℝ k X p) (hd : ContDiffAt ℝ k d p) :
    ContDiffAt ℝ k (fun a => (m a).advance (g a) (θ a) (κ a) (X a) (d a)) p := by
  have hm := h.comp (b := (p, (0:ℝ))) (a := Prod.fst) contDiffAt_fst
  have hg := hg.comp (b := (p, (0:ℝ))) (a := Prod.fst) contDiffAt_fst
  have ht := ht.comp (p, (0:ℝ)) contDiffAt_fst
  have hv := dslope_cd (dslope_cd (hm.value hg ht contDiffAt_snd))
  have hx := dslope_cd (hm.dx hg ht contDiffAt_snd (j := k+1) le_rfl)
  have hb := (dslope_cd (hm.drift hg ht contDiffAt_snd)).of_le (m := k) (by simp)
  have e : κ p * X p = 0 := by rw [hz, zero_mul]
  rw [show (p, (0:ℝ)) = (p, κ p * X p) by rw [e]] at hv hx hb
  have hc := contDiffAt_id.prodMk (hk.mul hX)
  exact ((((hv.comp p hc).mul (hX.pow 2)).add (hd.snd.fst.mul hX)).add hd.fst).prodMk
    ((hd.snd.fst.add (hX.mul (hx.comp p hc))).prodMk
      (hd.snd.snd.add (hX.smul (hb.comp p hc))))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Meter
