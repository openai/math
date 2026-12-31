module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportCurve
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.WaveTransportStrongAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportWeightShift

-- internal

/-!
# Velocity relative to a graph

Two calculations on slices, common to qualitative and quantitative analysis.

* `equation`: substituting the relative velocity in evolution.
* `choir`: testing against it in the energy method.

The latter is important for tolerance of rough forcing: with Hermitian
order-zero symbol B, we can trade B applied to relative velocity
for four Hermitian tests on derivatives, modulo lower order.
The graph symbol need only have skew scalar principal form.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Velocity

set_option autoImplicit false
open scoped Accelerate FastAdditive FastMat WeylNotation

@[expose] public section
noncomputable section

open PDO HF Ric Torus
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] {P : Plan 3}
  {d α β γ : ℋ ℝ} {k l : ℕ∞} {s t : ℝ}

/-- Equation giving the driver on relative velocity. RHS: its derivative
assuming exact wave generator with acceleration modeled by m,n; plus
residual applied to displacement. -/
lemma equation {m n a : ℋ (ℝ → SymbM ι)} (r : ℋ ℝ)
    (hm : P.S 2 α (m r)) (hn : P.S 1 α (n r))
    (ha : P.S 1 α (a r)) (hd : P.S 1 α (dt a r))
    (hα : P.g.Dom (1 : ℋ ℝ) α)
    {u v : ℋ (V 3 ι)} (hu : Ev (((torR 3 P.R).pi ι).Has s u))
    (hv : Ev (((torR 3 P.R).pi ι).Has t v)) :
    Ev ((n r - a r) ⋆ₒ (v - a r ⋆ₒ u) =
      m r ⋆ₒ u + n r ⋆ₒ v - (dt a r ⋆ₒ u + a r ⋆ₒ v) + res m n a r ⋆ₒ u) := /-impl-/ by
  have h : P.g.Dom α (α*α) := by simpa using hα.mul_left α
  have aa := ha.compM ha (1/2)
  have na := hn.compM ha (1/2)
  have p := (hd.mono (by norm_num) h).add aa
  have q := p.sub (hm.mono (by norm_num) h)
  have w := ha.opM_has (1/2) hu
  evt [(hn.sub ha).opM_sub (1/2) hv w, hn.opM_sub_left ha (1/2) hv, hn.opM_sub_left ha (1/2) w,
    q.opM_sub_left na (1/2) hu, p.opM_sub_left hm (1/2) hu, hd.opM_add_left aa (1/2) hu,
    ha.opM_compM ha (1/2) hu, hn.opM_compM ha (1/2) hu] with h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, h2, h3, res, h4, h5, h6, h7, h8]
  abel

/-! ## Jet tests -/

def tri {E : Type} [Add E] (f : Fin 3 → E) := f 0 + f 1 + f 2
def quad {E : Type} [Add E] (f : Fin 4 → E) := f 0 + tri (fun i => f i.succ)

/-- Hop from relative velocity to jets: send B to the time derivative,
and additional scalar multiples `p ξᵢ / (R²+|ξ|²)` times B
to spatial derivatives. Here p is real and `−i p` models the graph. -/
def voice (R : ℝ) (p : Symb 3 ℝ) (B : SymbM ι) : Fin 4 → SymbM ι :=
  Fin.cases B (fun i z => (p z * z.2 i * brR R z.2 ^ (-2:ℝ)) • B z)

omit [Fintype ι] in
lemma voice_herm (R : ℝ) (p : Symb 3 ℝ) (B : SymbM ι)
    (i : Fin 4) (z) (h : (B z).conjTranspose = B z) :
    (voice R p B i z).conjTranspose = voice R p B i z := /-impl-/ by
  refine Fin.cases h (fun j => ?_) i
  rw [voice, Fin.cases_succ, Matrix.conjTranspose_smul, star_trivial, h]

-- begin internal

private abbrev invSq (R : ℝ) : Symb 3 ℝ := fun z => brR R z.2 ^ (-2:ℝ)

private lemma weight (hd : P.g.Dom (1 : ℋ ℝ) d) : P.Strong d k (-2) 1 (invSq P.R) :=
  ((P.strong_weight (-2)).lower le_top).cost hd

private lemma freq (hd : P.g.Dom (1 : ℋ ℝ) d) (i : Fin 3) :
    P.Strong d k 1 1 (fun z => z.2 i) :=
  ((P.strong_coord i).lower le_top).cost hd

-- end internal

lemma voice_strong {T : Clock} {p : ℋ (ℝ → Symb 3 ℝ)} {B : ℋ (ℝ → SymbM ι)}
    (hp : P.TStrong T d k l 1 α p) (hb : P.TStrong T d k l 0 β B)
    (hd : P.g.Dom (1 : ℋ ℝ) d) (hα : P.g.Dom (1 : ℋ ℝ) α) (i : Fin 4) :
    P.TStrong T d k l 0 (β*α) (fun r => voice P.R (p r) (B r) i) := /-impl-/ by
  refine Fin.cases (hb.amp (by simpa using hα.mul_left β)) (fun j => ?_) i
  exact (((hp.mul (freq hd j).tStrong).mul (weight hd).tStrong).smul hb).relabel
    (by norm_num) (by simp [mul_comm])

-- begin internal

section
variable [DecidableEq ι]

private def tooth (i : Fin 3) : SymbM ι := skew (fun z => -z.2 i)

private lemma tooth_act (i : Fin 3) (x : State ι) :
    tooth i ⋆ₒ x.1 = x.jet (some i.succ) := by
  unfold tooth skew
  rw [opM_freq _ (fun ξ => (-Complex.I * ↑(-ξ i)) • 1)]
  funext s k
  simp [State.jet, dp, Matrix.one_apply]

private lemma principal {r} (hr : 0 < r) (p) (B : SymbM ι) :
    B * skew p + tri (fun i => voice r p B i.succ * tooth i) =
      fun z => r^2 • (invSq r z • (B * skew p : SymbM ι) z) := by
  funext z
  have h (i : Fin 3) :
      (voice r p B i.succ * tooth i : SymbM ι) z =
        (-(z.2 i)^2 * invSq r z) • (B * skew p : SymbM ι) z := by
    change ((p z * z.2 i * invSq r z) • B z) * skewL (-z.2 i) = (_ : ℝ) • (B z * skewL (p z))
    rw [smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm, ← map_smul, ← map_smul]
    congr 2
    simp only [smul_eq_mul]
    ring
  simp only [tri, Pi.add_apply, h, ← add_smul, smul_smul]
  nth_rw 1 [← one_smul ℝ ((B * skew p : SymbM ι) z)]
  rw [← add_smul]
  congr 1
  have d := sq_brR r z.2
  rw [dotProduct, Fin.sum_univ_three] at d
  rw [invSq, Real.rpow_neg (brR_nonneg ..), Real.rpow_two]
  field_simp [(brR_pos hr z.2).ne']
  linear_combination d

end

private lemma sq_down (hd : P.g.Dom (1 : ℋ ℝ) d) (h : P.g.Dom (α * d^2) γ) : P.g.Dom α γ := by
  simpa using ((hd.pow 2).mul_left α).trans h

/-- Tracking an order-one output with its principal symbol. -/
private def Mark (P : Plan 3) (d : ℋ ℝ) (l : ℕ∞) (γ : ℋ ℝ) (u : ℋ (V 3 ι))
    (b : ℋ (SymbM ι)) (v : ℋ (V 3 ι)) : Prop :=
  ∃ a : ℋ (SymbM ι), P.S 1 γ a ∧ P.Strong d l 0 γ (a-b) ∧ Ev (a ⋆ₒ u = v)

namespace Mark
variable {u v w : ℋ (V 3 ι)} {a b : ℋ (SymbM ι)}

private lemma add (hu : Ev (((torR 3 P.R).pi ι).Has s u))
    (ha : Mark P d l γ u a v) (hb : Mark P d l γ u b w) :
    Mark P d l γ u (a+b) (v+w) := by
  obtain ⟨x, hx, rx, ex⟩ := ha
  obtain ⟨y, hy, ry, ey⟩ := hb
  refine ⟨_, hx.add hy, by simpa only [add_sub_add_comm] using! rx.add ry, ?_⟩
  evt [ex, ey, hx.opM_add_left hy (1/2) hu] with ex ey h
  rw [h, ex, ey]

private lemma pair (hu : Ev (((torR 3 P.R).pi ι).Has s u)) (hl : l+1 ≤ k)
    (hd : P.g.Dom (1 : ℋ ℝ) d)
    (ha : P.Strong d k 0 α a) (hb : P.Strong d k 1 β b)
    (h : P.g.Dom (α*β * d^2) γ) :
    Mark P d l γ u (a*b) (a ⋆ₒ b ⋆ₒ u) :=
  ⟨_, (ha.compM hb (1/2)).sy.mono (by simp) (sq_down hd h),
    (ha.compSub hb (1/2) hl).mono (by simp) h, ha.sy.opM_compM hb.sy (1/2) hu⟩

end Mark

-- end internal

variable [DecidableEq ι]

/-- Four voices can replicate `B` applied to the relative velocity, up to
an order-zero operator on displacement. This converts the pairing test on
relative velocity to four tests on jets (still Hermitian by `voice_herm`). -/
lemma choir {p : ℋ (Symb 3 ℝ)} {a B : ℋ (SymbM ι)}
    (hp : P.Strong d k 1 α p) (hlo : P.Strong d k 0 α (a - skew p))
    (hb : P.Strong d k 0 β B)
    (hd : P.g.Dom (1 : ℋ ℝ) d) (hα : P.g.Dom (1 : ℋ ℝ) α)
    (hl : l+1 ≤ k) (hc : P.g.Dom (β*α * d^2) γ) (hr : P.g.Dom (P.R^2 * (β*α)) γ)
    (x : ℋ (State ι)) (hu : Ev (((torR 3 P.R).pi ι).Has s x.1))
    (hv : Ev (((torR 3 P.R).pi ι).Has t x.2)) :
    ∃ e : ℋ (SymbM ι), P.Strong d l 0 γ e ∧
      Ev (e ⋆ₒ x.1 = quad (fun i => voice P.R p B i ⋆ₒ x.jet (some i)) -
        B ⋆ₒ (x.2 - a ⋆ₒ x.1)) := /-impl-/ by
  let C : ℋ (Fin 4 → SymbM ι) := voice P.R p B
  have ha : P.Strong d k 1 α a := by simpa using (hlo.order zero_le_one).add hp.skew_sym
  -- Combine outputs, keeping track only of pointwise product symbols.
  have space (i : Fin 3) : Mark P d l γ x.1 (C i.succ * tooth i)
      (C i.succ ⋆ₒ x.jet (some i.succ)) := by
    have g : P.Strong d k 0 (β*α) (C i.succ) :=
      (voice_strong (T := fullClock) (k := ⊤) hp.tStrong hb.tStrong hd hα i.succ).eval
        0 (Ev.all (Set.mem_univ _))
    simp only [← tooth_act]
    exact Mark.pair hu hl hd g (freq hd i).neg.skew_sym (by simpa only [mul_one] using hc)

  let E : ℋ (SymbM ι) := B * a + tri (fun i => C i.succ * tooth i)
  let y : ℋ (V 3 ι) := tri (fun i => C i.succ ⋆ₒ x.jet (some i.succ))
  have h : Mark P d l γ x.1 E (B ⋆ₒ a ⋆ₒ x.1 + y) :=
    (Mark.pair hu hl hd hb ha hc).add hu (((space 0).add hu (space 1)).add hu (space 2))

  suffices g : P.Strong d l 0 γ E by
    obtain ⟨e, -, he, eqn⟩ := h
    refine ⟨e, by simpa using he.add g, ?_⟩
    evt [eqn, hb.sy.opM_sub (1/2) hv (ha.sy.opM_has (1/2) hu)] with eqn sub
    rw [eqn, sub]
    change _ = B ⋆ₒ x.2 + y - _
    abel

  -- Principal cancellation (mismatch due to the frequency floor).
  have sq : P.Strong d k 0 (P.R^2) (fun _ => P.R^2) :=
    (Plan.TStrong.const' (T := fullClock) (q := ⊤) .refl).eval 0 (Ev.all (Set.mem_univ _))
  have v : P.Strong d k 0 γ (B * skew p + tri (fun i => C i.succ * tooth i)) :=
    ((sq.smul ((weight hd).smul (hb.mat_mul hp.skew_sym))).mono (by norm_num)
      (by simpa using hr)).congr
        (P.one_le_R.mono fun hr => (principal (zero_lt_one.trans_le hr) p B).symm)
  have w : P.Strong d k 0 γ (B * (a - skew p)) :=
    (hb.mat_mul hlo).mono (by simp) (sq_down hd hc)
  simpa only [mul_sub, ← add_assoc, sub_add_cancel] using! (w.add v).lower (le_self_add.trans hl)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Velocity
