module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierParamCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobFourierGauge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierVolume -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobIntegralDom

-- internal

/-!
# Symbol estimates for Fourier series

For periodic symbols. If spatial derivatives cost `c`, then coefficients
decay rapidly beyond that box; this holds also with (possibly masked)
symbol dependence on auxiliary parameters, with its own costs.

In `sym_partial_series` we give symbol estimates for the Fourier tail,
i.e. error of a finite synthesis, rapidly decreasing in how far out we
truncate. Key observation: differentiation, even in parameters, commutes
with the truncation (write each term as a coefficient of a translate).
Thus we need only the scalar bound; sum coefficient decay and use
eventual Fourier inversion, at large finite derivative order.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open scoped Accelerate FastAdditive
open MeasureTheory Filter
open scoped Real ContDiff ComplexConjugate Topology

open scoped Dominance

variable {d : ℕ} {G : Gauge}

open Gauge

theorem ev_syn_fc {f : ℋ (X d → ℂ)} (pf : Ev (Per f))
    (hf : ∀ x : ℋ (X d), UCAt ⊤ f x) :
    Ev (Summable (fc f) ∧ syn (fc f) = f) := /-impl-/ by
  evt [pf, ev_global hf (d+1) le_top] with pf hc
  obtain ⟨_, h⟩ := pf.cBd hc
  obtain ⟨_, _, hb⟩ := norm_fc_le_cBd d (d+1)
  have hs := ((summable_wt (by push_cast; linarith only)).mul_left _).of_norm_bounded (hb pf h)
  exact ⟨hs, syn_fc pf hc.continuous hs⟩

theorem dom_fc {f : ℋ (X d → ℂ)} {a : ℋ ℝ}
    (hf : ∀ x : ℋ (X d), G.Dom (f x) a) (k : ℋ (Z d)) :
    G.Dom (fc f k) a := /-impl-/ by
  obtain ⟨C, h, hb⟩ := Dom.uniform (p := fun _ => True) (x := f) (a := fun _ => a)
    (fun x _ => hf x)
  apply h.apply
  evt [hb]
  refine (norm_integral_le_of_norm_le_const (C := C * |a|) ?_).trans (by simp)
  exact Eventually.of_forall fun x => by simpa using hb.2 x trivial

theorem dom_fc_decay {f : ℋ (X d → ℂ)} (c : ℋ (X d)) {a : ℋ ℝ}
    (hc : Ev (∀ i, 0 < c i)) (pf : Ev (Per f))
    (hf : ∀ x : ℋ (X d), G.Sym ⊤ f x c a)
    (k : ℋ (Z d)) (n : ℕ) :
    G.Dom (fc f k) (a * (br (lat k / c) ^ n)⁻¹) := /-impl-/ by
  induction n generalizing f a with
  | zero => simpa using dom_fc (fun x => (hf x).val) k
  | succ n ih =>
    simp only [pow_succ, mul_inv, ← mul_assoc]
    apply dom_decay_step hc (ih pf hf)
    intro i
    have ep : Ev (Per (pd i f)) := by evt [pf]; exact pf.pd i
    refine ((ih ep (fun x => (hf x).pd i le_top)).trans (by dominance only)).congr ?_
    evt [pf, ev_global (fun x => (hf x).uc) 1 le_top] with pf h
    rw [fc_pd pf (by simpa using h)]
    simp [dp]

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [Finite ι]

variable {f : ℋ (P × X d → ℂ)} {p : ℋ P} {cap : ℋ (ι → ℝ)}
  {m : Mask ι} {a : ℋ ℝ}

-- begin internal

omit [Finite ι] in
private lemma per_joint {f : P × X d → ℂ} {p : P} (w : List (ι ⊕ Fin d))
    (pf : ∀ᶠ q in 𝓝 p, Per (fun x => f (q, x))) : Per (fun x => pds w f (p, x)) := by
  intro x k
  have h : (fun z => f (z + (0, step k))) =ᶠ[𝓝 (p, x)] f := by
    filter_upwards [continuousAt_fst.eventually pf] with ⟨q, y⟩ h
    simpa using h y k
  simpa [pds_comp_add_right] using pds_congr w h

omit [Finite ι] in
private lemma sym_joint {c : ℋ (X d)} {x : ℋ (X d)}
    (hf : G.Sym ⊤ f (p, x) (Sum.elim cap c) a m.left)
    (w : List (ι ⊕ Fin d)) (hw : w ∈ m.left) :
    G.Sym ⊤ (fun y => pds w f (p, y)) x c (a * (w.map (Sum.elim cap c)).prod) := by
  refine (hf.pds_mask w le_top (m' := m.left.after w hw) (fun _ h => h)).curryRight ?_
  intro v _
  rw [Mask.mem_after, Mask.mem_via]
  rw [Mask.mem_via] at hw
  simpa using hw

-- end internal

theorem sym_param_fc (c : ℋ (X d)) (hc : Ev (∀ i, 0 < c i))
    (pf : Ev (∀ᶠ q in 𝓝 p, Per (fun x => f (q, x))))
    (hf : ∀ x : ℋ (X d), G.Sym ⊤ f (p, x) (Sum.elim cap c) a m.left)
    (k : ℋ (Z d)) (n : ℕ) :
    G.Sym ⊤ (fun q => fc (fun x => f (q, x)) k) p cap
      (a * (br (lat k / c) ^ n)⁻¹) m := /-impl-/ by
  refine ⟨fun j _ => ?_, fun v _ hv => ?_⟩
  · evt [ev_joint hf j] with hr
    exact reg_param_fc (ι := ι) hr _
  · have hr := ev_joint hf v.length
    have hs (x) := sym_joint (hf x) (v.map Sum.inl) (by simpa [Mask.mem_via])
    simp only [List.map_map, Function.comp_def, Sum.elim_inl] at hs
    refine ((dom_fc_decay c hc (pf.mono (per_joint _)) hs k n).congr_right
      (Ev.all (mul_right_comm ..))).congr ?_
    evt [hr]
    simp_rw [pds_param_fc v hr, pds_left v (hr _)]

-- begin internal

private def tail (t : Finset (Z d)) (f : X d → ℂ) (x : X d) : ℂ :=
  f x - ∑ k ∈ t, wave (lat k) x * fc f k

private lemma dom_tail {f : ℋ (X d → ℂ)} (R : ℋ ℝ) (hR : Ev (1 ≤ R))
    (pf : Ev (Per f)) (hf : ∀ x : ℋ (X d), G.Sym ⊤ f x (fun _ => R) a)
    (t : ℋ (Finset (Z d))) {N : ℋ ℝ} (hN : Ev (0 < N))
    (ht : Ev (∀ k, ‖k‖ ≤ N*R → k ∈ t)) (x : ℋ (X d)) (n : ℕ) :
    G.Dom (tail t f x) (a * R ^ d * (N ^ n)⁻¹) := by
  let g : ℋ (Z d → ℂ) := (t : Set (Z d))ᶜ.indicator (fun k => wave (lat k) x * fc f k)
  have hg : G.SumDom g (R ^ d * (a * (N ^ n)⁻¹)) := by
    apply (sumDom_tail G R hR).scale
    intro k
    by_cases hk : Ev (k ∈ t)
    · exact Dom.zero.congr (by evt [hk]; simp [g, hk])
    have ko := Ev.not_iff.mpr hk
    apply Dom.congr (x := wave (lat k) x * fc f k) _ (by evt [ko]; simp [g, ko])
    have hw : G.Dom (wave (lat k) x) 1 := Dom.of_le (by evt []; simp)
    have hdec := dom_fc_decay (fun _ => R) (by evt [hR]; intro; positivity)
      pf hf k (n+(d+1))
    have div_eq (k : Z d) (r : ℝ) : lat k / (fun _ => r) = r⁻¹ • lat k := by
      funext i; simp [div_eq_inv_mul]
    simp only [div_eq, pow_add] at hdec
    have gap : Ev (N ≤ br (R⁻¹ • lat k)) := by
      evt [ht, hR, ko]
      apply le_trans _ (norm_le_br _)
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_lat,
        le_inv_mul_iff₀' (by positivity)]
      exact (not_le.mp (mt (ht k) ko)).le
    dominance only [gap, hN, hw, hdec]
  apply (hg.dom.trans (by dominance only)).congr
  evt [ev_syn_fc pf (fun y => (hf y).uc)] with H
  have hsum := (summable_syn H.1 x).sum_add_tsum_compl (s := t)
  rw [← syn, H.2, tsum_subtype _ (fun k => wave (lat k) x * fc f k)] at hsum
  exact eq_sub_iff_add_eq'.mpr hsum

include ι in
private lemma reg_term {f : P × X d → ℂ} {p : P} {n : ℕ∞} (hr : ∀ y, CAt n f (p, y))
    (x : X d) (k : Z d) :
    CAt n (fun z => wave (lat k) z.2 * fc (fun y => f (z.1, y)) k) (p, x) :=
  ((contDiff_wave_right _).comp contDiff_snd).contDiffAt.mul
    ((reg_param_fc (ι := ι) hr k).comp (p, x) (f := Prod.fst) contDiffAt_fst)

private lemma pds_tail {f : P × X d → ℂ} {p : P} (v : List (ι ⊕ Fin d))
    (pf : ∀ᶠ q in 𝓝 p, Per (fun x => f (q, x))) (hr : ∀ y, CAt v.length f (p, y))
    (t : Finset (Z d)) (x : X d) :
    pds v (fun z => tail t (fun y => f (z.1, y)) z.2) (p, x) =
      tail t (fun y => pds v f (p, y)) x := by
  unfold tail
  have hs := reg_term (ι := ι) hr x
  rw [pds_sub v (hr x) (ContDiffAt.sum fun k _ => hs k), pds_sum v (fun k _ => hs k)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have e := pds_fc_shift (p := (p, x)) (f := f) v (fun y => (0, y)) (by fun_prop)
    (fun y => by simpa using hr (y+x)) k
  simp only [Prod.add_def, zero_add, fc_translate (per_joint v pf)] at e
  refine (pds_congr v ?_).trans e
  filter_upwards [continuousAt_fst.eventually pf] with z hz
  exact (congrFun (fc_translate hz z.2) k).symm

-- end internal

/-- Tail estimate when spatial cost is `R ≥ 1` and truncation retains
all frequencies up to `N * R` (in sup norm). `N` can vary. -/
theorem sym_partial_series (R : ℋ ℝ) (hR : Ev (1 ≤ R))
    (pf : Ev (∀ᶠ q in 𝓝 p, Per (fun x => f (q, x))))
    (hf : ∀ x : ℋ (X d), G.Sym ⊤ f (p, x) (Sum.elim cap (fun _ => R)) a m.left)
    (t : ℋ (Finset (Z d))) {N : ℋ ℝ} (hN : Ev (0 < N))
    (ht : Ev (∀ k, ‖k‖ ≤ N * R → k ∈ t))
    (x : ℋ (X d)) (n : ℕ) :
    G.Sym ⊤
      (fun z => f z - ∑ k ∈ t, wave (lat k) z.2 * fc (fun y => f (z.1, y)) k)
      (p, x) (Sum.elim cap (fun _ => R)) (a * R ^ d * (N ^ n)⁻¹) m.left := /-impl-/ by
  constructor
  · intro j _
    evt [ev_joint hf j] with hr
    exact (hr x).sub (ContDiffAt.sum fun k _ => reg_term (ι := ι) hr x k)
  · intro v _ hv
    have h := dom_tail R hR (pf.mono (per_joint v)) (fun y => sym_joint (hf y) v hv)
      t hN ht x n
    refine (h.congr_right (by evt []; ac_rfl)).congr ?_
    evt [pf, ev_joint hf v.length] with pf hr
    exact (pds_tail v pf hr t x).symm

theorem sym_tail {f : ℋ (X d → ℂ)} (R : ℋ ℝ) (hR : Ev (1 ≤ R))
    (pf : Ev (Per f)) (hf : ∀ x : ℋ (X d), G.Sym ⊤ f x (fun _ => R) a)
    (t : ℋ (Finset (Z d))) {N : ℋ ℝ} (hN : Ev (0 < N))
    (ht : Ev (∀ k, ‖k‖ ≤ N * R → k ∈ t))
    (x : ℋ (X d)) (n : ℕ) :
    G.Sym ⊤ (fun y => f y - ∑ k ∈ t, wave (lat k) y * fc f k) x (fun _ => R)
      (a * R ^ d * (N ^ n)⁻¹) := /-impl-/
  (sym_partial_series (p := (0 : ℋ ℝ)) (cap := 1) (m := ⊤)
    (f := fun z => f z.2) R hR (pf.mono fun h => .of_forall fun _ => h)
    (fun y => (hf y).liftRight) t hN ht x n).curryRight fun _ _ => trivial

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
