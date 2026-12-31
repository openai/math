module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRMonoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowSettingsCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow.Iteration
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Contraction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Rig.Flight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Rig.Returns -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.WaveEvolutionTorusExtension

-- internal

/-!
# Nonlinear stability and low extension (V E5.2, Stow)

Public results: `interior_step`, `ancient_low`, `periodic_low`.
Fixed period and fixed channels. These are
corollaries of two estimates (`Rig.fly`, `Rig.contraction`) in
a common setup (`Rig`). Interior argument here, exterior in `Returns`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5

set_option autoImplicit false
noncomputable section

open Set ER Wave Cyl Cyl.Stow

-- begin internal

section
set_option synthInstance.maxSize 512
open scoped Accelerate
open Filter Topology

/-!
## Interior argument

Combine one-step existence (`fly`) with many-step contraction
(`contraction`), on the interior ball with outflow boundary,
perturbed cosmological constant, and general ball data. Use one definite
(not necessarily continuous) step selector. In the contracting estimate
we suppose inputs measured by outer infinitesimal ε and parameters by a
much smaller δ; we move a fixed finite number of steps to get the estimate.
-/

namespace Rig

private theorem extension {n : ℕ} {R : ℝ} (hn : 3 ≤ n) (hr : Radius R) :
    ∃ C, 0 ≤ C ∧ ∀ {d : Datum}, YOn n (ball R) d →
      ∃ y : Datum, YHas n y ∧ PairOn (ball R) y d ∧ ynorm n y ≤ C * yn n (ball R) d := by
  obtain ⟨G, hG⟩ := hr.domain.lip.hGeom (ball_compact _).isBounded
  have sub : ball R ⊆ Metric.closedBall 0 R :=
    fun x hx => mem_closedBall_zero_iff.mpr ((norm_le_len x).trans hx)
  obtain ⟨A, hA, f⟩ := Torus.hExtendR_bound (Ten ℝ) G (show 3 < 2*n by omega) hr
  obtain ⟨B, hB, g⟩ := Torus.hExtendR_bound (Ten ℝ) G (show 3 < 2*(n-1) by omega) hr
  have hp := hA.trans (le_max_left A B)
  refine ⟨max A B, hp, fun {d} hd => ?_⟩
  obtain ⟨e₁, h₁⟩ := f _ hG sub _ hd.1
  obtain ⟨e₂, h₂⟩ := g _ hG sub _ hd.2
  refine ⟨(_, _), ⟨h₁.has, h₂.has⟩, ⟨e₁, e₂⟩, max_le (h₁.le.trans ?_) (h₂.le.trans ?_)⟩
  · exact mul_le_mul (le_max_left ..)
      (le_add_of_nonneg_right (hNorm_nonneg ..)) (hNorm_nonneg ..) hp
  · exact mul_le_mul (le_max_right ..)
      (le_add_of_nonneg_left (hNorm_nonneg ..)) (hNorm_nonneg ..) hp

variable {m : ℕ} {R a L : ℝ} {s₀ : Settings} {g₀ : TenF}
  (r : Rig m .out R a L s₀ g₀)

/-- Output w of an interior solve step in response to data d and
cosmological parameter v. Size parameter ε and cost K. -/
structure Response (d : Datum) (v K ε : ℝ) (w : TenF) : Prop where
  initial : PairOn (ball R) (ydata w a) d
  light : Light a L m (K*ε) w
  jets : JetsBd (m-3 : ℕ) w (strip a (a+L)) (K*ε)
  flight : ∃ p, r.Allows (K * |v|) p ∧ r.Flight p w
  solves : ∀ x ∈ box R a L, ({s₀ with Lambda := v} : Settings).law.F (g₀ + w) x = 0

private theorem lambda_small :
    ∃ δ > 0, ∃ A > 0, ∀ {v}, |v| ≤ δ → r.Allows (A * |v|) (r.payload {s₀ with Lambda := v} g₀) := by
  obtain ⟨δ, hd, A, ha, prod⟩ := r.produce
  refine ⟨δ, hd, A, zero_lt_one.trans_le ha, fun {v} hv => ?_⟩
  by_cases h : v = 0
  · rw [h, abs_zero, mul_zero,
      show ({s₀ with Lambda := 0} : Settings) = s₀ by rw [← r.cycle.periodic.Lambda],
      payload_ref]
    exact r.allows_ref
  · exact prod _ ⟨abs_pos.mpr h, hv⟩ _ _ (r.interior_scene le_rfl)

/-- Existence with a consistent step selector. -/
private theorem responses :
    ∃ σ > 0, ∃ K > 0, ∃ pick : Datum → ℝ → TenF, ∀ {d v ε},
      YOn m (ball R) d → yn m (ball R) d ≤ ε → |v| ≤ ε → ε ≤ σ →
      r.Response d v K ε (pick d v) := by
  obtain ⟨δ, hd, C, hC, fly⟩ := r.fly
  obtain ⟨γ, hg, A, hA, hp⟩ := r.lambda_small
  obtain ⟨B, hB, ext⟩ := extension (le_trans (by decide) r.order) r.cycle.radius
  obtain ⟨μ, hμ, hm⟩ := r.margin
  let M := max A B
  let K := C * M
  have hM : 0 < M := hA.trans_le (le_max_left ..)
  have km : M ≤ K := le_mul_of_one_le_left hM.le hC
  have hk := hM.trans_le km
  refine threshold ?_
  filter_upwards [pad hg, pad hμ, pad.mul hk hμ, pad.mul hM hd] with σ pay scene safe launch
  have dofly {d : Datum} {v ε} (hr : YOn m (ball R) d)
      (hn : yn m (ball R) d ≤ ε) (hv : |v| ≤ ε) (he : ε ≤ σ) :
      ∃ w, r.Response d v K ε w := by
    obtain ⟨y, hy, pair, hyb⟩ := ext hr
    have ep := (abs_nonneg v).trans hv
    have seed : r.Seed (M*ε) y :=
      ⟨hy, (hyb.trans (mul_le_mul_of_nonneg_left hn hB)).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) ep), nofun⟩
    have allows := hp (hv.trans (pay he))
    obtain ⟨w, recd, hf⟩ := fly (launch he)
      (allows.mono (mul_le_mul (le_max_left ..) hv (abs_nonneg _) hM.le)) seed
    rw [← mul_assoc] at recd
    refine ⟨w, recd.init.symm ▸ pair, recd.light, recd.jets,
      ⟨_, allows.mono (mul_le_mul_of_nonneg_right ((le_max_left ..).trans km)
        (abs_nonneg _)), hf⟩, ?_⟩
    exact fun x hx => ((r.interior_scene hv).physical hm (scene he) hf
      (fun _ hx => (recd.light.value hx).trans (safe he))
      (fun _ hx => JEq.refl (hf.reg _ hx.1)) x hx).2
  -- Choose a response with minimum input bound.
  let size (d : Datum) v := max (yn m (ball R) d) |v|
  have minfly (d : Datum) v (hr : YOn m (ball R) d) (he : size d v ≤ σ) :=
    dofly hr (le_max_left ..) (le_max_right ..) he
  choose! pick pick_spec using minfly
  refine ⟨K, hk, pick, fun {d v ε} hr hn hv he => ?_⟩
  have b : size d v ≤ ε := max_le hn hv
  have kb := mul_le_mul_of_nonneg_left b hk.le
  have h := pick_spec d v hr (b.trans he)
  exact ⟨h.initial, h.light.mono kb, h.jets.mono kb, h.flight, h.solves⟩

private theorem sep {ε δ : ℋ ℝ} (h : TwoTiny ε δ) (A : ℝ) : Ev (A * δ ≤ ε) := by
  have nh : ¬ ordinary.Dom ε (A * δ) :=
    fun hd => h.sep (hd.trans (Gauge.Dom.refl.const_mul A))
  exact (le_of_tiny h.outer.pos nh).mono fun e => (le_abs_self _).trans e

/-- Contraction on chains of responses: after N steps, the terminal
data have size at most half the size parameter ε, when parameters
have size at most δ (small enough relative to ε). -/
private theorem contracts (hd : Decay R a L s₀ g₀ m) {K : ℝ} (hk : 0 < K) :
    ∃ N : ℕ, 0 < N ∧ ∃ γ > 0, ∃ A : ℝ, ∀ {δ ε}, δ ≤ ε → A*δ ≤ ε → ε ≤ γ →
      ∀ (d : ℕ → Datum) (v : ℕ → ℝ) (w : ℕ → TenF),
        (∀ i < N, r.Response (d i) (v i) K ε (w i)) →
        (∀ i < N, |v i| ≤ δ) →
        (∀ i < N, d (i+1) = ydata (w i) (a+L)) →
        yn m (ball R) (d N) ≤ ε/2 := by
  -- Contraction on N steps requested with a factor paying for the
  -- fixed cost of a response, and leaving room for source effects.
  let q := (1/4) / K
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨N, hN, γ, hg, D, _, h⟩ :=
    r.contraction (le_trans (by decide) r.order) le_rfl hd hq
  refine ⟨N, hN, γ/K, div_pos hg hk, 4*D*K, ?_⟩
  intro δ ε hδε cost eg d v w resp hv pair
  have bε := (le_div_iff₀' hk).mp eg
  have bδ := (mul_le_mul_of_nonneg_left hδε hk.le).trans bε
  have fl i (hi : i < N) : r.Shift m γ (K*δ) (w i) := by
    obtain ⟨p, hp, hf⟩ := (resp i hi).flight
    exact hf.shift bδ (hp.mono (mul_le_mul_of_nonneg_left (hv i hi) hk.le))
      ((resp i hi).light.mono bε)
  have contracted := h w fl
    (fun i hi => pair i (by omega) ▸ (resp _ hi).initial.symm)
  have last := pair (N-1) (by omega)
  rw [Nat.sub_add_cancel hN] at last
  rw [last]
  refine contracted.trans ?_
  calc
    _ ≤ q * (K*ε) + D * (K*δ) :=
      add_le_add (mul_le_mul_of_nonneg_left ((resp 0 hN).light.bound _ r.left) hq.le) le_rfl
    _ ≤ _ := by
      rw [← mul_assoc, div_mul_cancel₀ (1/4) hk.ne']
      linarith only [cost]

end Rig

end

-- end internal

public section
open scoped EO

variable {R a L : ℝ} {s₀ : Settings} {g₀ : TenF}

/-- Stable dynamics on the interior cylinder. Existence of a step (block
solve) map for small data with cosmological parameter `v`. Input data `d`
is measured from the reference; output is the metric (not difference).

The solutions obey a linear bound and a strict size-contraction estimate after
`n` periods. Stated on infinitesimal neighborhoods (Cur; fixed model):

* For input and parameter O(ε), analogously bound the solutions
  (Cauchy size and jets to m−5).
* After n steps, the terminal Cauchy size is at most ε/2 if at each
  launch the input has size at most ε and parameters are bounded by
  a δ which is little-oh of ε.
-/
theorem interior_step
    (m : ℕ) (hm : 300 ≤ m) (h : Cycle (m + 30 : ℕ) .out R a L s₀ g₀)
    (hs : (s₀.eBlock g₀).Stable m .out (ball R) a (a + L))
    (hd : Decay R a L s₀ g₀ m) :
    ∃ (step : YData (Ten ℝ) → ℝ → TenF) (n : ℕ), 0 < n ∧
      (∀ (d : ℋ (YData (Ten ℝ))) (v ε : ℋ ℝ), Tiny ε →
        Ev (YOn m (ball R) d) → ordinary.Dom (yn m (ball R) d) ε → ordinary.Dom v ε →
        ∃ C > 0, Ev (
          let g := step d v
          let s := { s₀ with Lambda := v }
          PairOn (ball R) (ydata (g - g₀) a) d ∧
          (∀ x ∈ box R a L, s.law.F g x = 0) ∧
          JetsBd (m - 5 : ℕ) (g - g₀) (box R a L) (C * ε) ∧
          SliceBd m (ball R) a (a + L) (g - g₀) (C * ε))) ∧
      (∀ (d : ℋ (ℕ → YData (Ten ℝ))) (v : ℋ (ℕ → ℝ)) (ε δ : ℋ ℝ),
        TwoTiny ε δ →
        (∀ j : ℕ, j < n → Ev (
          YOn m (ball R) (d j) ∧ yn m (ball R) (d j) ≤ ε ∧ |v j| ≤ δ ∧
          d (j + 1) = ydata (step (d j) (v j) - g₀) (a + L))) →
        Ev (yn m (ball R) (d n) ≤ ε / 2)) := /-impl-/ by
  obtain ⟨r⟩ := Rig.interior_rig hm h hs
  obtain ⟨σ, hσ, K, hk, pick, hpick⟩ := r.responses
  obtain ⟨n, hn, γ, hg, A, cost⟩ := r.contracts hd hk
  refine ⟨fun d v => g₀ + pick d v, n, hn, ?_, ?_⟩
  · -- Respond with input bound C * ε and restrict to the ball.
    intro d v ε ht hy hd hv
    obtain ⟨C, hC, hc⟩ : ∃ C, 1 ≤ C ∧ Ev (‖yn m (ball R) d‖ ≤ C*ε ∧ ‖v‖ ≤ C*ε) :=
      of_huge fun _ hc => (hc.bound hd ht.pos).and (hc.bound hv ht.pos)
    obtain ⟨B, hB, restrict⟩ := restriction (Ten ℝ) R m
    have bp := zero_lt_one.trans_le hB
    have cp := zero_lt_one.trans_le hC
    refine ⟨B * K * C, mul_pos (mul_pos bp hk) cp, ?_⟩
    evt [hy, hc, ht.pos, Rig.tiny_le ht (div_pos hσ cp)] with hy hc ep eσ
    have b := hpick hy ((le_abs_self _).trans hc.1) hc.2 ((le_div_iff₀' cp).mp eσ)
    have nn := (mul_pos hk (mul_pos cp ep)).le
    simp only [add_sub_cancel_left, mul_assoc]
    refine ⟨b.initial, b.solves, ?_, ?_⟩
    · exact jbd_mono b.jets (fun _ hx => hx.1) (by enat_omega)
        (le_mul_of_one_le_left nn hB)
    · intro t ht'
      have py := b.light.path.has _ ht'
      exact ⟨yOn py R, (restrict py).trans
        (mul_le_mul_of_nonneg_left (b.light.bound _ ht') bp.le)⟩
  · -- Respond with input bound ε at each step. Apply contraction on the chain.
    intro d v ε δ ht steps
    have run := (Ev.forall_mem_finite (finite_Iio n)).mpr steps
    evt [run, Rig.sep ht 1, Rig.sep ht A, Rig.tiny_le ht.outer hg, Rig.tiny_le ht.outer hσ]
      with run hδε price eg eσ
    rw [one_mul] at hδε
    exact cost hδε price eg d v (fun i => pick (d i) (v i))
      (fun i hi => hpick (run i hi).1 (run i hi).2.1 ((run i hi).2.2.1.trans hδε) eσ)
      (fun i hi => (run i hi).2.2.1)
      (fun i hi => by rw [(run i hi).2.2.2, add_sub_cancel_left])

/-- Exterior low extension on blocks numbered to the past, preserving
smallness and exponential convergence to the reference. Assume small
changes of settings and input collar solutions, with size bounded by
ε times a geometric factor (can be constant). The collar solves with
cap channels off. Get exact agreement outside r' and bounds through
m−10. -/
theorem ancient_low
    (m : ℕ) (hm : 300 ≤ m) (h : Cycle (m + 30 : ℕ) .supp R a L s₀ g₀)
    (hs : (s₀.eBlock g₀).Stable m .supp (ball R) a (a + L))
    (hd : Decay R a L s₀ g₀ m)
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    ∃ r' ∈ Ioo r R, ∃ δ > 0, ∃ C > 0,
    ∀ ε ∈ Ioc 0 δ, ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ (s : ℕ → Settings) (v : ℕ → TenF),
      (∀ j, Near (m + 30 : ℕ) (box R a L) (s j) s₀ (ε * θ ^ j)) →
      Joins (ann r R) a L v →
      (∀ j, JetsBd (m + 30 : ℕ) (v j - g₀) (cyl (ann r R) a (a + L)) (ε * θ ^ j)) →
      (∀ j, ∀ x ∈ cyl (ann r R) a (a + L), (s j).base.F (v j) x = 0) →
      ∃ g : ℕ → TenF,
        Joins (ball R) a L g ∧
        (∀ j, JetsBd (m - 10 : ℕ) (g j - g₀) (box R a L) (C * (ε * θ ^ j))) ∧
        (∀ j, ∀ x ∈ box R a L, (s j).law.F (g j) x = 0) ∧
        (∀ j, ∀ x, r' ≤ rad x → g j x = v j x) := /-impl-/ by
  obtain ⟨_, ⟨q⟩⟩ := Rig.exterior_rig hm h hs hr
  obtain ⟨δ, hδ, C, hC, ext⟩ := q.extend_ancient hd
  refine ⟨_, q.tight, δ, hδ, C, hC, ?_⟩
  intro ε he θ ht s v hn hj hv eqn
  have ha : Antitone (fun j : ℕ => ε * θ ^ j) :=
    fun _ _ hle => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.1.le ht.2 hle) he.1.le
  have small j : ε * θ ^ j ∈ Ioc 0 δ :=
    ⟨mul_pos he.1 (pow_pos ht.1 _), (ha (Nat.zero_le j)).trans (by simpa using he.2)⟩
  obtain ⟨g, hg, out⟩ := ext _ s v ha small (fun j => ⟨hn j, hv j, eqn j⟩) hj
  exact ⟨g, hg, fun j => (out j).jets, fun j => (out j).solves,
    fun j => (out j).far⟩

/-- Periodic exterior low extension under a small change of settings
and collar solution. Get periodic extensions, convergence to reference
through m−10, and exact agreement with the input outside r'. -/
theorem periodic_low
    (m : ℕ) (hm : 300 ≤ m) (h : Cycle (m + 30 : ℕ) .supp R a L s₀ g₀)
    (hs : (s₀.eBlock g₀).Stable m .supp (ball R) a (a + L))
    (hd : Decay R a L s₀ g₀ m)
    (hd' : Decay R a L s₀ g₀ (m - 25))
    {r : ℝ} (hr : r ∈ Ioo 0 R)
    {s : ℋ Settings} {v : ℋ TenF}
    (hp : Ev (s.Periodic L))
    (hc : SettingsCv (m + 30 : ℕ) (box R a L) s s₀)
    (hp' : Ev (Cyl.Periodic v L))
    (hc' : JetsCv (m + 30 : ℕ) (cyl (ann r R) a (a + L)) v g₀)
    (hv : Ev (∀ x ∈ cyl (ann r R) a (a + L), s.base.F v x = 0)) :
    ∃ r' ∈ Ioo r R, ∃ g : ℋ TenF,
      JetsCv (m - 10 : ℕ) (Cyl.tube R) g g₀ ∧
      Ev (Cyl.Periodic g L ∧ COn (m - 10 : ℕ) g (Cyl.tube R) ∧
        (∀ x ∈ Cyl.tube R, (s.repeated a L).F g x = 0) ∧
        (∀ x, r' ≤ rad x → g x = v x)) := /-impl-/ by
  obtain ⟨_, ⟨q⟩⟩ := Rig.exterior_rig hm h hs hr
  refine ⟨_, q.tight, q.extend_periodic hd hd' hp hp' (fun ε he => ?_)⟩
  exact (near_cv (compact_box ..) hc he).and
    ((jbd_cv (Rig.compact_ring ..) hc' he).and hv)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5
