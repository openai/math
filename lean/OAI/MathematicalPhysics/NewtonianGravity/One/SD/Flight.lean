module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Launch
public import OAI.MathematicalPhysics.NewtonianGravity.One.Probes
import OAI.MathematicalPhysics.NewtonianGravity.One.SD.Gate.Volume
import OAI.MathematicalPhysics.NewtonianGravity.One.SD.Impulse
import OAI.MathematicalPhysics.NewtonianGravity.One.Sites.Strip
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

/-!
# Free flight: the tests (Paper I, SD)

Here we set up the probes for use in the occupation method and
apply the packet cost bound to rule out failure of our tests on
ray data. Indeed we have the gate reduction of SB: if we capture
a paid cut by an open target, it can't be too cheap in packet
volume.

This gives `flight` on funded arcs.
-/

noncomputable section

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

namespace OAI.MathematicalPhysics.NewtonianGravity.One.SD
open Ul

namespace Gate
open Scale Table Labels

/-! ## Probe on packet space

Test when the coefficient c is zero or i's ray has nonzero longitudinal
and transverse components. Use a single adjustable threshold h to test:

* that rC is between 1 and L;
* that rD is of order L;
* that if c ≠ 0 then i has substantial longitudinal speed;
* that the width product is of order 1/rC² or smaller.
-/

variable [Table] [Labels]

open scoped RealInnerProductSpace

def hit (c L h : ℝ) : Set Packets :=
  let r (a) (q : Packets) := ‖q.1 a‖
  let n (a : Edge) (q : Packets) := (r a.2 q)⁻¹ • q.1 a.2
  let v (a : Edge) (q : Packets) := q.2.1 a.2 - s.coeff a.src • q.2.2
  let l a q := ⟪n a q, v a q⟫
  let w a q := ‖wedge (n a q) (v a q)‖
  let lever q := 1 - r i.2 q / r j.2 q * (l j q / l i q)
  let kick q := (2 / (r i.2 q * w i q ^ 2)) • (v i q - l i q • n i q)
  let Z q := ‖wedge (n j q) (v j q + (c * lever q) • kick q)‖
  let widths q := w θ q * w i q * w k q * Z q
  let score q :=
    |(r C q)⁻¹| + |r C q / L| + |r D q / L| + |L / r D q| +
      |c / l i q| + |(r C q)^2 * widths q|
  {q | r C q ≠ 0 ∧ r D q ≠ 0 ∧
    (c ≠ 0 → l i q ≠ 0 ∧ w i q ≠ 0) ∧ score q < h}

open Filter Topology

lemma open_hit (c L h : ℝ) : IsOpen (hit c L h) := by
  unfold hit
  extract_lets r n v l w lever kick Z widths score
  apply isOpen_iff_mem_nhds.mpr
  rintro q ⟨hc, hd, good, low⟩
  have hr (a) : r a q ≠ 0 := by rcases either a with rfl | rfl <;> assumption
  have hx (a) : ContinuousAt (fun q : Packets => q.1 a) q := by fun_prop
  have hv (a) : ContinuousAt (v a) q := by unfold v; apply Continuous.continuousAt; fun_prop
  have rr (a) : ContinuousAt (r a) q := (hx a).norm
  have nn (a) : ContinuousAt (n a) q := ((rr _).inv₀ (hr _)).smul (hx _)
  have ll (a) : ContinuousAt (l a) q := (nn a).inner (hv a)
  have hwedge (a) {f} (hf : ContinuousAt f q) :
      ContinuousAt (fun x => ‖wedge (n a x) (f x)‖) q :=
    ((wedge.continuous.continuousAt.comp (nn a)).clm_apply hf).norm
  have ww (a) : ContinuousAt (w a) q := hwedge a (hv a)
  have hh (x : ℝ) : ContinuousAt (fun _ => x) q := continuousAt_const
  have div : ContinuousAt (fun q => c / l i q) q := by
    by_cases hz : c = 0
    · simp only [hz, zero_div]; exact hh _
    exact (hh _).div (ll i) (good hz).1
  have zz : ContinuousAt Z q := by
    by_cases hz : c = 0
    · simp only [Z, hz, zero_mul, zero_smul, add_zero]; exact ww _
    have lv : ContinuousAt lever q :=
      (hh _).sub (((rr _).div (rr _) (hr _)).mul ((ll j).div (ll i) (good hz).1))
    have kk : ContinuousAt kick q :=
      ((hh _).div ((rr _).mul ((ww i).pow _))
        (mul_ne_zero (hr _) (pow_ne_zero _ (good hz).2))).smul
          ((hv i).sub ((ll i).smul (nn i)))
    exact hwedge j ((hv j).add (((hh _).mul lv).smul kk))
  have product : ContinuousAt widths q := (((ww θ).mul (ww i)).mul (ww k)).mul zz
  have cont : ContinuousAt score q :=
    ((rr C).inv₀ hc).abs
      |>.add ((rr C).div_const L).abs
      |>.add ((rr D).div_const L).abs
      |>.add ((hh L).div (rr D) hd).abs
      |>.add div.abs
      |>.add (((rr C).pow _).mul product).abs
  refine ((rr C).eventually_ne hc).and <| ((rr D).eventually_ne hd).and <|
    Eventually.and ?_ (cont.tendsto.eventually (gt_mem_nhds low))
  exact eventually_all.mpr fun hz =>
    ((ll i).eventually_ne (good hz).1).and ((ww i).eventually_ne (good hz).2)

def probe (c L : ℝ) : Probe Packets where
  hit := hit c L
  mono := by rintro _ _ le q ⟨a, b, g, h⟩; exact ⟨a, b, g, h.trans_le le⟩
  isOpen := open_hit c L

variable [World] [Scale]

def score (x : Pos) (R : Edge → Ray) (c : K) :=
  |(r x C)⁻¹| + |r x C / L| + |r x D / L| + |L / r x D| +
    |c / (R i).l| + |(r x C)^2 * product c R|

lemma hit_iff {q : Ul Packets} {c : ℝ} {h} :
    q ∈ Probe.uhit (std (probe c) L) h ↔
      let R := rays q.fst q.snd
      r q.fst C ≠ 0 ∧ r q.fst D ≠ 0 ∧
        (std c ≠ 0 → (R i).l ≠ 0 ∧ (R i).w ≠ 0) ∧
        score q.fst R (std c) < h := by
  dsimp only [score, product, Ray.Z, Ray.lever, Ray.ratio, Ray.kick, Ray.p,
    Ray.l, Ray.r, Ray.w, Ray.J, Ray.n, rays, r]
  transfer
  rfl

lemma in_target {q : Ul Packets} {c : ℝ} {h} {j₀}
    (small : h ≼ 1)
    (hq : s.Regular g j₀ q ∧ q ∈ Probe.uhit (std (probe c) L) h) :
    Target j₀ (std c) q.fst q.snd := by
  obtain ⟨reg, hp⟩ := hq
  obtain ⟨hc, hd, good, bill⟩ := hit_iff.mp hp
  have bounds :
      1 ≼ r q.fst C ∧ r q.fst C ≼ L ∧ r q.fst D ≍* L ∧
      std c / (rays q.fst q.snd i).l ≼ 1 ∧
      (r q.fst C)^2 * product (std c) (rays q.fst q.snd) ≼ 1 := by
    utrop <score> [small, hc, hd, bill, large]
  obtain ⟨lo, hi, long, speed, narrow⟩ := bounds
  exact {
    shape := ⟨lo, hi, long⟩
    speed := fun ne => by trop [speed, ne, (good ne).1]
    narrow
    vel := by trop [reg.vel, reg.speed, un_prod q.snd]
    ang := reg.ang }

omit [Labels] [Scale] in
lemma packet_rays (q v : Config3 ι) :
    rays (s.upacket q v).fst (s.upacket q v).snd = ray s q v := by
  funext a
  simp only [Sites.upacket, fst_pair, snd_pair, rays, ray, disp_formula]

/-- Capturing test failure. -/
lemma capture {q v : Config3 ι} {τ H} (start : Launch g L s q v τ H)
    (short : un ((s.uretro q v).at C) ≍* τ)
    (long : un ((s.uretro q v).at D) ≍* L)
    {c : ℝ} (good : std c ≠ 0 →
      (ray s q v i).w ≠ 0 ∧ 1 ≼ (ray s q v i).l)
    (narrow : product (std c) (ray s q v) ≼ (τ⁻¹)^2) :
    ∃ h, h ≼ 1 ∧ s.upacket q v ∈ Probe.uhit (std (probe c) L) h := by
  have speed : std c / (ray s q v i).l ≼ 1 := by
    by_cases ne : std c ≠ 0
    · trop [(good ne).2]
    · trop [not_ne_iff.mp ne]
  let x := s.uretro q v
  change r x C ≍* τ at short
  change r x D ≍* L at long
  refine ⟨score x (ray s q v) (std c) + 1, ?_, hit_iff.mpr ?_⟩
  · utrop <score> [start.large, start.upper, short, long, speed, narrow]
  · dsimp only
    rw [packet_rays, Sites.upacket, fst_pair]
    exact ⟨by utrop [short, start.large], by utrop [long, large],
      fun ne => ⟨by trop [(good ne).2], (good ne).1⟩, lt_add_one _⟩

end Gate

/-! ## Packing the probes -/

open Gate

variable {ι : Type} {m : Mass ι}

def factor (s : Sites m Bool) (b : Option Vertex) : ℝ :=
  b.elim 0 (fun a => -s.wt a)

lemma factor_eq [World] (s : Sites m Bool) (b : Option Vertex) :
    b.elim 0 (coef s) = std (factor s b) := by
  cases b
  · show (0 : K) = std (0 : ℝ)
    transfer; rfl
  · show -std _ = std (-_)
    transfer; rfl

/-- Probe tags cover possible sites, test labels (including choice
of coefficient), and gate anchor. -/
public def Tag (m : Mass ι) := Sites m Bool × Labels × Option Vertex × Vertex × Vertex

variable [Fintype ι]

public instance : Finite (Tag m) := by unfold Tag; infer_instance

/-- Probe at a cut for a width product failure. -/
public def flightProbe : Tag m → ℝ → Probe (Phase ι 3 × ℝ)
  | (s, labels, b, p, q), l =>
      s.gate p q (@probe ⟨ι, m, s⟩ labels (factor s b) l)

variable [World] {B : K}

open Scale in
lemma tests [Scale] {s : Sites m Bool} {z : Ul (Phase ι 3)} {τ H u}
    (high : L ≺ B) (he : m.uH z ≼ 1)
    (paid : ∀ tag : Tag m, Paid m B (std (flightProbe tag) L) z u)
    (start : Launch g L s z.fst z.snd τ H) (hu : τ * u ≼ 1) :
    Tests (ray s z.fst z.snd) τ⁻¹ (coef s) := by
  obtain ⟨a, short, long⟩ := start.labels
  intro i j k tree b
  rw [factor_eq]
  intro good θ narrow
  let : Table := ⟨ι, m, s⟩
  let labels : Labels := ⟨a, i, j, k, θ, tree⟩

  -- Capture.
  obtain ⟨_, small, hit⟩ := capture start short long good narrow

  -- Gate reduction.
  have gates (p q) : Paid m B (std (s.gate p q) (std (probe (factor s b)) L)) z u := by
    have eq : std (s.gate p q) (std (probe (factor s b)) L) =
        std (flightProbe (m := m) (s, labels, b, p, q)) L := by
      transfer
      rfl
    rw [eq]
    exact paid _
  obtain ⟨_, cheap, cloud, budget, in_gate⟩ :=
    start.cut.pay (.inr rfl) gates he (by trop [hu, start.clock, start.large]) small hit

  -- Cost on packet space.
  exact high.not_ge (budget.trans (estimate _ _ cloud (fun _ hv => in_target cheap (in_gate _ hv))))

open scoped Gauge

/-- Free flight on a funded arc. -/
public theorem flight {g : Gauge K} {L : K} {T : UArc m 3}
    (pos : 0 < L) (large : 1 ≺⟦g⟧ L) (log_le : log L ≼⟦g⟧ 1)
    (high : L ≺⟦g⟧ B) (energy : T.energy ≺⟦g⟧ 1)
    (fund : Funded B (fun tag : Tag m => std (flightProbe tag) L) T) :
    Flight g L T := by
  let : Scale := ⟨g, L, pos, large, log_le⟩
  intro x y lt sub
  obtain ⟨a, ha, u, hu, paid⟩ := fund lt sub
  refine ⟨a, ha, ?_⟩
  intro s τ b hb le start
  have e : m.uH (T.z a) ≼⟦g⟧ 1 := by rw [T.H_eq (sub ha)]; exact energy.le
  exact dynamics T energy (sub ha) hb start (tests high e paid start
    (show τ * u ≼⟦g⟧ 1 by trop [hu, le]))

end OAI.MathematicalPhysics.NewtonianGravity.One.SD
