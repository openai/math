module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Rocket.Thrust
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Rocket.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.RedAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketEpochValid
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketSchExact
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinAngle
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.OpticsSelectContact
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Running the rocket train

The train is a finite number of stationary epochs in the idealization,
with sharp positive jumps in the mass aspect. Its shape is the propagation
through those epochs (unchanged at jumps). For realization we replace
the jumps by short pulses, maintaining reachability.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Rocket

set_option autoImplicit false

noncomputable section

open SmoothBranching

open Set Filter AP Block Edge
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Shape evolution through one short epoch -/

section

abbrev Wave (N : ℕ) := ℝ × V N × ℝ → Front

variable {N : ℕ}

/-- Family based at an identity-label round front; first-order effect on an
initial round r=2 front is h. -/
structure Fit (f : Wave N) (h : V N → V 3 → ℝ) : Prop where
  zero (p r) : f (0, p, r) = .round r
  smooth (p : V N) : ∀ᶠ z in 𝓝 (0, p, 2), Front.Smooth ∞ f z ∧ (f z).Regular
  effect (p n) (hn : rad n = 1) :
    HasDerivAt (fun t => (f (t, p, 2) n).2.1) (h p n) 0

theorem fit_round : Fit (N := N) (fun z => .round z.2.2) 0 where
  zero _ _ := rfl
  smooth _ := .of_forall fun _ => ⟨Front.smooth_round contDiffAt_snd.snd, Front.regular_round _⟩
  effect _ _ _ := hasDerivAt_const ..

def Burn.engine (b : Burn N) (p : V N) : Ham :=
  Edge.engine 1 (Sch.lapse b.a) (Sch.state b.a (b.m p))

def glide (b : Burn N) (f : Wave N) : Wave N :=
  fun z => (b.engine z.2.1).advance 0 (f z) z.1

theorem diag {g : ℝ × ℝ → ℝ} {a b : ℝ}
    (hd : DifferentiableAt ℝ g (0, 0))
    (ha : HasDerivAt (fun t => g (t, 0)) a 0)
    (hb : HasDerivAt (fun t => g (0, t)) b 0) :
    HasDerivAt (fun t => g (t, t)) (a + b) 0 := by
  have di := hasDerivAt_id' (0 : ℝ)
  have dc := hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have ea := ha.unique (hd.hasFDerivAt.comp_hasDerivAt (f := fun x => (x, 0)) 0 (di.prodMk dc))
  have eb := hb.unique (hd.hasFDerivAt.comp_hasDerivAt 0 (dc.prodMk di))
  rw [ea, eb, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact hd.hasFDerivAt.comp_hasDerivAt (f := fun x => (x, x)) 0 (di.prodMk di)

variable [EngineAPI] {b : Burn N} {f : Wave N} {h : V N → V 3 → ℝ}

theorem speed (hb : b.Good) (p n) (hn : rad n = 1) :
    b.engine p (0, n, 2, 0) = b.rate p n := by
  have h := EngineAPI.engine_zero 1 (Sch.lapse_isInv b.a) (Sch.isEquiv b.a (b.m p))
    (spinor_ne_zero (nz hn)) 0 2
  dsimp only at h
  rw [n_spinor (nz hn), dir_eq hn,
    Sch.speed _ _ _ (hb.pos.lapse (spinor_ne_zero (nz hn))).ne'] at h
  refine h.trans ?_
  dsimp only [Pt.u, Pt.w]
  rw [n_spinor (nz hn), dir_eq hn, ← mul_assoc]
  norm_num [Burn.rate]

def Clear (b : Burn N) (f : Wave N) (z : ℝ × V N × ℝ) : Prop :=
  (b.engine z.2.1).Ride 0 (f z) z.1 (fun _ => 0.6)

theorem short (hb : b.Good) (hf : Fit f h) (p : V N) :
    (∀ᶠ z in 𝓝 (0, p, 2), Front.Smooth ∞ (glide b f) z ∧ Clear b f z) ∧
    ∀ n, rad n = 1 →
      HasDerivAt (fun t => (glide b f (t, p, 2) n).2.1) (h p n + b.rate p n) 0 := by
  obtain ⟨hG, hD⟩ := EngineAPI.short
    (L := Sch.lapse b.a) (s := fun z : ℝ × V N × ℝ => Sch.state b.a (b.m z.2.1))
    (fun _ _ hz => ⟨Sch.good _ _ hb.pos hz,
      Sch.cd_lapse contDiffAt_const contDiffAt_id hz,
      Sch.cd_state contDiffAt_const
        ((hb.cd.comp contDiff_fst.snd.fst).contDiffAt)
        contDiffAt_snd hb.pos hz⟩)
    (hf.smooth p) (hf.zero p 2)
  constructor
  · filter_upwards [((continuousAt_id.prodMk continuousAt_fst).eventually hG)]
      with z hz
    exact ⟨hz.1.comp (g := fun z : ℝ × V N × ℝ => (z, z.1))
      (contDiffAt_id.prodMk contDiffAt_fst), hz.2⟩
  · intro n hn
    rw [← speed hb p n hn]
    apply diag (g := fun w =>
      ((b.engine p).advance 0 (f (w.1, p, 2)) w.2 n).2.1)
    · have hg := (hG.self_of_nhds.1 n hn).snd.fst.differentiableAt (by simp)
      exact hg.comp (f := fun w : ℝ × ℝ => (((w.1, p, 2), w.2), n)) (0, 0)
        (((differentiableAt_fst.prodMk (differentiableAt_const _)).prodMk
          differentiableAt_snd).prodMk (differentiableAt_const _))
    · simp only [Ham.advance_self]
      exact hf.effect p n hn
    · exact hD n hn

theorem Fit.glide (hf : Fit f h) (hb : b.Good) :
    Fit (glide b f) (h + b.rate) where
  zero p r := (Ham.advance_self _ _ _).trans (hf.zero p r)
  effect p := (short hb hf p).2
  smooth p := (short hb hf p).1.mono fun _ hz => ⟨hz.1, hz.2.toCross.final⟩

theorem Fit.clear (hf : Fit f h) (hb : b.Good) (p : V N) :
    ∀ᶠ z in 𝓝 (0, p, 2), Clear b f z :=
  (short hb hf p).1.mono fun _ => And.right

end

/-!
## Gliding at the chosen redshift and duration parameters

One flight advances reachability across a mass jump and a quiet interval.
-/

section

open Optics

variable {N : ℕ}

def point (η τ : ℝ) (u : Tilt N) (z : Param) : ℝ × V N × ℝ :=
  (τ, steer u z, Red.radius mStart (η * z.1))

def fronts (f : Wave N) (η τ : ℝ) (u : Tilt N) (z : Param) : Front :=
  f (point η τ u z)

/-- Clear for parameters near the test domain. -/
def Window (b : Burn N) (f : Wave N) (η τ : ℝ) : Prop :=
  ∀ u : Tilt N, u.Small → ∀ᶠ z in 𝓝ˢ params, Clear b f (point η τ u z)

variable {b : Burn N} {f : Wave N} {h : V N → V 3 → ℝ}

theorem transfer [RedAPI] {P : ℝ × V N × ℝ → Prop}
    (h : ∀ p, ∀ᶠ z in 𝓝 ((0 : ℝ), p, (2 : ℝ)), P z) :
    ∀ᶠ η in 𝓝 (0 : ℝ), ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∀ u : Tilt N, u.Small → ∀ᶠ z in 𝓝ˢ params, P (point η τ u z) := by
  let K : Set (V N × ℝ) := Metric.closedBall 0 1 ×ˢ Icc (-3) 3
  have hc : IsCompact K := (isCompact_closedBall ..).prod isCompact_Icc
  have he : ∀ᶠ w in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ y ∈ K,
      P (w.2, y.1, Red.radius mStart (w.1 * y.2)) := by
    refine hc.eventually_forall_of_forall_eventually fun y _ => ?_
    have hr : Tendsto (Red.radius mStart) (𝓝 0) (𝓝 2) := by
      rw [← RedAPI.radius_zero m_start]
      exact (RedAPI.radius_cd m_start ⟨by norm_num, by norm_num⟩).continuousAt
    have ht : Tendsto (fun z : (ℝ × ℝ) × V N × ℝ => z.1.1 * z.2.2) (𝓝 ((0, 0), y)) (𝓝 0) := by
      rw [show 𝓝 0 = 𝓝 (0 * y.2) by rw [zero_mul]]
      exact continuousAt_fst.fst.mul continuousAt_snd.snd
    exact (continuousAt_fst.snd.tendsto.prodMk_nhds
      (continuousAt_snd.fst.tendsto.prodMk_nhds (hr.comp ht))).eventually (h y.1)
  have hs : ∀ᶠ z in 𝓝ˢ params, z.1 ∈ Icc (-3 : ℝ) 3 := by
    rw [eventually_nhdsSet_iff_forall]
    intro z hz
    exact continuousAt_fst.eventually
      (Icc_mem_nhds (lt_of_lt_of_le (by norm_num) hz.1.1) (hz.1.2.trans_lt (by norm_num)))
  rw [nhds_prod_eq] at he
  filter_upwards [he.curry] with η h
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with τ h
  intro u hu
  filter_upwards [steer_small hu, hs] with z hz hz'
  exact h (steer u z, z.1) ⟨by simpa using hz, hz'⟩

theorem window [RedAPI] [EngineAPI] (hb : b.Good) (hf : Fit f h) :
    ∀ᶠ η in 𝓝 (0 : ℝ), ∀ᶠ τ in 𝓝[>] (0 : ℝ), Window b f η τ :=
  transfer (hf.clear hb)

variable {B : Set Cargo} {W η τ : ℝ} {u : Tilt N} {k : ℕ}

def Launch (B : Set Cargo) (k : ℕ) (b : Burn N) (W : ℝ) (f : Wave N)
    (η τ : ℝ) (u : Tilt N) : Prop :=
  AtBurn B k b u W (fronts f η τ u)

theorem low (hw : 0.8 ≤ W) : 0.6 ≤ W :=
  le_trans (by norm_num : (0.6 : ℝ) ≤ 0.8) hw

theorem pos (hw : 0.8 ≤ W) : 0 < W := lt_of_lt_of_le (by norm_num) hw
theorem small (hw : W ≤ 0.9) : W < 2 := hw.trans_lt (by norm_num)

variable [EvolutionAPI] [CellAPI] [JoinAPI]

theorem Window.jump (hw : Window b f η τ) (hk : 3 ≤ k)
    {a : Burn N} (ha : a.Good) (hb : b.Good) (hj : a.Jump b) (hu : u.Small)
    {V : ℝ} (hv : 0.8 ≤ V) (hlt : V < W) (hW : W ≤ 0.9)
    (h : Launch B (needStep k) a W f η τ u) :
    Launch B k b V f η τ u := by
  refine AtBurn.jump hk h ha hb hj hu (pos hv) hlt (small hW) ?_
  intro p hp
  have hr := (hw u hu).filter_mono (nhds_le_nhdsSet hp) |>.self_of_nhds
  refine ⟨hr.toCross.initial, fun y => ?_⟩
  have h := hr.clear _ left_mem_uIcc y
  rw [Ham.advance_self] at h
  exact ⟨h.1, h.2.trans_le (low hv)⟩

theorem Window.run (hw : Window b f η τ) (hk : 3 ≤ k)
    (hb : b.Good) (ho : b.Out) (hu : u.Small)
    (hτ : 0 < τ) (hW : W ∈ Icc 0.8 0.9)
    (h : Launch B (needStep k) b W f η τ u) :
    Launch B k b W (glide b f) η τ u := by
  let m := b.m ∘ steer u
  have hm (p) (_ : p ∈ params) : ContDiffAt ℝ (needStep k) m p :=
    (hb.cd.comp (steer_cd u)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have htop (p) (hp : p ∈ params) (q : Q) (hq : q ≠ 0) :
      Sch.rate b.a (m p) (n q) W < 0 :=
    ho _ ((steer_small hu).filter_mono (nhds_le_nhdsSet hp) |>.self_of_nhds)
      _ (rad_n hq) _ hW
  refine AtBurn.steady (r := Sch.cell b.a m W) (T := τ)
    hk h (Sch.valid hb.pos hm hτ (pos hW.1) htop)
    (Sch.face_cd hb.pos hm _) (fun _ _ => small hW.2) ?_
  filter_upwards [hw u hu] with p hp
  exact ⟨hp.mono (fun _ _ => low hW.1), rfl⟩

end

/-!
## The rocket train

Iterate the flight steps a fixed finite number of times. The fitting
first variation is additive because at zero duration all intermediate
fronts are still round. All width and duration choices work for the
whole redshift-to-shot interface family. The AP evolution and its
regularity accounting is entirely separate from the speed profile design.
-/

section

open Optics

variable {N j : ℕ}

theorem tail {b : Burn N} {e : Fin (j + 1) → Burn N}
    (h : Course b e) : Course (e 0) (fun i => e i.succ) where
  good := h.valid 0
  end_jump := h.stop 0
  valid i := h.valid i.succ
  out i := h.out i.succ
  start i := h.step (Fin.succ_pos i)
  step hlt := h.step (Fin.succ_lt_succ_iff.mpr hlt)
  stop i := h.stop i.succ

theorem last_good : (last (N := N)).Good :=
  ⟨Sch.pos_zero, contDiff_const⟩

section Course

variable [EvolutionAPI]

def cost (k : ℕ) : ℕ → ℕ
  | 0 => needStep k
  | j + 1 => needStep (needStep (cost k j))

theorem cost_ge (k j) : k ≤ cost k j := by
  induction j with
  | zero => rw [cost]; exact needStep_ge _
  | succ j ih =>
    rw [cost]
    exact (ih.trans (needStep_ge _)).trans (needStep_ge _)

theorem through [CellAPI] [JoinAPI] [EngineAPI] [RedAPI]
    {k : ℕ} (hk : 3 ≤ k) {b : Burn N} {e : Fin j → Burn N} (hc : Course b e)
    {f : Wave N} {h : V N → V 3 → ℝ} (hf : Fit f h) :
    ∃ g : Wave N, Fit g (h + total e) ∧
      ∀ᶠ η in 𝓝 (0 : ℝ), ∀ᶠ τ in 𝓝[>] (0 : ℝ),
        ∀ B, ∀ u : Tilt N, u.Small → ∀ W ∈ Ioc (0.8 : ℝ) 0.9,
          Launch B (cost k j) b W f η τ u → Launch B k last 0.8 g η τ u := by
  induction j generalizing b f h with
  | zero =>
    rw [show total e = 0 by simp [total], add_zero, cost]
    refine ⟨f, hf, ?_⟩
    filter_upwards [window last_good hf] with η hw
    filter_upwards [hw] with τ hw
    exact fun B u hu W hW =>
      hw.jump hk hc.good last_good hc.end_jump hu le_rfl hW.1 hW.2
  | succ j ih =>
    have hb := hc.valid 0
    obtain ⟨g, hg, h⟩ := ih (tail hc) (hf.glide hb)
    rw [show total e = (e 0).rate + total (fun i => e i.succ) from Fin.sum_univ_succ _,
      ← add_assoc, cost]
    refine ⟨g, hg, ?_⟩
    filter_upwards [h, window hb hf] with η h hw
    filter_upwards [h, hw, self_mem_nhdsWithin] with τ h hw hτ
    intro B u hu W hW hL
    obtain ⟨V, hV, hlt⟩ := exists_between hW.1
    have hv := hlt.le.trans hW.2
    have hk' := hk.trans (cost_ge k j)
    exact h B u hu V ⟨hV, hv⟩
      (hw.run hk' hb (hc.out 0) hu hτ ⟨hV.le, hv⟩
        (hw.jump (hk'.trans (needStep_ge _)) hc.good hb (hc.start 0)
          hu hV.le hlt hW.2 hL))

end Course

open JetControl

theorem jets_congr {f g : V N → V 3 → ℝ}
    (hf : OnSphere 7 3 f)
    (he : ∀ p y, rad y = 1 → g p y = f p y) : OnSphere 7 3 g := by
  have h (i) : view g i = view f i :=
    funext fun _ => funext fun _ => he _ _ (rad_eq_one.mpr (sph.param_unit _ _))
  constructor
  · intro i x
    rw [h]
    exact hf.single i x
  · intro i x j y
    simp only [h]
    exact hf.paired i x j y

theorem good {e : Fin N → Burn N} {S : Shape N}
    (hp : Peak (total e 0) S.n0) (hj : OnSphere 7 3 (response e))
    (hf : Fit S.front (total e)) : S.Good := by
  have ht (p n) (hn : rad n = 1) : S.profile p n = total e p n := (hf.effect p n hn).deriv
  refine ⟨hf.zero, hf.smooth, hp.transfer (b := 0) one_pos
    (fun x hx => by rw [ht 0 x hx, one_mul, add_zero]), jets_congr hj ?_⟩
  intro v n hn
  simp only [ht _ n hn, response]

/-- Rocket steering from a round redshifted front. -/
public theorem train [EvolutionAPI] [CellAPI] [JoinAPI] [EngineAPI] [RedAPI]
    [JetOpenAPI] :
    ∃ N : ℕ, ∀ k : ℕ, 3 ≤ k → ∃ j : ℕ, k ≤ j ∧
    ∀ (n : V 3), rad n = 1 → ∀ U ∈ 𝓝 n,
    ∃ S : Shape N, S.Good ∧ S.n0 ∈ U ∧
    ∀ᶠ η in 𝓝 (0 : ℝ), ∀ᶠ τ in 𝓝[>] (0 : ℝ),
    let r : Param → ℝ := fun z => Red.radius mStart (η * z.1)
    ∀ (B : Set Cargo) (u : Optics.Tilt N), u.Small →
      AtBurn B j first u 0.9 (fun z => .round (r z)) →
      AtBurn B k last u 0.8
        (fun z => S.front (τ, (u.map z).2, r z)) := by
  obtain ⟨N, hd⟩ := canDesign
  refine ⟨N, fun k hk => ⟨cost k N, cost_ge k N, fun n hn U hU => ?_⟩⟩
  obtain ⟨e, hc, ⟨x, hx, hp⟩, hj⟩ := hd n hn U hU
  obtain ⟨g, hg, h⟩ := through hk hc fit_round
  rw [zero_add] at hg
  let S : Shape N := ⟨g, x⟩
  refine ⟨S, good hp hj hg, hx, ?_⟩
  filter_upwards [h] with η h
  filter_upwards [h] with τ h
  intro _ B u hu hB
  exact h B u hu 0.9 ⟨by norm_num, le_rfl⟩ hB

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Rocket
