module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.KerrScriQuadAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.KerrHorizonSecant
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Select.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.KerrScriCylinderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Bridge.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.OpticsDelayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.SelectScenario
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormTools
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusParams

/-!
# Setting the exterior regime

We'll reason at two levels: an inner selection problem on a fixed prototype;
and an outer one at the scale of the limiting template with the Schwarzschild
solution. We collect estimates on the backdrops, including the convergence
arguments for these two levels. We also use the exterior theory to initiate
the lens analysis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Select

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter
open scoped Topology ContDiff

/-!
## Housekeeping for the exterior regime

Collect finitely many smallness requests for the backdrop obtained by evolving an
input metric. Fix this setting before taking templates; use it throughout the
inner and outer selection arguments.
-/

section

open Kerr

/-- Uniform contact transfer assertion on a set of backdrops. -/
def TransferOn (T : Set Backdrop) :=
  ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ d ∈ T, ε ≤ d.ε →
    ∀ (f : V 3 → ℝ), d.cyl.Edge 6 f →
      (∃ m, rad m = 1 ∧ f m < d.h (0, m)) →
      ∀ n, rad n = 1 → |dir (Model.spin d.p) ⬝ᵥ n| ≤ 1/8 →
        (∀ m, rad m = 1 → f m < d.h (0, m) →
          dist m n + (d.h (0, m) - f m) < r) →
        d.cyl.Gap (d.cyl.cap f)

structure Pool where
  good : Backdrop → Prop
  L : ℝ
  hδ : ℝ
  H : ℝ
  Hp : 0 < H
  S : Set Backdrop
  T : Set Backdrop
  QS : Set Backdrop
  QH : Set Backdrop
  scri : Backdrop.ScriRegime S
  transfer : TransferOn T
  horizon : Horizon.Bounds Horizon.height hδ H
  scriQ : Backdrop.ScriQuadRegime QS
  horizonQ : Backdrop.HorizonQuadRegime QH

/-- Conclusions available on every evolved backdrop. -/
structure Success (p : Pool) (d : Backdrop) : Prop where
  delay : d.Delay p.L
  cyl : d.cyl.Good 6 100
  out : d.cyl.Outflow
  valid : d.Valid 40 p.hδ
  scri : d ∈ p.S
  transfer : d ∈ p.T
  scriQ : d ∈ p.QS
  horizonQ : d ∈ p.QH
  late : p.good d

structure House extends Pool, Solver (Success toPool)

namespace House

variable (h : House)

abbrev OK (d : Backdrop) := Success h.toPool d

lemma height {d} (hd : h.OK d) : d.h.Good d.g d.m h.H :=
  h.horizon.good hd.valid

end House

lemma House.choose [FlowAPI] [Backdrop.ScriQuadAPI]
    [Backdrop.HorizonQuadAPI] [HorizonAPI] [Backdrop.DelayAPI] [Backdrop.ScriAPI]
    [Transfer.API] (good : Backdrop → Prop) (k₀ : ℕ) (hg : ∀ᶠ d in Backdrop.spinning, good d) :
    ∃ h : House, h.good = good ∧ k₀ ≤ h.k := by
  obtain ⟨S, s, scri⟩ := Backdrop.ScriAPI.regime
  obtain ⟨T, t, tr⟩ := Transfer.API.contact
  obtain ⟨L, delay⟩ := Backdrop.DelayAPI.delay
  obtain ⟨hδ, pos, H, hp, hor⟩ := Horizon.spec
  obtain ⟨QS, qs, scriQ⟩ := Backdrop.ScriQuadAPI.regime
  obtain ⟨QH, qh, horizonQ⟩ := Backdrop.HorizonQuadAPI.regime
  let pool : Pool := ⟨good, L, hδ, H, hp, S, T, QS, QH, scri, tr, hor, scriQ, horizonQ⟩
  have suc : ∀ᶠ d in Backdrop.spinning, Success pool d := by
    filter_upwards [delay.filter_mono Backdrop.spinning_le,
      Backdrop.ScriAPI.regular.filter_mono Backdrop.spinning_le,
      (Backdrop.eventually_valid 40 pos).filter_mono Backdrop.spinning_le,
      Backdrop.spinning_le s, t, Backdrop.spinning_le qs, Backdrop.spinning_le qh,
      hg] with d dl cy v s t qs qh g
    exact ⟨dl, cy.1, cy.2, v, s, t, qs, qh, g⟩
  obtain ⟨solver, le⟩ := Solver.choose _ k₀ suc
  exact ⟨⟨pool, solver⟩, rfl, le⟩

end

/-!
## Small jets
-/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure JSmall (k : ℕ) (ε : ℝ) (f : E → F) (x : E) : Prop where
  cd : ContDiffAt ℝ k f x
  le : jnorm k f x ≤ ε

variable {k : ℕ} {ι : Type*}

namespace JSmall

variable {ε τ : ℝ} {f : E → F} {x : E}

lemma mono (h : JSmall k ε f x) {δ} (he : ε ≤ δ) : JSmall k δ f x :=
  ⟨h.cd, h.le.trans he⟩

lemma lower (h : JSmall k ε f x) {j} (hj : j ≤ k) : JSmall j ε f x :=
  ⟨h.cd.of_le (by exact_mod_cast hj), (jnorm_mono hj).trans h.le⟩

lemma slice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : G × E → F}
    (h : JSmall k ε f (0, x)) : JSmall k ε (fun y => f (0, y)) x := by
  let L := ContinuousLinearMap.inr ℝ G E
  have norm : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by simp [L]
  refine ⟨h.cd.comp x L.contDiff.contDiffAt, ?_⟩
  have est := jnorm_comp_clm (y := x) L h.cd
  rw [max_eq_left norm, one_pow, one_mul] at est
  exact est.trans h.le

lemma div (h : JSmall k (ε * τ) f x) (hτ : 0 < τ) :
    JSmall k ε (τ⁻¹ • f) x := by
  refine ⟨h.cd.const_smul _, ?_⟩
  rw [jnorm_const_smul _ h.cd, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ),
    inv_mul_le_iff₀ hτ, mul_comm]
  exact h.le

variable {l : Filter ι} {s : Set E} {g : ι → E → F} {δ : ι → ℝ}

lemma tends (hs : s ∈ 𝓝 x) (td : Tendsto δ l (𝓝 0))
    (h : ∀ᶠ i in l, ∀ y ∈ s, JSmall k (δ i) (g i) y) :
    TendsCAt k l g (fun _ => 0) x := by
  have ev : ∀ᶠ z in l ×ˢ 𝓝 x, JSmall k (δ z.1) (g z.1) z.2 := by
    filter_upwards [tendsto_fst.eventually h, tendsto_snd.eventually hs] with z h hz
    exact h _ hz
  exact TendsCAt.of_tendsto_jnorm (ev.mono fun _ v => v.cd)
    (squeeze_zero' (.of_forall fun _ => jnorm_nonneg ..)
      (ev.mono fun _ v => v.le) (td.comp tendsto_fst))

lemma tends_sub {g' : ι → E → F} (t : TendsCAt k l g f x) (hs : s ∈ 𝓝 x)
    (td : Tendsto δ l (𝓝 0))
    (h : ∀ᶠ i in l, ∀ y ∈ s, JSmall k (δ i) (g' i - g i) y) :
    TendsCAt k l g' f x := by
  simpa only [Pi.sub_apply, sub_add_cancel, zero_add] using (tends hs td h).add t

end JSmall

end

/-!
## The horizon level and its stability
-/

section

open Kerr

def level (d : Backdrop) (n : V 3) : ℝ := d.h (0, n)
def baseline (d : Backdrop) : ℝ := Model.xPlus (d.m.path 0)

/-- Backdrop convergence in the ingredients needed to pass optical data. -/
structure Approaches {ι : Type} (l : Filter ι) (d : ι → Backdrop)
    (c : Cyl) (H : V 3 → ℝ) : Prop where
  cyl : Cyl.Tends 6 100 l (fun i => (d i).cyl) c
  horizon : ∀ n, TendsCAt 2 l (fun i => level (d i)) H n

lemma zero_times {ι : Type*} {l : Filter ι} {r : ι → ℝ} (C : ℝ) (tr : Tendsto r l (𝓝 0)) :
    Tendsto (fun i => C * r i) l (𝓝 0) := by simpa only [mul_zero] using tr.const_mul C

namespace House

variable (h : House)

private lemma zero : -(0.01 : ℝ) < 0 := by norm_num

lemma level_bound {d : Backdrop} (hd : h.OK d) (n) :
    JSmall 2 (h.H * d.ε) (fun x => level d x - baseline d) n := by
  have v := hd.valid.settles.env_le 0
  rw [decay, abs_zero, add_zero, Real.one_rpow, mul_one] at v
  have good := h.height hd
  have j : JSmall 30 (h.H * d.ε) (fun y => d.h y - baseline d) (0, n) :=
    ⟨(good.cd (u := (0, n)) zero).sub contDiffAt_const,
      (good.jet (u := (0, n)) zero).trans (mul_le_mul_of_nonneg_left v h.Hp.le)⟩
  exact (j.lower (by decide : 2 ≤ 30)).slice

variable {ι : Type} {l : Filter ι} {d : ι → Backdrop} (hd : ∀ᶠ i in l, h.OK (d i))
include hd

lemma baseline_limit (tp : Tendsto (fun i => (d i).p) l (𝓝 0))
    (te : Tendsto (fun i => (d i).ε) l (𝓝 0)) :
    Tendsto (fun i => baseline (d i)) l (𝓝 (1/2)) := by
  have t : Tendsto (fun i => (d i).m.path 0 - (d i).p) l (𝓝 0) :=
    squeeze_zero_norm' (hd.mono fun _ v => v.valid.settles.near 0) te
  have z := t.add tp
  simp only [sub_add_cancel, zero_add] at z
  rw [← Model.xPlus_zero]
  exact (Model.contDiffAt_xPlus (by norm_num)).continuousAt.tendsto.comp z

lemma schwarz (tp : Tendsto (fun i => (d i).p) l (𝓝 0))
    (te : Tendsto (fun i => (d i).ε) l (𝓝 0)) :
    Approaches l d (stage (Model.g 0)) (fun _ => 1/2) where
  cyl := h.scri.schwarz (hd.mono fun _ v => v.scri) tp te
  horizon _ := JSmall.tends_sub (k := 2)
    (tendsCAt_const (h.baseline_limit hd tp te)) univ_mem
    (zero_times h.H te)
    (hd.mono fun _ v _ _ => h.level_bound v _)

lemma stable {e : Backdrop} (he : h.OK e) {r : ι → ℝ} (tr : Tendsto r l (𝓝 0))
    (cl : ∀ᶠ i in l, OutClose 40 (d i).g e.g (r i)) :
    Cyl.Tends 6 100 l (fun i => (d i).cyl) e.cyl :=
  h.scri.stable (hd.mono fun _ v => v.scri) he.scri tr
    (cl.mono fun _ c => out_lower c (by decide))

end House
end

/-!
## Reaching infinity; the seed configuration
-/

open Kerr

def Escape (d : Backdrop) (f : V 3 → ℝ) :=
  ∃ n, rad n = 1 ∧ f n < level d n

variable {h : House} {d : Backdrop} {f : V 3 → ℝ}

variable [Cyl.API]

lemma hasLens (hd : h.OK d) (e : d.cyl.Edge 6 f) (esc : Escape d f) :
    d.cyl.HasLens f 100 := by
  obtain ⟨n, hn, pos⟩ := esc
  have cap := e.mem_cap hd.cyl hn
  have gap : 0 < d.h.gap (edgePt f n) := by
    rw [edgePt, d.h.gap_polar 0 (e.lt hd.cyl hn) hn]; exact sub_pos.mpr pos
  have xp : 0 < x (edgePt f n) := (e.x_edgePt hd.cyl hn).symm ▸ (e.val n hn).1
  obtain ⟨T, acc⟩ := hd.delay.access cap.1 xp gap
  refine ⟨hd.cyl, e, fun s _ m hm => ?_⟩
  have t : max T 0 ∈ d.cyl.times := le_max_right T 0
  exact ⟨_, t, _, cap, hd.cyl.causal_of_chron (acc _ (hd.cyl.face_mem t hm) (le_max_left ..))⟩

lemma outside (hd : h.OK d) (e : d.cyl.Edge 6 f) {n} (hn : rad n = 1) (w : Winning d f n) :
    f n < level d n := by
  obtain ⟨r, win, eq⟩ := w
  by_contra! le
  have ng : d.h.gap r.src ≤ 0 := by
    rw [eq, edgePt, d.h.gap_polar 0 (e.lt hd.cyl hn) hn]; exact sub_nonpos.mpr le
  have v := hd.delay.inside (win.toIsRay.causal hd.cyl) ng
  have ng' := v.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ng)
  rw [Height.gap, win.dst, sub_zero] at ng'
  have t : 0 ≤ r.dst 0 := win.toIsRay.dst_mem.1
  have pos := ((h.height hd).range (u := (r.dst 0, ang r.dst))
    (lt_of_lt_of_le (by norm_num) t)).1
  exact (lt_of_le_of_lt (by norm_num : (0 : ℝ) ≤ 0.4999999) pos).not_ge ng'

abbrev schwarzCyl := stage (Model.g 0)

variable {ι : Type} {l : Filter ι} {D : ι → Backdrop}

private lemma schwarz_full [l.NeBot] (hd : ∀ᶠ i in l, h.OK (D i))
    (ah : Approaches l D schwarzCyl (fun _ => 1/2)) {r : ℝ} (lo : 0.49 < r) (hi : r < 1/2)
    (e : schwarzCyl.Edge 6 (fun _ => r)) :
    schwarzCyl.Full (schwarzCyl.cap (fun _ => r)) := by
  intro s _ n hn
  let P := edgePt (fun _ => r) n
  have c := ah.cyl.limit
  have cp := e.mem_cap c hn
  have xp : 1 / 100 ≤ x P := le_trans (by linarith only [lo] : 1 / 100 ≤ r) (e.x_edgePt c hn).ge
  let κ := (1 / 2 - r) / 2
  have pos : 0 < κ := half_pos (sub_pos.mpr hi)
  let t := max 0 (8 * (0 - Real.log κ + h.L))
  have ht : 0 ≤ t := le_max_left ..
  let Q := schwarzCyl.face s t n
  have mq : Q ∈ schwarzCyl.dom := c.face_mem ht hn
  refine ⟨t, ht, P, cp, ah.cyl.causal cp.1.1 tendsto_const_nhds tendsto_const_nhds ?_⟩
  have th := (ah.horizon n).tendsto_apply tendsto_const_nhds
  have lt : κ + r < (1 / 2 : ℝ) := (lt_sub_iff_add_lt.mp (half_lt_self (sub_pos.mpr hi)))
  filter_upwards [hd, th.eventually (le_mem_nhds lt)] with i hd hi
  have gap : κ ≤ (D i).h.gap P := by
    rw [show P = polar 0 r n from rfl, (D i).h.gap_polar 0 (e.lt c hn) hn]
    exact le_sub_iff_add_le.mpr hi
  refine hd.cyl.causal_of_chron (hd.delay.sharp cp.1 mq xp (lt_of_lt_of_le pos gap) ?_)
  change (D i).K 0 - _ + _ ≤ (D i).K t
  have bound := (hd.delay.increment ht).1
  rw [hd.delay.K_zero] at bound ⊢
  have chosen : 8 * (0 - Real.log κ + h.L) ≤ t := le_max_right ..
  linarith only [bound, chosen, Real.log_le_log pos gap]

/-- Regular seed at any limiting exterior radius suitably close to 1/2. For
reachability in the model, we used the approximants and the uniform delay estimate;
regularity comes from bridge identification with the round Schwarzschild lens. -/
lemma seed [l.NeBot] [Bridge.CoreAPI] [Bridge.API] [Lens.API] [Backdrop.ScriAPI]
    (hd : ∀ᶠ i in l, h.OK (D i))
    (ah : Approaches l D schwarzCyl (fun _ => 1/2))
    {r : ℝ} (lo : 0.49 < r) (hi : r < 1/2)
    {g : ι → V 3 → ℝ} (has : ∀ᶠ i in l, (D i).cyl.HasLens (g i) 100)
    (tg : ∀ n, rad n = 1 → TendsCAt 6 l g (fun _ => r) n) :
    ∀ᶠ i in l, ((D i).cyl.lens (g i)).Clear := by
  have e : schwarzCyl.Edge 6 (fun _ => r) :=
    ⟨Backdrop.ScriAPI.model.self_of_nhds.1.2, (show (0 : ℝ) ≤ 0 from le_rfl),
      fun _ _ => ⟨lt_trans (by norm_num) lo,
        hi.trans (by show (1:ℝ)/2 < wallX; norm_num [wallX])⟩, fun _ _ => contDiffAt_const⟩
  have exactLens : schwarzCyl.HasLens (fun _ => r) 100 :=
    ⟨ah.cyl.limit, e, schwarz_full hd ah lo hi e⟩
  have near := Bridge.CoreAPI.near exactLens ah.cyl ⟨e, has.mono (fun _ v => v.edge), tg⟩
  exact Lens.API.clear near (has.mono (fun _ v => Bridge.CoreAPI.sound v))
    (Bridge.CoreAPI.sound exactLens) (Bridge.API.seed exactLens (fun _ _ => rfl)
      (fun _ _ => rfl))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Select
