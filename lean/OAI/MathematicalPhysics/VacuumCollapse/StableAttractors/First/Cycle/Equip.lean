module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleFrameFreeze
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleFrameScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Studio
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartRay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Global
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Config
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Transport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.GasLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Early
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

/-!
# Feed the retraction with radial solutions

Supply `Equipped` to `Prepare`, using C5's spherical family and C6's density theorem.
Extend the pre-Cauchy-horizon solution to a complete frame by transport (early
uniqueness by the Cauchy horizon barrier), checking regularity, conservation,
continuity and smallness of ray rates. The solutions thus give solver seeds at all
needed orders.
-/
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

set_option autoImplicit false
open scoped Accelerate FastAdditive FastGear

open Red Filter Topology

private theorem extend {b c : Br} (hb : Gas 4 b) (hc : Gas 4 c)
    (e : ∀ x, x 0 < lip * len x → b x = c x) :
    ∀ x, x 0 ≤ lip * len x → b x = c x := by
  intro x hx
  ext p
  by_cases hp : p = 0
  · rw [hp, hb.zeroP, hc.zeroP]
  by_cases n : x = 0
  · rw [n, hb.zeroX, hc.zeroX]
  have cont {b : Br} (h : Gas 4 b) : ContinuousAt (fun x => b x p) x :=
    (h.reg _ _ n hp).continuousAt.comp (f := fun y => (y, p)) (by fun_prop)
  exact tendsto_nhds_unique_of_frequently_eq (cont hb) (cont hc)
    ((mem_closure_iff_frequently.mp (early_closure hx)).mono fun _ h => congrFun (e _ h) p)

/-! ### Continuity of initial components -/

private theorem joint_cv {F G P ι : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace P] [Axes F ι]
    {f : P → F → G} {n : ℕ∞} {p₀ : P} {x₀ : F} {p : ℋ P} {x : ℋ F}
    (h : Joint n f p₀ x₀) (hp : Cv p p₀) (hx : Cv x x₀) :
    CvJet n (f p) x (f p₀) x₀ := by
  have hu : UCAt n (f p) x :=
    fun j hj => ((hp.prodMk_nhds hx).eventually (h j hj)).mono fun _ a => a.1
  refine ⟨hu, h.contDiffAt, fun w hw => ?_⟩
  rw [pds_eq_iter _ (h _ hw).self_of_nhds.1]
  have hi := (h _ hw).self_of_nhds.2.tendsto.comp (hp.prodMk_nhds hx)
  refine (hi.eval tendsto_const_nhds).congr' ?_
  evt [hu _ hw] with a; rw [pds_eq_iter _ a]
  rfl

open Radial
variable {n : ℕ} {cfg : Config} {t : ℋ ℝ} {t₀ : ℝ}

private theorem metric (h : Cv t t₀) :
    Gear.Freeze cfg.reg (cfg.seed t).g (cfg.seed t₀).g := by
  have aux {r : ℋ ℝ} {r₀ : ℝ} (hr : Cv r r₀) :
      Frost cfg.reg (cfg.seed r).g (cfg.seed r₀).g :=
    fun _ hx _ hy => joint_cv (p := r) (cfg.joint_g _ hx) hr hy
  refine Gear.Freeze.of_frost (aux h) ?_ ?_ (Seed.g_zero _)
  · evt []; exact aux tendsto_const_nhds
  · evt []; exact Seed.g_zero _

private theorem beta (h : Cv t t₀) :
    Gear.Freeze cfg.reg (cfg.seed t).beta (cfg.seed t₀).beta := by
  have aux {r : ℋ ℝ} {r₀ : ℝ} (hr : Cv r r₀) :
      Thaws cfg.reg (cfg.seed r).beta (cfg.seed r₀).beta :=
    fun _ _ hx hp _ _ hy hq => joint_cv (p := r) (cfg.joint_beta _ hx hp) hr (hy.prodMk_nhds hq)
  refine Gear.Freeze.of_dir (aux h) ?_ ?_ (Seed.beta_gas _).rep
  · evt []; exact aux tendsto_const_nhds
  · evt []; exact (Seed.beta_gas _).rep

private theorem cssm (s : Seed) : Gear.CSS s.g :=
  fun _ h => funext (fun x => s.g_css x h)

private theorem cssb (s : Seed) : Gear.CSS s.beta :=
  fun _ h => funext (fun x => s.beta_css x h)

private theorem temporal (s : Seed) : Temp s.g :=
  fun x hx => (s.temporal x hx).eventually_temporal.self_of_nhds

private theorem symmetric (s : Seed) : s.g.Symm := by
  intro x
  by_cases hx : x = 0
  · rw [hx, s.g_zero]; intro i j; rfl
  exact (temporal s x hx).lorentz.symm

/-! ### High regularity transport -/

private abbrev highB (n : ℕ) := 8*n
private abbrev need (n : ℕ) := 2*n+100
private abbrev b (s : Seed) := s.frame.b

variable (h : Suitable n cfg)
include h

private theorem gentle {j : ℕ} (hj : j ≤ 10*n) (t : ℝ) :
    Gentle (cfg.seed t).g (rate j) := by
  have e : 10 * (cfg.seed t).κ < rate j := by
    have : rate (10*n) ≤ rate j := by unfold rate; gcongr
    linarith [h.small, (cfg.seed t).κ_lt, (cfg.seed t).κ_pos]
  refine gentle_of_round (cfg.seed t).round ?_
  intro s; cases s with
  | inner => rwa [Seed.rate_inner]
  | outer => rw [Seed.rate_outer]; linarith [(cfg.seed t).χ_upper, (cfg.seed t).κ_pos]

private theorem regN : highB n + 1 ≤ cfg.reg := by
  have := h.reg
  unfold highB Config.reg; omega

private theorem room (ht : Cv t t₀) :
    Roomy (highB n) 1 (cfg.seed t).g := by
  have hh := metric (cfg := cfg) ht
  have hs : highB n + 1 ≤ (cfg.reg : ℝ) := by exact_mod_cast regN h
  apply Roomy.of_strip
  · have := h.big; unfold highB; omega
  · evt []; decide
  · evt [hh.reg] with a
    exact (a.has (cssm _).periodic).lower hs
  · evt []; exact symmetric _
  intro i
  refine ⟨_, (hh.reg₀.has (cssm _).periodic).lower hs,
    temporal _, gentle h (by unfold highB; omega) t₀, ?_⟩
  have e : Ev ((cfg.seed t).g = Gear.scale (2^i) (cfg.seed t).g) := by
    evt []; exact (cssm _ _ (by positivity)).symm
  exact (hh.congr e).stripLim hs

private theorem room_one (t : ℝ) : ∃ K, Room (highB n) 1 (cfg.seed t).g K :=
  let ⟨K, hK⟩ := room h (tendsto_const_nhds (x := t))
  ⟨K, Ev.const_iff.mp hK⟩

private theorem launch (t : ℝ) : Gear.Has 1 (highB n) (cfg.seed t).beta :=
  ((beta (tendsto_const_nhds (x := t))).reg₀.has (cssb _).periodic).lower (by
    exact_mod_cast Nat.le_of_succ_le (regN h))

private theorem big : 20 ≤ highB n := by have := h.big; unfold highB; omega

private theorem solution (t : ℝ) :
    let s := cfg.seed t
    Gear.Has 1 (highB n) (b s) ∧ initial (b s) = s.beta * s.beta ∧
      tr s.g (b s) = 0 ∧ D s.g (mom s.g (b s)) = 0 := by
  obtain ⟨_, hr⟩ := room_one h t
  obtain ⟨r, i, a, _, d⟩ := hr.bright_spec (c := (cfg.seed t).frame.cell) (big h) (launch h t)
  exact ⟨r, i, a, d⟩

-- Brightness is continuous too: restrict t to a set Y where the hypotheses
-- for transport continuity hold uniformly.

private theorem tiny (ht : Cv t t₀) :
    Cv (Gear.norm 1 (highB n - 1) (b (cfg.seed t) - b (cfg.seed t₀))) 0 := by
  obtain ⟨K, r⟩ := room h ht
  obtain ⟨K₀, r₀⟩ := room_one h t₀
  let s : ℝ := highB n
  let a := Gear.norm 1 s (cfg.seed t₀).beta
  have ca : Cv (Gear.norm 1 s (cfg.seed t).beta) a := by
    simp only [a, Gear.norm_one]
    apply (beta ht).strip_cv
    unfold s
    exact_mod_cast Nat.le_of_succ_le (regN h)
  let L := max (max K K₀) (a+1)
  have kl : K ≤ L := le_max_of_le_left (le_max_left ..)
  have kl₀ : K₀ ≤ L := le_max_of_le_left (le_max_right ..)
  have al : a < L := lt_of_lt_of_le (lt_add_one _) (le_max_right ..)
  let Y := {t : ℝ | Room (highB n) 1 (cfg.seed t).g L ∧
      Gear.Bd 1 s (cfg.seed t).beta L}
  let c := fun t : Y => (cfg.seed t).frame.cell
  have tY : Ev (t ∈ Y) := by
    evt [r, ca.eventually (ge_mem_nhds al)] with e f
    exact ⟨e.weaken kl, launch h _, f⟩
  let q₀ : Y := ⟨t₀, r₀.weaken kl₀, launch h _, al.le⟩
  have g : Continuous (fun t => (c t).g) :=
    continuous_iff_continuousAt.mpr fun _ => tendsto_of_follows fun _ hc =>
      (metric (tendsto_subtype_rng.mp hc)).cv_field
  have l : Continuous (fun t => (c t).β) :=
    continuous_iff_continuousAt.mpr fun _ => tendsto_of_follows fun _ hc =>
      (beta (tendsto_subtype_rng.mp hc)).cv_dir
  have br := continuous_bright (c := c) (big h) (fun t => t.2.1) (fun t => t.2.2)
    (continuous_pi_iff.mp g) (fun x => continuous_pi_iff.mp (continuous_pi_iff.mp l x))
    q₀ trivial
  rw [nhdsWithin_univ] at br
  have lim : Tendsto (fun t => Gear.norm 1 (s-1) (b (cfg.seed t) - b (cfg.seed t₀)))
      (𝓝[Y] q₀.val) (𝓝 0) := by
    rw [← map_nhds_subtype_val, tendsto_map'_iff]
    exact br
  exact lim.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, tY⟩)

/-! ### Full frames -/

private theorem frame (ht : Cv t t₀) :
    Gear.Freeze (need n) (cfg.seed t).frame (cfg.seed t₀).frame := by
  have nb := h.big
  have hb : Gear.Freeze (need n) (b (cfg.seed t)) (b (cfg.seed t₀)) := by
    have reg (t : ℝ) : Gear.Has 1 (highB n - 1) (b (cfg.seed t)) :=
      (solution h t).1.lower (sub_le_self _ zero_le_one)
    refine .of_norm_cv Nat.one_pos (Ev.all (reg _)) (reg _) (tiny h ht) ?_
    have : (10000 : ℝ) ≤ n := by exact_mod_cast nb
    unfold need highB; push_cast; linarith only [this]
  have high : (need n : ℕ∞) + 2 ≤ cfg.reg := by
    have : need n + 2 ≤ cfg.reg := by have := regN h; unfold need highB at *; omega
    exact_mod_cast this
  have hi : (need n : ℕ∞) ≤ cfg.reg := le_self_add.trans high
  have hg := metric (cfg := cfg) ht
  have g := hg.lower hi
  have a : Gear.Freeze (need n) (C (cfg.seed t).g) (C (cfg.seed t₀).g) :=
    (hg.lower ((add_le_add le_rfl (by decide : (1 : ℕ∞) ≤ 2)).trans high)).C
  have te : Ev (Temp (cfg.seed t).g) := by evt []; exact temporal _
  have stress := ((hg.lower high).E te (temporal _)).sub (g.mom te (temporal _) hb)
  exact (g.prod (((beta ht).lower hi).prod (a.prod stress))).prod hb

private theorem css (t : ℝ) : Gear.CSS (cfg.seed t).frame := by
  let s := cfg.seed t
  intro r hr
  obtain ⟨_, room⟩ := room_one h t
  let u := s.frame.cell
  have B : Gear.scale r (b s) = b s := by
    change Gear.scale r (bright u) = bright u
    rw [← room.bright_scale (c := u) (big h) (launch h t) hr]
    change trSolve (Gear.scale r s.g) (fun x p => Gear.scale r s.beta x p ^ 2) 0 = _
    rw [cssm s _ hr, cssb s _ hr]; rfl
  have A : Gear.scale r (C s.g) = C s.g := by rw [← C_scale hr, cssm s _ hr]
  have S : Gear.scale r (E s.g - mom s.g (b s)) = E s.g - mom s.g (b s) := by
    rw [Gear.scale_sub, ← E_scale hr, ← mom_scale, cssm s _ hr, B]
  exact Prod.ext (Prod.ext (cssm s _ hr) (Prod.ext (cssb s _ hr) (Prod.ext A S))) B

private theorem agree (t : ℝ) :
    ∀ x, x 0 ≤ lip * len x → b (cfg.seed t) x = (cfg.seed t).bright x := by
  let s := cfg.seed t
  obtain ⟨_, room⟩ := room_one h t
  obtain ⟨hb, i, a, -⟩ := solution h t
  have g : Gas 4 (b s) := by
    apply br_gas (by decide) (hb.lower ?_)
    exact_mod_cast (by have := big h; omega : 6 ≤ highB n)
  apply extend g s.bright_gas
  apply room.early_eq (big h) s.barrier g s.bright_gas
  · intro x hx; rw [a]; exact (funext (fun p => s.bright_tr x p hx.le)).symm
  · rw [i]; ext x p; exact (sq _).symm

private theorem globe (t : ℝ) : Global n (cfg.seed t) := by
  let s := cfg.seed t
  have r := frame h (tendsto_const_nhds (x := t))
  have t₀ := temporal s
  have r3 := r.lower (l := 3) (by exact_mod_cast (by unfold need; omega : 3 ≤ need n))
  have r1 := r3.lower (by decide : (1 : ℕ∞) ≤ 3)
  refine ⟨gentle h (by omega) _, r.reg₀, css h t, ?_, ?_, agree h t⟩
  · refine ⟨⟨symmetric _, ?_, ?_, by simp⟩, by simp⟩
    · have a := E_symm (r3.metric.reg₀.lower (by decide)) t₀
      intro x i j
      change E s.g x i j - mom s.g (b s) x i j = E s.g x j i - mom s.g (b s) x j i
      exact congrArg₂ _ (a x i j) (mom_symm x i j)
    · intro x hx
      change lip*len x ≤ x 0
      by_contra! hlt
      apply hx
      change E s.g x - mom s.g (b s) x = 0
      rw [s.einstein x hlt.le]
      unfold mom
      rw [show b s x = _ from agree h t x hlt.le, sub_self]
  · obtain ⟨_, i, a, d⟩ := solution h t
    have z : D s.g (E s.g - mom s.g (b s)) = 0 := by
      have et := Ev.const_iff.mpr t₀
      have e : Gear.C 1 (E s.g) := (r3.metric.E (n := 1) et t₀).reg₀
      have m : Gear.C 1 (mom s.g (b s)) := (r1.metric.mom et t₀ r1.bright).reg₀
      funext x
      rw [sub_eq_add_neg, ← neg_one_smul ℝ, ← one_smul ℝ (E s.g), D_lin _ _ (e.2 x) (m.2 x),
        Bianchi (t₀.gearMetric r3.metric.reg₀)]
      change D s.g (mom s.g (b s)) = 0 at d
      rw [d]; simp
    change (E s.g - mom s.g (b s) - (E s.g - mom s.g (b s)),
      C s.g - C s.g, D s.g (E s.g - mom s.g (b s)), tr s.g (b s),
      pack (initial (b s) - s.beta * s.beta)) = 0
    change tr s.g (b s) = _ at a
    change initial (b s) = s.beta * s.beta at i
    rw [z, a, i, sub_self, sub_self, sub_self, pack_zero]; rfl

private theorem smaller {j : ℕ} (hj : 10000 ≤ j) (hj' : j ≤ n) : Suitable j cfg :=
  ⟨hj, (Nat.mul_le_mul_left 10 hj').trans h.reg,
   h.small.trans_le (by unfold rate; gcongr)⟩

private theorem seed (t : ℝ) : Solve.Seed n (cfg.seed t).frame :=
  let g := globe h t
  ⟨g.reg.lower (by exact_mod_cast (by omega : n ≤ 2*n+100)), g.css, g.allowed, g.solved,
    temporal _, (cfg.seed t).pole, g.gentle, g.dense h⟩

omit h

public theorem equip [Cut] (n : ℕ) (h : Cut.M ≤ n) : ∃ cfg, Equipped n cfg := by
  have big : 10000 ≤ stock n := by unfold stock Solve.fee; omega
  let r := rate (10*stock n) / 100
  have rp : 0 < r := by unfold r rate; positivity
  let cfg : Config := ⟨10 * stock n, min (Real.exp (-100)) (r/2), by positivity⟩
  have hs : Suitable (stock n) cfg :=
    ⟨big, le_rfl, lt_of_le_of_lt (min_le_right ..) (half_lt_self rp)⟩
  refine ⟨cfg, h, min_le_left .., hs, globe hs,
    fun _ _ hj hj' => seed (smaller hs hj hj') _,
    fun ht => (frame hs ht).lower ?_⟩
  exact_mod_cast (by unfold need; omega : stock n ≤ need (stock n))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle
