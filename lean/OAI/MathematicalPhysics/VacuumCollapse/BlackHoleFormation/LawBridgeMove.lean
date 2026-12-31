module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transport.Opening
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Shifting through a slab

With the opening field as velocity, we can perturb timelike paths through
the slab: even with only a slight decrease of terminal depth relative to the
moving null face (arbitrarily small multiple of the parameter change).
This file constructs the shift maps.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Matrix Matrix.Norms.Elementwise

open SmoothBranching SmoothBranching.Extensions

/-- Monotone first coordinate fixes the orientation. -/
def Up (c : Cone 4) := c.Good ∧ ∀ w, c.causal w → 0 ≤ w 0

lemma Up.pos {c : Cone 4} (hu : Up c) {w} (hw : c.time w) : 0 < w 0 := by
  have hm : c.mono (Pi.single 0 1) := fun v hv => by simpa using hu.2 v hv
  simpa using hu.1.mono_dot_pos hm (by simp) hw

lemma Up.tendsto {α : Type} {l : Filter α} {C : α → Cone 4} {c : Cone 4} (hu : Up c)
    (ev : ∀ᶠ i in l, Up (C i))
    (hg : Tendsto (fun i => (C i).g) l (𝓝 c.g)) :
    Tendsto C l (𝓝 c) := by
  obtain ⟨w, hw⟩ := hu.1.exists_time
  refine (hu.1.tendsto_iff hw).mpr ⟨hg, ev.mono fun _ h => h.1, ?_⟩
  filter_upwards [ev, (hg.bil tendsto_const_nhds tendsto_const_nhds).eventually
    (gt_mem_nhds (hu.1.neg hw))] with i u neg
  refine (u.1.time_or_neg neg).resolve_right fun no => ?_
  exact (neg_lt_zero.mpr (hu.pos hw)).not_ge (u.2 _ (u.1.causal_of_time no))

namespace Law.Transport.Opening
open SmoothBranching.Cone.Extensions SmoothBranching.Ultra.Extensions
open SmoothBranching.Ultra

lemma time_test {c : Cone 4} {k : Hy (Cone 4)} (h : c.Good) (n : Near (𝓝 c) k)
    (P : Hy (V 4 → Prop))
    (scale : Ev (∀ (r : ℝ), 0 < r → ∀ v, P v → P (r • v)))
    (test : ∀ (v : V 4), ‖v‖ = 1 → c.causal v →
      ∀ w : Hy (V 4), Near (𝓝 v) w → Ev (k.causal w) → Ev (P w)) :
    Ev (∀ w, k.time w → P w) := by
  have units : Ev (∀ w, ‖w‖ = 1 → k.causal w → P w) := by
    refine ev_forall.mpr fun w => ev_imp.mpr fun u => ev_imp.mpr fun g => ?_
    obtain ⟨v, unit, nw⟩ := (isCompact_sphere (0 : V 4) 1).exists_near
      (u.mono mem_sphere_zero_iff_norm.mpr)
    exact test v (mem_sphere_zero_iff_norm.mp unit)
      (Cone.causal_of_tendsto n nw g) w nw g
  filter_upwards [units, scale, n.ev h.eventually] with _ u s g w t
  have pos := norm_pos_iff.mpr (g.ne_zero t)
  have eq : ‖‖w‖⁻¹ • w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (g.ne_zero t)
  have p := s _ pos _ (u _ eq ((g.causal_of_time t).smul (inv_nonneg.mpr pos.le)))
  rwa [smul_inv_smul₀ pos.ne'] at p

private lemma orient {c : Cone 4} {k : Hy (Cone 4)} (h : c.Good) (n : Near (𝓝 c) k)
    {v} (hv : c.causal v) (nz : v ≠ 0) {w : Hy (V 4)} (nw : Near (𝓝 v) w)
    (neg : Ev (bil k.g w w < 0)) : Ev (k.time w) := by
  obtain ⟨u, t⟩ := h.exists_time
  filter_upwards [neg, n.ev h.eventually, n.tendsto.eventually_time_const t,
    (n.tendsto.cone_g.bil tendsto_const_nhds nw).eventually
      (gt_mem_nhds (h.bil_time_causal t hv nz))]
      with _ g b t m
  exact (b.time_iff t).mpr ⟨g, m⟩

def cone (C : ℝ → Corridor) (p : Pair) := (C p.1).g.cone p.2

private def kin (C : ℝ → Corridor) (z : Pair × V 4) := bil (G C z.1) z.2 z.2

variable {C : ℝ → Corridor} {p : Pair} {d : ℝ} {W : Pair → V 4}

private lemma deriv_kin (h : ContDiffAt ℝ 1 (G C) p) (lor : Lorentz (G C p)) (v) :
    fderiv ℝ (kin C) (p, v) ((d, W p), fderiv ℝ W p (0, v)) = rate C d W p v := by
  have g := (h.differentiableAt one_ne_zero).hasFDerivAt.comp (f := Prod.fst) (p, v) hasFDerivAt_fst
  rw [rate, two_mul]
  change fderiv ℝ (fun z => bil ((G C ∘ Prod.fst) z) z.2 z.2) _ _ = _
  rw [fderiv_bil g.differentiableAt differentiableAt_snd differentiableAt_snd]
  erw [g.fderiv, fderiv_snd, add_assoc, ← lor.bil_comm v]
  rfl

private def kick (W : Pair → V 4) (b : ℝ) (A B : V 4) (z : V 4) :=
  W (b, z) + A + z 0 • B

private def map (W : Pair → V 4) (σ b : ℝ) (A B : V 4) (z : V 4) :=
  z + σ • kick W b A B z

private lemma deriv_map (σ b : ℝ) (A B z : V 4) (cw : ContDiffAt ℝ 1 W (b, z)) :
    ContDiffAt ℝ 1 (map W σ b A B) z ∧
      ∀ v, fderiv ℝ (map W σ b A B) z v =
        v + σ • (fderiv ℝ W (b, z) (0, v) + v 0 • B) := by
  let L : V 4 →L[ℝ] V 4 := (ContinuousLinearMap.proj 0).smulRight B
  constructor
  · have c : ContDiffAt ℝ 1 (kick W b A B) z :=
      ((cw.comp z (contDiffAt_const.prodMk contDiffAt_id)).add contDiffAt_const).add
        L.contDiff.contDiffAt
    exact contDiffAt_id.add ((contDiffAt_const (c := σ)).smul c)
  · have g := (cw.differentiableAt one_ne_zero).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right b z)
    have h : HasFDerivAt (map W σ b A B) _ z :=
      (hasFDerivAt_id (𝕜 := ℝ) z).add
        (((g.add_const A).add L.hasFDerivAt).const_smul σ)
    intro v
    rw [h.fderiv]
    rfl

variable {σ b b' : Hy ℝ}

def ShiftAt (C : ℝ → Corridor) (b b' : ℝ) (f : V 4 → V 4) (z : V 4) :=
  ContDiffAt ℝ 1 f z ∧ ∀ w, (C b).g.time z w → (C b').g.time (f z) (fderiv ℝ f z w)

private lemma shift (cg : ContDiffAt ℝ 1 (G C) p)
    (h : (cone C p).Good) (cc : ContinuousAt (cone C) p)
    (cw : ContDiffAt ℝ 1 W p)
    (neg : ∀ v, ‖v‖ = 1 → bil (G C p) v v ≤ 0 → rate C d W p v < 0)
    (n : Near (𝓝 0) σ) (pos : Ev (0 < σ)) (step : Ev (b' - b = σ * d))
    {A B z : Hy (V 4)} (a : Near (𝓝 0) A) (g : Near (𝓝 0) B)
    (nz : Near (𝓝 p) (b, z)) :
    Near (𝓝 p) (b', map W σ b A B z) ∧ Ev (ShiftAt C b b' (map W σ b A B) z) := by
  let f : Hy (V 4 → V 4) := map W σ b A B
  let x : Hy Pair := (b, z)
  let y : Hy Pair := (b', f z)
  let u : Hy Pair := (d, kick W b A B z)
  have e : Ev (y - x = σ • u) :=
    step.mono fun e => Prod.ext e (add_sub_cancel_left ..)
  have nu : Near (𝓝 (d, W p)) u := by
    simpa [u, kick] using (Near.const d).prodMk (((nz.map_nhds cw.continuousAt).add a).add
      ((nz.snd.map_nhds (continuous_apply 0).continuousAt).smul g))
  have ny : Near (𝓝 p) y := by
    have k := ((n.smul nu).add nz).congr (e.mono fun e => (sub_eq_iff_eq_add.mp e).symm)
    simpa using k
  have nc := ny.map_nhds cc
  have df := (nz.ev (cw.eventually (by decide))).mono fun c => deriv_map σ b A B z c
  refine ⟨ny, df.left.and (time_test h (nz.map_nhds cc)
    (fun w => (cone C y).time (fderiv ℝ f z w)) ?_ ?_)⟩
  · filter_upwards [nc.ev h.eventually] with _ h r pos w t
    rw [map_smul]
    exact h.time_smul pos t
  intro v unit hv w nw hc
  let D : Hy (V 4) := fderiv ℝ W x (0, w) + w 0 • B
  have nd : Near (𝓝 (fderiv ℝ W p (0, v))) D := by
    simpa using ((nz.map_nhds (cw.continuousAt_fderiv one_ne_zero)).clm_apply
      ((Near.const 0).prodMk nw)).add ((nw.map_nhds (continuous_apply 0).continuousAt).smul g)
  let w' : Hy (V 4) := fderiv ℝ f z w
  have eq : Ev (w' = w + σ • D) := df.right.mono fun e => e w
  have nw' : Near (𝓝 v) w' := by
    simpa using (nw.add (n.smul nd)).congr (eq.mono Eq.symm)
  refine orient h nc hv (ne_zero_of_norm_one unit) nw' ?_
  have ck : ContDiffAt ℝ 1 (kin C) (p, v) :=
    (cg.comp (f := Prod.fst) (p, v) contDiffAt_fst).bil contDiffAt_snd contDiffAt_snd
  have k : Ev ((y, w') - (x, w) = σ • (u, D)) := (e.and eq).mono fun a =>
    Prod.ext a.1 (sub_eq_iff_eq_add'.mpr a.2)
  obtain ⟨r, nr, de⟩ := secant ck (ny.prodMk nw') (nz.prodMk nw) (nu.prodMk nd) k
  rw [deriv_kin cg h.toLorentz] at nr
  filter_upwards [hc, de, pos, nr.ev (gt_mem_nhds (neg v unit hv.1))]
    with _ c de pos rneg
  exact (sub_neg.mp (de.trans_lt (mul_neg_of_pos_of_neg pos rneg))).trans_le c.1

/-- For prescribed endpoints in a shift, construct a map in slab coordinates
that hits both targets and sends future timelike vectors to future timelike
vectors, everywhere infinitely near the axis. -/
theorem move {I : Set ℝ} (h : Regular I C) {c} (i : I ∈ 𝓝 c)
    (cc : ∀ p ∈ axis I C, p.1 = c → ContinuousAt (cone C) p)
    {s t} (hs : (c, s) ∈ axis I C) (ht : (c, t) ∈ axis I C)
    (lt : s 0 < t 0)
    (low : ∀ p ∈ axis I C, p.1 = c → s 0 ≤ p.2 0)
    (start : fderiv ℝ (Q C) (c, s) (d, 0) = 0)
    {v} (finish : fderiv ℝ (Q C) (c, t) (d, v) < 0)
    (n : Near (𝓝 0) σ) (pos : Ev (0 < σ)) (step : Ev (b' - b = σ * d))
    (nb : Near (𝓝 c) b)
    {x y δ : Hy (V 4)}
    (nx : Near (𝓝 s) x) (ny : Near (𝓝 t) y) (nd : Near (𝓝 v) δ) :
    ∃ f : Hy (V 4 → V 4),
      Ev (f x = x ∧ f y = y + σ • δ) ∧
      ∀ p ∈ axis I C, ∀ z : Hy (V 4), Near (𝓝 p) (b, z) →
        Near (𝓝 p) (b', f z) ∧ Ev (ShiftAt C b b' f z) := by
  obtain ⟨W, bot, top, g⟩ := exists_opener h c i _ _ hs ht lt low d v start finish
  -- Correct the infinitesimal variation to get *exact* endpoint values.
  let B : Hy (V 4) := (y 0 - x 0)⁻¹ • ((δ - W (b, y)) + W (b, x))
  let A : Hy (V 4) := -W (b, x) - x 0 • B
  have wx := (nb.prodMk nx).map_nhds (g _ hs rfl).1.continuousAt
  have wy := (nb.prodMk ny).map_nhds (g _ ht rfl).1.continuousAt
  have tx := nx.map_nhds (continuous_apply 0).continuousAt
  have time := (ny.map_nhds (continuous_apply 0).continuousAt).sub tx
  have β : Near (𝓝 0) B := by
    have k := (time.inv₀ (sub_pos.mpr lt).ne').smul ((nd.sub wy).add wx)
    rw [bot, top, sub_self, add_zero, smul_zero] at k
    exact k
  have α : Near (𝓝 0) A := by simpa [bot] using wx.neg.sub (tx.smul β)
  refine ⟨map W σ b A B, ?_, ?_⟩
  · filter_upwards [time.ev_pos (sub_pos.mpr lt)] with _ m
    simp only [map, kick, A]
    have e : y 0 • B = δ - W (b, y) + W (b, x) + x 0 • B :=
      sub_eq_iff_eq_add.mp ((sub_smul ..).symm.trans (smul_inv_smul₀ m.ne' _))
    rw [e]
    constructor
    · rw [add_assoc, sub_add_cancel, add_neg_cancel, smul_zero, add_zero]
    · congr 2; abel
  · intro p hp z nz
    have e := nz.fst.unique nb
    exact shift (h.regular hp).mat ((h.regular hp).here hp).good (cc p hp e)
      (g p hp e).1 (g p hp e).2 n pos step α β nz

end Law.Transport.Opening

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
