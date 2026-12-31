module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Symbol
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer

open Compact

open Analysis.AsymptoticField Set Filter Topology HarmonicTransfer.Frame
open scoped FastPack

variable [Scale]
open TrigonometricField
attribute [-simp] norm_cpowN

variable {w : Width} {i : Label} {f : QFld} {p : Qpkt} {x : Coord} {a : 𝓡} {M r : ℝ}

/-! ## Traces -/

public theorem Packet.Macro.compactLift {g : Ypk}
    (hg : Packet.Macro w g) : CompactSym w (liftQ g) := by
  apply compact (vert_liftQ.isMacro hg)
  intro i
  apply TrigonometricField.Rate.of_pd_eq_zero (fun _ _ => norm_nonneg _)
  rw [liftQ_coeff, TrigonometricField.pd_fst_eq_zero _ rfl]

namespace Compact

theorem trace_compact (hp : CompactSym w p) (ha : a ∈ qBand.dom) (hc : ¬ Central a) :
    Packet.Macro w (dipQ a p) where
  t := (vert_dipQ a).tSlow hp.t
  core i y hy := by
    rw [dipQ_coeff, slice_apply _ ha hy]
    exact (hp i).exterior_core (x := (y, a)) ⟨hy, ha⟩ hc
  z j := by
    rw [dipQ_coeff, ZSlow, ← (FVert.slice a).zenv_eq]
    refine ⟨‖p j‖, fun y hy n => ?_⟩
    rw [pdn_map (fun g => ((FVert.slice a).dz g).symm), slice_apply _ ha hy]
    exact rate_E.mpr ((hp j).exterior_rate (x := (y, a)) ⟨hy, ha⟩ hc) n

theorem traced (hf : Symbol w i f) : Symbol w i (fst (slice qBand.lo f)) := by
  have h := (trace_compact (.single hf) qBand.lo_mem low_exterior).compactLift i
  rw [liftQ_coeff, dipQ_coeff] at h
  simpa using! h

namespace Primitive

abbrev P : QFld →L[𝓒] QFld := qBand.prim

theorem vert : FVert P := qBand.fvert_prim

theorem diff (f) : TrigonometricField.pd eQ (P f) = f := qBand.pd_prim _

theorem ftc (f : QFld) : P (TrigonometricField.pd eQ f) = f - fst (slice qBand.lo f) := by
  ext x hx
  rw [← slice_apply _ hx.2 hx.1, qBand.slice_prim _ hx.2,
    qBand.integ_vertical _ qBand.lo_mem hx.2, TrigonometricField.sub_apply, slice_apply _ hx.2 hx.1,
    TrigonometricField.sub_apply, fst_apply _ hx]

theorem upper (f : QFld) : qBand.upper f = fst (slice qBand.hi (P f)) - P f := by
  ext x hx
  rw [← slice_apply _ hx.2 hx.1, qBand.slice_upper _ hx.2,
    ← diff f]
  rw [qBand.integ_vertical _ hx.2 qBand.hi_mem, diff, TrigonometricField.sub_apply,
    slice_apply _ hx.2 hx.1, TrigonometricField.sub_apply, fst_apply _ hx]

theorem euler (j f) : Y j (P f) = P (Y j f + f) + fst (slice qBand.lo (speedFld * f)) := by
  have eq : Y j f + f = rconst j * zFld * TrigonometricField.pd ez f +
    TrigonometricField.pd eQ (speedFld * f) := by
    rw [Y, pd_mul, pd_speed, snd_eQ, map_one, one_mul, add_assoc, add_comm _ f]
  rw [eq, map_add, ftc, add_assoc, sub_add_cancel, Y, diff, ← vert.dz]
  congr 1
  symm
  ext x hx
  rw [TrigonometricField.mul_apply]
  apply vert.congr_mul _ _ hx
  intro y hy _ hz
  simp [zFld, rconst, tame_z.eqn hy, tame_z.eqn hx, hz]

theorem level (hf : Symbol w i f) (hx : x ∈ qSlab.dom) (n)
    (b : ∀ y ∈ qSlab.dom, Shell (z x) (z y) → ‖f y‖ ≤ M) :
    Level x (R w x) M n (P f) := by
  have hr := (rad_one w (z x)).le
  induction n generalizing M f with
  | zero => exact .init (vert.point _ hx fun _ hy _ hz => b _ hy (by rw [hz]))
  | succ n ih =>
    apply (ih hf b).step hx hr
    rw [euler, map_add]
    refine ((ih (hf.euler _) ?_).add ((ih hf b).pay hr)).add ?_
    · intro y hy s
      have c : LocalBd y f M := fun _ hu t => b _ hu (s.trans t.shell)
      rw [← s.mode_eq, Y_at hy,
        ← show R w y = R w x from s.rad w]
      exact (hf.rad.of_local hy c).pd.val
    · have h := traced (Symbol.speed.mul_left hf)
      apply Level.pay _ hr
      exact h.rad.of_local hx (by
        intro y hy s
        have hm : (y.1, qBand.lo) ∈ qSlab.dom := ⟨hy.1, qBand.lo_mem⟩
        rw [fst_apply _ hy, slice_apply _ hm.2 hy.1, TrigonometricField.mul_apply, norm_mul,
          speedFld_apply hm]
        trop [norm_q hm, b _ hm s.shell]) n

theorem radial_kept (hf : Symbol w i f) : Radial w (P f) :=
  ⟨_, fun _ hx n => level hf hx n (fun _ _ _ => norm_apply_le ..)⟩

theorem short (hf : Symbol w i f) : ShortIf (w.κ i) (P f) := by
  intro x hx hz hk
  exact norm_le_zero_iff.mp (vert.point _ hx fun _ hy _ e =>
    norm_le_zero_iff.mpr (hf.far _ hy (by rw [e]; exact hz) hk))

theorem time (hf : Symbol w i f) : TSlow w i (P f) := by
  rw [TSlow, ← vert.tenv_eq]
  exact vert.rate (fun _ _ => _) vert.dt hf.t

theorem pass (hx : x ∈ qSlab.dom)
    (b : ∀ y ∈ qSlab.dom, t y = t x → z y = z x → Test (E w i) r f y M) :
    Test (E w i) r (P f) x M := by
  apply rate_E.mp
  rw [← vert.zenv_eq]
  intro n
  rw [pdn_map (fun g => (vert.dz g).symm)]
  exact vert.point _ hx fun _ hy ht hz => rate_E.mpr (b _ hy ht hz) n

theorem envelope (hf : Symbol w i f) (hx : x ∈ qSlab.dom) :
    Test (E w i) w.zMax (P f) x ‖f‖ :=
  pass hx fun _ hy _ _ => (hf.E_norm hy).mono (env_pos ..).le (env_le ..)

theorem coarse (hf : Symbol w i f) : EA0 w i (P f) :=
  ⟨_, fun _ hx => rate_E.mpr (envelope hf hx)⟩

/-! ## Absorbing when carrier exceeds free rate

Use only radial and coarse envelope rates. In
```
ziκ f = Y f - z E f - q∂q f
```
on the inner zone, absorb both the radial and envelope terms on a
patch. We can afford a coarser radial rate (smaller patch), given by
`|z| * max(zMax, χ)`. In particular the speed window can be as
narrow as `1 / (|z| * zMax)`, important later (`tail_dead`).
-/

theorem radial_value (hz : ‖z x‖ ≤ ‖emissionTimescale‖) (g : QFld) :
    pd (radial x) g x = z x • pd ez g x + x.2 • pd eQ g x := by
  rw [radial_eq, arm, ite_eq_left hz, pd_add_dir, pd_smul_dir, pd_smul_dir]
  rfl

theorem rad_paid (hz : ‖z x‖ ≤ ‖emissionTimescale‖) (hn : 1 ≤ ‖z x‖) :
    R w x ≤ ‖z x‖ * χ w x := by
  rw [R, ← normal_pay _ hz, max_eq_right hn]
  exact mul_le_mul_of_nonneg_left (normal_le_x ..) (norm_nonneg _)

theorem high_absorb (hr : Radial w f) (he : EA0 w i f)
    (hx : x ∈ qSlab.dom) (hz : ‖z x‖ ≤ ‖emissionTimescale‖) (hn : 1 ≤ ‖z x‖)
    (hk : χ w x < ‖w.κ i‖) (hp : 0 ≤ M)
    (b : ∀ y ∈ qSlab.dom, Same x y → t y = t x →
      ‖y.2 - x.2‖ ≤ (‖z x‖ * w.zMax)⁻¹ → ‖pd eQ f y‖ ≤ M) :
    ‖f x‖ * (‖z x‖ * ‖w.κ i‖) ≤ M := by
  let r := max w.zMax (χ w x)
  have zg := w.zMax_pos
  have er : w.zMax ≤ r := le_max_left ..
  have cr : χ w x ≤ r := le_max_right ..
  have kl := Width.zMax_lt_norm_κ (norm_pos_iff.mp ((x_pos ..).trans hk))
  have rr : R w x ≤ ‖z x‖ * r := (rad_paid hz hn).trans
    (mul_le_mul_of_nonneg_left cr (norm_nonneg _))
  let S (y : Coord) := Same x y ∧ t y = t x ∧ ‖y.2 - x.2‖ ≤ (‖z x‖ * w.zMax)⁻¹
  apply absorb S hx ⟨.refl _, rfl, by rw [sub_self, norm_zero]; positivity⟩
    ((rad_pos ..).le.trans rr) (mul_lt_mul_of_pos_left (max_lt kl hk) (zero_lt_one.trans_le hn)) hp
  rintro A ha h y hy ⟨s, t, q⟩
  have ee := (sharp_E he (ok_coarse w) hy er fun a h' =>
    h _ (Panel.step_ez_mem hy a) ⟨
      s.trans (.zStep ((phase_le_x ..).trans ((s.xEq w).trans_le cr)) h'.le),
      by rwa [map_add, map_smul, t_ez, smul_zero, add_zero],
      by rwa [Prod.snd_add, Prod.smul_snd, snd_ez, smul_zero, add_zero]⟩).first
  have vr : ‖pd (radial y) f y‖ ≤ A * (‖z x‖ * r) := by
    refine (hr.promote hy ((s.rEq w).trans_le rr) ?_).pd.val
    intro a h' hu
    have h1 := h'.trans (inv_lt_one_of_one_lt₀ ((rad_one ..).trans_le rr))
    refine h _ hu ⟨s.trans (.radialStep hy h1),
      by rwa [map_add, map_smul, t_radial, smul_zero, add_zero], ?_⟩
    rw [Prod.snd_add, Prod.smul_snd, snd_radial, add_sub_right_comm]
    exact um_add q (um_smul_right (h'.le.trans
      (inv_anti₀ (by positivity) (by gcongr))) (norm_q hy).le)
  rw [radial_value (s.shell.near.mpr hz)] at vr
  rw [E_apply] at ee
  trop [ee, vr, b y hy s t q, s.shell.norm hn, norm_q hy, hn, zg, er, hp, ha]

/-! ## The X estimate -/

private def error (i : Label) (n : ℕ) := fconst n * (fconst (iw i) * invFld ^ 2)

theorem X_comm (i g) :
    pd eQ (X i g) = X i (pd eQ g) + error i 1 * g := by
  rw [X, map_sub, pd_comm eQ ez, pd_mul, pd_mul, pd_inv, pd_fc, X]
  rw [error, Nat.cast_one, snd_eQ, map_one, map_one]
  ring

theorem X_error (i g h n) :
    X i (g + error i n * h) = X i g + error i n * X i h := by
  have e : pd ez (error i n) = 0 := by
    simp only [error, pow_two, pd_mul, pd_fc, pd_inv_zero snd_ez, zero_mul, mul_zero, zero_add]
  rw [X, map_add, pd_mul, e, X, X]
  ring

private abbrev u (i : Label) (f : QFld) (n : ℕ) := (X i)^[n] (P f)

theorem X_diff (i f n) :
    pd eQ (u i f (n + 1)) = (X i)^[n + 1] f + error i (n + 1) * u i f n := by
  induction n with
  | zero => simpa [u, diff] using X_comm i (P f)
  | succ n ih =>
    have e : error i (n + 1 + 1) = error i (n + 1) + error i 1 := by
      unfold error
      rw [Nat.cast_add, map_add, add_mul]
    rw [u, Function.iterate_succ_apply', X_comm, ih, X_error, e]
    simp [u, Function.iterate_succ_apply', add_mul, add_assoc]

theorem norm_error (i n) (hx : x ∈ qSlab.dom) :
    ‖error i n x‖ ≤ ‖Label.ω i‖ := by
  simp only [error, pow_two, fconst, TrigonometricField.mul_apply, inv_at hx]
  change ‖(n : 𝓒) * (iw i * _)‖ ≤ _
  unfold iw
  trop [norm_q hx]

theorem u_good (hf : Symbol w i f) (n) :
    Radial w (u i f n) ∧ EA0 w i (u i f n) := by
  induction n with
  | zero => exact ⟨radial_kept hf, coarse hf⟩
  | succ n ih =>
    rw [u, Function.iterate_succ_apply']
    exact ⟨ih.1.free _, coarse_X ih.2⟩

theorem low_step (hr : Radial w f) (hx : x ∈ qSlab.dom) (hz : ‖z x‖ ≤ ‖emissionTimescale‖)
    (hn : 1 ≤ ‖z x‖) (hl : ‖Label.ω i‖ ≤ χ w x)
    (b : LocalBd x f M) (d : ‖pd eQ f x‖ ≤ M) : ‖X i f x‖ ≤ M * χ w x := by
  have v := (hr.of_local hx b).pd.val
  rw [radial_value hz] at v
  have k := q_mul_X hx i f
  unfold iw at k
  trop [congrArg norm k, v, b.val hx, d, norm_q hx, rad_paid (w := w) hz hn,
    rad_one w (z x), hl, hn]

/-- Induction for the free rate. When ω is low enough, keep a simultaneous
bound for one speed derivative. Otherwise we do not need it on the
preceding iterate, only the current one. -/
theorem u_bound (hf : Symbol w i f) (hx : x ∈ qSlab.dom)
    (hz : ‖z x‖ ≤ ‖emissionTimescale‖) (hn : 1 ≤ ‖z x‖) (n) :
    ‖u i f n x‖ ≤ ‖f‖ * χ w x ^ n ∧
    (‖Label.ω i‖ ≤ χ w x → ‖pd eQ (u i f n) x‖ ≤ ‖f‖ * χ w x ^ n) := by
  induction n generalizing x with
  | zero =>
    simp only [u, Function.iterate_zero_apply, diff, pow_zero, mul_one]
    exact ⟨vert.point _ hx fun _ _ _ _ => norm_apply_le .., fun _ => norm_apply_le ..⟩
  | succ n ih =>
    let A := ‖f‖ * χ w x ^ n
    have pos := x_pos w (z x) x.2
    have pA : 0 ≤ A := mul_nonneg (norm_nonneg _) (pow_nonneg pos.le _)
    have b : LocalBd x (u i f n) A := by
      intro y hy s
      have hp := (ih hy (s.shell.near.mpr hz) (by rwa [s.shell.norm hn])).1
      rwa [s.xEq w] at hp
    let r := max (χ w x) ‖Label.ω i‖
    have b' : LocalBd x (pd eQ (u i f (n + 1))) (A * r) := by
      intro y hy s
      rw [X_diff, TrigonometricField.add_apply, TrigonometricField.mul_apply]
      have k := hf.X_norm hy (n + 1)
      rw [s.xEq w, pow_succ, ← mul_assoc] at k
      change _ ≤ A * χ w x at k
      unfold r
      trop [b y hy s, k, norm_error i (n + 1) hy, pA, pos]
    rw [pow_succ, ← mul_assoc]
    refine ⟨?_, fun h => ?_⟩
    · rcases le_or_gt ‖Label.ω i‖ (χ w x) with h | h
      · rw [u, Function.iterate_succ_apply']
        exact low_step (u_good hf n).1 hx hz hn h b ((ih hx hz hn).2 h)
      · have wk := w.norm_ω_le_κ i
        have ok := u_good hf (n + 1)
        have e := high_absorb ok.1 ok.2 hx hz hn (h.trans_le wk)
          (mul_nonneg pA ((lt_max_of_lt_left pos).le : 0 ≤ r)) (fun y hy s _ _ => b' y hy s)
        change _ ≤ A * _
        trop [e, wk, h, hn, pA, pos, rad_paid (w := w) hz hn, rad_one w (z x)]
    · exact (b'.val hx).trans_eq (by rw [show r = _ from max_eq_left h])

theorem free (hf : Symbol w i f) (hx : x ∈ qSlab.dom) :
    Test (X i) (χ w x) (P f) x ‖f‖ := by
  rcases le_or_gt ‖z x‖ ‖emissionTimescale‖ with hz | hz
  · rcases le_total 1 ‖z x‖ with hn | hn
    · exact fun n => (u_bound hf hx hz hn n).1
    · rw [χ, x_B _ (hn.trans Zone.bp.le), phaseB hn]
      exact (test_shift hx ((detune_bound w i hx).trans
        ((w.norm_κ_le i).trans (by tfast)))).mp
        ((envelope hf hx).mono w.zMax_pos.le (w.zMax_le.trans Zone.bp.le))
  by_cases hk : w.κ i = 0
  · have d {y} (hy : y ∈ qSlab.dom) : ‖detune w i y.2‖ ≤ χ w y :=
      (detune_bound w i hy).trans (by rw [hk, norm_zero]; exact (x_pos ..).le)
    apply (test_shift hx (d hx)).mp
    apply pass hx
    intro y hy _ h
    rw [show χ w x = χ w y by rw [χ, χ, h, x_far _ hz, x_far _ hz]]
    exact (test_shift hy (d hy)).mpr (hf.X_norm hy)
  · intro n
    have s : ShortIf (w.κ i) (u i f n) := by
      induction n with
      | zero => exact short hf
      | succ n ih => rw [u, Function.iterate_succ_apply']; exact ih.X i
    change ‖u i f n x‖ ≤ _
    rw [s x hx hz hk, norm_zero]
    exact mul_nonneg (norm_nonneg _) (pow_nonneg (x_pos ..).le _)

/-! ## Early extra envelope gain

The only issue is at distance of order T: upstream of the crossing,
q integration can potentially bring in a later Era. However if the
gain is not already accounted for by free rate, detuning exceeds
the envelope rate and we can absorb as above with zero source.
-/

theorem tail_dead (hf : Symbol .narrow i f) (hx : x ∈ qSlab.dom)
    (hz : ‖emissionTimescale‖ ≤ ‖z x‖) (hd : envRate .narrow x < ‖detune .narrow i x.2‖) :
    P f x = 0 := by
  have hn : 1 ≤ ‖z x‖ := le_trans (by tfast) hz
  have e := (x_tail hz x.2).trans (env_lower .narrow x)
  have hk := e.trans_lt (hd.trans_le (detune_bound _ _ hx))
  have hp := (x_pos ..).trans hk
  rcases lt_or_ge ‖emissionTimescale‖ ‖z x‖ with h | h
  · exact short hf _ hx h (norm_pos_iff.mp hp)
  by_contra g
  apply (mul_pos (norm_pos_iff.mpr g) (mul_pos (zero_lt_one.trans_le hn) hp)).not_ge
  apply high_absorb (radial_kept hf) (coarse hf) hx h hn hk le_rfl
  intro y hy s ht hq
  rw [diff, norm_le_zero_iff]
  by_contra g'
  have eq := env_shift .narrow hx hy (by rw [ht, sub_self, norm_zero]; tfast)
    (s.shell.trans_le (by rwa [max_eq_right hn])) s.qlt
  have d := hf.aligned hy g'
  rw [eq, s.xEq .narrow, max_eq_left e] at d
  apply hd.not_ge
  rw [show detune .narrow i x.2 = detune .narrow i y.2 - Width.narrow.κ i * (y.2 - x.2)
    by unfold detune; ring]
  trop [d, hq, hz, env_lower .narrow x, Width.narrow.norm_κ_le i, Width.narrow.rho_le_zMax]

theorem full_env (hf : Symbol w i f) (hx : x ∈ qSlab.dom) :
    Test (E w i) (envRate w x) (P f) x ‖f‖ := by
  rcases lt_or_ge ‖z x‖ ‖emissionTimescale‖ with hz | hz
  · apply pass hx
    intro y hy ht he
    rw [env_era _ hx hz, ← ht, ← env_era _ hy (by rwa [he])]
    exact hf.E_norm hy
  cases w with
  | wide => rw [env_wide]; exact envelope hf hx
  | narrow =>
    rcases le_or_gt ‖detune .narrow i x.2‖ (envRate .narrow x) with h | h
    · exact (test_shift hx h).mpr
        ((free hf hx).mono (x_pos ..).le ((x_tail hz _).trans (env_lower ..)))
    · apply E_dead hx _ (env_pos ..).le (norm_nonneg _)
      filter_upwards [ev_dom hx, Same.eventually x, detune_eventually hx h] with y hy s d
      exact tail_dead hf hy (by rwa [s.shell.norm (le_trans (by tfast) hz)]) d

theorem kept (hf : Symbol w i f) : Symbol w i (P f) where
  t := time hf
  z := ⟨_, fun _ hx => rate_E.mpr (full_env hf hx)⟩
  far := short hf
  x := ⟨_, fun _ hx => (rate_X (short hf).live).mpr (free hf hx)⟩
  rad := radial_kept hf

end Primitive
end Compact

public section

namespace CompactSym

open Primitive

theorem traceLow (hp : CompactSym w p) : Packet.Macro w (dipQ qBand.lo p) :=
  trace_compact hp qBand.lo_mem low_exterior

theorem loQ (hp : CompactSym w p) : CompactSym w (loQ p) := by
  intro j
  rw [loQ_coeff]
  exact kept (hp j)

theorem traceHigh (hp : CompactSym w p) : Packet.Macro w (dipQ qBand.hi p) :=
  trace_compact hp qBand.hi_mem high_exterior

theorem intQ (hp : CompactSym w p) : Packet.Macro w (intQ p) := by
  have eq : HarmonicTransfer.intQ p = dipQ qBand.hi (HarmonicTransfer.loQ p) := by
    apply Pack.ext
    intro j
    rw [intQ_coeff, dipQ_coeff, loQ_coeff]
    exact (qBand.slice_prim _ qBand.hi_mem).symm
  rw [eq]
  exact traceHigh (loQ hp)

theorem hiQ (hp : CompactSym w p) : CompactSym w (hiQ p) := by
  intro j
  rw [hiQ_coeff, upper]
  have h := hp.loQ.traceHigh.compactLift j
  rw [liftQ_coeff, dipQ_coeff, loQ_coeff] at h
  exact h.sub (kept (hp j))

end CompactSym
end
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
