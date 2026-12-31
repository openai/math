module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxialSweep.Surface
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.DirectionalDerivative
import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Derivative gains for the axial sweep

First recover global caps and temporal rate, then lock on to the
pointwise axial rate. Also treat angular rotation on the sweep.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.AxialSweep

open Analysis.AsymptoticField TrigonometricField InverseSweeps HarmonicTransfer.Frame
open scoped FastPack

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
  {b : Tile X}

variable [Panel b] {f g : TrigonometricField b} {A : ℝ}

private theorem directions {v} (hv : v ∈ b.cap) :
    ∃ u ∈ b.cap, ∃ α β : 𝓡, t u = 0 ∧ z u = 0 ∧ ‖α‖ ≤ 1 ∧ ‖β‖ ≤ 1 ∧
      v = u + α • ez + β • (Om⁻¹ • et) := by
  refine ⟨setZ (setT v 0) 0, Panel.setZ_cap (Panel.setT_cap hv (by trop)) (by trop),
    z v, t v * Om, by simp, by simp, by trop [Panel.z_cap hv], by trop [Panel.t_cap hv], ?_⟩
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ (cpowN_pos _).ne']
  simp [setZ, setT]

/-! ## Invariance under differentiation -/

namespace Ball

omit [Panel b] in
theorem mul (hf : Ball A f) (hg : Ball 1 g) : Ball A (g * f) :=
  ⟨hg.toSymbol.mul hf.toSymbol, um_mul_left hg.norm_le hf.norm_le⟩

omit [Panel b] in
theorem sub (hf : Ball A f) (hg : Ball A g) : Ball A (f - g) :=
  ⟨hf.toSymbol.sub hg.toSymbol, um_sub hf.norm_le hg.norm_le⟩

theorem z (hf : Ball A f) : Ball A (dz f) :=
  ⟨hf.toSymbol.pd _, hf.toSymbol.dz_le.trans hf.norm_le⟩

theorem u (hf : Ball A f) : Ball A (pd boost f) :=
  ⟨hf.toSymbol.pd _, hf.toSymbol.boost_le.trans hf.norm_le⟩

theorem cap (hf : Ball A f) {v} (hv : v ∈ b.cap) : Ball A (pd v f) :=
  ⟨hf.toSymbol.pd _, (pd_bound hv f).trans hf.norm_le⟩

end Ball

namespace Surface

/-- Algebraic hull of unit solves (or solves at fixed amplitude A),
over the unit symbol ring. -/
inductive Span (s : Surface b) (e : Flex b) (A : ℝ) : TrigonometricField e.c → Prop where
| solve {f : TrigonometricField b} {g : TrigonometricField e.c}
  (hf : Ball A f) (hg : TrigonometricField.Silent g)
  (eqn : adv (e.push s.w) g = e.push f) : Span s e A g
| add {g k : TrigonometricField e.c} : Span s e A g → Span s e A k → Span s e A (g + k)
| mul {g : TrigonometricField e.c} {f : TrigonometricField b} :
  Span s e A g → Ball 1 f → Span s e A (e.push f * g)

namespace Span

variable {s : Surface b} {e : Flex b} {k : TrigonometricField e.c}

omit [Panel b] in
theorem bound (hs : Span s e A k) (hr : Raw (e.push s.a) (e.push s.w)) :
    ‖k‖ ≤ ‖emissionTimescale‖ * A := by
  induction hs with
  | solve hf hg eqn =>
    apply (hr.bound hg).trans
    rw [eqn, Flex.norm_push]
    exact mul_le_mul_of_nonneg_left hf.norm_le (norm_nonneg _)
  | add _ _ hf hg => exact um_add hf hg
  | mul _ hf ih => exact um_mul_left ((e.norm_push _).trans_le hf.norm_le) ih

omit [Panel b] in
private theorem lift {v : X}
    (hs : Span s e A k) (hv : ∀ f : TrigonometricField b, Ball 1 f → Ball 1 (pd v f))
    (step : ∀ f g, Ball A f → TrigonometricField.Silent g → adv (e.push s.w) g = e.push f →
      Span s e A (pd v g)) :
    Span s e A (pd v k) := by
  induction hs with
  | solve hf hg eqn => exact step _ _ hf hg eqn
  | add _ _ hf hg => rw [map_add]; exact hf.add hg
  | mul hg hf ih =>
    rw [pd_mul, Flex.pd_push]
    exact (hg.mul (hv _ hf)).add (ih.mul hf)

private theorem jZ (hf : Ball A f) (hk : TrigonometricField.Silent k)
    (eqn : adv (e.push s.w) k = e.push f) : Span s e A (e.push s.j * dz k) := by
  refine solve (hf.z.mul s.Jj.right) ((hk.pd _).mul_left _) ?_
  rw [(s.rules.push e).axial, eqn, Flex.dz_push, map_mul]

omit [Panel b] in
private theorem cancel (p : UnitPair f g) (h : Span s e A (e.push g * k)) : Span s e A k := by
  have m := h.mul p.left
  rwa [← mul_assoc, ← map_mul, p.cancel, map_one, one_mul] at m

theorem axial (hs : Span s e A k) : Span s e A (dz k) :=
  hs.lift (fun _ h => h.z) fun _ _ hf hg eqn => cancel s.Jj (jZ hf hg eqn)

theorem lateral (hs : Span s e A k) {v} (hv : v ∈ b.cap) (ht : t v = 0) (hz : z v = 0) :
    Span s e A (pd v k) := by
  refine hs.lift (fun _ h => h.cap hv) (fun f g hf hg eqn => ?_)
  have ha : Ball 1 (pd v s.a) := ⟨s.symbol.pd _, s.transverse _ hv ht hz⟩
  rw [← sub_add_cancel (pd v g) (pd v (e.push s.a) * (e.push s.j * dz g))]
  apply add
  · refine solve ((hf.cap hv).sub ((hf.z.mul s.Jj.right).mul ha))
      ((hg.pd _).sub (((hg.pd _).mul_left _).mul_left _)) ?_
    rw [(s.rules.push e).lateral, eqn, Flex.pd_push, Flex.pd_push, Flex.dz_push,
      map_sub, map_mul, map_mul]
  · rw [Flex.pd_push]
    exact (jZ hf hg eqn).mul ha

theorem drive (hs : Span s e A k) : Span s e A (pd boost k) := by
  refine hs.lift (fun _ h => h.u) (fun f g hf hg eqn => cancel s.nh (cancel s.Jj ?_))
  refine solve ((hf.mul s.nh.right).u.mul s.Jj.right)
    (((hg.pd _).mul_left _).mul_left _) ?_
  rw [(s.rules.push e).drive, eqn, map_mul e.push, ← map_mul e.push s.h, Flex.pd_push]

theorem tempo (hs : Span s e A k) : Span s e A (pd (Om⁻¹ • et) k) := by
  rw [show Om⁻¹ • (et : X) = boost + ez by simp [boost], pd_add_dir]
  exact hs.drive.add hs.axial

omit [Panel b] in
theorem smul (hs : Span s e A k) {c : 𝓡} (hc : ‖c‖ ≤ 1) : Span s e A (c • k) := by
  have h : Ball 1 (algebraMap 𝓡 (TrigonometricField b) c) :=
    ⟨Symbol.const _, (norm_algebraMap' _ c).le.trans hc⟩
  simpa [Algebra.smul_def] using hs.mul h

theorem cap (hs : Span s e A k) {v} (hv : v ∈ b.cap) : Span s e A (pd v k) := by
  obtain ⟨u, hu, _, _, ht, hz, ha, hb, rfl⟩ := directions hv
  rw [pd_add_dir, pd_add_dir, pd_smul_dir, pd_smul_dir]
  exact ((hs.lateral hu ht hz).add (hs.axial.smul ha)).add (hs.tempo.smul hb)

theorem restore (hs : Span s e A k) (hr : Raw (e.push s.a) (e.push s.w)) :
    ∃ f, e.push f = k := by
  have hr' : RegularOn k b.dom := e.same ▸ k.reg
  have fits : b.Fits k := by
    refine ⟨hr', ‖emissionTimescale‖ * A, fun x hx => ⟨hr'.regAt (b.isOpen.mem_nhds hx), ?_⟩⟩
    intro vs hv
    have h : Span s e A (pds vs k) := by
      induction vs with
      | nil => exact hs
      | cons v vs ih =>
        rw [List.forall_mem_cons] at hv
        exact (ih hv.2).cap hv.1
    rw [← pds_apply _ _ (e.same.symm.subset hx)]
    exact (norm_apply_le _ _).trans (h.bound hr)
  exact ⟨TrigonometricField.of _ fits, TrigonometricField.ext fun _ hx => (e.push_apply _ hx).trans
    (TrigonometricField.of_apply _ fits (e.same.subset hx))⟩

end Span

variable (s : Surface b)

theorem global (hf : Symbol f) (hp : TrigonometricField.Silent f) :
    ∃ g, TrigonometricField.Silent g ∧ adv s.w g = f ∧ Rate et (fun _ => ‖Om‖) g := by
  let e := loosen s.a
  have hr := s.raw
  obtain ⟨k, hk, eqn⟩ := hr.solve (e.pre.mpr hp)
  have hs : Span s e ‖f‖ k := .solve ⟨hf, le_rfl⟩ hk eqn
  obtain ⟨g, rfl⟩ := hs.restore hr
  refine ⟨g, e.pre.mp hk, e.injective ((e.adv_push _ _).symm.trans eqn), ?_⟩
  refine ⟨‖emissionTimescale‖ * ‖f‖, fun x _ n => ?_⟩
  have h : Span s e ‖f‖ (e.push (pdn (Om⁻¹ • et) n g)) := by
    induction n with
    | zero => exact hs
    | succ n ih =>
      rw [pdn_succ', ← Flex.pd_push]
      exact ih.tempo
  have k := h.bound hr
  rw [Flex.norm_push, pdn_smul_dir, norm_smul, norm_pow, norm_inv, inv_pow] at k
  trop [k, (pdn et n g).norm_apply_le x, pow_pos (show 0 < ‖Om‖ by trop) n]

/-! ## Pointwise axial rate

Fast downstream: the transport equation in the boost frame gives
one axial derivative for free, since speed dominates inverse axial
rate. Its RHS includes the boosted derivative of g, but we arranged
for this to obey a transport equation of the same form as g.

Otherwise, earlier along the characteristic, rates at least as good
are available for the source. Just use commuting axial derivatives.
-/

private abbrev R (x : X) := zRate .wide (z x)

/-- A source with budget A, at the appropriate rates along the
characteristic, or else a global source and a speed gain. -/
private def Ticket (x : X) (A : ℝ) (f : TrigonometricField b) : Prop :=
  (‖s.ri x‖ ≤ R x ∧ Ball A f) ∨
  (∀ y ∈ b.dom, t y ≤ t x → Related s.a x y →
    R y ≤ R x ∧ RateAt ez (R x) f y A)

variable {x : X}

private theorem here (hf : Ball A f) (hx : x ∈ b.dom) :
    RateAt ez (R x) f x A :=
  (hf.space.rateAt (Panel.rate_zRate _) hx).mono_amp (zRate_pos ..).le hf.norm_le

private theorem ticket (hf : Ball A f) (hx : x ∈ b.dom) : s.Ticket x A f := by
  rcases s.dichotomy hx with h | h
  · refine .inl ⟨?_, hf⟩
    rw [s.norm_ri, s.norm_r hx]
    trop [h, zRate_pos .wide (z x)]
  · exact .inr fun y hy ht hr => ⟨h y hy ht hr, (here hf hy).mono
      (zRate_pos ..).le (h y hy ht hr) le_rfl⟩

private theorem ticket_zero (hx : x ∈ b.dom) (hA : 0 ≤ A)
    (hg : TrigonometricField.Silent g) (hf : s.Ticket x A (adv s.w g)) :
    ‖g x‖ ≤ ‖emissionTimescale‖ * A := by
  refine s.point (blank hg) hx hA fun y hy ht hr => ?_
  rcases hf with h | h
  · exact (norm_apply_le ..).trans h.2.norm_le
  · exact (h y hy ht hr).2.val

private def H (g) := s.j * (s.h * pd boost g)

private theorem rearrange (g) :
    dz g = s.ri * (s.h * adv s.w g - Ω * s.J * s.H g) := by
  rw [adv_boost_eq, H]
  linear_combination
    -(s.ri * dz g) * s.boosted - dz g * s.r_ri + (s.ri * Ω * pd boost g * s.h) * s.Jj.cancel

private theorem pushH (hf : Ball A (adv s.w g)) :
    Ball A (adv s.w (s.H g)) := by
  rw [H, s.rules.drive]
  exact (hf.mul s.nh.right).u.mul s.Jj.right

/-- Induct the axial derivative count; quantify also over tests
(multiplier of local axial rate A') to absorb Leibniz terms. -/
private theorem test (hx : x ∈ b.dom) (hA : 0 ≤ A)
    (hg : TrigonometricField.Silent g) (hf : s.Ticket x A (adv s.w g))
    {F : TrigonometricField b} {A' : ℝ} (hF : RateAt ez (R x) F x A') (n : ℕ) :
    ‖pdn ez n (F * g) x‖ ≤ ‖emissionTimescale‖ * A * A' * R x ^ n := by
  have hr : 0 < R x := zRate_pos ..
  induction n generalizing g F A A' with
  | zero =>
    simp
    trop [s.ticket_zero hx hA hg hf, hF.val, hA]
  | succ n ih =>
    have hp := hF.nonneg
    have hpow := pow_pos hr n
    rw [pdn_succ, pd_mul, map_add, TrigonometricField.add_apply, pow_succ]
    apply um_add
    · trop [ih hA hg hf hF.pd, hA, hp, hr, hpow]
    change ‖pdn ez n (F * dz g) x‖ ≤ _
    rcases hf with ⟨hi, hf⟩ | hs
    · -- fast
      have hi' : RateAt ez (R x) s.ri x (R x) :=
        (RateAt.of_pd_eq_zero hr.le s.dz_ri).mono_amp hr.le hi
      have ho : RateAt ez (R x) (Ω : TrigonometricField b) x 1 :=
        (RateAt.const hr.le (Om : 𝓒)).mono_amp hr.le (by trop)
      rw [s.rearrange, ← mul_assoc, mul_sub, map_sub, TrigonometricField.sub_apply]
      apply um_sub
      · trop [((hF.mul hi').mul ((here s.nh.right hx).mul (here hf hx))) n,
          hp, hA, hr, hpow]
      · rw [← mul_assoc _ _ (s.H _)]
        have hz : TrigonometricField.Silent (s.H g) := ((hg.pd _).mul_left _).mul_left _
        have k := ih hA hz (.inl ⟨hi, s.pushH hf⟩)
          ((hF.mul hi').mul (ho.mul (here s.Jj.left hx)))
        trop [k, hA, hp, hr, hpow]
    · -- entire earlier ray has the needed gain
      have t : s.Ticket x (A * R x) (adv s.w (s.j * dz g)) := by
        rw [s.rules.axial]
        refine .inr fun y hy ht hz => ?_
        obtain ⟨hy', hh⟩ := hs y hy ht hz
        have k := (here s.Jj.right hy).mono (zRate_pos ..).le hy' le_rfl
        exact ⟨hy', by simpa using k.mul hh.pd⟩
      have k := ih (mul_nonneg hA hr.le) ((hg.pd _).mul_left _) t
        (hF.mul (here s.Jj.left hx))
      rw [mul_assoc F, ← mul_assoc s.J, s.Jj.cancel, one_mul] at k
      trop [k, hA, hp, hr, hpow]

/-- Solve on the original tile and recover both wide rates. -/
theorem solve (hf : Symbol f) (hp : TrigonometricField.Silent f) :
    ∃ g, TrigonometricField.Silent g ∧ adv s.w g = f ∧ Symbol g := by
  obtain ⟨g, hg, rfl, ht⟩ := s.global hf hp
  have q {x} (hx : x ∈ b.dom) := s.ticket ⟨hf, le_rfl⟩ hx
  refine ⟨g, hg, rfl, ht, ‖emissionTimescale‖ * ‖adv s.w g‖, fun x hx n => ?_⟩
  simpa using s.test hx (norm_nonneg _) hg (q hx) (.one (zRate_pos ..).le) n

end Surface

/-! ## Angular waves

The angular shift need not be small (in particular we must really
exponentiate, not just use a formal Taylor series). But it is
transverse-mild, constant in exterior along the material
rays, hence also bounded; its angular waves are thus symbols at
**wide** rates. We use them to conjugate any angular mode back to
an axial problem.
-/

/-- Angular displacement at zero label. -/
structure Turn (s : Surface b) extends Slide b where
  blank : Blank a
  exterior : ∀ x ∈ b.dom, ‖B‖ < ‖z x‖ → adv s.w a x = 0

namespace Turn
variable {s : Surface b} (q : Turn s) {x : X}

private theorem upstream (hx : x ∈ b.dom) (hz : ‖B‖ < ‖z x‖) (hn : z x < 0) :
    q.a x = 0 := by
  rw [← norm_le_zero_iff]
  apply (s.point q.blank hx (le_refl 0) ?_).trans_eq (mul_zero _)
  intro y hy ht hr
  rw [q.exterior y hy (hz.trans_le (s.upstream hx hy ht hr hz hn).1), norm_zero]

private theorem core (hx : x ∈ b.dom) (hz : ‖z x‖ ≤ ‖B‖) : ‖q.a x‖ ≤ ‖Bs‖ := by
  have e := q.upstream (x := setZ x (-Bs)) (Panel.setZ_dom hx)
    (by rw [z_setZ]; trop) (by rw [z_setZ]; exact neg_neg_of_pos (cpowN_pos _))
  have h := axial_bound hx q.a (-Bs - z x)
  rw [← setZ, e, sub_zero] at h
  trop [h, hz, q.jac]

omit [Panel b] in
private theorem power (x : X) (n : ℕ) :
    ‖adv s.w (q.a ^ (n + 1)) x‖ ≤ ‖q.a x‖ ^ n * ‖adv s.w q.a x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, adv_mul, TrigonometricField.add_apply, TrigonometricField.mul_apply,
      TrigonometricField.mul_apply, TrigonometricField.pow_apply]
    apply um_add
    · rw [pow_succ ‖q.a x‖]
      trop [ih, pow_nonneg (norm_nonneg (q.a x)) n]
    · rw [norm_mul, norm_pow]

/-- Power trick barrier: the transport derivative of a^(n+1)
is supported in the core where a is controlled. -/
theorem bound : ‖q.a‖ ≤ ‖Bs‖ := by
  refine TrigonometricField.norm_le fun x hx => le_of_not_gt fun lt => ?_
  have hB : 0 < ‖Bs‖ := by trop
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt (‖emissionTimescale‖ * ‖adv s.w q.a‖ / ‖q.a x‖)
    ((one_lt_div hB).mpr lt)
  have hb : Blank (q.a ^ (n + 1)) := fun y hy he => by simp [q.blank _ hy he]
  have k := s.point hb hx (M := ‖Bs‖ ^ n * ‖adv s.w q.a‖) (by positivity)
    (fun y hy _ _ => (q.power y n).trans (by
      rcases le_or_gt ‖z y‖ ‖B‖ with hz | hz
      · exact mul_le_mul_of_nonneg (pow_le_pow_left₀ (norm_nonneg _) (q.core hy hz) _)
          (norm_apply_le ..) (by positivity) (by positivity)
      · rw [q.exterior _ hy hz, norm_zero, mul_zero]; positivity))
  rw [TrigonometricField.pow_apply, norm_pow, pow_succ] at k
  rw [div_pow] at h
  trop [lt, h, k, pow_pos hB n, pow_nonneg (norm_nonneg (q.a x)) n]

private theorem tempo (hx : x ∈ b.dom) :
    RateAt et ‖Om‖ (dt q.a) x ‖Om‖ :=
  (q.time.rateAt Panel.rate_sig hx).pd.mono (norm_nonneg _) (by trop) (by trop [q.bound])

private theorem axial (hx : x ∈ b.dom) :
    RateAt ez (zRate .wide (z x)) (dz q.a) x (zRate .wide (z x)) := by
  have hp := (zRate_pos .wide (z x)).le
  rcases le_or_gt 1 (zRate .wide (z x)) with le | lt
  · exact ((q.symbol.pd ez).space.rateAt (Panel.rate_zRate _) hx).mono_amp hp (q.jac.le.trans le)
  by_cases hn : z x < 0
  · have hz : ‖B‖ < ‖z x‖ := lt_of_not_ge fun he => lt.ne (zRate_eq_B _ he)
    have hz' := Width.wide.inv_zMax_lt.trans hz
    have h : RateAt ez (zRate .wide (z x)) q.a x 1 := by
      refine q.symbol.space.promote (Panel.rate_zRate _) hx fun r hr hy => ?_
      have k : ZNear .wide (z x) (z (x + r • ez)) := by simpa [ZNear] using hr.le
      simp [q.upstream hy (hz.trans_eq (k.norm hz').symm) ((k.sign hz').mpr hn)]
    simpa using h.pd
  apply (q.space.rateAt (Panel.rate_zRate _) hx).pd.mono (zRate_pos ..).le (le_zRate ..)
  simp only [zRate, Width.zNum, Width.zMax, Width.zFar, ite_eq_right hn] at lt ⊢
  trop [lt, q.bound]

private theorem cap {v} (hv : v ∈ b.cap) : ‖pd v q.a‖ ≤ 1 := by
  have ht : ‖dt q.a‖ ≤ ‖Om‖ := TrigonometricField.norm_le fun _ hx => (q.tempo hx).val
  obtain ⟨u, hu, _, _, ht', hz, ha, hb, rfl⟩ := directions hv
  rw [pd_add_dir, pd_add_dir, pd_smul_dir, pd_smul_dir, pd_smul_dir, ← dt, ← dz]
  trop [ht, q.transverse u hu ht' hz, ha, hb, q.jac]

variable {m : 𝓡}

private theorem fits (hm : ‖m‖ ≤ 1) : b.Fits (fun y => wave (m * cre (q.a y))) := by
  refine ⟨((RegularOn.const _).mul q.a.reg.cre).wave, 1, fun x hx => (cjet_wave _).comp ?_⟩
  exact (jet_cre hx zero_le_one (fun _ => q.cap)).const_smul m (fun _ hy =>
    um_smul_left hm hy)

def rotor (m : 𝓡) : TrigonometricField b := build _ fun y => wave (m * cre (q.a y))

theorem rotor_apply (hm : ‖m‖ ≤ 1) (hx : x ∈ b.dom) :
    q.rotor m x = wave (m * cre (q.a x)) :=
  build_apply (q.fits hm) hx

theorem norm_rotor (hm : ‖m‖ ≤ 1) : ‖q.rotor m‖ ≤ 1 :=
  TrigonometricField.norm_le fun _ hx => by rw [q.rotor_apply hm hx, norm_wave]

theorem spin_back (hm : ‖m‖ ≤ 1) : q.rotor m * q.rotor (-m) = 1 :=
  TrigonometricField.ext fun x hx => by
    rw [TrigonometricField.mul_apply, q.rotor_apply hm hx, q.rotor_apply (by simpa) hx, ← wave_add]
    simp

open Filter Topology in
theorem pd_rotor (hm : ‖m‖ ≤ 1) (v) :
    pd v (q.rotor m) = const (cI * m) * pd v q.a * q.rotor m := by
  refine TrigonometricField.ext fun x hx => ?_
  let c := (((q.a.jet hx).reg.cdat v).clm (m • cre)).wave
  have e : q.rotor m =ᶠ[𝓝 x] fun y => wave ((m • cre) (q.a y)) :=
    (b.isOpen.eventually_mem hx).mono fun y hy => q.rotor_apply hm hy
  rw [pd_apply _ _ hx, dirDerivWithin_univ, e.fderiv_eq, ← dirDerivWithin_univ, c.eqn,
    TrigonometricField.mul_apply, TrigonometricField.mul_apply, const_apply,
    q.rotor_apply hm hx, ← pd_apply _ _ hx]
  simp only [_root_.smul_apply, smul_eq_mul, map_mul,
    TrigonometricField.ofReal_cre_apply (pd_real q.real v), mul_assoc]

private theorem rate (hm : ‖m‖ ≤ 1) {v : X} {r : ℝ} (hr : 0 ≤ r)
    (hv : RateAt v r (pd v q.a) x r) : RateAt v r (q.rotor m) x 1 := by
  have hc : RateAt v r (const (b := b) (cI * m)) x 1 :=
    (RateAt.const hr _).mono_amp hr (by trop [hm])
  suffices ∀ {F : TrigonometricField b} {A}, RateAt v r F x A → RateAt v r (F * q.rotor m) x A by
    simpa using this (RateAt.one hr)
  intro F A hf n
  induction n generalizing F A with
  | zero =>
    simp
    trop [hf.val, norm_apply_le (q.rotor m) x, q.norm_rotor hm]
  | succ n ih =>
    rw [pdn_succ, pd_mul, q.pd_rotor hm, ← mul_assoc F, ← add_mul, pow_succ', ← mul_assoc A]
    refine ih (hf.pd.add ?_)
    simpa using hf.mul (hc.mul hv)

theorem ball (hm : ‖m‖ ≤ 1) : Ball 1 (q.rotor m) :=
  ⟨⟨⟨1, fun _ hx => q.rate hm (norm_nonneg _) (q.tempo hx)⟩,
    1, fun _ hx => q.rate hm (zRate_pos ..).le (q.axial hx)⟩, q.norm_rotor hm⟩

end Turn
end HarmonicTransfer.AxialSweep

end

end OAI.MathematicalPhysics.NavierStokes
