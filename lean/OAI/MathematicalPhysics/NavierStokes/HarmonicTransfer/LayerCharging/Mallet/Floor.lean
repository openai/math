module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Mallet.MomentumAndPhaseDensity


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace HarmonicTransfer.LayerCharging.Mallet

open Analysis.AsymptoticField Set Filter Skyline ChargingGeometry
open scoped FastPack Topology

/-- Use `x` when the mask is 1, `y` when it is 0. -/
@[expose] def mix {R : Type} [Ring R] (a x y : R) := a * x + (1 - a) * y

section
variable {R : Type} [Ring R]

theorem mix_zero (x y : R) : mix 0 x y = y := by simp [mix]
theorem mix_one (x y : R) : mix 1 x y = x := by simp [mix]

theorem mix_target {a x y z : R} (hx : a ≠ 0 → x = z) (hy : a ≠ 1 → y = z) :
    mix a x y = z := by
  nontriviality R
  by_cases h : a = 0
  · subst a; rw [mix_zero, hy zero_ne_one]
  by_cases k : a = 1
  · rw [k, mix_one, hx h]
  rw [mix, hx h, hy k, ← add_mul, add_sub_cancel, one_mul]

theorem mix_congr {a a' x x' y y' : R} (ha : a = a') (hx : x = x')
    (hy : a ≠ 1 → y = y') : mix a x y = mix a' x' y' := by
  rw [← ha, hx]
  by_cases h : a = 1
  · rw [h, mix_one, mix_one]
  rw [hy h]

end

variable [Scale]

section

@[expose] def mixPrice (a : 𝓡) (n m : ℝ) :=
  max (‖a‖ * n) (‖1 - a‖ * m)

theorem mixPrice_lower {b n m : ℝ} (h : 0 ≤ b) (hn : b ≤ n) (hm : b ≤ m) (a) :
    b ≤ mixPrice a n m := by
  unfold mixPrice
  trop [h, hn, hm]

theorem mixPrice_near {f} (hf : SkyMask f) {q q'} (h : ‖q - q'‖ < 1)
    {n n' m m' : ℝ} (hn : n = n') (hm : m = m') :
    mixPrice (f q) n m = mixPrice (f q') n' m' := by
  rw [mixPrice, mixPrice, hf.norm_eq h, hf.norm_eq_sub h, hn, hm]

abbrev soft : ℝ := scalePowerNorm (-0.83)

/-- Positive summand or zero, and its price (norm). -/
structure Weight (z : 𝓒) (n : ℝ) : Prop where
  real : ∃ x : 𝓡, 0 ≤ x ∧ z = x
  cost : ‖z‖ = n

variable {z w : 𝓒} {n m : ℝ} {a : 𝓡}

theorem Weight.add (hz : Weight z n) (hw : Weight w m) :
    Weight (z + w) (max n m) := by
  obtain ⟨x, hx, rfl⟩ := hz.real
  obtain ⟨y, hy, rfl⟩ := hw.real
  rw [← map_add]
  refine ⟨⟨_, add_nonneg hx hy, rfl⟩, ?_⟩
  rw [← hz.cost, ← hw.cost, norm_algebraMap', norm_algebraMap', norm_algebraMap']
  exact um_add_nonneg hx hy

theorem Weight.mul (hz : Weight z n) (hw : Weight w m) :
    Weight (z * w) (n * m) := by
  obtain ⟨x, hx, rfl⟩ := hz.real
  obtain ⟨y, hy, rfl⟩ := hw.real
  exact ⟨⟨_, mul_nonneg hx hy, (map_mul _ x y).symm⟩, by rw [norm_mul, hz.cost, hw.cost]⟩

theorem Weight.cast (ha : 0 ≤ a) : Weight (cOfReal a) ‖a‖ :=
  ⟨⟨_, ha, rfl⟩, norm_algebraMap' ..⟩

/-- Nominal and observed values. -/
structure Snap (u z : 𝓒) (n : ℝ) : Prop extends Weight z n where
  close : ‖u - z‖ ≤ soft * n

namespace Snap

variable {u v : 𝓒}

theorem readout (h : Snap u z n) (hn : 0 < n) : 0 < cre u ∧ ‖u‖ = n := by
  obtain ⟨x, hx, rfl⟩ := h.real
  have e : ‖x‖ = n := (norm_algebraMap' ..).symm.trans h.cost
  rw [← e] at hn ⊢
  refine near_real (hx.lt_of_ne' (norm_pos_iff.mp hn)) (h.close.trans_lt ?_)
  trop [e, hn]

theorem add (h : Snap u z n) (k : Snap v w m) :
    Snap (u + v) (z + w) (max n m) := by
  refine ⟨h.toWeight.add k.toWeight, ?_⟩
  rw [add_sub_add_comm]
  trop [h.close, k.close, h.cost, k.cost]

theorem mul (h : Snap u z n) (ha : 0 ≤ a) :
    Snap (cOfReal a * u) (cOfReal a * z) (‖a‖ * n) :=
  ⟨(Weight.cast ha).mul h.toWeight, by rw [← mul_sub]; trop [h.close, h.cost]⟩

theorem mix_of {f} (hf : SkyMask f) (q) (h : Snap u z n) (k : f q ≠ 1 → Snap v w m) :
    Snap (mix (f q : 𝓒) u v) (mix (f q : 𝓒) z w) (mixPrice (f q) n m) := by
  by_cases c : f q = 1
  · have hp : 0 ≤ n := h.cost ▸ norm_nonneg z
    simpa [mixPrice, c, mix_one, hp] using h
  rw [mix, mix, ← map_one (algebraMap 𝓡 𝓒), ← map_sub]
  exact (h.mul (hf.nonneg q)).add ((k c).mul (sub_nonneg.mpr (hf.le_one q)))

end Snap

variable [Params] [FarApart]

theorem mix_apply (a u v : Plain) (x) : mix a u v x = mix (a x) (u x) (v x) := rfl

variable {u v : Plain} {f : 𝓡 → 𝓡} {x : PlainPt}

theorem mix_pick (hf : SkyMask f) (hx : x ∈ plain.dom) (u v : Plain) :
    mix (pick f) u v x = mix (f x.2 : 𝓒) (u x) (v x) := by
  rw [mix_apply, hf.pickable.apply hx]

theorem mix_norm (hf : SkyMask f) {D : ℝ} (hu : ‖u‖ ≤ D) (hv : ‖v‖ ≤ D) :
    ‖mix (pick f) u v‖ ≤ D := by
  rw [mix]
  trop [hf.pick_le, hu, hv]

theorem mix_disc (a : Plain) {u v : 𝓡 → Plain} (hu : Disc u) (hv : Disc v) :
    Disc (fun z => mix a (u z) (v z)) :=
  ((Disc.const _).mul hu).add ((Disc.const _).mul hv)

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]

theorem mix_clear (hf : SkyMask f) {slow : Bool} {r : ℝ} (hr : 1 ≤ r)
    (hu : Clear slow r u) (hv : Clear slow r v) :
    Clear slow r (mix (pick f) u v) :=
  ((hf.pickable.clear hr).mul hu).add (((Clear.one hr).sub (hf.pickable.clear hr)).mul hv)

end

namespace Inp

/-!
## Vacuum and corridor estimates for the tiny solution

Differentiate the tiny solution in q: this is mostly the
tiny-solution density times derivative of the tiny seed
(`flick`). Their difference is driven by coefficient derivatives,
through the spur (the q derivative of flux at frozen momentum).
We absorb on each horizontal fiber separately, so this will do
double duty:

* Tiny-solution slope estimate at all corridor labels.
* Vacuum: where we know the spur vanishes and the seed
  is zero, we get zero slope exactly. On these labels,
  the actual solution is the tiny one.
-/

private theorem norm_deriv {f : 𝓡 → 𝓡} {q A} (h : JetBound {v | ‖v‖ ≤ 1} f q A) :
    ‖deriv f q‖ ≤ A := by
  rw [deriv_as_dirDerivWithin]
  exact (h.cd (show ‖(1 : 𝓡)‖ ≤ 1 by simp)).norm

section
variable {R : Type} [CommRing R] [Module 𝓡 R]

private theorem diff_flux (c : Co R) (u : R) (D : R → R)
    (plus : ∀ x y, D (x + y) = D x + D y) (scale : ∀ (a : 𝓡) x, D (a • x) = a • D x)
    (h : ∀ x y, D (x * y) = D x * y + x * D y) (o : D 1 = 0) :
    D (c.flux u) = c.vel u * D u +
      ((1 / 2 : 𝓡) • (D c.a * (u * u)) + D c.b * u + D c.i) := by
  rw [Co.flux, Co.vel, sq, plus, plus, scale, h, h, h,
    plus, o, zero_add, mul_comm (D u) u, mul_add (1 + c.a), smul_add,
    smul_add, ← add_smul, add_halves, one_smul,
    ← mul_assoc (1 + c.a), add_mul _ c.b]
  abel

end

variable [Params] [FarApart]

theorem near_mask {f} (hf : SkyMask f) {x : PlainPt} (hx : x ∈ plain.dom) (h : f x.2 ≠ 0) :
    ∀ᶠ y in 𝓝 x, y ∈ plain.dom ∧ f y.2 ≠ 0 :=
  (plain.isOpen.eventually_mem hx).and
    (((hf.cjet x.2).reg.continuousAt.comp continuousAt_snd).eventually_ne h)
theorem dq_mul (u v : Plain) : dqP (u * v) = dqP u * v + u * dqP v := TrigonometricField.pd_mul ..

theorem dq_smul (a : 𝓡) (u : Plain) : dqP (a • u) = a • dqP u :=
  dqP.map_smul_of_tower a u

private def spur (p : Inp) (x : PlainPt) (v : 𝓒) : 𝓒 :=
  (1 / 2 : 𝓡) • (dqP p.h.a x * (v * v)) + dqP p.h.b x * v + dqP p.h.i x

private theorem dq_flux (p : Inp) (u : Plain) (x : PlainPt) :
    dqP (p.h.flux u) x - p.h.vel u x * dqP u x = p.spur x (u x) := by
  rw [diff_flux _ _ _ (map_add dqP) dq_smul dq_mul
    (TrigonometricField.pd_const _ _), TrigonometricField.add_apply,
    TrigonometricField.mul_apply, add_sub_cancel_left]
  rfl

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
variable {p : Inp} {slow : Bool} {r : ℝ} {x : PlainPt}

private theorem absorb (m : Fiber) {w j H v : Plain}
    (e : w = j - strideP (sinceP H)) (cut : ∀ y ∈ skin.dom, j (m.atP y) = 0)
    (hs : Silk slow H) (hv : ‖v‖ ≤ tight) {D : ℝ} (hd : 0 ≤ D)
    (err : ∀ y ∈ skin.dom,
      ‖H (m.atP y) - v (m.atP y) * w (m.atP y)‖ ≤ D) :
    ∀ y ∈ skin.dom, ‖w (m.atP y)‖ ≤ D := by
  have hj : m.crop j = 0 := TrigonometricField.ext fun y hy => (m.crop_apply _ hy).trans (cut y hy)
  have cp : ‖m.crop w‖ ≤ ‖m.crop H‖ := by
    rw [e, map_sub, hj, zero_sub, norm_neg, m.crop_stride, m.crop_since]
    exact (hs.crop m).since.norm_stride.trans (norm_since _)
  have d : ‖m.crop H - m.crop v * m.crop w‖ ≤ D :=
    TrigonometricField.norm_le fun y hy => by
      rw [TrigonometricField.sub_apply, TrigonometricField.mul_apply,
        m.crop_apply _ hy, m.crop_apply _ hy, m.crop_apply _ hy]
      exact err y hy
  intro y hy
  rw [← m.crop_apply _ hy]
  refine ((m.crop w).norm_apply_le _).trans ?_
  trop [d, (m.norm_crop v).trans hv, cp, hd]

-- Common context within each stage.
variable [Layout] [Skyline] [Selected] [SkylineLaw]

private theorem Good.dq_tiny (g : p.Good slow r) :
    dqP p.tiny = invGP * dqP p.seed - strideP (sinceP (dqP (p.h.flux p.tiny))) := by
  conv_lhs => rw [g.tiny_eq]
  rw [map_sub, dq_mul, dqP_invG, zero_mul, zero_add, dqP_stride, dqP_since]

abbrev flick (s : Reed) (q : 𝓡) : 𝓡 := ns (-5) * deriv (gamma s.b s.i) q

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] in
theorem dq_seed (p : Inp) (hx : x ∈ plain.dom) :
    dqP p.seed x = cOfReal (flick p.s x.2) := by
  rw [seed, dq_smul, TrigonometricField.smul_apply, (SkylineLaw.gamma_mask _ _).pickable.dq hx,
    Algebra.smul_def, flick, map_mul]

private theorem Good.tiny_compare (g : p.Good slow r) (m : Fiber) {D : ℝ} (hd : 0 ≤ D)
    (err : ∀ y ∈ skin.dom, ‖p.spur (m.atP y) (p.tiny (m.atP y))‖ ≤ D) :
    ∀ y ∈ skin.dom,
      ‖dqP p.tiny (m.atP y) - cOfReal (flick p.s m.q) * p.slowK (m.atP y)‖ ≤ D := by
  let z := cOfReal (flick p.s m.q)
  have e : dqP p.tiny - z • p.slowK =
      (invGP * dqP p.seed - z • invGP) -
      strideP (sinceP (dqP (p.h.flux p.tiny) - z • (p.slowV * p.slowK))) := by
    conv_lhs => rw [g.dq_tiny, g.slowK_eq]
    rw [smul_sub, map_sub, map_sub, map_smul _ z, map_smul _ z, sub_sub_sub_comm]
  refine absorb (slow := slow) m e ?_ ?_ g.slowV_bound hd ?_
  · intro y hy
    rw [TrigonometricField.sub_apply, TrigonometricField.mul_apply,
      TrigonometricField.smul_apply, p.dq_seed (m.mem hy),
      smul_eq_mul, mul_comm, sub_self]
  · exact (((tiny_build.flux.ok g Clear.zero).dqP g.rate_one).toSilk.sub
        (((slowV_build.clear g).mul (slowK_build.clear g)).toSilk.smul _))
  · intro y hy
    rw [TrigonometricField.sub_apply, TrigonometricField.sub_apply,
      mul_sub, sub_sub_sub_comm, TrigonometricField.smul_apply,
      TrigonometricField.mul_apply, TrigonometricField.smul_apply,
        mul_smul_comm, sub_self, sub_zero, slowV, dq_flux]
    exact err y hy

omit [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] in
theorem flick_bound (s : Reed) (q : 𝓡) : ‖flick s q‖ ≤ scalePowerNorm (-5) := by
  have h := SkylineLaw.gamma_mask s.b s.i
  rw [flick]
  trop [(norm_deriv (h.cjet q)).trans (h.norm_le _)]

abbrev Light (p : Inp) (x : PlainPt) :=
  Co.All (fun f => ‖dqP f x‖ ≤ scalePowerNorm (-70)) p.h

/-- Tiny-solution slope under smallness of coefficient derivatives (`Light`). -/
theorem Good.tiny_slope (g : p.Good slow r) (m : Fiber)
    (hl : ∀ y ∈ skin.dom, p.Light (m.atP y)) :
    ∀ y ∈ skin.dom,
      ‖dqP p.tiny (m.atP y) - cOfReal (flick p.s m.q) *
        p.slowK (m.atP y)‖ ≤ scalePowerNorm (-70) := by
  refine g.tiny_compare m (by trop []) ?_
  intro y hy
  rw [spur]
  obtain ⟨a, b, i⟩ := hl y hy
  trop [a, b, i, (p.tiny.norm_apply_le (m.atP y)).trans g.tiny_bound]

abbrev InNight (p : Inp) (q : 𝓡) := night p.s.b p.s.i q ≠ 0
abbrev Dry (p : Inp) (q : 𝓡) := gamma p.s.b p.s.i q = 0

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] in
theorem InNight.lab (hx : x ∈ plain.dom) (h : p.InNight x.2) : p.s.V x = 0 := by
  rw [p.s.vp.apply hx, Reed.v, SkylineLaw.night_lab hx.2 h, map_zero]

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] in
theorem Dry.flick_zero {q} (h : p.Dry q) : flick p.s q = 0 := by
  have d := norm_deriv ((SkylineLaw.gamma_mask p.s.b p.s.i).cjet q)
  rw [h, norm_zero, norm_le_zero_iff] at d
  rw [flick, d, mul_zero]

variable [Ray] [ReadySlot]

omit [ReadySlot] [MovingLoop.Wind] [MovingLoop.Room] in
theorem InNight.one (hx : x ∈ plain.dom) (h : p.InNight x.2) : p.u x = p.tiny x :=
  at_zero (h.lab hx)

omit [ReadySlot] [MovingLoop.Wind] [MovingLoop.Room] in
theorem InNight.slope (hx : x ∈ plain.dom) (h : p.InNight x.2) :
    dqP p.u x = dqP p.tiny x := by
  apply TrigonometricField.pd_congr hx hx
  exact (near_mask (SkylineLaw.night_mask ..) hx h).mono (fun _ hy => InNight.one hy.1 hy.2)

abbrev Aligned (p : Inp) (x : PlainPt) :=
  dqP (p.h.flux p.u) x = p.h.vel p.u x * dqP p.u x

omit [ReadySlot] in
/-- Zero slope in vacuum. Here `Aligned` is the audit identity. -/
theorem Good.flat (g : p.Good slow r) (m : Fiber) (hn : p.InNight m.q) (hd : p.Dry m.q)
    (hf : ∀ y ∈ skin.dom, p.Aligned (m.atP y)) :
    ∀ y ∈ skin.dom, dqP p.u (m.atP y) = 0 := by
  intro y hy
  rw [hn.slope (m.mem hy)]
  have d := g.tiny_compare m le_rfl (fun t ht => by
    rw [← hn.one (m.mem ht), ← dq_flux, hf t ht, sub_self, norm_zero]) y hy
  rwa [hd.flick_zero, map_zero, zero_mul, sub_zero, norm_le_zero_iff] at d

/-!
## Positive width floor

The floor is mixed from day and night densities and from the transverse
momentum slope (the latter is only used on corridors).
Its nominal is independent of all the Hamiltonian coefficients;
actual values are close to nominal relatively, provided coefficient
variations are small in the transverse direction in the corridors.

See A4, especially positive spacing across the gaps.
-/

abbrev d (s : Reed) := day s.b s.i
abbrev e (s : Reed) := night s.b s.i
abbrev lane (s : Reed) := Corridor s.b s.i

omit [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Ray] [ReadySlot] in
theorem dayMask (s : Reed) : SkyMask (d s) := SkylineLaw.day_mask ..
omit [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Ray] [ReadySlot] in
theorem nightMask (s : Reed) : SkyMask (e s) := SkylineLaw.night_mask ..

abbrev LightAll (p : Inp) :=
  ∀ x ∈ plain.dom, lane p.s x.2 → p.Light x

abbrev σ := ns (-20000)

@[expose] def baseSlope (s : Reed) :=
  dqP s.P + ns (-5) • invGP

/-- Nominal floor. -/
@[expose] def nominal (s : Reed) :=
  mix (pick (d s)) s.J
    (mix (pick (e s)) invGP (baseSlope s))

@[expose] def pad (p : Inp) := (p.c ^ 2) • p.k

/-- Actual floor (before scaling). -/
@[expose] def floor (p : Inp) :=
  mix (pick (d p.s)) p.pad
    (mix (pick (e p.s)) p.slowK (dqP p.u))

abbrev low (p : Inp) := σ • p.floor

private def slopePrice (s : Reed) (x) :=
  max ‖s.P x‖ (scalePowerNorm (-5) * ‖invGP x‖)

private def price (s : Reed) (x : PlainPt) :=
  mixPrice (d s x.2) ‖s.G x‖
    (mixPrice (e s x.2) ‖invGP x‖ (slopePrice s x))

omit [Layout] [Skyline] [Selected] [SkylineLaw] [Ray] [ReadySlot] in
private theorem cabin (hx : x ∈ plain.dom) : scalePowerNorm (-2.1) ≤ ‖invGP x‖ := by
  rw [invG_apply hx]
  trop [MovingLoop.Room.g_upper (point x), MovingLoop.one_le_g (point x)]

omit [Layout] [Skyline] [Selected] [SkylineLaw] [Ray] [ReadySlot] in
private theorem roof (x : PlainPt) : ‖invGP x‖ ≤ 1 :=
  (invGP.norm_apply_le x).trans invG_le

omit [Skyline] [SkylineLaw] [ReadySlot] in
private theorem slopeLower (s : Reed) (hx : x ∈ plain.dom) :
    scalePowerNorm (-10) ≤ slopePrice s x := by
  unfold slopePrice
  trop [cabin hx]

private theorem priceLower (s : Reed) (hx : x ∈ plain.dom) :
    scalePowerNorm (-10) ≤ price s x :=
  mixPrice_lower (by trop []) (by trop [s.G_lower hx])
    (mixPrice_lower (by trop []) (by trop [cabin hx]) (slopeLower s hx) _) _

private theorem priceNear (s : Reed) (hr : 1 ≤ r) {y}
    (hx : x ∈ plain.dom) (hy : y ∈ plain.dom)
    (n : plainNear slow r x y) : price s y = price s x := by
  have c : ‖invGP y‖ = ‖invGP x‖ := by
    rw [invG_apply hx, invG_apply hy, norm_algebraMap', norm_algebraMap', norm_inv, norm_inv,
      n.1.1.norm_g hx.1.1]
  have q := n.2.trans_le (inv_le_one_of_one_le₀ hr)
  exact mixPrice_near (dayMask s) q (s.G_near hr hx hy n)
    (mixPrice_near (nightMask s) q c (by unfold slopePrice; rw [s.P_near hr hx hy n, c]))

omit [Layout] [Skyline] [Selected] [SkylineLaw] [Ray] [ReadySlot] in
private theorem nightWeight (hx : x ∈ plain.dom) : Weight (invGP x) ‖invGP x‖ :=
  ⟨⟨_, inv_nonneg.mpr (MovingLoop.g_pos _).le, invG_apply hx⟩, rfl⟩

private theorem dayWeight (s : Reed) (hx : x ∈ plain.dom) :
    Weight (s.J x) ‖s.G x‖ := by
  refine ⟨?_, s.J_norm hx⟩
  have h := s.J_pos hx
  rw [s.J_apply hx, cre_ofReal] at h
  exact ⟨_, h.le, s.J_apply hx⟩

private theorem slopeWeight (s : Reed) (hx : x ∈ plain.dom) (l : lane s x.2) :
    Weight (baseSlope s x) (slopePrice s x) := by
  have nsCost : ‖ns (-5)‖ = scalePowerNorm (-5) := norm_cpowN _
  rw [baseSlope, TrigonometricField.add_apply, s.slope,
    TrigonometricField.mul_apply, TrigonometricField.smul_apply,
    Algebra.smul_def, slopePrice, s.P_norm, ← nsCost]
  apply Weight.add
  · refine Weight.mul ?_ (dayWeight s hx)
    rw [s.vp.dq hx, s.V_norm hx]
    have h : RisingHere s.v x.2 := SkylineLaw.corridor_rise hx.2 l
    rw [← h.2]
    exact Weight.cast h.1
  · exact (Weight.cast (cpowN_pos _).le).mul (nightWeight hx)

namespace Good

variable (g : p.Good slow r)
include g

private theorem day_snap (hx : x ∈ plain.dom) :
    Snap (p.pad x) (p.s.J x) ‖p.s.G x‖ := by
  refine ⟨dayWeight p.s hx, ?_⟩
  rw [pad, TrigonometricField.smul_apply, ← sub_add_cancel
    (p.c ^ 2) 1, add_smul, one_smul, add_sub_assoc]
  trop [g.cal_small, g.k_close hx, p.s.J_norm hx, g.k_norm hx]

omit [Ray] [ReadySlot] in
private theorem night_snap (hx : x ∈ plain.dom) :
    Snap (p.slowK x) (invGP x) ‖invGP x‖ := by
  refine ⟨nightWeight hx, ?_⟩
  have e : invGP * (metricP * p.slowK - 1) = p.slowK - invGP := by
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm invGP metricP, metric_invG, one_mul]
  rw [← TrigonometricField.sub_apply, ← e, TrigonometricField.mul_apply]
  trop [((metricP * p.slowK - 1).norm_apply_le x).trans g.slowK_bound]

private theorem error_slope (hx : x ∈ plain.dom) :
    ‖dqP (p.s.V * p.z) x‖ ≤ soft * ‖p.s.P x‖ := by
  calc
    _ ≤ (tight * ‖p.s.P x‖) * r := by
      apply ((p.s.vp.clear g.rate_one).mul (z_build.clear g)).dqP_bound g.rate_one hx
      intro q hq hn
      let y := (x.1, q)
      have hy : y ∈ plain.dom := ⟨hx.1, hq⟩
      have n : plainNear slow r x y :=
        ⟨(plainNear_self (slow := slow) hx g.rate_one).1, hn⟩
      rw [← p.s.P_near g.rate_one hx hy n]
      exact g.error_bound hy
    _ ≤ _ := by trop [g.rate_one, g.rate_le]

private theorem flick_cost (hx : x ∈ plain.dom) (l : lane p.s x.2) :
    ‖cOfReal (flick p.s x.2) * p.slowK x - ns (-5) • invGP x‖ ≤
      soft * slopePrice p.s x := by
  unfold slopePrice
  by_cases h : ‖p.s.v x.2‖ < 1
  · rw [flick, SkylineLaw.corridor_gamma hx.2 l h, mul_one,
      Algebra.smul_def, ← mul_sub]
    trop [(g.night_snap hx).close]
  · trop [le_of_not_gt h, p.s.V_norm hx, p.s.P_norm x, p.s.G_lower hx,
      roof x, (p.slowK.norm_apply_le x).trans g.slowK_unit, flick_bound p.s x.2]

private theorem slope_snap (hl : p.LightAll) (hx : x ∈ plain.dom) (l : lane p.s x.2) :
    Snap (dqP p.u x) (baseSlope p.s x) (slopePrice p.s x) := by
  have tiny : ‖dqP p.tiny x - cOfReal (flick p.s x.2) * p.slowK x‖ ≤ scalePowerNorm (-70) :=
    g.tiny_slope (Fiber.here hx) (fun _ h => hl _ ((Fiber.here hx).mem h) l)
      (point x) hx.1.1
  refine ⟨slopeWeight p.s hx l, ?_⟩
  rw [u, map_add, map_add, TrigonometricField.add_apply, TrigonometricField.add_apply,
    baseSlope, TrigonometricField.add_apply, TrigonometricField.smul_apply,
    add_left_comm, add_sub_add_left_eq_sub, add_sub_right_comm,
    ← sub_add_sub_cancel (dqP p.tiny x) (cOfReal (flick p.s x.2) * p.slowK x)]
  have sp : ‖p.s.P x‖ ≤ slopePrice p.s x := le_max_left ..
  trop [tiny, g.error_slope hx, g.flick_cost hx l, slopeLower p.s hx, sp]

theorem slope_lower (hl : p.LightAll) (hx : x ∈ plain.dom) (l : lane p.s x.2) :
    scalePowerNorm (-10) ≤ ‖dqP p.u x‖ :=
  (slopeLower p.s hx).trans_eq
    ((g.slope_snap hl hx l).readout ((Real.exp_pos _).trans_le (slopeLower p.s hx))).2.symm

private theorem low_snap (hl : p.LightAll) (hx : x ∈ plain.dom) :
    Snap (p.low x) ((σ • nominal p.s) x) (‖σ‖ * price p.s x) := by
  rw [low, TrigonometricField.smul_apply,
    TrigonometricField.smul_apply, Algebra.smul_def, Algebra.smul_def]
  refine Snap.mul ?_ (cpowN_pos _).le
  rw [Inp.floor, nominal, mix_pick (dayMask _) hx, mix_pick (dayMask _) hx,
    mix_pick (nightMask _) hx, mix_pick (nightMask _) hx]
  exact Snap.mix_of (dayMask _) _ (g.day_snap hx) fun hd =>
    Snap.mix_of (nightMask _) _ (g.night_snap hx) fun he =>
      g.slope_snap hl hx ⟨hd, he⟩

private theorem low_read (hl : p.LightAll) (hx : x ∈ plain.dom) :
    0 < cre (p.low x) ∧ ‖p.low x‖ = ‖σ‖ * price p.s x :=
  (g.low_snap hl hx).readout (by unfold σ; trop [priceLower p.s hx])

theorem low_pos (hl : p.LightAll) (hx : x ∈ plain.dom) :
    0 < cre (p.low x) :=
  (g.low_read hl hx).1

theorem low_lower (hl : p.LightAll) (hx : x ∈ plain.dom) :
    scalePowerNorm (-20010) ≤ ‖p.low x‖ := by
  rw [(g.low_read hl hx).2, σ]
  trop [priceLower p.s hx]

theorem low_rel (hl : p.LightAll) (hx : x ∈ plain.dom) :
    ‖p.low x - (σ • nominal p.s) x‖ ≤ soft * ‖p.low x‖ := by
  rw [(g.low_read hl hx).2]
  exact (g.low_snap hl hx).close

theorem low_clear : Clear slow r p.low :=
  (mix_clear (dayMask p.s) g.rate_one ((k_build.clear g).smul _)
    (mix_clear (nightMask p.s) g.rate_one (slowK_build.clear g)
      ((u_build.clear g).dqP g.rate_one))).smul _

theorem low_jet (hl : p.LightAll) (hx : x ∈ plain.dom) :
    JetBound (plainCap slow r x) p.low x ‖p.low x‖ :=
  g.low_clear.jet g.rate_one hx (fun _ hy n => by
    rw [(g.low_read hl hx).2, (g.low_read hl hy).2, priceNear p.s g.rate_one hx hy n])

theorem k_bound : ‖p.k‖ ≤ 1 :=
  TrigonometricField.norm_le fun _ hx => (g.k_norm hx).trans_le (p.s.G_le hx)

theorem u_global : ‖p.u‖ ≤ scalePowerNorm 1.00001 :=
  TrigonometricField.norm_le fun _ hx => by trop [g.u_bound hx, p.s.P_le hx, p.s.V_bound hx]

theorem low_bound : ‖p.low‖ ≤ scalePowerNorm (-19990) := by
  have q : ‖dqP p.u‖ ≤ scalePowerNorm 1.00001 * r :=
    TrigonometricField.norm_le fun _ hx => (u_build.clear g).dqP_bound g.rate_one hx
      (fun _ _ _ => (p.u.norm_apply_le _).trans g.u_global)
  have f : ‖p.floor‖ ≤ scalePowerNorm 10 :=
    mix_norm (dayMask p.s) (by rw [pad]; trop [g.norm_cal, g.k_bound])
      (mix_norm (nightMask p.s) (by trop [g.slowK_unit]) (by trop [q, g.rate_one, g.rate_le]))
  rw [low, σ]
  trop [f]

end Good

omit [MovingLoop.Wind] [MovingLoop.Room] [ReadySlot] in
theorem low_day (p : Inp) (hx : x ∈ plain.dom) (h : d p.s x.2 = 1) :
    p.low x = (p.c ^ 2 * σ) • p.k x := by
  rw [low, TrigonometricField.smul_apply, Inp.floor, mix_pick (dayMask _) hx, h, map_one, mix_one,
    pad, TrigonometricField.smul_apply, smul_smul, mul_comm σ]

omit [MovingLoop.Wind] [MovingLoop.Room] [ReadySlot] in
theorem low_gap (p : Inp) (hx : x ∈ plain.dom) (h : d p.s x.2 = 0) (k : e p.s x.2 = 0) :
    p.low x = σ • dqP p.u x := by
  rw [low, TrigonometricField.smul_apply, Inp.floor, mix_pick (dayMask _) hx, h, map_zero, mix_zero,
    mix_pick (nightMask _) hx, k, map_zero, mix_zero]

/-! ### Disc dependence and locality -/

theorem low_disc {p : 𝓡 → Inp} (h : Sweep slow r p) :
    Disc (fun z => (p z).low) := by
  have t : Disc (fun z => (p z).pad) := (h.cal.pow 2).smul (k_build.disk h)
  refine (Disc.const σ).smul (show Disc (fun z => (p z).floor) from ?_)
  exact (mix_disc (pick (d (p 0).s)) t
    (mix_disc (pick (e (p 0).s)) (slowK_build.disk h)
      ((u_build.disk h).map (dqP.restrictScalars 𝓡)))).congr
    (fun z _ => by rw [Inp.floor, h.reed z]; rfl)

end Inp

-- For locality away from corridors, transverse slopes aren't used.
variable [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
variable [Layout] [Skyline]

variable {slow slow' : Bool} {r r' : ℝ} {p p' : Inp} {m m' : Fiber} {x : SkinPt}

theorem Built.point {f} (b : Built f) (g : p.Good slow r) (g' : p'.Good slow' r')
    (k : Match p p' m m') (hx : x ∈ skin.dom) :
    f p (m.atP x) = f p' (m'.atP x) := by
  rw [← m.crop_apply _ hx, ← m'.crop_apply _ hx, b.like g g' k]

namespace Inp
variable [Selected] [SkylineLaw] [Ray] [ReadySlot]

theorem low_point (g : p.Good slow r) (g' : p'.Good slow' r') (k : Match p p' m m')
    (h : ¬ lane p.s m.q) (hd : d p.s m.q = d p'.s m'.q) (he : e p.s m.q = e p'.s m'.q)
    (hx : x ∈ skin.dom) :
    p.low (m.atP x) = p'.low (m'.atP x) := by
  rw [low, low, TrigonometricField.smul_apply, TrigonometricField.smul_apply, Inp.floor, Inp.floor,
    mix_pick (dayMask _) (m.mem hx), mix_pick (dayMask _) (m'.mem hx)]
  congr 1
  refine mix_congr (congrArg _ hd) ?_ (fun a => ?_)
  · rw [pad, pad, TrigonometricField.smul_apply,
      TrigonometricField.smul_apply, k.cal, k_build.point g g' k hx]
  rw [mix_pick (nightMask _) (m.mem hx), mix_pick (nightMask _) (m'.mem hx)]
  refine mix_congr (congrArg _ he) (slowK_build.point g g' k hx)
    (fun b => (h ⟨?_, ?_⟩).elim)
  · exact fun h => a ((congrArg _ h).trans (map_one _))
  · exact fun h => b ((congrArg _ h).trans (map_one _))

end Inp
end HarmonicTransfer.LayerCharging.Mallet

end

end OAI.MathematicalPhysics.NavierStokes
