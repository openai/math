module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.PhaseDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RawMatch

/-!
Access to Mix action as `Neb.act` and its pattern specification.
Estimates on template/bare states.

This file exposes the powered-gate construction. For the abstract API (no gate
internals) import `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Mix` and
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Cost` instead.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
open H.Row _root_.Filter Filter Info

variable {S : World} {X G : Type} [Finite X] [Nonempty X] [Finite G] [Nonempty G]

namespace Neb

theorem val_pulse (z : S.Mix X G) (p : Pulse X G) :
    (z.pulse p).val = z.val.act (p.gate S.e) := by
  obtain ⟨g,h,e⟩ := pulse_spec (S:=S) p
  have : g = p.gate S.e := by
    ext m i a b
    rw [(p.pattern ..).entry, h m]
    rfl
  rw [e, this]

theorem val_wave (z : S.Mix X G) (f : X → MatU G) :
    (z.wave f).val = z.val.act ((Pulse.const f).gate S.e) :=
  val_pulse ..

theorem gate_same (p : Pulse X G) :
    ((S.bank X ⊗ₛ (0 : S.Space (S.fullReg G))).act (p.gate S.e)).Same
      (S.bank X ⊗ₛ (0 : S.Space (S.fullReg G))) := by
  apply (val_pulse _ p) ▸ (pulse p (Space.center _)).same

theorem pulse_eq (p : Pulse X G) (z : S.Mix X G) :
    z.pulse p = (z.act (p.gate S.e)).rebase (gate_same p) :=
  Neb.ext (val_pulse ..)

theorem pulse_pattern (z : S.Mix X G) (p : Pulse X G) :
    PatternAct (Block.join S.e.lam X G) (fun m i => MatU.block (p m i))
      z.val (z.pulse p).val := by
  rw [val_pulse]; exact p.patternAct _

theorem wave_pattern (z : S.Mix X G) (f : X → MatU G) :
    PatternAct (Block.join S.e.lam X G) (fun _ _ => MatU.block f)
      z.val (z.wave f).val :=
  pulse_pattern z (.const f)

theorem pulse_le_bare (z : S.Mix X G) (a)
    (hz : z.val = S.bare a) {p : Pulse X G} {c : ℝ}
    (h : ∀ᶠ m in deep, dist (a m) ((a m).act (p.gate S.e m)) ^ 2 ≤ c) :
    dist z (z.pulse p) ≤ S.μ * √c := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg S.μ_pos.le (Real.sqrt_nonneg c)),
    ← edist_dist, ← edist_val, val_pulse, hz, act_bare]
  apply le_of_tendsto (S.edist_bare ..)
  exact h.mono fun m hm => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le hm) S.μ_pos.le)

end Neb

namespace Sky

theorem val_fog_bare (x : S.Sky X) (t : ℝ) (a) (hx : x.space = S.bare a) :
    (x.fog G t).val =
      S.bare (fun m => a m ⊗ₛ S.a.q (S.fullReg G) (S.k*t)) := by
  rw [fog_eq, Neb.val_ten, ← space_def, hx, val_ghost, ten_bare]

theorem fee_le_matched {Y : Type} (f : X → Y) (x : S.Sky X) (t : ℝ) (a)
    (hx : x.space = S.bare a)
    (hm : ∀ᶠ m in deep, (a m ⊗ₛ S.a.q (S.fullReg G) (S.k*t)).Matched f)
    {p : Pulse X G} (hp : ∀ m i, Determines f (p m i))
    {c : ℝ} (hc : ∀ m i, avg (fun y => (p m i y).charge) ≤ c) :
    x.fee t p ≤ S.μ * √c :=
  Neb.pulse_le_bare _ _ (x.val_fog_bare t a hx)
    (hm.mono fun m h => h.dist_sq_le (p.pattern ..) (hp m) (hc m))

theorem fee_beacon_aux {l t : ℝ} (ht : t ≤ l) (p : Pulse X G)
    {c : ℝ} (hc : ∀ m i, avg (fun y => (p m i y).charge) ≤ c) :
    (S.beacon X l).fee t p ≤ S.μ * √c := by
  refine fee_le_matched id (S.beacon X l) t _ (S.mast_eq (S.fullReg X) l) ?_ (fun _ _ x y => congrArg _) hc
  have htl := mul_le_mul_of_nonneg_left ht S.k_pos.le
  exact (S.eventually_above t).mono fun _ h =>
    ((Core.Taps.ghz (S.rated_fullReg X) (h.trans htl)).sub h le_rfl htl).matched (S.rated_fullReg G) _

end Sky

theorem ghost_pattern (t : ℝ) {u : ℕ → ℕ → MatU G}
    (hu : ∃ a, ∀ m i, (u m i).Bound a)
    {c : ℝ} (hc : ∀ m i, (u m i).charge ≤ c) :
    ∃ y, PatternAct (.refl _) u (S.ghost G t).val y ∧
      edist (S.ghost G t).val y ≤ ENNReal.ofReal (S.μ * √c) := by
  let g m : Gate S.e (S.fullReg G) (S.fullReg G) :=
    .fromPattern (.refl _) (u m) (hu.imp fun _ h => h m)
  have p m : (g m).HasPattern (.refl _) (u m) := Gate.hasPattern ..
  refine ⟨_, .ofGate g p _, ?_⟩
  rw [val_ghost, act_bare]
  exact le_of_tendsto (S.edist_bare ..) (Eventually.of_forall fun m =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (Core.dist_q_le (p m) _ (hc m))) S.μ_pos.le))

namespace Sky

variable (x : S.Sky X) (t : ℝ) (p : Pulse X G)

theorem fee_of_pattern {y} (h : PatternAct (Block.join S.e.lam X G)
    (fun m i => MatU.block (p m i)) (x.space ⊗ₛ (S.ghost G t).val) y) :
    ENNReal.ofReal (x.fee t p) = edist (x.space ⊗ₛ (S.ghost G t).val) y := by
  rw [fee, ← edist_dist, ← Neb.edist_val]
  have e : (x.fog G t).val = x.space ⊗ₛ (S.ghost G t).val := by rw [fog_eq]; rfl
  rw [← e] at h ⊢
  rw [h.unique (Neb.pulse_pattern ..)]

theorem fee_ghost_aux (u : ℕ → ℕ → MatU G) (hp : ∀ m i a, p m i a = u m i)
    {c : ℝ} (hc : ∀ m i, (u m i).charge ≤ c) :
    x.fee t p ≤ S.μ * √c := by
  have hu : ∃ a, ∀ m i, (u m i).Bound a :=
    p.bound.imp fun _ h m i => hp m i (Classical.ofNonempty) ▸ h m i _
  obtain ⟨y,py,hy⟩ := ghost_pattern (S:=S) t hu hc
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg S.μ_pos.le (Real.sqrt_nonneg c)),
    fee_of_pattern x t p (y:=x.space ⊗ₛ y), Space.edist_ten_left]
  · exact hy
  · apply ((PatternAct.id _).ten py).reframe (.refl _) (by rfl)
    intro m i
    rw [funext (hp m i), MatU.block_const]
    simp

theorem fee_scalar_aux (s : ℝ) (u : ℕ → ℕ → X → ℂˣ)
    (hp : ∀ m i a, p m i a = MatU.scalar G (u m i a)) :
    x.fee t p = x.fee s p := by
  have h m : ∃ a, ∀ i, (MatU.diag (u m i)).Bound a := by
    refine p.bound.imp fun a b i => (MatU.bound_diag ..).mpr fun y => ?_
    have hs := hp m i y ▸ b m i y
    exact (MatU.bound_diag (fun _ : G => u m i y) a).mp hs Classical.ofNonempty
  let g m : Gate S.e (S.fullReg X) (S.fullReg X) :=
    .fromPattern (.refl _) _ (h m)
  have pg := PatternAct.ofGate g (fun m => Gate.hasPattern (.refl _) _ (h m)) x.space
  have e (v : ℝ) : ENNReal.ofReal (x.fee v p) = edist x.space (x.space.act g) := by
    rw [fee_of_pattern x v p (y:=x.space.act g ⊗ₛ (S.ghost G v).val), Space.edist_ten_right]
    apply (pg.ten (.id _)).reframe (.refl _) (by rfl)
    intro m i
    rw [funext (hp m i), MatU.block_scalar, MatU.diag_kron_one]
    simp
  rw [← ENNReal.ofReal_eq_ofReal_iff (show 0 ≤ x.fee t p from dist_nonneg)
    (show 0 ≤ x.fee s p from dist_nonneg), e, e]

end Sky
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
