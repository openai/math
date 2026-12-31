module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.EchoCusp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Listening to modes on a short chord

For the forward propagation test we push through early support.
Weight on a child at a non-slip gap and receipt of a nonempty label
would force cancellation by nonstationarity.

For the converse, the input need not sing. Instead use analytic
output along the ride; it is inconsistent with a singing result
if the ride through a point of nonempty spectrum runs at high speed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J Geo Geo.Meridian Filter

open scoped XPay
open Clip Geo.Echo

/-! ## No nonstationary holomorphic signal -/

section
omit [Request] [Design] [Forecast]
variable [ArcTheory] [ElemTheory]

variable {r : ℝ} {f : K → KC} {x : K}

private theorem improvement {p q : ℝ} {ξ : K} (a : Hol f (disc r x))
    (b : Hol (fun y => KC.phase (ξ*y) * f y) (disc r x))
    (e : ExactPrice q ξ) (h : ∀ y ∈ disc r x, Price p (f y)) :
    ∀ y ∈ disc r x, Price (p-r-q) (f y) := by
  intro y hy
  have d : HasDifZ (fun t => ξ*t) y 1 ξ := by
    simpa using ((HasDifZ.const ξ).mul (.id (x := y) (v := 1)))
  have u := a.price_difZ_disc h hy .one
  have v := b.price_difZ_disc (fun _ hz => (Price.phase _).mul (h _ hz)) hy .one
  rw [(d.phase.mul ((a.at_disc hy).hasDifZ 1)).difZ] at v
  zprice [e, u, v]

/-- Holomorphic but also holomorphic after demodulating at a frequency too large
for this width. Cauchy overcomes possible smallness of the value at the center. -/
theorem muffled (a : Hol f (disc r x)) (h : NonstationaryZ r f x) : f x = 0 := by
  obtain ⟨t, ht, ξ, bad, b⟩ := h
  obtain ⟨q, e⟩ := exists_exact (show ξ ≠ 0 by rintro rfl; exact bad .zero)
  obtain ⟨s, hs, sq⟩ := exists_between (show t < -q by
    linarith only [lt_of_not_ge (mt e.price_iff.mpr bad)])
  obtain ⟨p, hp⟩ := a.exists_price (ht.trans_lt hs)
  simp only [pairZ_k, ← neg_mul, smul_eq_mul] at b
  let d := -s-q
  have gd : 0 < d := by dsimp [d]; linarith only [sq]
  have m (n : ℕ) : ∀ y ∈ disc s x, Price (p+n*d) (f y) := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using
        (show ∀ y ∈ disc s x, Price p (f y) from fun _ hy => hp _ (High.price hy))
    | succ n ih =>
      rw [show p+(n+1 : ℕ)*d = p+n*d-s-q by push_cast; dsimp [d]; ring]
      exact improvement (a.mono (disc_anti (ht.trans hs.le))) (b.mono (disc_anti hs.le))
        e.neg ih
  refine zero_of_price fun v => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((v-p)/d)
  exact (m n x mem_disc_self).mono (sub_le_iff_le_add'.mp ((div_lt_iff₀ gd).mp hn).le)

end

namespace Receiver
variable {f : Gateway} {s : Slip} {B : Type} {E : Move B}
variable (L : Receiver f s E) (g : f.Usable) (S : Step f.c s)
variable {u : K4} {h : K}

variable {n : ℕ} {ℓ : f.register.Label} {a : KV 3} {F : Road.Song}
variable {θ : K} {b : K → KV 3 → B}

include S in
theorem edge_gap (low : L.H < f.ear ℓ) : L.H + ζL s ≤ edge f ℓ :=
  add_le_add low.le ((ζL_lt_span s).le.trans (by rw [S.span]; xpay f.c.y.pos []))

variable [ArcTheory]
include g S

theorem stripped (w : f.road.Sings n F) (c : L.Cusp n ℓ a u h) (θ) :
    Hol (fun x => KC.phase (-L.bend ℓ a u x) *
      f.road.proj F ℓ (f.road.point θ a (L.m.child u x)))
      (disc (edge f ℓ) h) :=
  ((w.hol (c.zone.active.toAllowed.mono c.zone.cost) c.zone.box θ a).comp
    ((Hol.const a).pair (c.child_hol S)) (fun _ hx => ⟨mem_disc_self, c.maps g S hx⟩)).mono
    (disc_anti (broad_edge ..))

variable [ElemTheory] [MeridianTheory] [OscTheory]

theorem kill_tape (w : f.road.Sings n F) (c : L.Cusp n ℓ a u h)
    (low : L.H < f.ear ℓ) (θ) :
    NonstationaryZ (edge f ℓ) (L.mic.tape (f.road.proj F ℓ) θ a u) h :=
  c.kill g S ((((L.info.weight_hol h).comp ((Hol.const u).pair .id)
    (fun _ hx => ⟨c.row, disc_anti (L.edge_gap S low) hx⟩)).mul
    (L.stripped g S w c θ)).congr (fun _ _ => mul_left_comm ..))

variable [IntegrationTheory] [FourierTheory] [GenericTheory]
variable (hn : n ≤ f.c.wall) (r : u ∈ L.p.rows) (l : Lifts F)

include hn r l in
theorem audible (w : f.road.Sings n F) (recp : L.mic.Receives F u)
    (hne : ℓ ≠ 0) (hl : f.road.pay.Allowed f.c.wall ℓ)
    (hit : f.road.proj (xfer E b F) ℓ (f.road.point θ a u) ≠ 0) :
    f.ear ℓ ≤ L.H := by
  by_contra! low
  rw [Road.proj, L.mic.mode_signal l r] at hit
  refine hit (volumeZ_eq_zero_of_nonstationary
    (L.mic.integrable (Mic.lift_mode l _ _) r _ _).lifts
    ⟨_, fun _ hw => (L.info.exact_price r (left_ne_zero_of_mul hw)).price⟩ (fun x hw => ?_))
  obtain ⟨k, m⟩ := mul_ne_zero_iff.mp hw
  have bx := recp x k (seen_mode m)
  exact ⟨_, L.kill_tape g S w ⟨Ping.awake r k, r, (L.info.exact_price r k).price.mono
    L.info.le_gap, ⟨bx, g.won.keyed.active w hn hl bx m, hne, hn⟩⟩ low θ⟩

variable [FlowTheory]

include r l

theorem armored (w : f.road.Sings n (xfer E b F))
    (z : Zone f n ℓ a u)
    (hit : f.road.proj (xfer E b F) ℓ (f.road.point θ a u) ≠ 0) :
    f.ear ℓ ≤ L.H := by
  by_contra! low
  obtain ⟨_, k, -⟩ := L.mic.mode_source l r hit
  have awake : L.On := Ping.awake r k
  have start := (L.info.ride awake).start r
  have c := L.zero_cusp awake r z
  have osc := c.kill g S (L.stripped g S w c θ)
  apply hit
  rw [← start]
  refine muffled ?_ osc
  have t : 0.001 * f.c.ω ≤ edge f ℓ :=
    le_trans (by rw [broad]; xpay f.c.y.pos []) (broad_edge f ℓ)
  have lf : Lifts (f.road.proj F ℓ) := Mic.lift_mode l _ _
  refine ((L.rides awake).output (b θ a) r (Mic.slice lf θ a) (L.edge_gap S low)
    ((L.s_fee S).le.trans t)
    (((L.r_fee S).le.trans t).trans (le_add_of_nonneg_right (span_pos _).le))).congr ?_
  intro x hx
  have e := c.maps g S (disc_anti (broad_edge ..) hx)
  rw [start] at e
  exact (L.mic.mode_xfer l (L.rows g S r e) b θ a _).symm

end Receiver

namespace Receiver
variable {f : Gateway} {s : Slip} {B : Type} {E : Move B}
variable (L : Receiver f s E) (g : f.Usable) (S : Step f.c s)
variable {u : K4} {h : K}

variable {n : ℕ} {ℓ : f.register.Label} {a : KV 3}
variable (hn : n ≤ f.c.wall) (r : u ∈ L.p.rows)
include r

theorem tiny (hi : f.ear ℓ ≤ L.H) (k : L.m.weight u h ≠ 0) :
    Price (0.9 * f.c.ω) (L.m.child u h - u) :=
  (L.movesH r k).mono (le_trans (by xpay f.c.y.pos []) ((f.ear_lo ℓ).trans hi))

variable [ArcTheory] [ElemTheory]
include g

theorem back (hi : f.ear ℓ ≤ L.H) (k : L.m.weight u h ≠ 0)
    (z : Zone f n ℓ a (L.m.child u h)) :
    Zone f n ℓ a u :=
  z.move g (z.cart g ((L.tiny r hi k).sub_symm.high (by xpay f.c.y.pos [])))

include S

theorem forward (hi : f.ear ℓ ≤ L.H) (k : L.m.weight u h ≠ 0)
    (z : Zone f n ℓ a u) :
    Zone f n ℓ a (L.m.child u h) ∧ Jump f.c s u (L.m.child u h) :=
  ⟨z.move g (z.cart g ((L.tiny r hi k).high (by xpay f.c.y.pos []))),
    .inl ⟨L.tiny r hi k, (L.gap S z.box r k).1.le⟩⟩

variable [MeridianTheory] [OscTheory] [IntegrationTheory] [FourierTheory] [GenericTheory]
variable {F : Road.Song} {θ : K} {b : K → KV 3 → B} (l : Lifts F)
include hn l

theorem armor [FlowTheory] (w : f.road.Sings n (xfer E b F)) (hu : u ∈ f.c.box)
    (hne : ℓ ≠ 0) (hl : f.road.pay.Allowed f.c.wall ℓ)
    (hit : f.road.proj (xfer E b F) ℓ (f.road.point θ a u) ≠ 0) :
    ∃ v ∈ f.c.box, Jump f.c s u v ∧ f.road.proj F ℓ (f.road.point θ a v) ≠ 0 := by
  have z : Zone f n ℓ a u := ⟨hu, g.won.keyed.active w hn hl hu hit, hne, hn⟩
  have hi := L.armored g S r l w z hit
  obtain ⟨_, k, m⟩ := L.mic.mode_source l r hit
  have j := L.forward g S r hi k z
  exact ⟨_, j.1.box, j.2, m⟩

variable (w : f.road.Sings n F)
include w

theorem locate (recp : L.mic.Receives F u)
    (hne : ℓ ≠ 0) (hl : f.road.pay.Allowed f.c.wall ℓ)
    (hit : f.road.proj (xfer E b F) ℓ (f.road.point θ a u) ≠ 0) :
    f.ear ℓ ≤ L.H ∧ Zone f n ℓ a u := by
  have hi := L.audible g S hn r l w recp hne hl hit
  obtain ⟨_, k, bx, m⟩ := L.mic.source_active l w g.won.keyed hn r recp hl hit
  exact ⟨hi, L.back g r hi k ⟨bx, m, hne, hn⟩⟩

theorem restores [FlowTheory] (e : Early f.c s F) (hu : u ∈ f.c.box) (b) :
    L.mic.Restores n b F u := by
  have recp := L.receives g S e hu r
  refine ⟨r, recp, ?_⟩
  intro θ a ℓ hl hit
  by_cases h : ℓ = 0
  · subst ℓ
    obtain ⟨_, k, m⟩ := L.mic.mode_source l r hit
    exact ⟨Road.LiveAt.zero,
      L.empty_hol g S hu r (L.reaches S e hu r k (seen_mode m)) l w hl b θ a⟩
  obtain ⟨hi, z⟩ := L.locate g S hn r l w recp h hl hit
  refine ⟨z.active, L.mic.trace g hn l w hu z.active (L.rows g S r) ?_ b θ⟩
  intro _ _ bx act rows _ k
  exact L.trace g S ⟨bx, act, h, hn⟩ (Ping.awake (rows ApertWidth.cart_self) k)
    (rows ApertWidth.cart_self)
    ((L.info.exact_price (rows ApertWidth.cart_self) k).price.mono hi)

omit g S hn w [ArcTheory] [ElemTheory] [MeridianTheory] [OscTheory] [FourierTheory] in
theorem tight (d : Sheath f s F) (b θ a) :
    f.road.proj (xfer E b F) 0 (f.road.point θ a u) = 0 := by
  by_contra hit
  obtain ⟨_, k, m⟩ := L.mic.mode_source l r hit
  obtain ⟨_, _, ne⟩ := seen_mode m
  exact m (d.tight (d.inside (L.info.legal r k).1 ne).1 ..)

theorem hard (d : Sheath f s F) (hit : xfer E b F (f.road.point θ a u) ≠ 0) :
    (u ∈ f.c.box ∧ f.c.d.Ap f.c.b 505 (u 3)) ∧
      ∃ v ∈ f.c.box, Price (0.9 * f.c.ω) (v - u) ∧ F (f.road.point θ a v) ≠ 0 := by
  have recp : L.mic.Receives F u := fun _ k ⟨_, _, ne⟩ =>
    (d.inside (L.info.legal r k).1 ne).1
  obtain ⟨Γ, i, m⟩ := L.mic.exists_mode l r (L.mic.period l w r recp b) hit
  obtain ⟨ℓ, hl, rfl⟩ := L.mic.decode l w r recp i m
  have h : ℓ ≠ 0 := by rintro rfl; exact m (L.tight r l d b θ a)
  obtain ⟨hi, z⟩ := L.locate g S hn r l w recp h (hl.mono hn) m
  obtain ⟨_, k, ne⟩ := L.mic.source l r hit
  obtain ⟨bx, ap⟩ := d.inside (L.info.legal r k).1 ne
  have t := L.tiny r hi k
  exact ⟨⟨z.box, ap.perturb f.c.Δ_pos.le f.c.Δ_exact.low
    ((t.sub_symm.apply 3).high (by xpay f.c.y.pos []))⟩, _, bx, t, ne⟩

end Receiver

variable [ArcTheory] [ElemTheory] [MeridianTheory] [OscTheory] [FlowTheory]
variable [IntegrationTheory] [FourierTheory] [GenericTheory]

theorem hears_L {f : Gateway} {s : Slip} {B : Type} {E : Move B}
    (g : f.Usable) (S : Step f.c s) (good : LGood f.c.b s E) :
    HearsEcho f s E where
  passive l h X b := by
    obtain ⟨_, hu, rfl⟩ := X
    obtain ⟨L, r⟩ := Receiver.choose (f := f) good hu
    exact L.mic.passive l r (fun _ k => h _ ⟨_, (L.info.legal r k).1, rfl⟩) b
  early l e b u θ a hu h := by
    obtain ⟨L, r⟩ := Receiver.choose (f := f) good hu
    obtain ⟨_, k, ne⟩ := L.mic.source (b := b) l r h
    exact L.early S e r k ⟨_, _, ne⟩
  fresh hn l w e b := by
    refine Mic.fresh g.valid l w hn (fun v hv => ?_)
    obtain ⟨L, r⟩ := Receiver.choose (f := f) good (S.box_range hv)
    exact ⟨_, L.restores g S hn r l w e hv b⟩
  armor hn l w _ _ _ _ h hl hu hit := by
    obtain ⟨L, r⟩ := Receiver.choose (f := f) good (S.box_range hu)
    exact L.armor g S hn r l w hu h hl hit
  sheath hn l w d b := by
    constructor
    · intro _ hu
      obtain ⟨L, r⟩ := Receiver.choose (f := f) good (S.box_range hu)
      exact L.tight r l d b
    · intro _ _ _ hu hit
      obtain ⟨L, r⟩ := Receiver.choose (f := f) good hu
      exact (L.hard g S hn r l w d hit).1
  tight_step hn l w d _ _ _ _ hu hit := by
    obtain ⟨L, r⟩ := Receiver.choose (f := f) good hu
    exact (L.hard g S hn r l w d hit).2

theorem provide_seance : Seance where
  echo g S d := d.elim (hears_L g S) (fun h => hears_A g S h)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Wave.provide_seance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave
