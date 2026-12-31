module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.EchoChamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Kinematics for a ping

General echo helpers, commuting passive modes, and width tests for
envelopes. Used in ADS demit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J Geo Geo.Meridian Filter

open Clip Geo.Echo

/-- Microphone: local echo data at an observation region. -/
structure Mic {B : Type} (R : Road) (E : Move B) where
  m : Ping
  p : Stool
  ζ : ℝ
  H : ℝ
  leg : K4 → K4 → Prop
  spec : m.Spec R.c.b.pocketChart p ζ H leg E

namespace Mic

open Road

variable {B : Type} {R : Road} {E : Move B} (M : Mic R E)
variable {F : Song} {u : K4} {θ : K} {a : KV 3} {b : K → KV 3 → B}

def tape (F : Song) (θ : K) (a : KV 3) (u : K4) (k : K) :=
  M.m.weight u k * F (R.point θ a (M.m.child u k))

omit [Request] [Design] [Forecast] in
theorem slice (l : Lifts F) (θ a) : Lifts fun Y => F (θ, a, Y) :=
  ((LiftsOn.const θ).pair ((LiftsOn.const a).pair .id)).post l

theorem signal (l : Lifts F) (hu : u ∈ M.p.rows) (b θ a) :
    xfer E b F (R.point θ a u) = ∫ᶻ k, M.tape F θ a u k :=
  M.spec.eq _ (slice l θ a) hu

theorem source (l : Lifts F) (hu : u ∈ M.p.rows)
    (h : xfer E b F (R.point θ a u) ≠ 0) :
    ∃ k, M.m.weight u k ≠ 0 ∧ F (R.point θ a (M.m.child u k)) ≠ 0 :=
  M.spec.exists_child (b := b θ a) hu (slice l θ a) h

abbrev rot (R : Road) (θ : K) (q : K × K) := θ + R.key.period * q.2
abbrev skyrot (a : KV 3) (q : K × K) := a + Pi.single (1 : Fin 3) (2 * K.pi * q.1)

section
variable {A X : Type} [Reps A X] {s : Set A} {q : A → K × K}

theorem lift_rot {θ : A → K} (h : LiftsOn θ s) (l : LiftsOn q s) (R : Road) :
    LiftsOn (fun x => rot R (θ x) (q x)) s :=
  h.add ((LiftsOn.const _).mul l.snd)

omit [Request] [Design] [Forecast] in
theorem lift_skyrot {a : A → KV 3} (h : LiftsOn a s) (l : LiftsOn q s) :
    LiftsOn (fun x => skyrot (a x) (q x)) s := by
  refine h.add (.pi fun i => ?_)
  simp only [Pi.single_apply]
  split
  · exact (LiftsOn.const _).mul l.fst
  · exact .const _

theorem tape_lifts (l : Lifts F) (hu : u ∈ M.p.rows)
    {θ : A → K} {a : A → KV 3} {k : A → K}
    (t : LiftsOn θ s) (v : LiftsOn a s) (h : LiftsOn k s) :
    LiftsOn (fun x => M.tape F (θ x) (a x) u (k x)) s := by
  by_cases w : M.m.Awake M.p
  · have g := (LiftsOn.const u).pair h
    exact (M.spec.weight_lifts.comp g (fun _ _ => ⟨hu, trivial⟩)).mul
      ((t.pair (v.pair ((M.spec.pos_lifts w).comp g (fun _ _ => ⟨hu, trivial⟩)))).post l)
  · refine (LiftsOn.const 0).congr fun _ _ => ?_
    rw [tape, Ping.weight_eq_zero w hu, zero_mul]

end

theorem lift_mode [FourierTheory] (l : Lifts F) (R : Road) (Γ) :
    Lifts (R.mode F Γ) :=
  liftsOn_fourierCoeffZ (f := fun z q => F (R.scroll z q))
    (((lift_rot LiftsOn.id.fst.fst LiftsOn.id.snd R).pair
      ((lift_skyrot LiftsOn.id.fst.snd.fst LiftsOn.id.snd).pair LiftsOn.id.fst.snd.snd)).post l)
    (.const Γ)

theorem periodic (l : Lifts F) (hu : u ∈ M.p.rows)
    (h : ∀ k, M.m.weight u k ≠ 0 → ∀ θ a q, CartInt q →
      F (R.scroll (R.point θ a (M.m.child u k)) q) = F (R.point θ a (M.m.child u k))) :
    ∀ θ a q, CartInt q → xfer E b F (R.scroll (R.point θ a u) q) =
      xfer E b F (R.point θ a u) :=
  fun θ a q hq => M.spec.congr _ _ hu (slice l (rot R θ q) (skyrot a q)) (slice l θ a)
    fun k hk => h k hk θ a q hq

variable [IntegrationTheory]

theorem compact (hu : u ∈ M.p.rows) : HasCompactSupportZ (M.m.weight u) :=
  BoundSupportZ.hasCompactSupport ⟨_, fun _ hk => (M.spec.exact_price hu hk).price⟩

theorem integrable (l : Lifts F) (hu : u ∈ M.p.rows) (θ a) :
    IntegrableZ (M.tape F θ a u) volumeZ :=
  (M.spec.integrand_lifts hu (slice l θ a)).integrable_volumeZ
    (M.spec.integrand_boundSupport hu _)

theorem passive {g : K → K4 → KC} (l : ∀ t ∈ delta, Lifts (g t)) (hu : u ∈ M.p.rows)
    (h : ∀ k, M.m.weight u k ≠ 0 →
      Arc (fun t => g t (R.c.b.pocketChart (M.m.child u k)))) (b : K → B) :
    Arc (fun t => E (b t) (g t) (R.c.b.pocketChart u)) := by
  have i t (ht : t ∈ delta) :
      IntegrableZ (M.m.integrand R.c.b.pocketChart (g t) u) volumeZ :=
    (M.spec.integrand_lifts hu (l t ht)).integrable_volumeZ
      (M.spec.integrand_boundSupport hu _)
  refine (arc_integralZ ?_ i).congr fun _ ht => (M.spec.eq _ (l _ ht) hu).symm
  intro k _
  unfold Ping.integrand
  by_cases hk : M.m.weight u k = 0
  · simp only [hk, zero_mul]; exact .const _
  · exact (Arc.const _).mul (h k hk)

variable [GenericTheory]

theorem wheel_lifts (l : Lifts F) (hu : u ∈ M.p.rows) (b θ a) :
    Lifts fun q => xfer E b F (R.scroll (R.point θ a u) q) := by
  obtain ⟨_, c, s, h⟩ := M.compact hu
  have e : Lifts (fun q => ∫ᶻ k, M.tape F (rot R θ q) (skyrot a q) u k) :=
    LiftsOn.integralZ
      (M.tape_lifts l hu (lift_rot (.const θ) LiftsOn.id.fst _)
        (lift_skyrot (.const a) LiftsOn.id.fst) LiftsOn.id.snd)
      ⟨_, c, s, fun _ _ k _ hk => h k trivial (left_ne_zero_of_mul hk)⟩
  exact e.congr fun _ _ => (M.signal l hu b _ _).symm

/-- Projection commutes with transfer by Fubini (despite spectator choices,
by ping uniformity). -/
theorem mode_signal (l : Lifts F) (hu : u ∈ M.p.rows) (b θ a Γ) :
    R.mode (xfer E b F) Γ (R.point θ a u) = ∫ᶻ k, M.tape (R.mode F Γ) θ a u k := by
  trans ∫ᶻ q, ∫ᶻ k, waveZ (-Γ) q * M.tape F (rot R θ q) (skyrot a q) u k ∂volumeZ ∂unitZ
  · rw [mode, fourierCoeffZ_apply]
    refine integralZ_congr fun q _ => ?_
    rw [integralZ_const_mul_c, ← M.signal l hu b]
    rfl
  rw [integralZ_swap]
  · refine integralZ_congr fun k _ => ?_
    unfold tape
    rw [mode, fourierCoeffZ_apply, ← integralZ_const_mul_c]
    exact integralZ_congr fun _ _ => mul_left_comm ..
  · refine LiftsOn.mul ?_ (M.tape_lifts l hu (lift_rot (.const θ) LiftsOn.id.fst _)
      (lift_skyrot (.const a) LiftsOn.id.fst) LiftsOn.id.snd)
    simp only [waveZ, pairZ_prod, pairZ_k]
    exact (((LiftsOn.const _).mul LiftsOn.id.fst.fst).add
      ((LiftsOn.const _).mul LiftsOn.id.fst.snd)).wave
  · obtain ⟨_, c, s, h⟩ := M.compact hu
    exact ⟨_, unitZ.compact_set.prod c, Set.prod_mono (Set.Subset.refl _) s,
      fun _ hz hk => ⟨hz.1, h _ trivial (left_ne_zero_of_mul (right_ne_zero_of_mul hk))⟩⟩

theorem mode_source (l : Lifts F) (hu : u ∈ M.p.rows) {Γ}
    (h : R.mode (xfer E b F) Γ (R.point θ a u) ≠ 0) :
    ∃ k, M.m.weight u k ≠ 0 ∧ R.mode F Γ (R.point θ a (M.m.child u k)) ≠ 0 := by
  rw [M.mode_signal l hu] at h
  by_contra! e
  refine h ((integralZ_congr (g := fun _ => 0) fun k _ => ?_).trans (integralZ_zero _))
  exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr (e k))

theorem mode_xfer [FourierTheory] (l : Lifts F) (hu : u ∈ M.p.rows) (b θ a Γ) :
    R.mode (xfer E b F) Γ (R.point θ a u) =
      xfer E b (R.mode F Γ) (R.point θ a u) := by
  rw [M.mode_signal l hu, M.signal (lift_mode l R Γ) hu]

theorem exists_mode [FourierTheory] (l : Lifts F) (hu : u ∈ M.p.rows)
    (per : ∀ θ a q, CartInt q → xfer E b F (R.scroll (R.point θ a u) q) =
      xfer E b F (R.point θ a u))
    (h : xfer E b F (R.point θ a u) ≠ 0) :
    ∃ Γ, CartInt Γ ∧ R.mode (xfer E b F) Γ (R.point θ a u) ≠ 0 := by
  have e q z : R.scroll (R.point θ a u) (q+z) =
      R.scroll (R.point (rot R θ q) (skyrot a q) u) z := by
    simp [scroll, point, rot, skyrot, add_assoc, mul_add, Pi.single_add]
  by_contra! bad
  have z := fourierCoeffZ_inj (M.wheel_lifts l hu b θ a)
    (fun q z hz => by rw [e]; exact per _ _ _ hz)
    (.const 0) (fun _ _ _ => rfl)
    (fun Γ hg => (bad Γ hg).trans (fourierCoeffZ_zero Γ).symm)
  have e0 : R.scroll (R.point θ a u) 0 = R.point θ a u := by simp [scroll]
  exact h (by simpa only [e0] using congrFun z 0)

end Mic

open Road
variable {B : Type} {R : Road} {E : Move B} {F : Song} {n : ℕ} {u : K4}

def Seen (R : Road) (F : Song) (u : K4) := ∃ θ a, F (R.point θ a u) ≠ 0

theorem seen_mode {θ a Γ} (h : R.mode F Γ (R.point θ a u) ≠ 0) : Seen R F u := by
  by_contra bad
  unfold Seen at bad
  push Not at bad
  refine h ?_
  unfold mode
  have e : (fun q => F (R.scroll (R.point θ a u) q)) = fun _ => 0 :=
    funext fun _ => bad ..
  rw [e]
  exact fourierCoeffZ_zero _

def leap (R : Road) (ℓ : R.r.Label) (u u' : K4) :=
  R.phase ℓ 0 u' - R.phase ℓ 0 u

theorem leap_eq (ℓ : R.r.Label) (a u u') :
    leap R ℓ u u' = R.phase ℓ a u' - R.phase ℓ a u := by
  rw [← zero_add a, phase_shift, phase_shift, add_sub_add_right_eq_sub]; rfl

namespace Mic
variable (M : Mic R E)

/-- Integrand for a stripped envelope. -/
def article (F : Song) (ℓ : R.r.Label) (θ : K) (z : KV 3 × K4) (k : K) :=
  KC.phase (-R.phase ℓ z.1 z.2) * M.tape (R.proj F ℓ) θ z.1 z.2 k

theorem article_eq (F : Song) (ℓ : R.r.Label) (θ z k) :
    M.article F ℓ θ z k =
      M.m.weight z.2 k *
      (KC.phase (leap R ℓ z.2 (M.m.child z.2 k)) * R.env F ℓ θ (z.1, M.m.child z.2 k)) := by
  unfold article tape env
  rw [mul_left_comm, ← mul_assoc (KC.phase (leap ..)), ← KC.phase_add, leap_eq ℓ z.1]
  rw [sub_eq_add_neg, add_right_comm (R.phase ..), add_neg_cancel, zero_add]

/-- Every child supporting F (at this observation location) is in the box. -/
def Receives (F : Song) (u : K4) :=
  ∀ k, M.m.weight u k ≠ 0 → Seen R F (M.m.child u k) → M.m.child u k ∈ R.c.box

variable (l : Lifts F) (w : R.Sings n F) (hu : u ∈ M.p.rows) (r : M.Receives F u)

include l w hu r in
theorem period (b θ a q) (hq : CartInt q) :
    xfer E b F (R.scroll (R.point θ a u) q) = xfer E b F (R.point θ a u) := by
  refine M.periodic l hu (fun k hk => ?_) θ a q hq
  by_cases h : Seen R F (M.m.child u k)
  · exact w.period (r k hk h)
  · unfold Seen at h
    push Not at h
    exact fun _ _ _ _ => (h ..).trans (h ..).symm

variable [IntegrationTheory]

include l

theorem integrable_article [FourierTheory] (ℓ θ) {z} (hz : z.2 ∈ M.p.rows) :
    IntegrableZ (M.article F ℓ θ z) volumeZ :=
  ((LiftsOn.const _).mul (M.integrable (lift_mode l _ _) hz θ z.1).lifts).integrable_volumeZ
    ⟨_, fun _ h => (M.spec.exact_price hz (left_ne_zero_of_mul (right_ne_zero_of_mul h))).price⟩

variable [GenericTheory]

theorem env_signal (b ℓ θ) {z} (hz : z.2 ∈ M.p.rows) :
    R.env (xfer E b F) ℓ θ z = ∫ᶻ k, M.article F ℓ θ z k := by
  rw [env, Road.proj, M.mode_signal l hz]
  exact (integralZ_const_mul_c ..).symm

include w hu r in
theorem deck (b) {ℓ t} (h : R.pay.Allowed R.c.wall ℓ) (ht : R.Deck t) (θ a) :
    R.env (xfer E b F) ℓ θ (a+t,u) = R.env (xfer E b F) ℓ θ (a,u) := by
  rw [M.env_signal l _ _ _ hu, M.env_signal l _ _ _ hu]
  refine integralZ_congr fun k _ => ?_
  rw [M.article_eq, M.article_eq]
  dsimp only
  by_cases hk : M.m.weight u k = 0
  · simp [hk]
  by_cases hs : Seen R F (M.m.child u k)
  · rw [w.deck h (r k hk hs) ht]
  · have e x : R.proj F ℓ (R.point θ x (M.m.child u k)) = 0 :=
      not_ne_iff.mp (fun n => hs (seen_mode n))
    simp [env, e]

end Mic

variable {b : K → KV 3 → B}

namespace Mic
variable [IntegrationTheory] [GenericTheory]
variable (M : Mic R E)

theorem decode (l : Lifts F) (w : R.Sings n F)
    (hu : u ∈ M.p.rows) (r : M.Receives F u) {θ a Γ} (i : CartInt Γ)
    (h : R.mode (xfer E b F) Γ (R.point θ a u) ≠ 0) :
    ∃ ℓ, R.pay.Allowed n ℓ ∧ R.pairFreq ℓ = Γ := by
  obtain ⟨k, hk, e⟩ := M.mode_source l hu h
  obtain ⟨ℓ, hl, g⟩ := w.spectrum (r k hk (seen_mode e)) i e
  exact ⟨ℓ, hl.toAllowed, g⟩

theorem source_active (l : Lifts F) (w : R.Sings n F)
    (t : R.Keyed) (hn : n ≤ R.c.wall)
    (hu : u ∈ M.p.rows) (r : M.Receives F u) {θ a ℓ} (hl : R.pay.Allowed R.c.wall ℓ)
    (h : R.proj (xfer E b F) ℓ (R.point θ a u) ≠ 0) :
    ∃ k, M.m.weight u k ≠ 0 ∧ M.m.child u k ∈ R.c.box ∧
      R.Active n ℓ a (M.m.child u k) := by
  obtain ⟨k, hk, e⟩ := M.mode_source l hu h
  have hb := r k hk (seen_mode e)
  exact ⟨k, hk, hb, t.active w hn hl hb e⟩

/-- Sufficient local test: recover activity and envelope width through
the slab whenever a reserved mode is detected at the center. -/
structure Restores (n : ℕ) (b) (F : Song) (u : K4) : Prop where
  region : u ∈ M.p.rows
  receives : M.Receives F u
  test {θ a ℓ} : R.pay.Allowed R.c.wall ℓ →
    R.proj (xfer E b F) ℓ (R.point θ a u) ≠ 0 →
      R.Active n ℓ a u ∧
      Hol (R.env (xfer E b F) ℓ θ) ((R.width .regular u).slab a u)

theorem fresh [ArcTheory] [ElemTheory] (v : R.c.Valid)
    (l : Lifts F) (w : R.Sings n F) (hn : n ≤ R.c.wall)
    (h : ∀ u ∈ R.c.box, ∃ M : Mic R E, M.Restores n b F u) :
    R.Sings n (xfer E b F) where
  period hu := by
    obtain ⟨m, g⟩ := h _ hu
    exact m.period l w g.region g.receives b
  deck hl hu ht := by
    obtain ⟨m, g⟩ := h _ hu
    exact m.deck l w g.region g.receives b hl ht
  spectrum hu i ne := by
    obtain ⟨m, g⟩ := h _ hu
    obtain ⟨ℓ, hl, rfl⟩ := m.decode l w g.region g.receives i ne
    exact ⟨ℓ, (g.test (hl.mono hn) ne).1, rfl⟩
  hol {ℓ u} hl hu θ a := by
    by_cases hit : ∃ z ∈ (R.width .regular u).slab a u,
      R.proj (xfer E b F) ℓ (R.point θ z.1 z.2) ≠ 0
    · obtain ⟨z, hz, ne⟩ := hit
      obtain ⟨_, g⟩ := h _ (Road.slab_box v hu hz)
      rw [← Road.slab_eq v hz]
      exact (g.test hl ne).2
    · push Not at hit
      refine (Hol.const 0).congr fun z hz => ?_
      rw [env, hit z hz, mul_zero]

omit [IntegrationTheory] [GenericTheory] in
theorem article_hol (w : R.Sings n F) {ℓ a k}
    (hl : R.pay.Allowed R.c.wall ℓ)
    (rows : (R.width .regular u).cart u ⊆ M.p.rows) (hk : M.m.weight u k ≠ 0)
    (child : M.m.child u k ∈ R.c.box)
    (move : Set.MapsTo (M.m.child · k) ((R.width .regular u).cart u)
      ((R.width .regular (M.m.child u k)).cart (M.m.child u k)))
    (phase : Hol (fun v => KC.phase (leap R ℓ v (M.m.child v k)))
      ((R.width .regular u).cart u))
    (θ) :
    Hol (fun z => M.article F ℓ θ z k) ((R.width .regular u).slab a u) := by
  simp only [M.article_eq]
  have p := M.spec.child_hol (Ping.near (rows ApertWidth.cart_self) hk)
  refine Hol.mul ((M.spec.weight_hol k).comp (Hol.id.snd.pair (.const k))
      (fun _ h => ⟨rows h.2, mem_disc_self⟩)) ?_
  exact (phase.comp Hol.id.snd (fun _ h => h.2)).mul ((w.hol hl child θ a).comp
    (Hol.id.fst.pair (p.comp (Hol.id.snd.pair (.const k))
      (fun _ h => ⟨rows h.2, mem_disc_self⟩)))
    (fun _ h => ⟨h.1, move h.2⟩))

theorem hol_fixed [FourierTheory] (l : Lifts F)
    {θ a ℓ} (rows : (R.width .regular u).cart u ⊆ M.p.rows)
    (h : ∀ z ∈ (R.width .regular u).slab a u, ∀ k, M.m.weight z.2 k ≠ 0 →
      Hol (fun y => M.article F ℓ θ y k) ((R.width .regular u).slab a u)) :
    Hol (R.env (xfer E b F) ℓ θ) ((R.width .regular u).slab a u) := by
  refine (hol_integralZ ?_ (fun _ hz => M.integrable_article l ℓ θ (rows hz.2))).congr
    fun _ hz => (M.env_signal l b ℓ θ (rows hz.2)).symm
  intro k _
  by_cases hit : ∃ z ∈ (R.width .regular u).slab a u, M.m.weight z.2 k ≠ 0
  · obtain ⟨z, hz, hk⟩ := hit
    exact h z hz k hk
  · push Not at hit
    refine (Hol.const 0).congr fun z hz => ?_
    rw [M.article_eq, hit z hz, zero_mul]

end Mic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave
