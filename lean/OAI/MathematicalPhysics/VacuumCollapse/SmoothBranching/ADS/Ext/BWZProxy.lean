module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.Prism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KBrokerCore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Raw

/-!
# Controlling leakage for a leading pair

The single-degree support argument has a caveat at the joint degree.
Even to compute optics right after the fast axes, we have to use
the actual vacuum solution, in particular slow waves. Thus support
may leak if solving along the slower axes can move the wave outside
the desired support.

We prove that such leakage is tiny if the lower-order waves carrying
a specified tag are tiny. This is the estimate needed when the leading
vacuum responses have been made very small (ADS breact). By turning
off vacuum solving on the slow axes and feeding slow waves in as seeds,
we can apply the global price theory to compare with an exact-support
solution. In particular we don't need a width to separate the desired
support from the point being measured.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-! ## Disable vacuum solving along selected axes -/

section
open ZoomCalc Set
namespace Score

variable [Zoom] {t : Tune} {σ β ρ i : Type}

def Pilot.disable (p : Pilot i) : Pilot i :=
  { p with ops := ⟨fun _ => 0, fun _ => 0⟩ }

theorem Pilot.OK.disable [Finite i] {p : Pilot i} {Λ w gain} (h : p.OK Λ w gain) :
    p.disable.OK Λ w gain where
  contracts := { h.contracts with
    linear := { h.contracts.linear with
      C_sub := fun _ _ => (sub_self _).symm
      T_sub := fun _ _ => (sub_self _).symm }
    T := fun _ _ => h.contracts.of_pay Price.zero
    contract := fun _ _ _ => h.contracts.sub
      (h.contracts.of_pay Price.zero) (h.contracts.of_pay Price.zero) }
  scaled := { h.scaled with
    C_smul := fun _ _ => (smul_zero _).symm
    T_smul := fun _ _ => (smul_zero _).symm }
  __ := h

namespace Line
variable {a : t.Note}

def disable (l : Line σ β ρ a) (H : Hall σ β ρ) (G : Gr t σ β ρ) : Line σ β ρ a where
  pilot b θ := (l.pilot b θ).disable
  accepts := l.accepts
  takes m := (∀ b, m b 0 = 0) ∧ ∀ n ∈ H.D, l.YOK G n (fun b => m b n)

theorem disable_yok {l : Line σ β ρ a} {H G n y} :
    (l.disable H G).YOK G n y ↔ l.YOK G n y :=
  ⟨fun h => ⟨h.1,h.2,h.3⟩, fun h => ⟨h.1,h.2,h.3⟩⟩

namespace Fit

variable {l : Line σ β ρ a} {H : Hall σ β ρ} {G J : Gr t σ β ρ}
  (h : l.Fit H G J) (v : Logic.Master H.D G.sliced H.w)
include h v

theorem zero {n} (hn : n ∈ H.D) : l.YOK G n 0 where
  ok := v.ok_zero hn
  only _ := .zero
  sane b θ := (h.ok b θ).contracts.linear.zeroY

theorem disable : (l.disable H G).Fit H G J where
  stable b _ _ he := congrArg Pilot.disable (h.stable b _ _ he)
  ok b θ := (h.ok b θ).disable
  linear := h.linear
  closure := {
    sane := h.closure.sane
    T := fun hn _ _ => disable_yok.mpr (h.zero v hn)
    C := fun hn _ => disable_yok.mpr (h.zero v hn)
    lim := fun hn hv => h.closure.lim hn (fun k => disable_yok.mp (hv k))
    seed_zero := fun e => e.1
    seed := fun e n hn => disable_yok.mpr (e.2 n hn) }
  safe hg ha b θ := ⟨(h.safe hg ha b θ).1, (h.safe hg ha b θ).2⟩
  optical := h.optical

end Fit
end Line
end Score

namespace WZ.VM.Session
open Score Logic
open scoped Classical

variable [Zoom] {t : Tune} {σ β ρ : Type}
variable (s : Session t σ β ρ) (u : Set t.Note)

/-- Keep the axes in `u` enabled. -/
def proxyLines : Lines t σ β ρ := fun a =>
  if a ∈ u then s.L a else (s.L a).disable s.H (s.G (Iio a.packet))

variable [Finite σ] (cut : Set (MI σ))

def relay (a : t.Note) (b : Cases β ρ) : Meter σ t.key :=
  ⟨fun m => if m ∈ cut then 0 else s.threads none b a m⟩

/-- Replay with vacuum solving disabled outside of `u`,
feeding in the corresponding waves as seeds except in degrees
where we cut the wave to zero. -/
def proxy : Session t σ β ρ where
  H := s.H
  L := s.proxyLines u
  G := s.G
  k b := {
    bed := (s.k b).bed
    seed a := if a ∈ u then (s.k b).seed a else s.relay cut a b }
  b := s.b

variable {u} {a : t.Note}

theorem proxy_L (ha : a ∈ u) :
    (s.proxy u cut).L a = s.L a := ite_eq_left ha

theorem proxy_L_not (ha : a ∉ u) :
    (s.proxy u cut).L a = (s.L a).disable s.H (s.G (Iio a.packet)) := ite_eq_right ha

theorem proxy_k (ha : a ∈ u) (b) :
    (s.proxy u cut).k.seed b a = s.k.seed b a := ite_eq_left ha

theorem proxy_k_not (ha : a ∉ u) (b) :
    (s.proxy u cut).k.seed b a = s.relay cut a b := ite_eq_right ha

theorem proxy_pilot (ha : a ∈ u) :
    (s.proxy u cut).pilot a = s.pilot a := by
  rw [pilot, s.proxy_L _ ha]; rfl

theorem proxy_pilot_not (ha : a ∉ u) (θ) :
    (s.proxy u cut).pilot a θ = (s.pilot a θ).disable := by
  rw [pilot, s.proxy_L_not _ ha]; rfl

theorem proxy_seed (ha : a ∈ u) :
    (s.proxy u cut).ink.seed a = s.ink.seed a := s.proxy_k cut ha s.b

theorem proxy_seed_not (ha : a ∉ u) (m) :
    (s.proxy u cut).ink.seed a m =
      if m ∈ cut then 0 else s.y none a m :=
  congrArg (fun z : Meter σ t.key => z m) (s.proxy_k_not cut ha s.b)

theorem proxy_ops (ha : a ∈ u) :
    ((s.proxy u cut).score.loom.ops a) = (s.score.loom.ops a) := by
  change ((s.proxy _ _).L a).ops s.b = _
  rw [s.proxy_L _ ha]; rfl

theorem proxy_ops_not (ha : a ∉ u) :
    ((s.proxy u cut).score.loom.ops a) = ⟨fun _ => 0, fun _ => 0⟩ := by
  change ((s.proxy _ _).L a).ops s.b = _
  rw [s.proxy_L_not _ ha]; rfl

variable (u)

theorem proxy_zone :
    (s.proxy u cut).frame.zone = s.frame.zone := by
  funext b a
  change ((s.proxy _ _).L a).zone b = _
  by_cases h : a ∈ u
  · rw [s.proxy_L _ h]; rfl
  · rw [s.proxy_L_not _ h]; rfl

theorem proxy_device (a θ) :
    ((s.proxy u cut).pilot a θ).device = (s.pilot a θ).device := by
  by_cases h : a ∈ u
  · rw [s.proxy_pilot _ h]
  · rw [s.proxy_pilot_not _ h]; rfl

theorem proxy_rig : (s.proxy u cut).score.rig = s.score.rig :=
  congrArg Avg.Rig.mk (funext fun _ => funext fun _ => s.proxy_device ..)

theorem proxy_painted (h : s.Painted) : (s.proxy u cut).Painted := by
  intro a θ
  change Ray.Paint ((s.proxy _ _).pilot a θ).device
  rw [proxy_device]
  exact h _ _

namespace Plays

variable [Finite ρ] [Score.Theory] {s} (h : s.Plays) {m n : MI σ}
include h

theorem relay (a) :
    ((s.L a).disable s.H (s.G (Iio a.packet))).takes (s.relay cut a) := by
  constructor
  · intro b
    change (if 0 ∈ cut then _ else _) = _
    split
    · rfl
    exact (h.threads_ok none).zero b a
  intro m hm
  change (s.L a).YOK _ m (fun b => if m ∈ cut then _ else _)
  by_cases hc : m ∈ cut
  · simp only [hc, ↓reduceIte]
    exact (h.packet_fit a).zero (h.guided.vac (isLowerSet_Iio _)) hm
  simp only [hc, ↓reduceIte]
  refine Line.YOK.lower (h.guided.link isLowerSet_empty (isLowerSet_Iio _) (empty_subset _))
    (a.packet.pre_note a.idx) hm ?_
  have k := (h.threads_ok none).yok hm a
  exact ⟨k.ok, k.only, k.sane⟩

private theorem fit_proxy (a) :
    ((s.proxy u cut).L a).Fit s.H (s.G (Iio a.packet)) (s.G (Iic a.packet)) := by
  by_cases ha : a ∈ u
  · rw [s.proxy_L cut ha]; exact h.packet_fit a
  · rw [s.proxy_L_not cut ha]
    exact (h.packet_fit a).disable (h.guided.vac (isLowerSet_Iio _))

theorem replay : (s.proxy u cut).Plays where
  chain := {
    ok := h.ok
    stage := h.chain.stage
    lambda := h.chain.lambda
    link := h.chain.link
    fit := fun _ _ => h.fit_proxy u cut _ }
  allowed := {
    head := h.played.allowed.head
    bed := h.played.allowed.bed
    bound := h.played.allowed.bound
    accepts := fun a => by
      by_cases ha : a ∈ u
      · rw [s.proxy_L cut ha]; exact h.played.allowed.accepts a
      · rw [s.proxy_L_not cut ha]; exact h.played.allowed.accepts a
    takes := fun a => by
      by_cases ha : a ∈ u
      · simp only [s.proxy_L cut ha, s.proxy_k cut ha]
        exact h.played.allowed.takes a
      · simp only [s.proxy_L_not cut ha, s.proxy_k_not cut ha]
        exact h.relay cut a
    seed_bound := fun {m} hm => by
      obtain ⟨p, hp⟩ := h.played.allowed.seed_bound hm
      obtain ⟨q, hq⟩ := (h.threads_ok none).bounded hm
      refine ⟨min p q, fun b a => ?_⟩
      by_cases ha : a ∈ u
      · rw [s.proxy_k cut ha]; exact (hp b a).mono (min_le_left ..)
      · rw [s.proxy_k_not cut ha]
        change Price _ (if m ∈ cut then _ else _)
        split
        · exact Price.zero
        · exact (hq b a).mono (min_le_right ..)
  }

/-! ### With no cuts, same fields -/

private theorem relay_fp (hm : m ∈ s.D) (a) :
    let s' := s.proxy u ∅
    s.y none a m = s'.score.loom.turn s'.ink.meter s'.ink.seed (s.y none) a m := by
  dsimp only
  by_cases hm0 : m = 0
  · subst m; rw [y_head, Loom.turn_zero]
  rw [Loom.turn_of_ne _ _ _ _ _ hm0]
  by_cases ha : a ∈ u
  · have e := h.turn hm none a
    rw [Loom.turn_of_ne _ _ _ _ _ hm0] at e
    rw [s.proxy_ops _ ha, s.proxy_seed _ ha]; exact e
  rw [s.proxy_ops_not _ ha, s.proxy_seed_not _ ha, ite_eq_right (notMem_empty _)]
  exact (show s.y none a m + 0 - 0 = _ by rw [add_zero, sub_zero]).symm

variable [RawTheory]

theorem replay_y (hm : m ∈ s.D) (a) :
    (s.proxy u ∅).y none a m = s.y none a m := by
  symm
  refine (h.replay u ∅).logic.unique hm s.b (s.y none) ?_ ?_ ?_
    (fun _ hn => h.relay_fp u (h.down.mem hm hn)) a
  · intro n hn c
    rw [proxy_zone]
    exact ((h.threads_ok none).yok (h.down.mem hm hn) c).sane s.b
  · exact fun _ hn c => h.y_wide (h.down.mem hm hn) _ c
  · intro n hn c
    obtain ⟨p, hp⟩ := (h.threads_ok none).bounded (h.down.mem hm hn)
    exact ⟨p, hp s.b c⟩

theorem replay_g (hm : m ∈ s.D) :
    (s.proxy u ∅).g none m = s.g none m :=
  stitch_congr rfl (h.replay_y u hm)

theorem replay_ham (hm : m ∈ s.D) (v) :
    (s.proxy u ∅).ham v m = s.ham v m := by
  have e : Series.Agree s.D (principal ((s.proxy u ∅).g none)) (principal (s.g none)) := by
    intro n hn
    funext z
    change form _ _ = form _ _
    congr 1
    exact upper_local fun _ hi => congrFun (h.replay_g u (h.down.mem hn hi)) _
  unfold ham Score.ham
  rw [proxy_rig]
  exact Avg.Rig.agree_cut h.down e v hm

theorem replay_trail (hm : m ∈ s.D) (v) :
    (s.proxy u ∅).trail v m = s.trail v m :=
  congrArg₂ (· - ·) (h.replay_ham u hm v)
    (congrArg (dq s.ink.lead ∘ Clocks.before v) (h.replay_g u hm))

end Plays

/-! ## Pricing leakage

Suppose we cut waves outside the active axes for certain degrees.
We prove a price estimate comparing with the replay without cuts
(thus, by the previous lemma, with the original).
-/

def discount (τ : Tariff σ) (d : MI σ) (w : ℝ) : Tariff σ where
  D := Iic d
  p m := τ.p m - w * m.size
  reserve := τ.reserve

structure Budget (τ : Tariff σ) (w : ℝ) : Prop where
  plays : s.Plays
  plan : s.H.PricePlan τ w
  funds : s.ink.Funds τ w

namespace Budget
variable {τ : Tariff σ} {w δ : ℝ} {s} (h : s.Budget τ w)
  {d : MI σ} (hd : d ∈ τ.D)
include h

omit [Finite σ] in
theorem pos : 0 < w := h.plays.ok.w_pos.trans_le h.plan.vac

private theorem cheap (d) {m : MI σ} (hm : m ≠ 0) :
    (discount τ d w).p m + w ≤ τ.p m := by
  have he : (1:ℝ) ≤ m.size := by exact_mod_cast MI.size_pos.mpr hm
  change τ.p m - w * m.size + w ≤ _
  linarith only [mul_le_mul_of_nonneg_left he h.pos.le]

include hd

theorem deal : s.H.PricePlan (discount τ d w) w where
  balanced := by
    refine ⟨MI.down_le d, fun {m n} he hm hn => ?_⟩
    have e := h.plan.balanced.add (h.plan.balanced.down.mem hd he) hm hn
    dsimp only [discount]
    rw [MI.size_add, Nat.cast_add, mul_add]
    linarith only [e]
  through := fun _ hm => h.plan.through (h.plan.balanced.down.mem hd hm)
  vac := h.plan.vac
  opt := h.plan.opt
  reserve := h.plan.reserve

omit hd in
theorem close (d) (tiny : ∀ m ≤ d, m ∈ cut → ∀ a ∉ u, Price (τ.p m + δ) (s.y none a m)) :
    (s.proxy u ∅).ink.Close (s.proxy u cut).ink (discount τ d w) w δ where
  lead := show Price _ (s.ink.lead - s.ink.lead) by rw [sub_self]; exact Price.zero
  bed {m} _ _ := show Price _ (s.ink.bed m - s.ink.bed m) by rw [sub_self]; exact Price.zero
  seed {m} hm hn a := by
    by_cases ha : a ∈ u
    · rw [s.proxy_seed _ ha, s.proxy_seed _ ha, sub_self]
      exact Price.zero
    rw [s.proxy_seed_not _ ha, s.proxy_seed_not _ ha, ite_eq_right (notMem_empty _)]
    split
    · rename_i hc
      rw [sub_zero, add_right_comm]
      exact (tiny m hm hc a ha).mono (add_le_add_left (h.cheap d hn) _)
    · rw [sub_self]
      exact Price.zero

variable [Finite ρ] [PriceTheory]

theorem funded : (s.proxy u cut).ink.Funds (discount τ d w) w where
  bed hm hn := (h.funds.bed (h.plan.balanced.down.mem hd hm) hn).mono
    ((le_add_of_nonneg_right h.pos.le).trans (h.cheap d hn))
  seed {m} hm hn a := by
    apply Price.mono _ (h.cheap d hn)
    have he : m ∈ τ.D := h.plan.balanced.down.mem hd hm
    by_cases ha : a ∈ u
    · rw [s.proxy_seed _ ha]
      exact (h.funds.seed he hn a).mono (le_add_of_nonneg_right h.pos.le)
    rw [s.proxy_seed_not _ ha]
    split
    · exact Price.zero
    exact (h.plays.played.cost h.plan h.funds he hn).wave a

variable [Score.Theory] (hd0 : d ≠ 0) {v : Set t.Note} (hv : IsLowerSet v)
include hd0 hv

/-- No effect at the same degree (the trailing field is quadratic). -/
theorem unchanged :
    EqOn ((s.proxy u (cut ∩ Iio d)).trail v d)
      ((s.proxy u cut).trail v d) (Avg.over s.Ω) := by
  refine ((h.plays.replay u (cut ∩ Iio d)).played.sameQuadratic
    (h.plays.replay u cut).played (h.plan.through hd) hd0 (b := s.b)
    (fun _ _ => rfl) ?_).trailing hv
  intro m hm a
  change (s.proxy u _).ink.seed a m = (s.proxy u cut).ink.seed a m
  by_cases ha : a ∈ u
  · rw [s.proxy_seed _ ha, s.proxy_seed _ ha]
  rw [s.proxy_seed_not _ ha, s.proxy_seed_not _ ha]
  simp [hm]

theorem compare
    (tiny : ∀ m < d, m ∈ cut → ∀ a ∉ u, Price (τ.p m + δ) (s.y none a m))
    (size : d.size ≤ 10^5) :
    Raw.Above s.Ω (τ.p d + δ)
      ((s.proxy u ∅).trail v d - (s.proxy u cut).trail v d) := by
  have k := (h.plays.replay u ∅).played.delta (h.plays.replay u (cut ∩ Iio d)).played
    (h.deal hd) (b := s.b) (h.funded u _ hd) (h.funded u _ hd)
    (h.close _ _ d (fun m _ hm => tiny m hm.2 hm.1)) (show d ≤ d from le_rfl) hd0

  intro x hx
  rw [Pi.sub_apply, ← h.unchanged u cut hd hd0 hv hx]
  refine (k.trailing hv x hx).mono ?_
  dsimp only [discount]
  have hs : (d.size:ℝ) ≤ 10^5 := by exact_mod_cast size
  linarith only [mul_le_mul_of_nonneg_left hs h.pos.le, h.pos, h.plan.reserve]

end Budget
end WZ.VM.Session
end

section
namespace WZ.VM
open Logic ZoomCalc Filter Clocks Set

variable [Zoom] {t : Tune} {σ β ρ : Type}

/-- A region from which to exclude support. We work through
a degree `n` and track one specific tag. -/
structure Exclusion (t : Tune) (σ : Type) where
  u : Set t.Note
  θ : Clocks t.key
  U : Set K4
  tag : σ
  n : MI σ

namespace Exclusion
variable (e : Exclusion t σ)

/-- Clocks at which we are measuring. -/
def shifts : Set (Clocks t.key) := {θ | ∀ a ∉ e.u, θ a = e.θ a}
abbrev region := e.shifts ×ˢ e.U
abbrev cut := {m : MI σ | m e.tag ≠ 0}
abbrev lower := IsLowerSet e.u
abbrev interior := ∀ x ∈ e.U, ∀ᶠ y in nhdsZ x, y ∈ e.U

structure Local {i : Type} (p : Score.Pilot i) : Prop where
  C {y} : p.zone.saneY y → EqOn y 0 (Prod.snd ⁻¹' e.U) →
    EqOn (p.ops.C y) 0 (Prod.snd ⁻¹' e.U)
  T {f} : p.zone.saneF f → EqOn f 0 (Prod.snd ⁻¹' e.U) →
    EqOn (p.ops.T f) 0 (Prod.snd ⁻¹' e.U)

/-- Conditions on the bed and the axes in `u`. -/
structure Barrier (s : Session t σ β ρ) : Prop where
  lower : e.lower
  interior : e.interior
  bed {m} : m ≤ e.n → m ∈ e.cut → s.ink.bed m = 0
  seed {m a} : m ≤ e.n → m ∈ e.cut → a ∈ e.u → EqOn (s.ink.seed a m) 0 e.region
  local_op {a θ} : a ∈ e.u → θ ∈ e.shifts → e.Local (s.pilot a θ)

/-- Stronger conditions for the proxy: the remaining axes are
disabled, with no marked waves. -/
structure Block [Finite σ] (s : Session t σ β ρ) : Prop extends e.Barrier s where
  plays : s.Plays
  member : e.n ∈ s.D
  rest {m a} : m ≤ e.n → m ∈ e.cut → a ∉ e.u → ∀ r, s.y r a m = 0

theorem self_shift : e.θ ∈ e.shifts := fun _ _ => rfl

variable {e} {θ : Clocks t.key} {m : MI σ} {a : t.Note} {s : Session t σ β ρ}

theorem update (ha : a ∈ e.u) (hθ : θ ∈ e.shifts) (z) :
    Function.update θ a z ∈ e.shifts := by
  intro b hb
  rw [Function.update_of_ne (show b ≠ a from fun he => hb (he.symm ▸ ha))]
  exact hθ b hb

theorem focus_nil (ha : a ∈ e.u) (hθ : θ ∈ e.shifts)
    {y : GM t.key} (hy : EqOn y 0 e.region) :
    EqOn (focus a y θ) 0 (Prod.snd ⁻¹' e.U) :=
  fun _ hz => hy ⟨update ha hθ _, hz⟩

theorem proj_nil (h : e.lower) (ha : a ∈ e.u) {y : GM t.key} (hy : EqOn y 0 e.region) :
    EqOn (proj a y) 0 e.region := by
  rw [← proj_zero a]
  rintro ⟨θ, x⟩ ⟨hθ, hx⟩
  apply proj_congr
  intro η he
  have hη : η ∈ e.shifts :=
    fun b hb => (he b (lt_of_not_ge (fun hba => hb (h hba ha)))).trans (hθ b hb)
  exact hy ⟨hη, hx⟩

theorem before_nil {y : GM t.key} (hy : EqOn y 0 e.region) :
    EqOn (before e.u y) 0 e.region := by
  rw [← before_zero e.u]
  rintro ⟨θ, x⟩ ⟨hθ, hx⟩
  exact before_congr (fun _ he => hy ⟨fun b hb => (he b hb).trans (hθ b hb), hx⟩)

theorem ne (hm : m ∈ e.cut) : m ≠ 0 :=
  fun he => hm (he ▸ rfl)

/-! ### Algebra of fields avoiding the region -/

def rule (e : Exclusion t σ) : WebRule σ Unit t.key :=
  fun f => ∀ m ≤ e.n, m ∈ e.cut → EqOn (f () m) 0 e.region

def avoids (e : Exclusion t σ) (g : Meter σ t.key) :=
  ∀ m ≤ e.n, m ∈ e.cut → EqOn (g m) 0 e.region

theorem avoids_iff (g) : e.avoids g ↔ Entries e.rule (fun _ => g) :=
  ⟨fun h i j m hm hc _ hz => congrArg (fun y : KM => y i j) (h m hm hc hz),
    fun h m hm hc _ hz => Matrix.ext fun i j => h i j m hm hc hz⟩

omit [Zoom] in
theorem eq_lim {X B : Type} [AddCommGroup B] [Prices B] [PriceGroup B]
    {f : X → B} {v : ℕ → X → B} {U} (hv : ∀ k, EqOn (v k) 0 U) (hl : Convs v f) :
    EqOn f 0 U := by
  intro x hx
  apply zero_of_price
  intro p
  obtain ⟨k, hk⟩ := (hl p).exists
  have h : Price p (v k x - f x) := hk x
  rw [hv k hx, Pi.zero_apply, zero_sub] at h
  simpa using h.neg

variable [Finite σ]

theorem rule_C (e : Exclusion t σ) (f) :
    e.rule (fun _ => Series.C f) := by
  intro m _ hc; rw [Series.C_ne _ (ne hc)]; exact fun _ _ => rfl

theorem web (h : e.interior) : Web (Iic e.n) e.rule where
  zero _ _ _ _ _ := rfl
  one := by
    have k := e.rule_C 1
    rw [map_one] at k; exact k
  half := e.rule_C _
  neg hf m hm hc x hx := (congrArg (- ·) (hf m hm hc hx)).trans (neg_zero)
  add hf hg m hm hc x hx :=
    (congrArg₂ (· + ·) (hf m hm hc hx) (hg m hm hc hx)).trans (zero_add _)
  mul hf hg m hm hc x hx := by
    rw [Pi.mul_apply, Series.mul_apply, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro p hp
    obtain rfl := MI.mem_split.mp hp
    by_cases hc₁ : p.1 e.tag = 0
    · have hc₂ : p.2 ∈ e.cut := by
        intro he; exact hc (by rw [Pi.add_apply, hc₁, he, zero_add])
      exact mul_eq_zero_of_right _ (hg _ (le_add_self.trans hm) hc₂ hx)
    · exact mul_eq_zero_of_left (hf _ (le_self_add.trans hm) hc₁ hx) _
  dx {f} hf j m hm hc := by
    rintro ⟨θ,x⟩ ⟨hθ, hx⟩
    have he : freeze (f () m) θ =ᶠ[nhdsZ x] (fun _ => 0) :=
      (h x hx).mono fun _ hy => hf m hm hc ⟨hθ, hy⟩
    exact (difZ_congr he _).trans (difZ_const _ _ _)
  lim hv hl m hm hc :=
    eq_lim (fun k => hv k m hm hc) ((hl m hm).limZ.apply ())

theorem input {g} (hg : e.avoids g) : WebInput e.rule (fun _ => g) :=
  ⟨(avoids_iff g).mp hg, e.rule_C _, e.rule_C _⟩

namespace Block
variable (h : e.Block s) {r : Round}
include h

theorem mem (hm : m ≤ e.n) : m ∈ s.D := h.plays.down.mem h.member hm

private theorem det (r) (z) : (s.g r 0 z).det ≠ 0 := by
  rw [s.g_head]; exact (h.plays.bg _).det_ne

theorem stitch (hy : ∀ a, e.avoids (s.y r a)) : e.avoids (s.g r) := by
  intro m hm hc x hx
  rw [s.g_eq, h.bed hm hc, Pi.add_apply, Finset.sum_apply,
    Finset.sum_eq_zero (fun a _ => hy a m hm hc hx), add_zero]
  rfl

theorem dens (hg : e.avoids (s.g r)) : e.avoids (s.d r) :=
  (avoids_iff _).mpr ((web h.interior).dens_entries (input hg)
    (fun _ => h.det r) (e.rule_C _))

private theorem metric (hg : e.avoids (s.g r)) : e.avoids (upper (s.g r)) :=
  (avoids_iff _).mpr ((web h.interior).upper_entries (input hg) (fun _ => h.det r))

variable [Finite ρ] [Score.Theory]

theorem step (hy : ∀ a, e.avoids (s.y r a)) (a) : e.avoids (s.y r.next a) := by
  rintro m hm hc ⟨θ,x⟩ ⟨hθ,hx⟩
  by_cases ha : a ∈ e.u
  · have hd := h.dens (h.stitch hy) m hm hc
    have hb := h.seed hm hc ha
    have l := h.local_op ha hθ
    have hC := l.C (h.plays.saneY (h.mem hm) r _ _) (focus_nil ha hθ (hy a m hm hc))
    have hT := l.T (h.plays.saneF (h.mem hm) r _ _) (focus_nil ha hθ (proj_nil h.lower ha hd))
    have hz : (θ a,x) ∈ Prod.snd ⁻¹' e.U := hx
    rw [← focus_self a (s.y r.next a m), h.plays.focus (h.mem hm), Pi.sub_apply, Pi.add_apply,
      hC hz, hT hz, focus_self, hb (show (θ,x) ∈ e.region from ⟨hθ,hx⟩)]
    simp
  · rw [h.rest hm hc ha]

theorem waves (r) : ∀ a, e.avoids (s.y r a) := by
  have k (n) : ∀ a, e.avoids (s.y (some n) a) := by
    induction n with
    | zero =>
      intro a m _ _; rw [s.y_zero]; exact fun _ _ => rfl
    | succ n ih => exact h.step ih
  cases r with
  | some n => exact k n
  | none =>
    intro a m hm hc
    exact eq_lim (fun n => k n a m hm hc) (h.plays.y_limit (h.mem hm) a)

theorem fabric : e.avoids (s.g none) := h.stitch (h.waves _)

end Block

abbrev over (e : Exclusion t σ) (s : Session t σ β ρ) : Avg.Port :=
  {z | z ∈ s.Ω ∧ z.1 ∈ e.U}

namespace Block
variable [Finite ρ] [Score.Theory] (h : e.Block s)
include h

theorem open_region : Ray.Open (e.over s) := by
  intro z hz
  refine (h.plays.open_Ω z hz.1).and ?_
  exact (LimZ.id (x := z)).fst.tendsto.eventually (h.interior z.1 hz.2)

theorem bare (hm : m ≤ e.n) (hc : m ∈ e.cut) :
    EqOn (s.ham ∅ m) 0 (e.shifts ×ˢ e.over s) := by
  rintro ⟨θ,z⟩ ⟨hθ,hz⟩
  have hy : upper (s.g none) m (θ,z.1) = 0 := h.metric h.fabric m hm hc ⟨hθ, hz.2⟩
  rw [Session.ham, Score.ham_empty]
  change Score.form (upper (s.g none) m _) _ = 0
  rw [hy]; simp [Score.form]

variable [Avg.SolverTheory] [ArcTheory] (paint : s.Painted)
include paint

/-- Through the leading cut, dormancy of rays at all marked
degrees on the exterior region. -/
theorem ham {v : Set t.Note} (hv : IsLowerSet v) (he : v ⊆ e.u) :
    ∀ m ≤ e.n, m ∈ e.cut → EqOn (s.ham v m) 0 (e.shifts ×ˢ e.over s) := by
  induction v, hv using cutInduction with
  | empty => exact fun _ => h.bare
  | step a ih =>
    have ha := he (mem_Iic.mpr (le_refl a))
    rintro m hm hc ⟨θ,z⟩ ⟨hθ,hz⟩
    have hready := Ray.ready _ (h.plays.frame_session a θ) h.member (paint a θ)
      h.open_region (fun _ hx => hx.1)
    have hdry : (s.frameRay a θ).Dormant (e.over s) m := by
      refine hready.dormant (legal := fun m => m e.tag = 0) ?_ ?_ hm hc
      · intro _ _ hp hq _
        rw [Pi.add_apply, hp, hq, zero_add]
      · intro i hi hn
        rw [s.frame_input]
        intro _ hx
        exact ih (Iio_subset_Iic_self.trans he) i hi hn ⟨update ha hθ _, hx⟩
    exact (s.turn a θ m z).trans (hdry.turn hz)

theorem trail (hm : m ≤ e.n) (hc : m ∈ e.cut) :
    EqOn (s.trail e.u m) 0 (e.shifts ×ˢ e.over s) := by
  rintro ⟨θ,z⟩ ⟨hθ,hz⟩
  have hy : s.score.h s.ink e.u m (θ,z.1) = 0 :=
    before_nil (h.fabric m hm hc) ⟨hθ,hz.2⟩
  change s.ham e.u m (θ,z) - formLinear z.2
    (-(s.ink.lead z.1)⁻¹ * (s.score.h s.ink e.u m (θ,z.1)) * (s.ink.lead z.1)⁻¹) = 0
  rw [hy, mul_zero, zero_mul, map_zero, sub_zero]
  exact h.ham paint h.lower (Subset.refl _) m hm hc ⟨hθ,hz⟩

end Block

variable [Finite ρ] [Score.Theory]

theorem Barrier.proxy (h : e.Barrier s) (hp : s.Plays) (hd : e.n ∈ s.D) :
    e.Block (s.proxy e.u e.cut) where
  plays := hp.replay ..
  member := hd
  lower := h.lower
  interior := h.interior
  bed := h.bed
  seed hm hc ha := by rw [s.proxy_seed _ ha]; exact h.seed hm hc ha
  local_op ha hθ := by rw [s.proxy_pilot _ ha]; exact h.local_op ha hθ
  rest {m a} hm hc ha r := by
    have he (b : Round) : (s.proxy e.u e.cut).y b.next a m = 0 := by
      rw [(hp.replay _ _).next (hp.down.mem hd hm),
        s.proxy_seed_not _ ha, ite_eq_left hc, s.proxy_ops_not _ ha]
      dsimp only; rw [add_zero, sub_zero]
    cases r with
    | none => exact he none
    | some k => cases k with
      | zero => exact Session.y_zero ..
      | succ k => exact he (some k)

variable [Score.PriceTheory] [Avg.SolverTheory] [RawTheory] [ArcTheory]

/-- Leakage estimate for any degree through the specified size.
An improvement at the lower-degree marked waves in the remaining
axes feeds straight into the off-support price for the trailing
Hamiltonian. -/
theorem Barrier.estimate (h : e.Barrier s)
    {τ : Tariff σ} {w δ : ℝ}
    (p : s.Budget τ w)
    (paint : s.Painted)
    (hn : e.n ∈ τ.D) (hc : e.n ∈ e.cut)
    (size : e.n.size ≤ 10^5)
    (tiny : ∀ m < e.n, m ∈ e.cut → ∀ a ∉ e.u, Price (τ.p m + δ) (s.y none a m))
    {z} (hz : z ∈ e.over s) :
    Price (τ.p e.n + δ) (s.trail e.u e.n (e.θ,z)) := by
  have r := p.compare e.u e.cut hn (ne hc) h.lower tiny size (e.θ,z) hz.1
  have hd := p.plan.through hn
  have nil := (h.proxy p.plays hd).trail (s.proxy_painted _ _ paint)
    le_rfl hc (show (e.θ,z) ∈ e.shifts ×ˢ e.over s from ⟨e.self_shift,hz⟩)
  rwa [p.plays.replay_trail e.u hd, Pi.sub_apply, nil, Pi.zero_apply, sub_zero] at r

end Exclusion
end WZ.VM
end

section
namespace WZ.VM.Session
open Logic Score ZoomCalc Clocks Set

variable [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ]

abbrev react (s : Session t σ β ρ) (u) := s.score.reaction s.ink u

namespace Plays

variable [Finite ρ] [Score.Theory] {s : Session t σ β ρ} (h : s.Plays)
  {u : Set t.Note} (hu : IsLowerSet u)
  {m : MI σ} (hm : m ∈ s.D)
include h hu hm

theorem proj_h {a} (ha : a ∉ u) :
    proj a (s.score.h s.ink u m) = s.y none a m :=
  (proj_before_eq (s.g none m) hu ha).trans (h.proj_g hm _ a)

variable [RawTheory]

theorem proj_react {a} (ha : a ∉ u) :
    proj a (s.react u m) =
      proj a (s.d none m) - Raw.lin s.Λ s.ink.lead (s.y none a m) := by
  have hg : UniformZ s.w (s.score.h s.ink u m) := (h.g_wide hm none).before _
  change proj a (before u (s.d none m) - Raw.lin _ _ (s.score.h s.ink u m)) = _
  rw [proj_sub, proj_before_eq _ hu ha, hg.proj_lin, h.proj_h hu hm ha]

variable (hn : m ≠ 0) {p : ℝ} (hp : Price p (s.react u m))
include hn hp

theorem slow {a} (ha : a ∉ u) (hz : s.ink.seed a m = 0) :
    Price (p - s.w) (s.y none a m) := by
  have hr := (h.reaction_wide hm hn u).proj_price hp a
  rw [← react, h.proj_react hu hm ha] at hr
  obtain ⟨q, hq⟩ := (h.threads_ok none).bounded hm
  refine (h.works.contracts s.b a).estimate (h.ground.gw _ _)
    (h.saneY hm none a) (h.saneF hm none a) ⟨q, hq _ _⟩ ?_ hr
  have he := h.next hm none a
  rw [hz, zero_add] at he
  exact (congrArg (Price p) (sub_eq_zero.mpr he)).mpr Price.zero

variable (hb : s.ink.bed m = 0) (hs : ∀ a ∉ u, s.ink.seed a m = 0)
include hb hs

theorem slow_h : Price (p - s.w) (s.score.h s.ink u m) := by
  change Price _ (before u (s.g none m))
  rw [s.g_eq, before_add, before_inert, before_sum, hb]
  apply Price.add
  · exact Price.zero
  apply Price.sum
  intro a _
  by_cases ha : a ∈ u
  · rw [(h.y_only hm _ _).before_eq_zero hu ha]
    exact Price.zero
  · rw [(h.y_only hm _ _).before_eq hu ha]
    exact h.slow hu hm hn hp ha (hs a ha)

theorem feedback :
    Raw.Above s.Ω (p - 11*s.w - s.H.ow)
      (s.ham u m - s.trail u m) := by
  change Raw.Above _ _ (s.ham u m - (s.ham u m - dq _ _))
  rw [sub_sub_cancel]
  rintro ⟨θ,z⟩ hz
  have hi := price_inv h.ok.w_pos.le (h.bg z.1)
  have hy := h.slow_h hu hm hn hp hb hs (θ,z.1)
  refine (form_price ((hi.neg.mul hy).mul hi) (h.ok.momentum s.b z hz)).mono ?_
  change _ ≤ -(5 * s.w) + (p - s.w) + _ + _ + _
  linarith only [h.ok.ow_pos]

end Plays
end WZ.VM.Session
end

/-! ## Excluding off coverage -/

section
namespace WZ
open Pen ZoomCalc

variable {σ : Type} {s : Staff} {stamp : Coin s.size → σ}

private theorem same_batch (hs : Function.Injective stamp) (n : Nib s) {m}
    (hon : n.On stamp m) {c : Coin s.size} (hc : m (stamp c) ≠ 0) :
    n.batch = c.batch := by
  by_contra h
  apply hc
  rw [← hon.1, Nib.degree, Pi.add_apply, Finset.sum_apply,
    MI.basis_ne (hs.ne (show c ≠ n.leaf from ?_)), zero_add]
  · apply Finset.sum_eq_zero
    intro t _
    rw [Pi.smul_apply, MI.basis_ne (hs.ne (show c ≠ n.marker t from ?_)), smul_zero]
    rintro rfl; apply h
    unfold Nib.marker; rcases n.batch with ⟨_|_, _⟩ <;> rfl
  · rintro rfl; apply h
    unfold Nib.leaf; rcases n.batch with ⟨_|_, _⟩ <;> rfl

variable [Zoom] [Chief]

theorem Slip.emit_zero {l : Slip s} (h : Landed l.k l.snap)
    (hu : l.snap.Periodic l.ink) (hs : Function.Injective stamp)
    {m : MI σ} (hm : m (stamp (.marker l.book l.neg)) ≠ 0)
    (cm : K) (z) (hz : ¬ l.covered z.2) :
    l.device.emit l.ct cm 0 l.drum l.ink stamp m z = 0 := by
  rw [Device.emit_eq, Finset.sum_apply]
  refine Finset.sum_eq_zero fun n _ => ?_
  split
  case isFalse => rfl
  rename_i hon
  have hb : n.batch = l.book := (same_batch hs n hon hm).trans (by
    rcases l.book with ⟨_|_, _⟩ <;> rfl)

  by_contra hw
  have hj : n.counts stamp m l.neg ≠ 0 := by rw [Nib.counts, Nib.marker, hb]; exact hm
  exact hz ((write_support h hu hon.2.1 hb hw (fun _ => hj)).covered (Finset.mem_univ _))

namespace VM.Single
open Set Clocks

variable {t : Tune} {β ρ : Type}

section
variable (a : Single s t σ) (o : Offer t σ β ρ)

/-- Off the coverage of a slip (at fixed remaining shifts). -/
def off (n : MI σ) (θ : Clocks t.key) : Exclusion t σ where
  u := Iic a.mask
  θ := θ
  U := {x | ¬(a.slip o θ).covered x}
  tag := a.stamp (.marker a.l.book a.l.neg)
  n := n

omit [Chief] in
private theorem split_shift (first : Iio a.hard = ∅) {n θ η}
    (he : η ∈ (a.off o n θ).shifts) : ∃ cm r, η = a.play θ cm r := by
  refine ⟨η a.mask 0, η a.hard, ?_⟩
  unfold play; erw [run_eq a θ (η a.mask)]
  funext b
  by_cases hh : b = a.hard
  · subst b; rw [Function.update_self]
  rw [Function.update_of_ne hh]
  by_cases hm : b = a.mask
  · subst b; rw [Function.update_self]
  rw [Function.update_of_ne hm]
  apply he b
  intro hb
  have bh : b ∈ Iic a.hard := a.seat.hard_mask.symm ▸ (lt_of_le_of_ne hb hm : b ∈ Iio a.mask)
  exact notMem_empty b (first ▸ (lt_of_le_of_ne bh hh : b ∈ Iio a.hard))

end

variable {a : Single s t σ} {o : Offer t σ β ρ}

theorem Holds.barrier [SpotTheory] [Stave.ShadeTheory]
    (h : a.Holds o) (first : Iio a.hard = ∅) (n θ)
    (bed : ∀ m ≤ n, m ≠ 0 → o.ink.bed m = 0)
    (quiet : ∀ m ≤ n, ∀ b, b ≠ a.hard → o.ink.seed b m = 0)
    (seed : ∀ m ≤ n, ∀ cm, focus a.hard (o.ink.seed a.hard m) (a.run θ cm) =
      a.l.device.emit (a.ct θ) cm 0 a.l.drum (o.fluid θ) a.stamp m)
    {p : Snap s K}
    (cert : ∀ b ≤ a.mask, ∀ η,
      Certified a.l.k p (a.l.snap.Read (a.ct η)) (o.pilot b η)) :
    (a.off o n θ).Barrier o.toSession := by
  have g := Slip.tight_covered (l := a.slip o θ) h.ready.snap
  refine ⟨isLowerSet_Iic _, fun _ => g.near, fun hm hc => bed _ hm (Exclusion.ne hc), ?_, ?_⟩
  · rintro m b hm hc hb ⟨η,x⟩ ⟨he,hx⟩
    by_cases bh : b = a.hard
    · subst b
      obtain ⟨cm,r,rfl⟩ := a.split_shift o first he
      change focus a.hard (o.ink.seed a.hard m) (a.run θ cm) (r,x) = 0
      rw [seed _ hm]
      exact Slip.emit_zero (l := a.slip o θ) h.ready.landed (h.periodic θ) h.sound hc cm (r,x) hx
    rw [quiet m hm b bh]
  · intro b η hb he
    have c := cert b hb η

    have eq : a.ct η = a.ct θ :=
      congrFun (he a.tile a.seat.mask_lt_tile.not_ge) 0
    rw [eq] at c
    constructor
    · rintro _ hf hu ⟨z,x⟩ hx
      exact (c.local_op (c.sane hf) (fun _ => hu hx)
        (fun _ hr _ => hu (fun hy => hx (g.read hr hy)))).1 z
    · rintro _ hf hu ⟨z,x⟩ hx
      exact (c.local_op hf (fun _ => hu hx)
        (fun _ hr _ => hu (fun hy => hx (g.read hr hy)))).2 z

end VM.Single
end WZ
end

/-! ## Through the joint degree

Combine the above estimates with the settled-degree rule. Through the
joint degree:

* Only a full head (or the joint degree itself) can be settled and carry
  a marker.
* The joint degree can only split positively, settled, as the two heads.
-/

namespace WZ.VM
open Pen

structure Pair (k : ℕ) (σ : Type) where
  stamp : Coin k → σ
  book : Bool × Fin k

namespace Pair
variable {k : ℕ} {σ : Type} (p : Pair k σ)

abbrev head (b) := billHead p.stamp p.book b
abbrev joint := p.head false + p.head true
abbrev mark (b) := p.stamp (.marker p.book b)
abbrev paid (m : MI σ) := Settled (m ∘ p.stamp)

theorem plus (b) : p.head b + p.head (!b) = p.joint := by
  cases b
  · rfl
  · exact add_comm ..

theorem le (b) : p.head b ≤ p.joint := (p.plus b) ▸ le_self_add

structure OK : Prop where
  inj : Function.Injective p.stamp
  txn : p.book.1 = false

namespace OK
variable {p} (h : p.OK)
include h

theorem book : p.book = (false, p.book.2) := Prod.ext h.txn rfl

theorem head (b) : p.head b = txnHead p.stamp p.book.2 b :=
  congrArg (fun x => billHead p.stamp x b) h.book

theorem mark (b) : p.mark b = p.stamp (.mark p.book.2 b) :=
  congrArg (fun x => p.stamp (.marker x b)) h.book

theorem size [Finite σ] : p.joint.size = 50 := by
  simp [joint, h.head, size_txnHead]

theorem one (b) : p.joint (p.mark b) = 1 := by
  cases b <;> simp [joint, Pair.head, Pair.mark, billHead_marker h.inj]

theorem pos (b) : p.head b ≠ 0 := billHead_ne_zero h.inj _ _

theorem injective : Function.Injective p.head :=
  fun _ _ he => ((billHead_eq_iff h.inj).mp he).2

variable {m : MI σ} {b : Bool}

/-- A strictly smaller settled subdegree of a head is zero. -/
theorem lt (hm : m < p.head b) (hs : p.paid m) : m = 0 := by
  have hm0 : ∀ t, m (p.mark t) = 0 := by
    by_contra! e
    obtain ⟨t, ht⟩ := e
    have bound (t) : m (p.mark t) ≤ 1 :=
      ((hm.le.trans (p.le _)) _).trans (h.one t).le
    have ht' : p.head t ≤ m :=
      hs.billHead_le_of_two h.inj ht (Nat.add_le_add (bound _) (bound _))
    have e := ht'.trans_lt hm
    exact e.ne (congrArg p.head (((billHead_le_iff h.inj).mp e.le).2))
  simp only [h.mark] at hm0
  rw [h.head] at hm
  have eq (i) : m (p.stamp (.wave p.book.2 i false)) = m (p.stamp (.wave p.book.2 i true)) := by
    simpa [hm0] using (hs.txn p.book.2).balanced i

  have nil (c : Coin k) (hc : ¬(c.batch = (false,p.book.2) ∧ c.neg = b)) : m (p.stamp c) = 0 :=
    Nat.eq_zero_of_le_zero ((hm.le _).trans (by rw [txnHead_stamp h.inj, ite_eq_right hc]))
  funext x
  change m x = 0
  by_cases hx : x ∈ Set.range p.stamp
  · obtain ⟨c, rfl⟩ := hx
    by_cases hc : c.batch = (false,p.book.2) ∧ c.neg = b
    · cases c with
      | mark r t =>
        obtain rfl : r = p.book.2 := congrArg Prod.snd hc.1
        exact hm0 t
      | wave r i t =>
        obtain rfl : r = p.book.2 := congrArg Prod.snd hc.1
        obtain rfl : t = b := hc.2
        cases t
        · rw [eq]; exact nil _ (fun h => Bool.noConfusion h.2)
        · rw [← eq]; exact nil _ (fun h => Bool.noConfusion h.2)
      | _ => simp [Coin.batch] at hc
    exact nil c hc
  exact Nat.eq_zero_of_le_zero ((hm.le x).trans (txnHead_off _ _ _ hx).le)

theorem marked (hm : m < p.joint) (hb : m (p.mark b) ≠ 0) (hs : p.paid m) :
    m = p.head b := by
  have bnd (t) : m (p.mark t) ≤ 1 := (hm.le _).trans (h.one t).le
  simp only [h.mark] at hb bnd
  obtain ⟨r, hr, hs'⟩ := hs.txn_split h.inj hb (Nat.add_le_add (bnd _) (bnd _))
  rw [← h.head] at hr
  have lt : r < p.head (!b) := by
    rw [← p.plus b, ← hr] at hm
    exact lt_of_add_lt_add_left hm
  rw [← hr, h.lt lt hs', add_zero]

theorem either {q r : MI σ} (he : q+r = p.joint) (hq : q ≠ 0) (hr : r ≠ 0)
    (sq : p.paid q) (sr : p.paid r) : ∃ b, q = p.head b := by
  rw [← p.plus false, h.head false] at he
  rcases sq.decomp_two sr h.inj he hq hr with e|e
  · exact ⟨_, e.1.trans (h.head _).symm⟩
  exact ⟨_, e.2⟩

end OK

open ZoomCalc Set
variable [Zoom] [Finite σ] {t : Tune} {β ρ : Type}

/-- Hypotheses through the joint degree, with the
settlement rule after a cut. -/
structure Holds (s : Session t σ β ρ) (u : Set t.Note) : Prop where
  plays : s.Plays
  paint : s.Painted
  ok : p.OK
  lower : IsLowerSet u
  member : p.joint ∈ s.D
  bed {m} : m ≤ p.joint → m ≠ 0 → s.ink.bed m = 0
  slow {m} : m ≤ p.joint → ∀ a ∉ u, s.ink.seed a m = 0
  metric {m} : m ≤ p.joint → ¬ p.paid m → s.score.h s.ink u m = 0
  ham {m} : m ≤ p.joint → ¬ p.paid m → EqOn (s.ham u m) 0 (Avg.over s.Ω)

namespace Holds

variable {p} {s : Session t σ β ρ} {u} (h : p.Holds s u)
  {m : MI σ} {b : Bool}
include h

theorem mem (hm : m ≤ p.joint) : m ∈ s.D := h.plays.down.mem h.member hm
theorem head (b) : p.head b ∈ s.D := h.mem (p.le b)

variable [Finite ρ] [Score.Theory]

theorem wave (hm : m ≤ p.joint) (hs : ¬ p.paid m) {a} (ha : a ∉ u) :
    s.y none a m = 0 := by
  rw [← h.plays.proj_h h.lower (h.mem hm) ha, h.metric hm hs, Clocks.proj_zero]

section
variable [RawTheory] {P : ℝ} (tiny : Price P (s.react u (p.head b)))
include tiny

theorem feedback : Raw.Above s.Ω (P - 11*s.w - s.H.ow)
    (s.ham u (p.head b) - s.trail u (p.head b)) :=
  h.plays.feedback h.lower (h.head _) (h.ok.pos _) tiny
    (h.bed (p.le _) (h.ok.pos _)) (h.slow (p.le _))

variable {τ : Logic.Tariff σ} {δ : ℝ} (hw : τ.p (p.head b) + δ ≤ P - s.w)
include hw

theorem improved (hm : m < p.joint) (hb : m (p.mark b) ≠ 0) {a} (ha : a ∉ u) :
    Price (τ.p m + δ) (s.y none a m) := by
  by_cases hs : p.paid m
  · obtain rfl := h.ok.marked hm hb hs
    exact (h.plays.slow h.lower (h.head _) (h.ok.pos _) tiny ha (h.slow hm.le a ha)).mono hw
  rw [h.wave hm.le hs ha]
  exact Price.zero

theorem estimate [Score.PriceTheory] [Avg.SolverTheory] [ArcTheory] {w}
    (budget : s.Budget τ w) (through : p.joint ∈ τ.D) {θ U}
    (barrier : (Exclusion.mk u θ U (p.mark b) p.joint).Barrier s)
    {z} (hz : z ∈ s.Ω) (hu : z.1 ∈ U) :
    Price (τ.p p.joint + δ) (s.trail u p.joint (θ,z)) :=
  barrier.estimate budget h.paint through
    ((h.ok.one b).trans_ne one_ne_zero)
    (h.ok.size.le.trans (by decide))
    (fun _ hm hc _ => h.improved tiny hw hm hc)
    ⟨hz,hu⟩

end

variable [Avg.SolverTheory] [ArcTheory]

theorem ray (a θ) : (s.frameRay a θ).Ready s.Ω p.joint :=
  h.plays.frame_ready h.paint a θ h.member

omit h in
/-- Billing Hamiltonians at a cut. -/
private def Bills (p : Pair k σ) (s : Session t σ β ρ) (v) :=
  ∀ m ≤ p.joint, ¬ p.paid m → EqOn (s.ham v m) 0 (Avg.over s.Ω)

private theorem dormant {a} (hv : Bills p s (Iio a)) (θ)
    (hm : m ≤ p.joint) (hs : ¬ p.paid m) :
    (s.frameRay a θ).Dormant s.Ω m :=
  (h.ray _ _).dormant (legal := p.paid)
    (fun _ _ hp hq _ => Settled.add hp hq)
    (fun m hm hs => by
      rw [s.frame_input]
      rintro ⟨z,x⟩ hx
      exact hv m hm hs (show (Function.update θ a z,x) ∈ Avg.over s.Ω from hx))
    hm hs

private theorem bills {v : Set t.Note} (hv : IsLowerSet v) (he : u ⊆ v) : Bills p s v := by
  have hu : Bills p s u := fun _ => h.ham
  induction v, hv using Clocks.cutInduction with
  | empty => rwa [← subset_empty_iff.mp he]
  | step a ih =>
    by_cases ha : a ∈ u
    · rwa [← he.antisymm (fun _ hb => h.lower hb ha)]
    have b : Bills p s (Iio a) :=
      ih (fun _ hb => lt_of_not_ge (fun e => ha (h.lower e hb)))
    rintro m hm hs ⟨θ,x⟩ hx
    exact (s.turn a θ m x).trans ((h.dormant b θ hm hs).turn hx)

theorem twin {a} (ha : a ∉ u) (θ) :
    (s.frameRay a θ).Twin s.Ω p.joint p.head := by
  have v : Bills p s (Iio a) :=
    h.bills (isLowerSet_Iio _) (fun _ hb => lt_of_not_ge (fun e => ha (h.lower e hb)))
  refine ⟨p.plus, h.ok.pos, h.ok.injective, ?_, ?_⟩
  · intro b q r hq hr he
    left
    have lt : q < p.head b := he ▸ lt_add_of_pos_right q (pos_of_ne_zero hr)
    exact h.dormant v θ (lt.le.trans (p.le b)) (fun hs => hq (h.ok.lt lt hs))
  · intro q r hq hr he hu hv
    have q_le : q ≤ p.joint := he ▸ le_self_add
    have r_le : r ≤ p.joint := he ▸ le_add_self
    exact h.ok.either he hq hr (of_not_not fun hs => hu (h.dormant v θ q_le hs))
      (of_not_not fun hs => hv (h.dormant v θ r_le hs))

end Holds
end Pair
end WZ.VM

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
