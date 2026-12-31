module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.RadioEcho
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserExteriorPacketIO
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# Pre-clipping certificates

`Patch` is the certificate after patching near the red with a wing. The
sector remainder has enough decay to start the bootstrap of extra decay
and regularity. For this we keep the short remainder of the slow part,
which has much higher decay.

Here we show how restored accuracy and these certificates give admissible
cut radii, for clipping the full remainder to the short remainder at very
small radius.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Set SmoothBranching.Ultra
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.WJ SmoothBranching.WJ

namespace Board

variable {θ : Turf} {B : Board θ}

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

section
variable (B)

/-- Wing localization. Around used lenses of non-negligible radius, the
wing is identically zero as a germ. -/
def Hidden (U : Set P) (l : Hy (P → Lilt θ)) (c : Hy (P → Plus)) : Prop :=
  ∀ ℓ : Hy Lens, Ev (B.Uses ℓ) → 1 ≲[B.ω.poly] ℓ.r →
    Ev (∀ᶠ x in 𝓝 ℓ.x, ∀ p ∈ U, (c p).wing ((l p).Y x) = 0)

variable [Cusp.Engine]

structure Patch (U : Set P) (r : Hy (P → Parade θ)) : Prop where
  trim : B.Trim U r
  hidden : B.Hidden U (fun p => (r p).l) (fun p => (r p).plus)
  pages : Ev (SmoothNotes U (fun p => (r p).plus.pages))
  ready : B.capsule.Ready B.ω.poly U (fun p => B.full (r p))
  play : Ev (∀ p ∈ U, B.capsule.cusp (B.full (r p)) = (r p).cusp)
  low : JointPure B.ω.poly U B.S 1 (B.capsule.start θ) (fun p => B.long (r p) B.ω.K)

structure PatchPair (z : Hy ℂ) (U : Set P) (r : Hy (P → Parade θ))
    (dr : Hy (P → Duo (Parade θ))) : Prop where
  trim : B.TrimPair z U r dr
  hidden (i) : B.Hidden U (fun p => (r p).l) (fun p => (dr p i).plus)
  variation (i) : B.capsule.Variation B.ω.poly U (fare B.P z)
    (fun p => B.full (r p)) (fun p => B.fullVar (dr p i))
  play : Ev (∀ p ∈ U, ∀ i, B.capsule.dcusp (B.full (r p)) (B.fullVar (dr p i)) = (dr p i).cusp)
  low (i) : JointPure B.ω.poly U B.S (fare B.P z) (B.capsule.start θ)
    (fun p => B.dlong (r p) (dr p i) B.ω.K)

end

variable {U : Set P} {r : Hy (P → Parade θ)}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma Hidden.freeze {l : Hy (P → Lilt θ)} {c : Hy (P → Plus)} {p : Hy P}
    (h : B.Hidden U l c) (hp : Ev (p ∈ U)) :
    B.Hidden U (fun _ => l p) (fun _ => c p) := by
  intro ℓ he hr
  filter_upwards [h ℓ he hr, hp] with _ h hp using h.mono fun _ h _ _ => h p hp

lemma Patch.freeze [Cusp.Engine] (h : B.Patch U r) {p : Hy P} (hp : Ev (p ∈ U)) :
    B.Patch U (fun _ => r p) where
  trim := h.trim.freeze hp
  hidden := h.hidden.freeze hp
  pages := (h.pages.and hp).mono fun h q _ j x =>
    (h.1 _ h.2 j x).comp (f := fun z : P × V 3 => (p, z.2)) (q, x)
      (contDiffAt_const.prodMk contDiffAt_snd)
  ready := h.ready.freeze hp h.ready.region
  play := (h.play.and hp).mono fun h _ _ => h.1 p h.2
  low := .of_const (h.low.slice hp)

/-! ## Choosing cutting scales -/

structure Floor (w : Scale) (d : Hy ℝ) : Prop where
  pos : Ev (0 < d)
  tiny : d ≺[w.poly] 1

private lemma slow_floor (w : Scale) {A : Hy ℝ} (hA : A ≺[w.poly] 1) :
    ∃ d : Hy ℝ, Floor w d ∧ ∀ n : ℕ, Ev (|A| < d ^ n) := by
  refine Exists.elim (sat (α := ℝ) (fun k d => 0 < d ∧ w.K ^ k * |d| < 1 ∧ |A| < d ^ k) ?_)
    (fun d hd =>
      ⟨d, ⟨(hd 0).left, w.negl_iff.mpr fun k => by simpa using (hd k).right.left⟩,
      fun n => (hd n).right.right⟩)
  intro n
  filter_upwards [w.huge.one_lt, w.negl_iff.mp hA ((n + 1) * n)] with _ hx ha
  let k := w.K ^ (n + 1)
  have k1 : 1 < k := one_lt_pow₀ hx (by omega)
  have k0 := zero_lt_one.trans k1
  use k⁻¹
  intro j hj
  refine ⟨by positivity, ?_, ?_⟩
  · rw [abs_of_pos (by positivity), ← div_eq_mul_inv, div_lt_one k0]
    exact pow_lt_pow_right₀ hx (by omega)
  · refine lt_of_lt_of_le (b := k⁻¹ ^ n) ?_
      (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ k1.le) hj)
    rw [inv_pow, ← one_div, lt_div_iff₀' (by positivity)]
    simpa only [pow_mul, abs_one] using ha

/-- The cut can be made at any sufficiently large negligible radius. -/
def Admits (w : Scale) (P : Hy ℝ → Prop) : Prop :=
  ∃ d : Hy ℝ, Floor w d ∧ ∀ d' : Hy ℝ, Floor w d' → Ev (d ≤ d') → P d'

namespace Admits

variable {w : Scale} {P Q : Hy ℝ → Prop}

lemma mono (h : Admits w P) (k : ∀ d : Hy ℝ, Floor w d → P d → Q d) : Admits w Q := by
  obtain ⟨a, ha, p⟩ := h
  exact ⟨a, ha, fun d hd he => k d hd (p d hd he)⟩

lemma choose (h : Admits w P) : ∃ d : Hy ℝ, Floor w d ∧ P d := by
  obtain ⟨a, ha, p⟩ := h
  exact ⟨a, ha, p a ha (.of_forall le_rfl)⟩

lemma and (h : Admits w P) (g : Admits w Q) : Admits w (fun d => P d ∧ Q d) := by
  obtain ⟨a, ha, p⟩ := h
  obtain ⟨b, hb, q⟩ := g
  refine ⟨a + b, ⟨(ha.pos.and hb.pos).mono fun h => add_pos h.1 h.2, by ugrow [ha.tiny, hb.tiny]⟩,
    fun d hd he => ⟨p d hd ?_, q d hd ?_⟩⟩
  · exact (he.and hb.pos).mono fun h => le_trans (le_add_of_nonneg_right h.2.le) h.1
  · exact (he.and ha.pos).mono fun h => le_trans (le_add_of_nonneg_left h.2.le) h.1

lemma le {a : Hy ℝ} (ha : Floor w a) : Admits w (fun d => Ev (a ≤ d)) :=
  ⟨a, ha, fun _ _ he => he⟩

lemma both {P : Bool → Hy ℝ → Prop} (h : ∀ i, Admits w (P i)) :
    Admits w (fun d => ∀ i, P i d) :=
  ((h false).and (h true)).mono fun _ _ g =>
    Bool.rec g.1 g.2

lemma pow {A : Hy ℝ} (h : A ≺[w.poly] 1) :
    Admits w (fun d => ∀ n : ℕ, A ≲[w.poly] d ^ n) := by
  obtain ⟨a, ha, e⟩ := slow_floor w h
  refine ⟨a, ha, fun d _ he n => .of_abs_le ?_⟩
  filter_upwards [ha.pos, he, e n] with _ ha he e
  exact e.le.trans ((pow_le_pow_left₀ ha.le he n).trans (le_abs_self _))

end Admits

attribute [local irreducible] AllJetAt

namespace Axle

variable (hb : B.Axle)
include hb

lemma joint_X (β : Budget) (p : Hy P) {x : Hy Sp} (hx : Ev (x ∈ B.S.domain)) :
    AllJetAt β 1 (fun u => (u.1, B.X u.2) - (p, B.X x)) (p, x) :=
  jet_sub_id.fst.prodMk (jet_const_family p (hb.X_jet _ (hx.mono fun hx =>
    (hb.sector_valid.norm_lt hx.2).le)))

lemma torque (hU : Ev (IsOpen U))
    {z : Hy ℂ} {h h₀ R f err : Hy (P → TenField)} {c : ℝ}
    (hl : JointPure B.ω.poly U B.S (fare B.P z) (B.capsule.start θ) h)
    (hh : JointPure B.ω.poly U B.S (fare B.P z) c h₀)
    (hf : JointDomain B.ω.poly U B.S.domain (fare B.P z) f)
    {A : Hy ℝ} (ha : A ≺[B.ω.poly] 1)
    (he : B.Sound B.ω.poly A z U 0 err)
    (hr : Ev (∀ p ∈ U, EqOn ((R - f) p) (err p ∘ B.X) B.S.domain)) :
    Admits B.ω (fun d => B.capsule.Torque θ B.ω.poly U (fare B.P z) d c h h₀ R f) := by
  refine (Admits.pow ha).mono fun d hd hn => ⟨hd.pos, hd.tiny, hl, hh, hf, fun n => ?_, fun n => ?_⟩
  · refine JointDomain.congr ?_ hU (.of_forall hb.sector_valid.isOpen_lower) (hr.mono
      (fun h p hp => (h p hp).mono hb.sector_valid.lower_subset))
    intro p hp x hx
    exact ((he.flat p hp (B.X x) (hx.mono fun hx => hb.lower_flat hx)).comp_centered
      (x := (p, x)) (f := fun u : P × Sp => (u.1, B.X u.2)) (hb.joint_X _ p (hx.mono fun hx =>
        hb.sector_valid.lower_subset hx))).mono ((hn n).mul .rfl)
  · have hs := hb.sector_valid.wvalid
    refine JointBand.mono_b (b := 0) (JointBand.congr ?_ hU hs hr) hs (.of_forall (by norm_num))
    intro p hp x hx
    simpa only [feeBand, fee, ← mul_assoc] using!
      (he.band p hp x hx).mono ((hn n).mul .rfl)

lemma target {z : Hy ℂ} {l : Hy (P → Lilt θ)} {q : Hy (P → TenField)}
    (hl : Ev (∀ p ∈ U, B.Fitted (l p)))
    (hξ : B.All .base 1 1 U (fun p => (l p).ξ))
    (hq : B.All .base 1 z U q) :
    JointDomain .base U B.S.domain (fare B.P z) (fun p => q p ∘ (l p).Y ∘ B.X) := by
  intro p hp x hx
  let y : Hy Sp := B.X x
  suffices AllJetAt .base (fare B.P z (x 0)) (fun u => q u.1 ((l u.1).Y u.2)) (p, y) from
    this.comp_centered (f := fun u : P × Sp => (u.1, B.X u.2)) (x := (p, x))
      (hb.joint_X .base p hx)
  refine ((hq p hp ((l p).Y y)).comp_centered
    (x := (p, y)) (f := fun u : P × Sp => (u.1, (l u.1).Y u.2))
    (Motion.centered_Y (f := fun p => (l p).ξ) ?_)).mono (.of_ev_eq ?_)
  · simpa only [fee, fare_one, mul_one] using! hξ p hp y
  · filter_upwards [hl, hp] with _ hl hp
    rw [fee, one_mul, (hl _ hp).Y_time]
    rfl

end Axle

namespace Patch

variable [Cusp.Engine]
variable (h : B.Patch U r)
variable (hb : B.Axle)
variable {φ : Scalar} {m : Hy (P → EnvFn)}
variable (hr : B.Roll φ U (fun p => (r p).toScroll))
variable (lock : Ev (∀ p ∈ U, EqOn (m p) B.τ.tip.env (B.sectorAt (r p).l)))
include h hb hr lock

lemma cut (hl : B.Medium U (fun p => (r p).l))
    (tr : B.capsule.Tracks U (fun p => B.muted (r p).l)) (ha : B.Accurate U r m) :
    Admits B.ω (B.Cut U r) := by
  obtain ⟨A, _, ht, he⟩ := ha.err
  have one : fare B.P 1 = 1 := funext (fare_one B.P)
  have k := hb.torque h.ready.region.open_ (z := 1) (f := 0)
    (R := B.capsule.R (fun p => B.full (r p)) (fun p => B.long (r p) B.ω.K))
    (one.symm ▸ h.low) (one.symm ▸ (hl.short.mono_budget B.ω.poly.base_le)) .zero ht he (by
      filter_upwards [h.trim.showtime hr, h.play, lock] with _ g hp hm p hp'
      rw [sub_zero]
      exact (g p hp').F_long hb (hp p hp') (hm p hp') _)
  simp only [one] at k
  exact k.mono fun _ _ g => ⟨h.ready, tr, g⟩

lemma cutPair {z : Hy ℂ} {dr : Hy (P → Duo (Parade θ))}
    {dm : Hy (P → Duo EnvFn)} {q : Hy (P → Duo TenField)}
    (g : B.PatchPair z U r dr)
    (gr : B.RollPair z U (fun p => (r p).toScroll) (fun p i => (dr p i).toScroll))
    (lock' : Ev (∀ p ∈ U, ∀ i, EqOn (dm p i) 0 (B.sectorAt (r p).l)))
    (gl : B.MediumPair z U (fun p => (r p).l) (fun p i => (dr p i).l))
    (ga : B.AccuratePair z U r dr m dm q)
    (hq : ∀ i, B.All .base 1 z U (fun p => q p i))
    (hz : B.capsule.Mild θ (fare B.P z)) :
    Admits B.ω (fun d => ∀ i, B.CutVar z U r (fun p => dr p i) d (fun p => q p i)) := by
  refine .both (P := fun i d => B.CutVar z U r (fun p => dr p i) d (fun p => q p i))
    (fun i => ?_)
  obtain ⟨A, _, ht, he⟩ := ga.err i
  have tg := hb.target (l := fun p => (r p).l)
    (hr.proper.mono fun h _ hp => (h _ hp).lilt.fit) hr.lilt.ξ (hq i)
  refine (hb.torque h.ready.region.open_ (g.low i) ((gl.dshort i).mono_budget B.ω.poly.base_le)
    (tg.mono_budget B.ω.poly.base_le) ht he ?_).mono (fun d _ t => ⟨g.variation i, hz, t⟩)
  filter_upwards [h.trim.showtime hr, g.trim.showtime gr, h.play, g.play, lock, lock'] with
    _ w v a b e f p hp
  exact (w p hp).dF_long hb (a p hp) (e p hp) (v p hp) (b p hp i) (f p hp i) _ _

end Patch

end Board

lemma OnAir.one {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
    {θ : Turf} {B : Board θ} {f : Hy (Duo (Sp → R))} {z : Hy ℂ}
    (h : OnAir B.P z f) (i : Bool) : B.All .base 1 z U (fun _ => f i) := by
  intro p hp x
  refine (h.all i p hp x).mono (.mul ?_ .rfl)
  ugrow [pulse.a_sub.strict]

lemma Board.Axle.sector_chip_now {θ : Turf} {B : Board θ} (a : B.Axle)
    {l : Lilt θ} (hf : B.Fitted l) : B.sectorAt l ⊆ B.chip := by
  rintro _ ⟨_, hx, rfl⟩
  exact (a.Y_chip hf).mpr (a.sector_chip hx)

/-! ## Priming a finale -/

open Branching.Stab.Laser.GlobalK (Request)

namespace Finale

variable [Keys] [Album.Base] [Port.Control.Base] [Ray.Layout] [Plan] [Mount] [Process] [Cusp.Engine]
variable {e : Cal.Env}

structure Prime (f : Hy (Cue e → Plus)) : Prop where
  patch : (board e).Patch (disk e) (fun p => ⟨Process.path e p, f p⟩)
  quiet : Ev ((board e).Quiet (f 0))

structure PrimePair (f : Hy (Cue e → Plus)) (r : Request e) (g : Hy (Duo Plus)) : Prop where
  patch : (board e).PatchPair r.twist (disk e) (fun _ => ⟨Process.path e r.point, f r.point⟩)
    (fun _ i => ⟨Process.response r i, g i⟩)
  pin : r.kind = .pin → Ev (∀ i, (g i).pages = 0)

def Primable (e : Cal.Env) : Prop :=
  ∃ f : Hy (Cue e → Plus), Prime f ∧
    ∀ r : Request e, Asked r → ∃ g : Hy (Duo Plus), PrimePair f r g

structure Primed [Finale] (e : Cal.Env) : Prop where
  path : Prime (gloss e)
  pair {r : Request e} : Asked r → PrimePair (gloss e) r (glossPair r)

lemma exists_primed [Requested] (h : ∀ e, Requested.valid e → Primable e) :
    ∃ _ : Finale, ∀ e, Requested.valid e → Primed e := by
  let : Nonempty Plus := ⟨⟨0, 0, 0⟩⟩
  choose! f hf hp using h
  choose! g hg using hp
  let F : Finale := ⟨f, fun {e} => g e⟩
  exact ⟨F, fun e he => ⟨hf e he, hg e he _⟩⟩

variable [Finale]

namespace Primed

variable (h : Primed e)
include h

lemma patch : (board e).Patch (disk e) (Finale.path e) := h.path.patch

lemma patchPair {r : Request e} (g : Asked r) :
    (board e).PatchPair r.twist (disk e) (spot r) (Finale.pair r) :=
  (h.pair g).patch

end Primed

section
omit [Ray.Layout] [Plan] [Mount] [Process] [Cusp.Engine] [Finale]
lemma requested_point {r : Request e} (g : Asked r) : Ev (r.point ∈ disk e) :=
  g.disk.mono fun hp => mem_ball_zero_iff.mpr hp

omit [Album.Base] [Port.Control.Base] in
lemma zero_disk (e : Cal.Env) : 0 ∈ disk e := by norm_num [disk]

end

lemma Primed.able (h : Primed e)
    (hb : (board e).Axle) {k} (hl : (board e).τ.Live k)
    {φ : Scalar} (c : Process.Compliant e φ) (m : Process.Audio e)
    (v : Valid e) : Able e := by
  have lock : Ev (∀ p ∈ disk e, EqOn (env e p)
      (board e).τ.tip.env ((board e).sectorAt (Finale.path e p).l)) := by
    filter_upwards [c.roll.proper] with _ hc p hp x hx
    have hc := hb.sector_chip_now (hc p hp).lilt.fit hx
    exact (hb.bare hl.shrink hc).self_of_nhds.env _
  have lock' {r : Request e} (g : Asked r) : Ev (∀ i, EqOn (denv r 0 i) 0
      ((board e).sectorAt (Finale.path e r.point).l)) := by
    filter_upwards [c.roll.proper, requested_point g, g.good.actuator_chip hb] with _ hc hp hg i x hx
    have hc := hb.sector_chip_now (hc _ hp).lilt.fit hx
    exact (congrArg₂ (· + ·) ((hb.bare hl.shrink hc).self_of_nhds.denv _ _)
      (hg x hc i).self_of_nhds).trans (add_zero _)
  refine ⟨h.patch.play, fun g => (h.patchPair g).play.mono fun h => h 0 (zero_disk _),
    lock, lock', ?_⟩
  obtain ⟨d, hd, cut⟩ := (h.patch.cut hb c.roll lock m.medium m.tracks v.accurate).choose
  refine ⟨d, cut, fun r g => ?_⟩
  have hp := requested_point g
  have p : (board e).Patch (disk e) (spot r) := h.patch.freeze hp
  have t := p.cutPair (m := spotEnv r) hb (c.roll.freeze hp)
    ((lock.and hp).mono fun h _ _ => h.1 _ h.2)
    (h.patchPair g) (c.pair_roll g) ((lock' g).mono fun h _ _ => h)
    (m.pair_medium g) (v.pair_accurate g) (g.good.rhs_onAir hl.pos (c.target g)).one (g.good.mild hl)
  obtain ⟨d', _, w⟩ := ((Board.Admits.le hd).and t).choose
  exact ⟨d', w⟩

end Finale

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
