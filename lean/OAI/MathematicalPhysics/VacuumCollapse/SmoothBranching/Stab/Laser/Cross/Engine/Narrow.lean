module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine.Readout

/-!
# Saturate the solution

We shrink the window and enlarge the core, both still inside the halo (and with
a gap between them). We can use an internal window here, so all properties of
the test are countable intersections of internal conditions. Saturate to a
solution with weighted negligible defect.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Filter Topology Ultra WJ
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {α β : Type*}

def Gδ (P : Hy α → Prop) : Prop :=
  ∃ p : Hy (ℕ → α → Prop), ∀ x : Hy α, P x ↔ ∀ n : ℕ, Ev (p n x)

def Internal (P : Hy α → Prop) : Prop :=
  ∃ p : Hy (α → Prop), ∀ x : Hy α, P x ↔ Ev (p x)

variable {P Q : Hy α → Prop}

theorem Internal.ev (p : Hy (α → Prop)) : Internal (fun x : Hy α => Ev (p x)) :=
  ⟨p, fun _ => .rfl⟩

theorem Internal.and (h : Internal P) (g : Internal Q) :
    Internal (fun x => P @x ∧ Q @x) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  exact ⟨fun x => p x ∧ q x, fun x => ((hp x).and (hq x)).trans ev_and.symm⟩

theorem Internal.or (h : Internal P) (g : Internal Q) :
    Internal (fun x => P x ∨ Q x) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  exact ⟨fun x => p x ∨ q x, fun x => ((hp x).or (hq x)).trans ev_or.symm⟩

theorem Internal.not (h : Internal P) : Internal (fun x => ¬ P x) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨fun x => ¬p x, fun x => (not_congr (hp x)).trans ev_not.symm⟩

namespace Gδ

theorem ev (p : Hy (α → Prop)) : Gδ (fun x : Hy α => Ev (p x)) :=
  ⟨fun _ => p, fun _ => ⟨fun h _ => h, fun h => h 0⟩⟩

theorem congr (h : Gδ P) (e : ∀ x, P x ↔ Q x) : Gδ Q :=
  h.imp fun _ hp x => (e x).symm.trans (hp x)

theorem and (h : Gδ P) (g : Gδ Q) : Gδ (fun x => P @x ∧ Q @x) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  exact ⟨fun n x => p n x ∧ q n x, fun _ => by simp only [hp, hq, ev_and, forall_and]⟩

theorem ball {B : Hy β → Prop} {q : Hy α → Hy β → Prop} (hb : Internal B)
    (hq : Gδ (fun z : Hy (α × β) => q z.1 z.2)) :
    Gδ (fun x => ∀ y, B @y → q @x @y) := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨p, hp⟩ := hq
  refine ⟨fun n x => ∀ y, b y → p n (x, y), fun x => ⟨fun h n => ?_, fun h y hy => ?_⟩⟩
  · exact ev_forall.mpr fun y => ev_imp.mpr fun hy =>
      (hp (x, y)).mp (h y ((hb y).mpr hy)) n
  · exact (hp (x, y)).mpr fun n => ev_imp.mp ((h n).all y) ((hb y).mp hy)

theorem ball₂ {B C : Hy β → Prop} {q : Hy α → Hy β → Prop}
    (hb : Internal B) (hc : Internal C)
    (hq : Gδ (fun z : Hy (α × β) => q z.1 z.2)) :
    Gδ (fun x => ∀ y, B @y → C @y → q @x @y) :=
  (ball (q := q) (hb.and hc) hq).congr (fun _ => forall_congr' fun _ => and_imp)

theorem all_nat {q : Hy α → ℕ → Prop} (hq : ∀ i, Gδ (fun x => q @x i)) :
    Gδ (fun x => ∀ i, q @x i) := by
  choose p hp using hq
  refine ⟨fun n => p n.unpair.1 n.unpair.2, fun x => ⟨fun h n => ?_, fun h i => ?_⟩⟩
  · exact (hp _ x).mp (h _) _
  · exact (hp i x).mpr fun n => by simpa only [Nat.unpair_pair] using h (Nat.pair i n)

theorem all_bool {q : Hy α → Bool → Prop} (hq : ∀ i, Gδ (fun x => q @x i)) :
    Gδ (fun x => ∀ i, q @x i) :=
  ((hq false).and (hq true)).congr fun _ => Bool.forall_bool.symm

theorem saturate (hp : Gδ P) (q : Hy (ℕ → α → Prop))
    (h : ∀ n, ∃ x : Hy α, P x ∧ ∀ k ≤ n, Ev (q k x)) :
    ∃ x : Hy α, P x ∧ ∀ k : ℕ, Ev (q k x) := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨x, hx⟩ := sat (fun k x => p k x ∧ q k x) (by
    intro n
    obtain ⟨x, hx, hq⟩ := h n
    have hall : Ev (∀ k : Set.Iic n, p k x ∧ q k x) :=
      ev_forall_fin.mpr fun k => ((hp x).mp hx k).and (hq k k.2)
    exact hall.mono fun h => ⟨x, fun k hk => h ⟨k, hk⟩⟩)
  exact ⟨x, (hp x).mpr fun k => (ev_and.mp (hx k)).1, fun k => (ev_and.mp (hx k)).2⟩

variable {ω : Scale}

theorem saturate_small {P : Hy ℝ → Hy α → Prop}
    (hp : Gδ (fun z : Hy (ℝ × α) => P z.1 z.2))
    (h : ∀ r : Hy ℝ, 1 ≲[ω.poly] r → ∃ x, P r x) :
    ∃ r : Hy ℝ, r ≺[ω.poly] 1 ∧ ∃ x, P r x := by
  obtain ⟨z, hz, hr⟩ := hp.saturate (fun k z => ω.K ^ k * |z.1| < |1|) (by
    intro n
    obtain ⟨x, hx⟩ := h ((ω.K ^ (n + 1))⁻¹) (by ugrow [ω.Kpow_poly (n + 1)])
    refine ⟨((ω.K ^ (n + 1))⁻¹, x), hx, fun k hk => ?_⟩
    filter_upwards [ω.huge.one_lt] with _ hK
    have hn := pow_pos (one_pos.trans hK) (n + 1)
    simp only [abs_one, abs_of_pos (inv_pos.mpr hn), ← div_eq_mul_inv]
    exact (div_lt_one hn).mpr (pow_lt_pow_right₀ hK (Nat.lt_succ_iff.mpr hk)))
  exact ⟨z.1, ω.negl_iff.mpr hr, z.2, hz⟩

theorem sub (ω : Scale) (u v : Hy (α → ℝ)) :
    Gδ (fun x : Hy α => u x ≲[ω.sub] v x) := by
  refine ⟨fun n x => |u x| ≤ ω.K ^ (1 / (n + 1:ℝ)) * |v x|, fun x =>
    ω.sub_iff.trans ⟨fun h n => h _ (by positivity), ?_⟩⟩
  intro h ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [h n, ω.huge.one_lt] with _ h hK
  exact h.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hK.le hn.le)
    (abs_nonneg _))

theorem jets {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ω : Scale) (r : Hy (α → ℝ)) (f : Hy (α → E → F)) (z : Hy (α → E)) :
    Gδ (fun x : Hy α => AllJetAt ω.sub (r x) (f x) (z x)) := by
  unfold AllJetAt
  refine all_nat fun n => ((ev (fun x => ContDiffAt ℝ n (f x) (z x))).and
      (sub ω (fun x => jnorm n (f x) (z x)) r)).congr fun _ =>
        ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.cd, h.bound⟩⟩

end Gδ

structure ClosedWindow (W : Window) : Prop where
  under : Internal W.under
  core i : Internal (W.core i)

namespace ClosedWindow

variable {W : Window} (h : ClosedWindow W)
include h

theorem low : Internal W.Low := h.under.and (.ev W.lower)

theorem band : Internal W.Band := h.under.and (.ev W.band)

theorem here (i) : Internal (W.Here i) := by
  cases i
  · exact h.under
  · exact h.low.or h.band

variable {E : Type*}

theorem holds (q : Hy (α → Bool → V 5 → Prop)) :
    Gδ (fun x : Hy α => W.Holds (q x)) := by
  unfold Window.Holds
  apply Gδ.all_bool
  intro i
  apply Gδ.ball (h.here i)
  exact .ev (fun p : α × V 5 => ∀ᶠ y in 𝓝 p.2, q p.1 i y)

theorem initial (f : Hy (α → Bool → V 5 → E)) (c : Hy (V 4 → E)) :
    Gδ (fun x : Hy α => W.Initial (f x) c) :=
  .all_bool fun i => .ball₂ (h.here i) (.ev (fun z : V 5 => z 0 = 0))
    (.ev fun p : α × V 5 => f p.1 i p.2 = c (sp p.2))

theorem supported [Zero E] (f : Hy (α → Bool → V 5 → E)) :
    Gδ (fun x : Hy α => W.Supported (f x)) :=
  .all_bool fun i => .ball₂ (h.here i) (h.core i).not
    (.ev fun p : α × V 5 => f p.1 i =ᶠ[𝓝 p.2] fun _ => 0)

theorem bounds [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : Scale) (r : Hy (α → ℝ)) (wt : Hy (V 5 → ℝ)) (f : Hy (α → Bool → V 5 → E)) :
    Gδ (fun x : Hy α => W.Bounds ω.sub (r x) wt (f x)) := by
  suffices g : Gδ (fun x : Hy α =>
      (∀ z : Hy (V 5), W.under z → AllJetAt ω.sub (r x) (f x false) z) ∧
      (∀ z : Hy (V 5), W.Low z → Ev (f x true =ᶠ[𝓝 z] f x false)) ∧
      (∀ z : Hy (V 5), W.Band z → W.ScaledAt ω.sub (r x * wt z)
        (fun y => f x true y - f x false y) z)) from
    g.congr fun _ => ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩
  refine .and (.ball h.under ?_) (.and (.ball h.low ?_) (.ball h.band ?_))
  · exact .jets ω (fun p : α × V 5 => r p.1) (fun p => f p.1 false) (·.2)
  · exact .ev (fun p : α × V 5 => f p.1 true =ᶠ[𝓝 p.2] f p.1 false)
  · exact .jets ω (fun p : α × V 5 => r p.1 * wt p.2)
      (fun p y => f p.1 true (p.2 + W.L p.2 * y) - f p.1 false (p.2 + W.L p.2 * y)) (fun _ => 0)

end ClosedWindow

namespace Kit

variable {ι : Type} [Fintype ι] (d : Kit ι)

theorem good_closed {W : Window} (h : ClosedWindow W) (τ : Bool) :
    Gδ (fun z : Hy (ℝ × Test ι) => d.GoodTest W τ z.1 z.2) := by
  let φ : ℝ × Test ι → Bool → V 5 → ℝ := fun z => z.2.φ
  let r : ℝ × Test ι → Bool → V 5 → ι → ℂ := fun z => z.2.r
  have hp := h.bounds d.ω (fun _ => d.ω.K⁻¹ * d.ρ) d.W.wHJ
    (fun z i y => φ z i y - d.Ψ i y)
  have ha := h.bounds d.ω (fun _ => 1) d.W.w1 (fun z => r z)
  have he := h.bounds d.ω (fun z : ℝ × Test ι => z.1) d.W.w2 (fun z => z.2.residual)
  have hs := h.supported (fun z => r z)
  have hi := (h.initial (fun z => φ z) d.ξ).and (h.initial (fun z => r z) d.c)
  have hq := h.holds (fun z i y =>
    equation τ d.P.σ d.b (d.physical i) (oscillate d.b (φ z i) (r z i)) y =
      carrier d.b (φ z i y) • z.2.residual i y)
  exact ((hp.and ha).and (hi.and (hs.and (he.and hq)))).congr fun _ =>
    ⟨fun ⟨⟨p, a⟩, ⟨i, j⟩, s, e, q⟩ => ⟨p, a, i, j, s, e, q⟩,
     fun ⟨p, a, i, j, s, e, q⟩ => ⟨⟨p, a⟩, ⟨i, j⟩, s, e, q⟩⟩

/-! ## Narrow to a disk -/

/-- Stay in the disk of three radii. -/
def Disc (R : Hy ℝ) (z : Hy (V 5)) : Prop :=
  d.P.Here z ∧ Ev (d.P.dist z ≤ 3 * R)

/-- Narrowed window. -/
def disc (R : Hy ℝ) : Window :=
  { d.focus with
    under := d.Disc R
    core := fun _ z => Ev (d.P.dist z ≤ R) }

theorem closed_disc (R) : ClosedWindow (d.disc R) where
  under := (Internal.ev (fun z : V 5 => z 0 ∈ Set.Icc 0 d.P.H)).and
    (.ev fun z => d.P.dist z ≤ 3 * R)
  core _ := .ev fun z => d.P.dist z ≤ R

structure Radius (R : Hy ℝ) : Prop where
  pos : Ev (0 < R)
  small : R ≺ 1
  halo_under (z : Hy (V 5)) : d.P.Halo z → d.W.under z
  core (i) (z : Hy (V 5)) :
    d.W.Here i z → d.W.core i z → d.P.Halo z → Ev (d.P.dist z ≤ R)
  kick : Ev (∀ x ∈ tsupport d.c, ‖x - d.P.x 0‖ ≤ R)

theorem radius (ht : d.W.Tight d.P) (hc : Kick d.ω.sub (d.P.x 0) d.c) :
    ∃ R, d.Radius R := by
  obtain ⟨r, hr, hr', hc⟩ := hc.radius
  obtain ⟨s, hs, hs', h⟩ := ht.core
  refine ⟨r + s, ⟨by ugrow [hr, hs], by ugrow [hr', hs'], ht.under, ?_, ?_⟩⟩
  · exact fun i z hz hg hp => ((h i z hz hg hp).and hr).mono fun ⟨a, b⟩ =>
      a.trans (le_add_of_nonneg_left b.le)
  · exact (hc.and hs).mono fun ⟨a, b⟩ x hx => (a x hx).trans (le_add_of_nonneg_right b.le)

variable {d} {z : Hy (V 5)} {R : Hy ℝ} {i : Bool}

theorem Disc.band (h : d.Disc R z) (hb : d.W.Band z) : (d.disc R).Band z := ⟨h, hb.2⟩

theorem Disc.low (h : d.Disc R z) (hl : d.W.Low z) : (d.disc R).Low z := ⟨h, hl.2⟩

theorem to_disc (h : (d.disc R).Here i z) : d.Disc R z := by
  cases i
  · exact h
  · exact Or.elim h (·.1) (·.1)

namespace Radius

variable (h : d.Radius R)
include h

theorem halo (hz : d.Disc R z) : d.P.Halo z := by
  have nn : Ev (0 ≤ d.P.dist z) := .of_forall (norm_nonneg _)
  exact ⟨hz.1, by ugrow [nn, hz.2, h.small]⟩

theorem under (hz : d.Disc R z) : d.W.under z := h.halo_under _ (h.halo hz)

theorem low (hz : (d.disc R).Low z) : d.W.Low z := ⟨h.under hz.1, hz.2⟩

theorem band (hz : (d.disc R).Band z) : d.W.Band z := ⟨h.under hz.1, hz.2⟩

theorem here (hz : (d.disc R).Here i z) : d.W.Here i z := by
  cases i
  · exact h.under hz
  · exact Or.imp h.low h.band hz

theorem bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {r : Hy ℝ} {wt : Hy (V 5 → ℝ)} {f : Pair E}
    (g : d.focus.Bounds b r wt f) : (d.disc R).Bounds b r wt f where
  under z hz := g.under z (h.under hz)
  low z hz := g.low z (h.low hz)
  band z hz := g.band z (h.band hz)

variable {τ : Bool}

theorem narrow {ε : Hy ℝ} {t : Hy (Test ι)}
    (g : d.GoodTest d.focus τ ε t) : d.GoodTest (d.disc R) τ ε t where
  phase := h.bounds g.phase
  amp := h.bounds g.amp
  error := h.bounds g.error
  eq i z hz := g.eq i z (h.here hz)
  start_phase i z hz := g.start_phase i z (h.here hz)
  start_amp i z hz := g.start_amp i z (h.here hz)
  supp i z hz hn := g.supp i z (h.here hz) (fun hc =>
    hn (h.core i z (h.here hz) hc (h.halo (to_disc hz))))

/-- A negligibly accurate solution. -/
theorem saturated (ht : τ = true → d.W.Flat) :
    ∃ ε : Hy ℝ, ε ≺[d.ω.poly] 1 ∧ ∃ t, d.GoodTest (d.disc R) τ ε t :=
  Gδ.saturate_small (P := d.GoodTest (d.disc R) τ) (d.good_closed (d.closed_disc R) τ)
    (fun _ hr => (d.solution ht hr).imp fun _ => h.narrow)

end Radius
end Kit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine
