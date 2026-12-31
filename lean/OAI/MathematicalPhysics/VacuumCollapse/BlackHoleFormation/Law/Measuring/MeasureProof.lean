module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Measuring.MeasureEstimate
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KBound
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.HorizonInterior
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.DeckAPI

import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Line.MeasureCuts
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Grid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Cutoffs for both experiments

Invert the price sequence at the log calibration depth, with a fixed
offset. By the chamber estimate there is transmission at the returned
index, but no transmission if trying from a certain bounded number of periods
deeper. So in the two chambers, accepted signals come from no deeper
than this. Conversely in chamber I all events are accepted down to
just short of this depth. This gives the `Cut`s used for both measurements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Measuring

set_option autoImplicit false
noncomputable section

section
open SmoothBranching
open scoped SmoothBranching.RealArith
open Physical Set Filter Real SmoothBranching.World
open scoped Topology

/-! ## Inverting the transmission cutoff -/

lemma transition [Chamber.API] {l : Line} (g : l.Base) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) :
    ∃ (n : ℝ → ℕ) (U : ℝ) (k : ℕ), map n atTop = atTop ∧
    ∀ᶠ d in atTop, |d - l.B (n d)| ≤ U ∧
      ∀ {S f T}, Calibration.Rate S l.c f l.z δ M d T →
        Chamber.reach l.c (arrivalSet S f T) (n d) ∧
        ¬ Chamber.reach l.c (arrivalSet S f T) (n d + k) := by
  obtain ⟨C, hC, cmp⟩ := Chamber.API.compare g.market g.premium hδ hM
  obtain ⟨n, U, visits, path⟩ := g.steps.inverse C
  obtain ⟨c, hc, _, slope⟩ := g.steps.slope
  obtain ⟨k, hk⟩ := (tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually
    (eventually_gt_atTop (U+C)) |>.exists
  have high : Tendsto n atTop atTop := visits.le
  have later : Tendsto (fun d => n d + k) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right ..) high
  refine ⟨n, U, k, visits, ?_⟩
  filter_upwards [path, high.eventually cmp, high.eventually slope, later.eventually cmp]
    with d p near s far
  refine ⟨(abs_of_nonneg (hC.le.trans p.1)).trans_le p.2, ?_⟩
  intro S f T r
  refine ⟨(near d _).2 r.lower (le_sub_iff_add_le'.mp p.1), fun no => ?_⟩
  have gap := (s _ (Nat.le_add_right _ k)).1
  rw [Nat.cast_add, add_sub_cancel_left] at gap
  rarith [p.2, hk, gap, (far d _).1 r.upper no]

section
open SmoothBranching.ADS.Star (Core)
variable {S : Scene} {c : Core} {f : V 4 → S.N} {T : Set S.N}
variable {δ M d : ℝ} {z : V 3}

lemma weaken {δ' M'} (small : δ ≤ δ') (big : M' ≤ M)
    (r : Calibration.Rate S c f z δ' M' d T) : Calibration.Rate S c f z δ M d T where
  subset := r.subset
  upper _ hp zero q x := (r.upper _ hp zero (q.trans small) x).trans
    (mul_le_mul_of_nonneg_right big (neg_nonneg.mpr hp.2.le))
  lower _ hp zero q eq lt := r.lower _ hp zero (q.trans small) eq
    ((mul_le_mul_of_nonneg_right big (exp_pos _).le).trans_lt lt)

/-! ## Cut implications from early records -/

variable {n : ℕ} {K : ℝ}
variable (e : EarlyRecord S c f c.T 1 K) (ht : T ⊆ S.D \ S.R)
include e ht

lemma reach_of_E
    {p} (hp : p ∈ Chamber.pre c) (hp₀ : p 0 ≤ -(n * c.T))
    (a : Accepted S T (f (switch p))) :
    Chamber.reach c (arrivalSet S f T) n := by
  obtain ⟨x, hx, sig⟩ := a
  obtain ⟨q, cross, hq, tail⟩ := e.liftE hp (ht hx) sig
  exact ⟨p, q, hp₀, cross, hq, x, hx, tail⟩

lemma reach_of_I
    {p} (hp : p ∈ iCoords) (hp₀ : n * c.T ≤ p 0)
    (a : Accepted S T (f p)) :
    Chamber.reach c (arrivalSet S f T) n := by
  obtain ⟨x, hx, sig⟩ := a
  obtain ⟨q, hq, hq₀, _, tail⟩ := e.liftArrowI hp (ht hx) sig
  exact reach_of_E e ht hq (hq₀.trans (neg_le_neg hp₀)) ⟨x, hx, tail⟩

lemma send
    (r : Chamber.reach c (arrivalSet S f T) n)
    {p} (hp : p ∈ iCoords) (hp₁ : c.T ≤ p 0) (hp₂ : p 0 ≤ n * c.T - 2 * c.T) :
    Accepted S T (f p) := by
  obtain ⟨s, q, hs, cross, hq, x, hx, a⟩ := r
  unfold seam at hs
  exact ⟨x, hx, e.lower cross hq (ht hx) a hp hp₁ (by rarith [hp₂, hs])⟩

lemma early (no : ¬ Chamber.reach c (arrivalSet S f T) n)
    {p} (hp : p ∈ iCoords) (a : Accepted S T (f p)) : p 0 ≤ n * c.T :=
  le_of_not_gt fun hi => no (reach_of_I e ht hp hi.le a)

end

/-! ## Upper bound -/

lemma upper {l : Line} (g : l.Base) (K J : ℝ) :
    ∃ C, ∀ {S f}, EarlyRecord S l.c f l.c.T 1 K → LateBound S J →
      ∀ {T n}, T ⊆ S.D \ S.R → ¬ Chamber.reach l.c (arrivalSet S f T) n →
      ∀ x ∈ S.R, Accepted S T x → log (1 + |S.g.kretsch x|) ≤ 4 * l.L * n + C := by
  have log_le (k : ℝ) : log (1 + |k|) ≤ |k| := by
    simpa using log_le_sub_one_of_pos (show 0 < 1 + |k| by positivity)
  obtain ⟨Ci, i⟩ := g.range.i
  obtain ⟨Ce, out⟩ := g.range.e
  obtain ⟨C, hK, hJ, hCi, hCe⟩ : ∃ C, K ≤ C ∧ J ≤ C ∧ Ci ≤ C ∧ Ce ≤ C :=
    ⟨max K (max J (max Ci Ce)), by simp⟩
  refine ⟨C, ?_⟩
  rintro S f e late T n sub no x ⟨hD, hW⟩ a
  unfold Line.L
  by_cases hx : x ∈ f '' iCoords
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [e.kretschI p hp, Lor.scale_one]
    exact (i p hp).trans (by rarith [hCi, early e sub no hp a * g.rate])
  by_cases hy : x ∈ (f ∘ switch) '' Chamber.pre l.c
  · obtain ⟨p, hp, rfl⟩ := hy
    have ht : -(n * l.c.T) < p 0 := lt_of_not_ge fun ht => no (reach_of_E e sub hp ht a)
    rw [Function.comp_apply, e.kretschE p hp, Lor.scale_one]
    exact (out p hp.1).trans (by rarith [hCe, ht * g.rate])
  refine (log_le _).trans (le_add_of_nonneg_of_le ?_ ?_)
  · have := g.rate
    have := g.period
    positivity
  rcases hD with hE | hL
  · exact (e.bounded ⟨hE, hW⟩ hx hy).trans hK
  · exact (late x ⟨hL.1, hW⟩).trans hJ

/-! ## Reading a line with uniform bounds -/

section Late
open Kerr

lemma germ {g : Lor (flat 4)} {m} {z : V 4}
    (h : g.mat =ᶠ[𝓝 z] m) :
    g.kretsch z = Coord.K m z := by
  rw [Lor.kretsch, Mfd.riemann_flat, Coord.riemann_congr h, h.eq_of_nhds]
  rfl

variable [Deck.API] [KAPI] [KBoundAPI]

lemma late {S : Scene} {D : Deck S} (h : D.Ok) {d : Backdrop}
    (m : D.m = d.cyl.g) {K : ℝ}
    (bound : ∀ z ∈ Cylinder, |Coord.K (physical d.g) z| ≤ K) :
    LateBound S ((D.R ^ 2)⁻¹ ^ 2 * K) := by
  intro p hp
  obtain ⟨z, hz, rfl⟩ := h.late_eq ▸ hp.1
  have hx := (h.W_symm hz).mp hp.2
  have hc : z ∈ Cylinder := Backdrop.mem_cylinder (d := d) hz.1 hx
  obtain ⟨_, incl, _, iso⟩ := h.iso_phys
  have agree : D.phys.mat =ᶠ[𝓝 z] (D.R ^ 2) • physical d.g := by
    filter_upwards [continuous_x.continuousAt (lt_mem_nhds hx)] with y hy
    change (D.R ^ 2) • ((x y)⁻¹ ^ 2 • D.m y) =
      (D.R ^ 2) • (((x y)^2)⁻¹ • d.g y)
    rw [m, d.cyl_g_eq hy, inv_pow]
  rw [KAPI.kretsch_iso (iso.toLocalIso.of_le (by decide))
      (h.regular.of_le (by decide)) (incl ⟨hz, hx⟩),
    germ agree, K_smul _ _ (pow_ne_zero _ h.R_pos.ne'), abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (bound _ hc) (sq_nonneg _)

end Late

variable {t : Team} {y : V 3}
local notation "atGap" => t.sample y

def allowed (t : Team) (y : V 3) (h : ℝ)
    (T : Set (t.sample y h).scene.N) : Set ((t.line y).s h).M :=
  let c := t.sample y h
  c.p.e '' {x ∈ c.scene.R | Accepted c.scene T x}

/-- Transfer of the scene estimates to the full solutions. -/
structure Read (t : Team) (y : V 3) (C h : ℝ) (T : Set (t.sample y h).scene.N) (n : ℕ) : Prop where
  prior : Chamber.reach t.a.c
    (arrivalSet (t.sample y h).scene (t.sample y h).s.seat.panel T) n →
    ∀ p ∈ Line.late t.a.c.T, p 0 ≤ t.a.c.T * n - 2 * t.a.c.T →
      (t.line y).place h p ∈ allowed t y h T
  upper : ¬ Chamber.reach t.a.c
    (arrivalSet (t.sample y h).scene (t.sample y h).s.seat.panel T) n →
    (∀ p ∈ Line.late t.a.c.T, (t.line y).place h p ∈ allowed t y h T →
      p 0 ≤ t.a.c.T * n) ∧
    (∀ x ∈ allowed t y h T,
      log (1 + |((t.line y).s h).g.kretsch x|) ≤ 4 * (t.line y).L * n + C)

def Reads (t : Team) (y : V 3) (C : ℝ) : Prop :=
  ∀ h ∈ Ico 0 (t.width y), ∀ T,
    T ⊆ (t.sample y h).scene.D \ (t.sample y h).scene.R →
      ∀ n, Read t y C h T n

lemma reads [Deck.API] [KAPI] [KBoundAPI] [Kerr.InteriorAPI] :
    ∃ U ∈ Backdrop.spinning, ∀ t : Team, t.OK → t.On U →
      ∀ y ∈ t.disk, (t.line y).Base → ∃ C, Reads t y C := by
  obtain ⟨L, _, cost⟩ := Kerr.InteriorAPI.kretsch
  refine ⟨_, Backdrop.spinning_le cost, ?_⟩
  intro t ok extra y hy g
  let f := (t.sample y 0).b
  let K := max t.a.Kmax f.Kmax
  let J := (f.R ^ 2)⁻¹ ^ 2 * L
  obtain ⟨C, sup⟩ := upper g K J
  refine ⟨C, ?_⟩
  intro h hh T sub n
  let c := t.sample y h
  have ready := ok.sample hy hh
  have zero := left_mem_Ico.mpr (ok.width_pos hy)
  have stable := (ok.route.series y hy).stationary (ok.dom hy hh).1 (ok.dom hy zero).1
  have e := ready.ready.record K (le_max_left ..)
    (stable.2.2.2.2.le.trans (le_max_right ..))
  have endgame : LateBound c.scene J := by
    unfold J
    rw [← show c.deck.R = f.R from stable.1]
    exact late ready.ready.deck (d := c.d) rfl (extra _ (ok.dom hy hh))
  constructor
  · intro r p hp time
    have inside := interior_subset hp.1
    exact ⟨_, ⟨e.rangeI inside, send e sub r inside hp.2.le (by rwa [mul_comm])⟩, rfl⟩
  · intro no
    constructor
    · rintro p hp ⟨x, ⟨hx, a⟩, he⟩
      have inside := interior_subset hp.1
      have eq := ready.restored.iso.injOn hx (e.rangeI inside) he
      rw [mul_comm]
      exact early e sub no inside (eq ▸ a)
    · rintro _ ⟨x, ⟨hx, a⟩, rfl⟩
      change log (1 + |c.p.g.kretsch (c.p.e x)|) ≤ _
      rw [KAPI.kretsch_iso (ready.restored.iso.toLocalIso.of_le (by decide))
        (ready.restored.regularM.of_le (by decide)) hx]
      exact sup e endgame sub no x hx a

lemma deadline (ok : t.OK) (hy : y ∈ t.disk) (a : sph 2) (u : ℝ) :
    {x | ((t.line y).s 0).sky.sendsChron x (u, a)} =
      allowed t y 0 {(atGap 0).deck.e (u, a)} := by
  have zero := left_mem_Ico.mpr (ok.width_pos hy)
  have full : ((t.line y).s 0).sky.Complete := ((ok.sample hy zero).sight.full (by simp)).1
  have dom : (u, a) ∈ ((t.line y).s 0).sky.dom := by
    show ↑u < ((t.line y).s 0).sky.last a
    rw [full]
    exact WithTop.coe_lt_top _
  ext x
  constructor
  · rintro ⟨_, z, hz, rfl, sig⟩
    exact ⟨z, ⟨hz, _, rfl, sig⟩, rfl⟩
  · rintro ⟨z, ⟨hz, _, rfl, sig⟩, rfl⟩
    exact ⟨dom, z, hz, rfl, sig⟩

/-! ## Applying calibration -/

variable [Chamber.API] {C : ℝ}

lemma bounded (s : Calibration.Segment t y) (g : (t.line y).Base) (r : Reads t y C) :
    ∀ h ∈ Ioo 0 (t.width y), (t.line y).Bounded h := by
  intro h hh
  obtain ⟨δ, hδ, M, hM, d, cal⟩ := s.hidden h hh
  obtain ⟨P, _, cmp⟩ := Chamber.API.compare g.market g.premium hδ hM
  obtain ⟨n, near, dear⟩ :=
    (cmp.and (g.steps.tendsto.eventually (eventually_gt_atTop (d + P)))).exists
  have hi := (r _ (Ioo_subset_Ico_self hh) _ cal.subset n).upper
    (fun sig => dear.not_ge ((near d _).1 cal.upper sig))
  refine ⟨exp (4 * (t.line y).L * n + C), fun x hx =>
    (le_add_of_nonneg_left (show (0 : ℝ) ≤ 1 from zero_le_one)).trans ?_⟩
  exact (log_le_iff_le_exp (by positivity)).mp (hi.2 _ hx)

lemma cuts (ok : t.OK) (hy : y ∈ t.disk) (s : Calibration.Segment t y)
    (g : (t.line y).Base) (r : Reads t y C) : (t.line y).Cuts := by
  obtain ⟨δ, hδ, M, hM, hide⟩ := s.peak
  obtain ⟨δ', hδ', M', _, stop⟩ := s.stop
  obtain ⟨n, U, k, visits, milestone⟩ :=
    transition g (lt_min hδ hδ') (hM.trans_le (le_max_left M M'))
  obtain ⟨A, price, time, level⟩ :
      ∃ A, U ≤ A ∧ t.a.c.T * k ≤ A ∧ 4 * (t.line y).L * k + C ≤ A :=
    ⟨max U (max (t.a.c.T * k) (4 * (t.line y).L * k + C)), by simp⟩
  refine ⟨n, A, visits, ?_⟩
  filter_upwards [milestone, hide, eventually_ge_atTop 0,
    tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds (ok.width_pos hy))]
    with d m hide' pos high
  have hit {h} (hh : h ∈ Ico 0 (t.width y)) {T}
      (rate : Calibration.Rate (atGap h).scene t.a.c (atGap h).s.seat.panel (t.line y).z
        (min δ δ') (max M M') d T) :
      (t.line y).Cut (allowed t y h T) (n d) A := by
    obtain ⟨reach, no⟩ := m.2 rate
    have up := (r _ hh T rate.subset _).upper no
    constructor
    · intro p
      exact (r _ hh T rate.subset _).prior reach p
    · intro p hp mem
      apply (up.1 p hp mem).trans
      rw [Nat.cast_add, mul_add]
      exact add_le_add_right time _
    · intro x hx
      apply (up.2 x hx).trans
      rw [Nat.cast_add, mul_add, add_assoc]
      exact add_le_add_right level _
  refine ⟨m.1.trans price,
    hit ⟨(exp_pos _).le, high⟩ (weaken (min_le_left ..) (le_max_left ..) hide'), ?_⟩
  intro a u hu
  rw [deadline ok hy]
  subst d
  exact hit (left_mem_Ico.mpr (ok.width_pos hy))
    (weaken (min_le_right ..) (le_max_right ..) (stop a u pos))

public lemma provide [Deck.API] [KAPI] [KBoundAPI] [Kerr.InteriorAPI]
    [Carrier.LevelAPI] [Lor.PathTheory] [Lor.PushAPI] : API where
  result := by
    obtain ⟨U, hU, line⟩ := reads
    refine ⟨U, hU, ?_⟩
    intro t ok extra y hy s l g
    obtain ⟨C, r⟩ := line t ok extra y hy g
    have c := cuts ok hy s g r
    exact ⟨bounded s g r, Line.band g c, fun _ _ _ _ _ e v => Line.results g c e v⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Main] attribute [instance] BlackHoleFormation.Law.Measuring.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Measuring
