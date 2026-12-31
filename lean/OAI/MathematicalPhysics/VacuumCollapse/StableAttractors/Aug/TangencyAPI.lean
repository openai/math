module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Tangency
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Poly
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SecondRobustRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Jet.Variation -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Test families and uniqueness

These results are used for the derivative of the path self-map, to
recognize solutions of the linearized equations or approximate solutions,
and to rule out kernel elements, also approximately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
open scoped Accelerate FastAdditive
public section
noncomputable section

open Set Filter Topology
open Source (Config)
open Aug.Jet -- internal

variable {c : Config} [c.Ready]

namespace Play

variable {p : Play c} {a : ℝ} {free : Bool}

/-- Differentiate a test family over one block. -/
theorem Test.tangency {u : Feed ℝ} {q}
    (h : p.Test (Icc a (a+p.L)) u q)
    (hp : p.Host) (hw : p.Window free a (a+p.L)) (hu : u.Reg (6*c.W)) :
    p.Tangency free (Icc a (a+p.L)) u q := /-impl-/ by
  let I := Icc a (a+p.L)
  have b := host_base hp I
  have hwave : EqOn (p.law.F p.g) p.force (p.lab I) :=
    hp.solves.sol.wave.mono (Play.lab_restrict (subset_univ _))
  have hR := reads_host hp (canRead_window hp.stage.pos hw)
  have hf : Plot p I u q :=
    ⟨⟨b.stage, b.feed, b.ok, b.reg.lower b.lo, le_rfl, b.lo⟩,
      hu, (hp.stage.lip_Icc (lt_add_of_pos_right _ hp.stage.pos)).uniqueDiffOn,
      h.stage, h.feed, h.base, h.slots, h.field⟩
  exact hf.tangency hp.settings hwave hR (fun _ ht => h.exact.mono fun _ he => he _ ht)

-- begin internal

omit [c.Ready] in
private lemma univ_unique (p : Play c) (h : p.Valid) : UniqueDiffOn ℝ (p.slab univ) := by
  have he : p.slab univ = p.D := by ext; simp [Stage.slab]
  rw [he]; exact h.lip.uniqueDiffOn

-- end internal

/-- Differentiate on the full line. Requires neither a high-regularity host nor
literally using the dot-run as representative; also differentiates the cusp. -/
theorem test_univ (hv : p.Valid) (hs : p.Settings) (hg : p.feed.Good c) (hp : p.Sol univ)
    (hper : p.Periodic)
    {u : Feed ℝ} (hu : u.Reg (6*c.W)) {q : ℝ → Play c}
    (stage : ∀ᶠ r in 𝓝 0, (q r).toStage = p.toStage)
    (feed : ∀ᶠ r in 𝓝 0, (q r).feed = p.feed + r • u)
    (base : p.Same univ p.path (q 0).path)
    (slots : ∀ t, CAt (6*c.W : ℕ) (fun a => (q a.1).slots a.2) (0, t))
    (field : ∀ y, y ∈ p.lab univ → CAt (6*c.W : ℕ) (fun a => (q a.1).g a.2) (0, y))
    (he : ∀ t, ∀ᶠ r in 𝓝 0, HasDerivAt (q r).slots ((q r).velocity t) t)
    {x : Run c ℝ} (hx : p.Reg univ c.W x) (same : p.Same univ x (dot q)) :
    (∀ t, HasDerivAt x.slots (p.linVelocity u x t) t) ∧
    (∀ y ∈ p.slab univ, HasDerivAt (fun r => p.defect false (q r) y)
      (p.linDefect false u x (p.phi y)) 0) ∧
    (∀ y, HasDerivAt (fun r => (q r).cusp y) (p.linCusp u x y) 0) := /-impl-/ by
  have b := sol_base hv hg hp
  have hf : Plot p univ u q :=
    ⟨b, hu, univ_unique p hv, stage, feed, base, fun t _ => slots t, field⟩
  have hR := reads_periodic (free := false) b hs hper (canRead_univ _ _)
  refine ⟨fun t => ?_, fun _ => hf.defect hp.wave hR hx same, fun y => ?_⟩
  · have he' : x.slots = (dot q).slots := funext fun _ => same.slots trivial
    rw [b.L_congr (smoothBase hs) hx hf.small same hf.unique trivial, he']
    exact hf.motion (smoothBase hs) trivial (he _)
  · rw [(b.LC_eq hu.profile hx (z := y) trivial).self_of_nhds, cusp_test b same trivial]
    exact hf.cusp_d trivial

/-- Host version on the full line, with snapshot derivative. -/
theorem Host.tangency_univ (hp : p.Host) {u : Feed ℝ} (hu : u.Reg (6*c.W))
    {q : ℝ → Play c}
    (stage : ∀ᶠ r in 𝓝 0, (q r).toStage = p.toStage)
    (feed : ∀ᶠ r in 𝓝 0, (q r).feed = p.feed + r • u)
    (base : p.Same univ p.path (q 0).path)
    (slots : ∀ t, CAt (6*c.W : ℕ) (fun a => (q a.1).slots a.2) (0, t))
    (field : ∀ y, y ∈ p.lab univ → CAt (6*c.W : ℕ) (fun a => (q a.1).g a.2) (0, y))
    (he : ∀ t, ∀ᶠ r in 𝓝 0, HasDerivAt (q r).slots ((q r).velocity t) t) :
    p.Tangency false univ u q := /-impl-/ by
  have hf : Plot p univ u q :=
    ⟨sol_base hp.stage hp.feed hp.solves.sol, hu, univ_unique p hp.stage, stage, feed, base,
      fun t _ => slots t, field⟩
  exact hf.tangency hp.settings hp.solves.sol.wave
    (reads_host hp (canRead_univ _ _)) (fun _ _ => he _)

/-- Snapshots agree up to extensions. -/
theorem Sol.snap {q : Play c} {a b : ℝ}
    (hp : p.Sol (Icc a b)) (hs : p.Valid) (hu : p.feed.Good c) (hab : a < b)
    (hstage : q.toStage = p.toStage) (hf : q.feed = p.feed)
    (h : p.Same (Icc a b) p.path q.path)
    (hr : p.Reg (Icc a b) c.W q.path)
    {t} (ht : t ∈ Icc a b) :
    Snap.Agree (p.slice t) (p.snap t) (q.snap t) := /-impl-/
  Copy.snap ⟨hstage, hf, h, hr⟩ (sol_base hs hu hp) (hs.lip_Icc hab).uniqueDiffOn ht

/-- Uniqueness modulo domain, without seam regularity. -/
theorem Host.linear_unique (hp : p.Host) {b : ℝ} {u : Feed ℝ} {x y : Run c ℝ}
    (hab : a < b) (hw : p.Window free a b) (hu : Source.Valid u.profile)
    (hx : p.LinWith free (Icc a b) u x)
    (hy : p.LinWith free (Icc a b) u y)
    (h₀ : Snap.Agree (p.slice a) (p.linSnap u x a) (p.linSnap u y a)) :
    p.Same (Icc a b) x y := /-impl-/ by
  have hd := hx.sub hy hp (Play.canRead_window hp.stage.pos hw)
  rw [sub_self] at hd
  have hs := snap_diff hp hu hx.reg hy.reg (left_mem_Icc.mpr hab.le) h₀
  have h : TestSlab growth p.toStage p free a b (x-y) :=
    ⟨fixed_var hp isCompact_Icc hd.reg hd.slots, fixed_small hs, PolyHost.of_const hp _,
      ⟨_, sub_pos.mpr hab, .all rfl⟩, .all hw, fun _ hz =>
        Scale.Negl.zero.congr (hz.mono fun a => (LWave hd a).symm)⟩
  exact ⟨fun t ht => sub_eq_zero.mp (exact_zero (h.motion_negl (t := t) (.all ht))),
    fun z hz => sub_eq_zero.mp (exact_zero (h.metric (z := z) (.all hz)))⟩

end Play

set_option linter.unusedVariables false in -- stronger assumptions kept for API stability
/-- Negligible residual and initial snapshot implies negligible aligned
variation on domain. -/
theorem PolyHost.linear_unique {K : Scale} {s : Stage} {p : ℋ (Play c)}
    (hp : PolyHost K s p) (hhost : Ev p.Host)
    {a : ℋ ℝ} {free : Bool} {x : ℋ (Run c ℝ)}
    (ha : Ev (a ∈ s.block)) (hw : Ev (p.Window free a (a+s.L)))
    (hr : Ev (p.Reg (Icc a (a+s.L)) (5*c.W) x))
    (hz : Ev (∀ t ∈ Icc a (a+s.L), HasDerivAt x.slots (p.linVelocity 0 x t) t))
    (he : ∀ y : ℋ (X 4), Ev (y ∈ p.lab (Icc a (a+s.L))) →
      K.Negl (p.linDefect free 0 x y))
    (hm : ∀ y : ℋ (X 4), Ev (y ∈ p.lab (Icc a (a+s.L))) →
      ∀ w : List (Fin 4), w.length ≤ 2*c.W → K.Modt (pds w x.g y))
    (hmz : ∀ t : ℋ ℝ, Ev (t ∈ Icc a (a+s.L)) →
      ∀ w : List Unit, w.length ≤ 2*c.W → K.Modt (pds w x.slots t))
    (h₀ : K.Negl (x.slots a))
    (h₀' : ∀ y : ℋ (X 3), Ev (y ∈ s.slice a) → K.Negl ((p.linSnap 0 x a).pair y))
    {y : ℋ (X 4)} (hy : Ev (y ∈ s.slab (Icc a (a+s.L)))) :
    K.Negl (p.linG x y) := /-impl-/ by
  have hl : c.W ≤ 2*c.W := by omega
  have hk : c.W ≤ 5*c.W := by omega
  have h : TestSlab K s p free a (a+s.L) x :=
    ⟨⟨hp.toPolyBase,
      fun _ hz => J.of_mod ((hr.and hz).mono fun h => (h.1.g _ h.2).lower (Nat.cast_le.mpr hk))
        (fun w hw => hm _ hz w (hw.trans hl)),
      fun _ ht => J.of_mod ((hr.and ht).mono fun h => (h.1.slots _ h.2).lower (Nat.cast_le.mpr hk))
        (fun w hw => hmz _ ht w (hw.trans hl)), hz⟩,
      ⟨h₀, fun z hz => h₀' z (by
        evt [hp.stage, hz] with e hz
        rwa [← e])⟩, hp, ⟨s.L, hp.valid.pos, .all (by intro; ring)⟩, hw,
      fun _ hz => (he _ hz).congr (.all (by intro; exact sub_zero _))⟩
  exact h.aligned (by
    evt [hp.stage, hy] with e hy
    rwa [e])

/-- Passing negligible metric and slot variation to the remainder. -/
theorem PolyBase.negl_linTail {K : Scale} {s : Stage} {p : ℋ (Play c)}
    (hp : PolyBase K s p) {b : ℋ ℝ} {x : ℋ (Run c ℝ)} {u : ℋ (Feed ℝ)}
    (hr : Ev (p.Reg {b} c.W x))
    (hu : Ev (u.speed = 0 ∧ u.profile = 0)) {j : ℕ} (hj : j ≤ c.W)
    (hg : ∀ y : ℋ (X 4), Ev (y ∈ p.lab {b}) → K.Negl (tape j x.g y))
    (hz : K.Negl (tape j x.slots b))
    {y : ℋ (X 4)} (hy : Ev (y ∈ p.slab {b})) :
    K.Negl (tape j (p.linTail u x) y) := /-impl-/ by
  have bkg : Back K s p := hp
  have hbase := bkg.base {b}
  have hf (w : ℋ (X 4)) (hw : Ev (w ∈ p.lab {b})) : JN K j x.g w :=
    J.of_neg ((hr.and hw).mono fun h => (h.1.g _ h.2).lower (Nat.cast_le.mpr hj)) (hg _ hw)
  have ht := bkg.lt hj (hy.mono fun h => h.1) (hf _ (hy.mono fun h => lab_in _ h))
    (hf _ ((hbase.and hy).mono fun h => h.1.ray_mem h.2.2))
    ((J.of_neg (hr.mono fun h => (h.slots b rfl).lower (Nat.cast_le.mpr hj)) hz).move
      (hy.mono fun h => h.2))
  refine (ht.congr ?_).ntape
  evt [hbase, hr, hy, hu] with hb hr hy hu
  have he : Jet.LT p u x = Jet.LT p 0 x := by
    unfold Jet.LT LC LA Feed.rates
    rw [hu.1, hu.2]
    rfl
  rw [← he]
  exact hb.LT_eq (by rw [hu.2]; exact .zero) hr hy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
