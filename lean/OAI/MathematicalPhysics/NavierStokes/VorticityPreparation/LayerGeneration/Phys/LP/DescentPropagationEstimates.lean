module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.LP.Spires


open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Phys.LP

open Filter Set
open scoped Topology ContDiff FastVector

/-- Impulse m, vorticity w, tangent gauge g, tangent scalar B (gauge correction). -/
structure Bundle where
  m : Field R3
  w : Field R3
  g : Field R3
  B : Field ℝ

/-- Bounds in order: impulse (and tangent gauge), vorticity, scalar. -/
structure Bundle.Bounds (z : Bundle) (t : ℝ) (x : R3) (a b c : ℝ) : Prop where
  m : ‖z.m t x‖ ≤ a
  g : ‖z.g t x‖ ≤ a
  w : ‖z.w t x‖ ≤ b
  B : |z.B t x| ≤ c

lemma Bundle.Bounds.up {z : Bundle} {t : ℝ} {x : R3} {a b c a' b' c' : ℝ}
    (h : z.Bounds t x a b c) (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    z.Bounds t x a' b' c' :=
  ⟨h.m.trans ha, h.g.trans ha, h.w.trans hb, h.B.trans hc⟩

/-- Natural active scaling of the three bounds with depth R, up to factor K. -/
abbrev Bundle.active (z : Bundle) (t : ℝ) (x : R3) (K R : ℝ) :=
  z.Bounds t x (K / R ^ 2) (K / R) (K / R ^ 3)

/-- Tail bound with tail size a. -/
abbrev Bundle.tail (z : Bundle) (t : ℝ) (x : R3) (a : ℝ) := z.Bounds t x a a a

/-- Bundle equations and crude conditions for real descent, with prior velocity bounds. -/
structure Evolution (d : Rigging) (s : Segment) (σ : ℝ)
    (ν ν' : ℝ → ℝ) (v v' : Field R3) (z : Bundle) : Prop where
  segment : s.Good
  wind : Wind d s ν σ v
  regν' : ContinuousOnR ν' s.I
  diffν' : ∀ t ∈ s.I, |ν' t| ≤ σ ^ 2 / d.p.tierBudget 159000
  vel' : ∀ t ∈ s.I, ∀ x, ‖v' t x‖ ≤ d.R t ^ (-1.27 : ℝ)
  regm : CxPer 2 d.L z.m s.I
  regw : CxPer 2 d.L z.w s.I
  regg : CxPer 2 d.L z.g s.I
  regB : CxPer 2 d.L z.B s.I
  smallm : Small d.p s z.m
  smallw : Small d.p s z.w
  smallg : Small d.p s z.g
  smallB : Small d.p s z.B
  impulse : Impulses ν v 0 z.m s.I
  vorts : VorticityEquation ν v 0 z.w s.I
  gauge : Impulses ν v
    (fun t x => cross (v' t x) (z.w t x) + ν' t • coordLaplacian (z.m t) x) z.g s.I
  scalar : Passive ν v (fun t x => dot (v' t x) (z.m t x)) z.B s.I

section
variable (d : Rigging)
variable (z : Bundle) (t : ℝ)

/-- Early leg: bounds on U; bounds in parked spectator/pilot; tail off all three.
The masks' warm thresholds can spend a little between input and output;
thus even in cool transition zones we'll retain a tail bound. -/
structure EarlyGate (K a e : ℝ) : Prop where
  active (x) : 0 < d.ufire t x → z.Bounds t x
    (K * d.p.E ^ 10 / d.R t ^ 2) (K * d.p.E ^ 10 / d.R t) (K * d.p.V ^ (-0.34 : ℝ))
  park (x) : (0 < d.sfire t x ∨ 0 < d.pfire t x) → z.Bounds t x
    (K * d.p.V ^ (-0.15 : ℝ) * d.R t ^ (-1.25 : ℝ)) (K * d.p.V ^ (-0.20 : ℝ))
    (K * d.p.V ^ (-0.34 : ℝ))
  tail (x) : d.ufire t x ≤ a → d.sfire t x ≤ a → d.pfire t x ≤ a → z.tail t x e

abbrev EarlyIn := EarlyGate d z t 1 0.92 (d.p.bond 8000)⁻¹
abbrev EarlyOut := EarlyGate d z t (d.p.tierBudget 118000) 0.90 (d.p.bond 7000)⁻¹

/-- First late leg: active scaling everywhere; tail, as in Early;
strict improvement when both inner cores T, wing are absent. -/
structure FirstGate (K a e b r : ℝ) : Prop where
  active (x) : z.active t x K (d.R t)
  tail (x) : d.ufire t x ≤ a → d.sfire t x ≤ a → d.pfire t x ≤ a → z.tail t x e
  residual (x) : d.tfire t x ≤ b → d.wfire t x ≤ b → z.active t x r (d.R t)

abbrev FirstIn :=
  FirstGate d z t (d.p.tierBudget 175000) 0.87 (d.p.bond 6000)⁻¹ 0.97 (d.p.D ^ (0.10 : ℝ))

abbrev FirstOut :=
  FirstGate d z t (d.p.tierBudget 175010) 0.85 (d.p.bond 5000)⁻¹ 0.96 (d.p.D ^ (0.09 : ℝ))

/-- Last leg: active scaling; tail off T and wing; improvement off T. -/
structure LastGate (K b r : ℝ) : Prop where
  active (x) : z.active t x K (d.R t)
  residual (x) : d.tfire t x ≤ b → d.wfire t x ≤ b → z.tail t x r
  exterior (x) : d.tfire t x ≤ b →
    z.active t x (K * (d.R t / d.p.Rs) ^ (0.20 : ℝ)) (d.R t)

abbrev LastIn :=
  LastGate d z t (d.p.tierBudget 175020) 0.96 (d.p.D ^ (0.08 : ℝ))
abbrev LastOut :=
  LastGate d z t (d.p.tierBudget 175030) 0.94 (d.p.D ^ (0.04 : ℝ))

/-- Dry version of last leg for Euler comparator: only T needed. -/
structure EulerGate (K a : ℝ) : Prop where
  active (x) : z.active t x K (d.R t)
  support (x) : d.tfire t x ≤ a → z.tail t x 0

abbrev EulerIn := EulerGate d z t (d.p.tierBudget 175020) 0.999
abbrev EulerOut := EulerGate d z t (d.p.tierBudget 175030) 0.995

end

namespace Descent

variable {d : Rigging} {s : Segment} {a : Air ℝ} {k : Kind}
  {t : ℝ} {x : R3} {z : Bundle}

lemma Watch.gust (h : Watch d s a) (ht : t ∈ s.I) : Descent.gust d t ∈ Icc 0 1 := by
  unfold Descent.gust
  constructor <;> payfund [h.lower ht]

variable {ν ν' : ℝ → ℝ} {σ : ℝ} {v v' : Field R3}

lemma outset (hd : d.OK) (ev : Evolution d s σ ν ν' v v' z)
    (lo : d.g ≤ s.a) (hi : s.b ≤ d.f) :
    Watch d s (breeze ν ν' σ v) :=
  set_watch hd ev.segment lo hi ev.wind ev.regν' ev.diffν'

/-- Slack to cascade the three estimates with loss L. -/
def Cascade (d : Rigging) (s : Segment) (L : ℝ) (M W B : ℝ → ℝ) : Prop :=
  ∀ t ∈ s.I, gust d t * (L * W t) ≤ M t ∧ gust d t * (L * M t) ≤ B t

variable {O I : Zone} {fee L : ℝ} {M W B : ℝ → ℝ}

local notation "air" => breeze ν ν' σ v

/-- Sequential propagation. Three covers, three loads: w, then (m,g), then B. -/
lemma Watch.send (h : Watch d s air) (ev : Evolution d s σ ν ν' v v' z)
    (hood : Hood d.p (arena d) s air O I fee) (hf : fee ≤ 10)
    (pm : Permit d s air O L .impulse M) (pw : Permit d s air O L .vorts W)
    (pb : Permit d s air O L .scalar B) (hc : Cascade d s L M W B)
    (init : ∀ x, O s.a x → z.Bounds s.a x (M s.a) (W s.a) (B s.a))
    (ht : t ∈ s.I) (hx : I t x) :
    z.Bounds t x (L * M t) (L * W t) (L * B t) := by
  obtain ⟨I₁, I₂, c₁, c₂, c₃⟩ := hood.triple hf (fun t _ x _ => h.quiet t x)
  have w₁ : WithinZone s O I₁ := c₁.within
  have w₂ : WithinZone s O I₂ := fun t ht x hx => w₁ t ht x (c₂.within t ht x hx)
  have vort := pw.send (.one ev.regw (fun _ => ev.smallw) ev.vorts) c₁ (fun _ _ _ => id)
    (fun x hx => Load.one_bound (init x hx).w)
    (fun t ht _ _ => Load.one_force (norm_zero.le.trans (pw.nonneg ht)))
  let G t x := cross (v' t x) (z.w t x)
  have impulse := pm.send (u := .impulses z.m z.g G)
    (.impulses rfl ev.regm ev.regg (fun _ => ev.smallm) (fun _ => ev.smallg) ev.impulse ev.gauge)
    c₂ w₁
    (fun x hx => let j := init x (w₁ _ h.start x hx); ⟨j.m, j.g⟩)
    (fun t ht x hx => ⟨norm_zero.le.trans (pm.nonneg ht),
      (norm_cross_le ..).trans ((mul_le_mul (ev.vel' t ht x) (vort t ht x hx).2
        (norm_nonneg _) (h.gust ht).1).trans (hc t ht).1)⟩)
  let F t x := dot (v' t x) (z.m t x)
  have scalar := pb.send (u := .one z.B F) (.one ev.regB (fun _ => ev.smallB) ev.scalar) c₃ w₂
    (fun x hx => Load.one_bound (init x (w₂ _ h.start x hx)).B)
    (fun t ht x hx => Load.one_force ((norm_dot_le ..).trans
      ((mul_le_mul (ev.vel' t ht x) (impulse t ht x hx).1 (norm_nonneg _) (h.gust ht).1).trans
        (hc t ht).2)))
  have hy := c₃.within t ht x hx
  exact ⟨(impulse t ht x hy).1, (impulse t ht x hy).2,
    (vort t ht x (c₂.within t ht x hy)).2, (scalar t ht x hx).2⟩

/-- Crude propagation of tails. Absorb loss L at each step (c=0 allowed if dry). -/
lemma Watch.tail (h : Watch d s air) (ev : Evolution d s σ ν ν' v v' z)
    (hood : Hood d.p (arena d) s air O I fee) (hf : fee ≤ 10)
    (hl : Price d s L)
    (c : ℝ) (hc : AboveFloor d.p σ c)
    {c' : ℝ} (hc' : L ^ 3 * c ≤ c')
    (init : ∀ x, O s.a x → z.tail s.a x c)
    (ht : t ∈ s.I) (hx : I t x) :
    z.tail t x c' := by
  have ho : 1 ≤ L := hl.one
  have hp : 0 ≤ c := hc.nonneg
  have h₁ : c ≤ L * c := by pay [hp, ho]
  have h₂ : c ≤ L * (L * c) := by pay [hp, ho]
  refine (h.send ev hood hf (h.crude hl (hc.up h₁)) (h.crude hl hc)
    (h.crude hl (hc.up h₂)) ?_
    (fun x hx => (init x hx).up h₁ le_rfl h₂) ht hx).up
    (by pay [ho, hp, hc']) (by pay [ho, hp, hc']) (by pay [ho, hp, hc'])
  intro t ht; constructor <;> pay [ho, hp, (h.gust ht).2]

/-- Shapes compatible with winding and cascade, for sharp propagation. -/
structure Recipe (d : Rigging) (s : Segment) (r : ℝ) (M W B : ℝ → ℝ) : Prop where
  m : Tempo d s r .impulse M
  w : Tempo d s r .vorts W
  b : Tempo d s r .scalar B
  cascade : Cascade d s (toll d) M W B

variable {χ : Field ℝ} {r : ℝ}

/-- Sharp propagation in hot area. -/
lemma Watch.sharp (h : Watch d s air) (ev : Evolution d s σ ν ν' v v' z)
    (l : Spire d s air r χ) (g : Recipe d s r M W B)
    (hood : Hood d.p (arena d) s air O I fee) (hf : fee ≤ 10)
    (warm : ∀ t ∈ s.I, ∀ x, O t x → 0.02 ≤ χ t x)
    (init : ∀ x, O s.a x → z.Bounds s.a x (M s.a) (W s.a) (B s.a))
    (ht : t ∈ s.I) (hx : I t x) :
    z.Bounds t x (toll d * M t) (toll d * W t) (toll d * B t) :=
  h.send ev hood hf (h.precise l warm g.m) (h.precise l warm g.w)
    (h.precise l warm g.b) g.cascade init ht hx

/-- In particular across one spire, losing a little temperature. -/
lemma Watch.spread (h : Watch d s air) (ev : Evolution d s σ ν ν' v v' z)
    (l : Spire d s air r χ) (g : Recipe d s r M W B)
    (init : ∀ x, 0 < χ s.a x → z.Bounds s.a x (M s.a) (W s.a) (B s.a))
    (ht : t ∈ s.I) (hx : 0.5 ≤ χ t x) :
    z.Bounds t x (toll d * M t) (toll d * W t) (toll d * B t) :=
  h.sharp ev l g (l.shade.warm 0.02 0.5 (by norm_num)) (by norm_num)
    (fun _ _ _ hw => hw.le)
    (fun x hw => init x (lt_trans (by norm_num) hw)) ht hx

-- To instantiate recipes, it suffices to name three exponents.
private def Fits (d : Rigging) (s : Segment) (A : ℝ → ℝ) (m t : ℝ) : Prop :=
  A t = A s.a / d.R s.a ^ m * d.R t ^ m ∧ (d.p.bond 156000)⁻¹ ≤ A t

private lemma tempo {A : ℝ → ℝ} {m : ℝ} (ok : m ≤ -critical k * r)
    (fit : ∀ t ∈ s.I, Fits d s A m t) : Tempo d s r k A :=
  ⟨⟨m, _, ok, fun t ht => (fit t ht).1⟩, fun t ht => (fit t ht).2⟩

private lemma cook (m w b : ℝ) (ok : m ≤ -2 * r ∧ w ≤ -1 * r ∧ b ≤ -0 * r)
    (fm : ∀ t ∈ s.I, Fits d s M m t)
    (fw : ∀ t ∈ s.I, Fits d s W w t)
    (fb : ∀ t ∈ s.I, Fits d s B b t)
    (cascade : Cascade d s (toll d) M W B) : Recipe d s r M W B :=
  ⟨tempo ok.1 fm, tempo ok.2.1 fw, tempo ok.2.2 fb, cascade⟩

/-! ## Early unwind -/

private lemma Watch.high (h : Watch d s a) (hb : s.b ≤ d.b) (ht : t ∈ s.I) :
    d.p.V ^ (0.109 : ℝ) ≤ d.R t := by
  payfund [(h.ok.r_early (Icc_subset_Icc h.lo hb ht)).1]

private lemma morning (h : Watch d s a) (hb : s.b ≤ d.b) :
    Recipe d s 1
      (fun t => 1 * d.p.E ^ 10 / d.R t ^ 2)
      (fun t => 1 * d.p.E ^ 10 / d.R t)
      (fun _ => 1 * d.p.V ^ (-0.34 : ℝ)) := by
  apply cook (-2) (-1) 0 (by norm_num)
  all_goals intro t ht; constructor <;> payfund [h.high hb ht, h.upper ht, h.pos h.start]

private lemma parking (h : Watch d s a) (hb : s.b ≤ d.b) :
    Recipe d s 0
      (fun t => 1 * d.p.V ^ (-0.15 : ℝ) * d.R t ^ (-1.25 : ℝ))
      (fun _ => 1 * d.p.V ^ (-0.20 : ℝ))
      (fun _ => 1 * d.p.V ^ (-0.34 : ℝ)) := by
  apply cook (-1.25) 0 0 (by norm_num)
  all_goals intro t ht; constructor <;> payfund [h.high hb ht, h.upper ht, h.pos h.start]

/-- Before the bodies split: exterior tail. -/
private lemma Watch.behind (h : Watch d s air) (ev : Evolution d s σ ν ν' v v' z) (hs : s.b ≤ d.s)
    (l u : ℝ) (gap : l + 1e-8 ≤ u)
    (c c' : ℝ) (hc : (d.p.bond 156000)⁻¹ ≤ c)
    (hc' : d.p.tierBudget 252000 ^ 3 * c ≤ c')
    (init : ∀ x, d.ufire s.a x ≤ u → d.sfire s.a x ≤ u → d.pfire s.a x ≤ u →
      z.tail s.a x c)
    (ht : t ∈ s.I) :
    ∀ x, d.ufire t x ≤ l → d.sfire t x ≤ l → d.pfire t x ≤ l → z.tail t x c' := by
  intro x hu hs' hp
  exact h.tail ev (((h.U hs).shade.cold l u gap).inter
    ((h.S.shade.cold l u gap).inter (h.P.shade.cold l u gap))) (by norm_num)
    h.price c (.inl hc) hc' (fun y hy => init y hy.1.le hy.2.1.le hy.2.2.le) ht ⟨hu, hs', hp⟩

/-- Early leg; intersect a three-mask tail with separate estimates on each. -/
theorem early (hd : d.OK) (ev : Evolution d s σ ν ν' v v' z)
    (lo : d.g ≤ s.a) (hb : s.b ≤ d.b) (hi : EarlyIn d z s.a) :
    ∀ t ∈ s.I, EarlyOut d z t := by
  have h := outset hd ev lo (hb.trans hd.bf)
  intro t ht
  have hs := hb.trans h.ok.b_s
  have tail := h.behind ev hs 0.90 0.92 (by norm_num) _ (d.p.bond 7000)⁻¹
    (by payfund []) (by payfund []) hi.tail ht
  have split := h.ok.fire_gap _ (Icc_subset_Icc h.release_le hs ht)
  refine ⟨?_, ?_, tail⟩
  · intro x hx
    rcases le_total 0.5 (d.ufire t x) with warm | cold
    · apply (h.spread ev (h.U hs) (morning h hb) hi.active ht warm).up
        <;> payfund [h.pos ht]
    · obtain ⟨hS, hP⟩ := (split x).1 hx
      apply (tail x (cold.trans (by norm_num)) (by rw [hS]; norm_num) (by rw [hP]; norm_num)).up
        <;> payfund [h.pos ht, h.upper ht]
  · intro x hx
    by_cases warm : 0.5 ≤ d.sfire t x ∨ 0.5 ≤ d.pfire t x
    · have pk := parking h hb
      refine Bundle.Bounds.up (warm.elim
        (h.spread ev h.S pk (fun y hy => hi.park y (.inl hy)) ht)
        (h.spread ev h.P pk (fun y hy => hi.park y (.inr hy)) ht)) ?_ ?_ ?_
        <;> payfund [h.pos ht]
    · have hu : d.ufire t x ≤ 0 := le_of_not_gt fun hu =>
        hx.elim (fun hs => hs.ne ((split x).1 hu).1.symm)
          (fun hp => hp.ne ((split x).1 hu).2.symm)
      push Not at warm
      apply (tail x (hu.trans (by norm_num))
        (warm.1.le.trans (by norm_num)) (warm.2.le.trans (by norm_num))).up
        <;> payfund [h.pos ht, h.upper ht]

/-! ## Active rate and first late leg -/

private lemma canonical (h : Watch d s a) (hr : r ≤ 1)
    {K : ℝ} (lo : d.p.D ≤ K) :
    Recipe d s r (fun t => K / d.R t ^ 2) (fun t => K / d.R t) (fun t => K / d.R t ^ 3) := by
  apply cook (-2) (-1) (-3) (by refine ⟨?_, ?_, ?_⟩ <;> linarith only [hr])
  all_goals intro t ht; constructor <;> payfund [lo, h.lower ht, h.upper ht, h.pos h.start]

/-- Some chart is warm here. -/
def Warm (d : Rigging) (s : Segment) (a : Air ℝ) (t : ℝ) (x : R3) : Prop :=
  ∃ r χ, Spire d s a r χ ∧ 0.5 ≤ χ t x

lemma Spire.cold (l : Spire d s a r χ) (hn : ¬ Warm d s a t x)
    {c : ℝ} (hc : 0.5 ≤ c) : χ t x ≤ c :=
  (lt_of_not_ge fun hw => hn ⟨_, _, l, hw⟩).le.trans hc

/-- Global active bound when a tail estimate is available outside the charts. -/
lemma Watch.active (h : Watch d s air) (ev : Evolution d s σ ν ν' v v' z)
    (K K' : ℝ) (lo : d.p.D ≤ K) (pr : toll d * K ≤ K')
    (init : ∀ x, z.active s.a x K (d.R s.a)) (ht : t ∈ s.I)
    (c : ℝ) (hc : c ≤ K' / d.R t ^ 3)
    (cold : ∀ x, ¬ Warm d s air t x → z.tail t x c) :
    ∀ x, z.active t x K' (d.R t) := by
  intro x
  by_cases warm : Warm d s air t x
  · obtain ⟨r, χ, l, hx⟩ := warm
    apply (h.spread ev l (canonical h l.roll.2 lo) (fun y _ => init y) ht hx).up
      <;> payfund [lo, pr, h.pos ht]
  · apply (cold x warm).up <;> payfund [lo, pr, hc, h.lower ht]

/-- First late leg. -/
theorem first (hd : d.OK) (ev : Evolution d s σ ν ν' v v' z)
    (lo : d.b ≤ s.a) (hs : s.b ≤ d.s) (hi : FirstIn d z s.a) :
    ∀ t ∈ s.I, FirstOut d z t := by
  have h := outset hd ev (hd.gb.trans lo) (hs.trans hd.sf)
  intro t ht
  have tail := h.behind ev hs 0.85 0.87 (by norm_num) _ (d.p.bond 5000)⁻¹
    (by payfund []) (by payfund []) hi.tail ht
  have cold x (hn : ¬ Warm d s air t x) :=
    tail x ((h.U hs).cold hn (by norm_num)) (h.S.cold hn (by norm_num)) (h.P.cold hn (by norm_num))
  refine ⟨h.active ev _ _ (by payfund []) (by payfund []) hi.active ht _
    (by payfund [h.pos ht, h.upper ht]) cold, tail, ?_⟩
  intro x ht' hw
  by_cases warm : Warm d s air t x
  · obtain ⟨r, χ, l, hx⟩ := warm
    -- Intersect the warm chart with the exterior of the two subcharts.
    have hood := (l.shade.warm 0.02 0.5 (by norm_num)).inter
      ((h.T.shade.cold 0.96 0.97 (by norm_num)).inter
        ((h.wing_shade hs).cold 0.96 0.97 (by norm_num)))
    apply (h.sharp ev l (canonical h l.roll.2 (by payfund [])) hood
      (by norm_num) (fun _ _ _ hy => hy.1.le)
      (fun y hy => hi.residual y hy.2.1.le hy.2.2.le) ht ⟨hx, ht', hw⟩).up
        <;> payfund [h.pos ht]
  · apply (cold x warm).up <;> payfund [h.pos ht, h.upper ht]

/-- At wing parking, first late output delivers last input. -/
theorem changeover (h : d.OK)
    (hi : FirstOut d z d.s) : LastIn d z d.s := by
  have lo := h.r_at_s.1
  constructor
  · intro x
    apply (hi.active x).up <;> payfund [lo]
  · intro x ht hw
    apply (hi.residual x ht hw).up <;> payfund [lo]
  · intro x _
    apply (hi.active x).up <;> payfund [lo]

/-! ## Final leg -/

private lemma exterior (h : Watch d s a) :
    let K t := d.p.tierBudget 175020 * (d.R t / d.p.Rs) ^ (0.20 : ℝ)
    Recipe d s 0 (fun t => K t / d.R t ^ 2) (fun t => K t / d.R t)
      (fun t => K t / d.R t ^ 3) := by
  apply cook (-1.8) (-0.8) (-2.8) (by norm_num)
  all_goals intro t ht; constructor <;> payfund [h.lower ht, h.upper ht, h.pos h.start]

/-- Last leg; wing, now parked, admits slower growth (`exterior`). -/
theorem last (hd : d.OK) (ev : Evolution d s σ ν ν' v v' z)
    (ha : d.s ≤ s.a) (hb : s.b ≤ d.f) (hi : LastIn d z s.a) :
    ∀ t ∈ s.I, LastOut d z t := by
  have h := outset hd ev (hd.gs.trans ha) hb
  intro t ht
  have high := (h.ok.r_deep (Icc_subset_Icc ha h.hi ht)).2
  have w := h.W ha
  have cold := h.T.shade.cold 0.94 0.96 (by norm_num)
  have tail x (ht' : d.tfire t x ≤ 0.94) (hw : d.wfire t x ≤ 0.94) :
      z.tail t x (d.p.D ^ (0.04 : ℝ)) :=
    h.tail ev (cold.inter (w.shade.cold 0.94 0.96 (by norm_num))) (by norm_num)
      (h.deep ha) _ (.inl (by payfund [])) (by payfund [])
      (fun y hy => hi.residual y hy.1.le hy.2.le) ht ⟨ht', hw⟩
  refine ⟨h.active ev _ _ (by payfund []) (by payfund []) hi.active ht _
    (by payfund [h.pos ht, high])
    (fun x hn => tail x (h.T.cold hn (by norm_num)) (w.cold hn (by norm_num))),
    tail, ?_⟩
  intro x ht'
  rcases le_total (d.wfire t x) 0.94 with hw | hw
  · apply (tail x ht' hw).up <;> payfund [h.pos ht, high]
  · apply (h.sharp ev w (exterior h)
      (cold.inter (w.shade.warm 0.02 0.94 (by norm_num))) (by norm_num)
      (fun _ _ _ hy => hy.2.le)
      (fun y hy => hi.exterior y hy.1.le) ht ⟨ht', hw⟩).up <;> payfund [h.pos ht]

/-! ## Euler -/

/-- Last leg for Euler comparator; dry tail propagates exact support. -/
theorem euler (hd : d.OK) (ev : Evolution d s σ ν ν' v v' z) (dry : σ = 0)
    (lo : d.s ≤ s.a) (hb : s.b ≤ d.f) (hi : EulerIn d z s.a) :
    ∀ t ∈ s.I, EulerOut d z t := by
  have h := outset hd ev (hd.gs.trans lo) hb
  intro t ht
  have support x (cold : d.tfire t x ≤ 0.995) : z.tail t x 0 := by
    have hood := h.T.shade.cold 0.995 0.999 (by norm_num)
    exact h.tail ev hood (by norm_num) h.price 0 (.inr ⟨dry, le_rfl⟩) (mul_zero _).le
      (fun y hy => hi.support y hy.le) ht cold
  exact ⟨h.active ev _ _ (by payfund []) (by payfund []) hi.active ht 0
    (by payfund [h.pos ht]) (fun x hn => support x (h.T.cold hn (by norm_num))),
    support⟩

end Descent
end VorticityPreparation.LayerGeneration.Phys.LP

end

end OAI.MathematicalPhysics.NavierStokes
