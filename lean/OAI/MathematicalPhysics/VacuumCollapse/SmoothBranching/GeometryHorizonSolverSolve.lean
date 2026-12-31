module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GGT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Geometry.Manifold.PartitionOfUnity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Mollify
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Infinitesimal stability of step certificates

For arrows C¹-close to a model. The model arrow already propagates the model graph.
For vertical contraction we use weight 1 (plain) or distance to a pin (an exact
orbit). The weight ratio in the latter case degenerates right at the pin, but is
controlled by differentiability and inverse base derivative.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions Ultra.Extensions

section
namespace Geometry.GGT
open scoped RealArith

open Ultra ContinuousLinearMap
open _root_.Filter _root_.Set
open scoped _root_.ContDiff Topology FastInstances FastInstances.Normed

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

section
variable (R : Retract X)

structure Gauge.IsPin (g : Gauge X Y) (p : X) : Prop where
  mem : p ∈ R.K
  w (x) : g.w x = dist x p

def Gauge.Plain (g : Gauge X Y) : Prop := ∀ x, g.w x = 1

structure Slice (g : Hy (Gauge X Y)) (g₀ : Gauge X Y) : Prop where
  canon : Ev (Canon R g.f)
  canon₀ : Canon R g₀.f
  tends {x} : x ∈ R.K → TendsCAt 1 uf (fun _ => g.f) g₀.f x

structure Pins (g : Hy (Gauge X Y)) (g₀ : Gauge X Y) (p : Hy X) (p₀ : X) : Prop where
  pin : Ev (g.IsPin R p)
  pin₀ : g₀.IsPin R p₀
  near : Near (𝓝 p₀) p

def Weight (g : Hy (Gauge X Y)) (g₀ : Gauge X Y) : Prop :=
  (Ev g.Plain ∧ g₀.Plain) ∨ ∃ (p : Hy X) (p₀ : X), Pins R g g₀ p p₀

def Gauge.s (g : Gauge X Y) := fderiv ℝ g.f

namespace Arrow

def ratio (g g' : Gauge X Y) (F : Arrow X Y) (x : X) :=
  g.w x / g'.w (F.base g.f x)

def a (g : Gauge X Y) (F : Arrow X Y) (x : X) :=
  ‖F.back R x (g.f x) (g.s x)‖

def N (g g' : Gauge X Y) (F : Arrow X Y) (x : X) :=
  F.normal x (g.f x) (g'.s (F.base g.f x))

def powers (n : ℕ) (a : ℝ) := if n = 0 then 0 else max a (a^n)

def factor (n : ℕ) (g g' : Gauge X Y) (F : Arrow X Y) (x : X) :=
  max (F.ratio g g' x) (powers n (F.a R g x))

def score (n : ℕ) (g g' : Gauge X Y) (F : Arrow X Y) (x : X) :=
  ‖F.N g g' x‖ * F.factor R n g g' x

end Arrow

structure Leg (n : ℕ)
    (g g' : Hy (Gauge X Y)) (F : Hy (Arrow X Y))
    (g₀ g₀' : Gauge X Y) (F₀ : Arrow X Y) : Prop where
  start : Slice R g g₀
  finish : Slice R g' g₀'
  tends {x} : x ∈ R.K → TendsCAt 1 uf (fun _ => F.total) F₀.total (x, g₀.f x)
  shell : Ev (F.Shell R)
  shell₀ : F₀.Shell R
  sends : Sends R F₀ g₀.f g₀'.f
  bij : BijOn (F₀.base g₀.f) R.K R.K
  inv {x} : x ∈ R.K → (fderiv ℝ (F₀.base g₀.f) x).IsInvertible
  cases :
    ((Ev g.Plain ∧ g₀.Plain) ∧ (Ev g'.Plain ∧ g₀'.Plain)) ∨
    ∃ (p p' : Hy X) (p₀ p₀' : X), Pins R g g₀ p p₀ ∧ Pins R g' g₀' p' p₀' ∧ 0 < n ∧
      Ev (F.total (p,g.f p) = (p',g'.f p')) ∧ F₀.base g₀.f p₀ = p₀'

end

/-! ## Convergence tools and weights -/

lemma near_bound {Z : Type*} [PseudoMetricSpace Z] {u v : Hy Z} {a : Z} {h : Hy ℝ}
    (hu : Near (𝓝 a) u) (hh : Near (𝓝 0) h) (he : Ev (dist v u ≤ h)) :
    Near (𝓝 a) v := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (g := fun (_ : UIdx) => h + dist u a)
     (Eventually.of_forall fun i =>
    dist_nonneg) ?_ ?_)
  · exact he.mono fun h' => (dist_triangle v u a).trans (add_le_add_left h' _)
  · simpa using hh.tendsto.add (tendsto_iff_dist_tendsto_zero.mp hu.tendsto)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.dnear {f : UIdx → X → Y} {f₀ : X → Y}
    {x : Hy X} {x₀ : X} (hf : TendsCAt 1 uf f f₀ x₀) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (fderiv ℝ f₀ x₀)) (fderiv ℝ (f inferInstance) x) :=
  (hf.fderiv_right (m := 0) (zero_add _).le).uf_near hx

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.cdnear {f : UIdx → X → Y} {f₀ : X → Y} {k : ℕ∞ω}
    {x : Hy X} {x₀ : X} (hf : TendsCAt k uf f f₀ x₀) (hx : Near (𝓝 x₀) x) (hk : k ≠ ∞ := by simp) :
    Ev (ContDiffAt ℝ k (f inferInstance) x) :=
  ev_prod_iff.mp (hf.eventually_contDiffAt le_rfl hk) _ hx

lemma tends_one {f : UIdx → X → Y} {f₀ : X → Y} {x₀ : X}
    (hc : ContDiffAt ℝ 1 f₀ x₀)
    (hf : ∀ x : Hy X, Near (𝓝 x₀) x →
      Ev (ContDiffAt ℝ 1 (f inferInstance) x) ∧
      Near (𝓝 (f₀ x₀)) (f inferInstance x) ∧
      Near (𝓝 (fderiv ℝ f₀ x₀)) (fderiv ℝ (f inferInstance) x)) :
    TendsCAt 1 uf f f₀ x₀ := by
  have hf₀ := hc.eventually (by simp)
  rw [← zero_add 1, ← Nat.cast_zero]
  refine TendsCAt.succ
    (tends_prod_iff.mpr fun x hx => (hf x hx).2.1)
    (ev_prod_iff.mpr fun x hx => (hf x hx).1.mono fun h => h.differentiableAt one_ne_zero)
    (hf₀.mono fun _ h => h.differentiableAt one_ne_zero) ?_
  rw [Nat.cast_zero]
  exact TendsCAt.zero
    (tends_prod_iff.mpr fun x hx => (hf x hx).2.2)
    (ev_prod_iff.mpr fun x hx => (hf x hx).1.mono fun h => h.continuousAt_fderiv one_ne_zero)
    (hf₀.mono fun _ h => h.continuousAt_fderiv one_ne_zero)

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.clmComp
    {L : Hy (Y →L[ℝ] Z)} {M : Hy (X →L[ℝ] Y)} {L₀ : Y →L[ℝ] Z} {M₀ : X →L[ℝ] Y}
    (hL : Near (𝓝 L₀) L) (hM : Near (𝓝 M₀) M) :
    Near (𝓝 (L₀.comp M₀)) (L.comp M) :=
  (continuousAt_fst.clm_comp continuousAt_snd).tendsto.comp (hL.tendsto.prodMk_nhds hM.tendsto)

variable {R : Retract X} {n : ℕ} {g g' : Hy (Gauge X Y)} {F : Hy (Arrow X Y)}
  {g₀ g₀' : Gauge X Y} {F₀ : Arrow X Y}
  {x : Hy X} {x₀ : X}

namespace Weight
omit [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma nonneg (hw : Weight R g g₀) : Ev (∀ x, 0 ≤ g.w x) := by
  rcases hw with ⟨h, _⟩ | ⟨_, _, hp⟩
  · exact h.mono fun hg x => hg x ▸ zero_le_one
  · exact hp.pin.mono fun hg x => hg.w x ▸ dist_nonneg

lemma nonneg₀ (hw : Weight R g g₀) (x) : 0 ≤ g₀.w x := by
  rcases hw with ⟨_, h⟩ | ⟨_, _, hp⟩
  · rw [h]; exact zero_le_one
  · rw [hp.pin₀.w]; exact dist_nonneg

lemma near (hw : Weight R g g₀) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (g₀.w x₀)) (g.w x) := by
  rcases hw with ⟨h, h₀⟩ | ⟨p, p₀, hp⟩
  · rw [h₀]
    exact near_change tendsto_const_nhds (h.mono fun h => (h x).symm)
  · rw [hp.pin₀.w]
    exact near_change (hx.tendsto.dist hp.near.tendsto) (hp.pin.mono fun h => (h.w x).symm)

end Weight

lemma Weight.error (hw : Weight R g g₀)
    {e : Hy (X → Y)} (he : ∀ x₀ ∈ R.K, TendsCAt 1 uf (fun _ => e) 0 x₀)
    (hz : Ev (∀ x ∈ R.K, g.w x = 0 → e x = 0))
    {c : ℝ} (hc : 0 < c) :
    Ev (∀ x ∈ R.K, ‖e x‖ ≤ c * g.w x) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨x₀, hx₀, nx⟩ := R.compact.exists_near hx
  have ht := he x₀ hx₀
  rcases (hw.nonneg₀ x₀).lt_or_eq with hpos|hzero
  · have ne : Near (𝓝 0) ‖e x‖ := by simpa [Near] using (ht.uf_near nx).tendsto.norm
    exact (ne.tendsto.eventually_lt ((hw.near nx).tendsto.const_mul c)
      (mul_pos hc hpos)).mono fun _ h => h.le
  rcases hw with ⟨-, h⟩ | ⟨p, p₀, hp⟩
  · rw [h] at hzero
    exact (zero_ne_one hzero).elim
  · rw [hp.pin₀.w] at hzero
    obtain rfl := dist_eq_zero.mp hzero.symm
    filter_upwards [hp.pin, hz, ht.uf_secant nx hp.near (M := c) (by simpa)] with i pin h hb
    rw [h p pin.mem (by rw [pin.w, dist_self]), dist_zero_right] at hb
    rwa [pin.w]

variable {h d : Hy ℝ} {z : Hy Y} {S S' : Hy (X →L[ℝ] Y)}

namespace Slice
variable (hs : Slice R g g₀)
include hs

lemma reg : Ev (Reg R 1 g.f) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨x₀, hx₀, nx⟩ := R.compact.exists_near hx
  exact (hs.tends hx₀).cdnear nx

lemma tube (hw : Weight R g g₀) (hh : Near (𝓝 0) h)
    (hx₀ : x₀ ∈ R.K) (nx : Near (𝓝 x₀) x) (hz : Ev (g.tube h x z)) :
    Near (𝓝 (g₀.f x₀)) z := by
  refine near_bound ((hs.tends hx₀).uf_near nx) ?_ hz
  simpa [Near] using hh.tendsto.mul (hw.near nx).tendsto

lemma slope (hd : Near (𝓝 0) d) (hx₀ : x₀ ∈ R.K)
    (nx : Near (𝓝 x₀) x) (hS : Ev (g.slope d x S)) :
    Near (𝓝 (g₀.s x₀)) S :=
  near_bound ((hs.tends hx₀).dnear nx) hd hS

end Slice

lemma Canon.deriv {u : X → Y} (hu : Canon R u)
    (hx₀ : x₀ ∈ R.K) (hc : DifferentiableAt ℝ u x₀) :
    (fderiv ℝ u x₀).comp (fderiv ℝ R.r x₀) = fderiv ℝ u x₀ := by
  have he := fderiv_comp x₀ (R.fix hx₀ ▸ hc)
    ((R.cd1 hx₀).differentiableAt one_ne_zero)
  rwa [show u ∘ R.r = u from funext hu, R.fix hx₀, eq_comm] at he

lemma Slice.good (hs : Slice R g g₀) (hw : Weight R g g₀)
    (hh : Near (𝓝 0) h) (hd : Near (𝓝 0) d)
    {u : Hy (X → Y)} (hu : Ev (Good R g h d u)) (hx₀ : x₀ ∈ R.K) :
    TendsCAt 1 uf (fun _ => u) g₀.f x₀ := by
  suffices TendsCAt 1 uf (fun _ => u ∘ R.r) g₀.f x₀ from
    this.uf_congr fun _ _ => hu.mono fun hu => hu.canon _
  have hc := (hs.tends hx₀).contDiffAt
  refine tends_one hc fun x nx => ?_
  have hr := (R.cd1 hx₀).tendsCAt (l := uf)
  have cr := hr.cdnear nx
  have nr : Near (𝓝 x₀) (R.r x) := R.fix hx₀ ▸ hr.uf_near nx
  have cu := hu.mono fun hu => hu.reg _ (R.mem x)
  refine ⟨(cu.and cr).mono (fun h => h.1.comp _ h.2),
    hs.tube hw hh hx₀ nr (hu.mono fun hu => hu.tube (R.mem x)), ?_⟩
  rw [← hs.canon₀.deriv hx₀ (hc.differentiableAt one_ne_zero)]
  refine near_change ((hs.slope hd hx₀ nr (hu.mono fun hu => hu.slope (R.mem x))).clmComp
    (hr.dnear nx)) ?_
  exact (cu.and cr).mono fun h => (fderiv_comp _ (h.1.differentiableAt one_ne_zero)
    (h.2.differentiableAt one_ne_zero)).symm

namespace Leg

variable (hl : Leg R n g g' F g₀ g₀' F₀)
include hl

lemma w : Weight R g g₀ := by
  rcases hl.cases with ⟨h, -⟩ | ⟨_, _, _, _, hp, -⟩
  · exact .inl h
  · exact .inr ⟨_, _, hp⟩

lemma w' : Weight R g' g₀' := by
  rcases hl.cases with ⟨-, h⟩ | ⟨_, _, _, _, -, hp, -⟩
  · exact .inl h
  · exact .inr ⟨_, _, hp⟩

lemma base_of {u : Hy (X → Y)} (hx₀ : x₀ ∈ R.K)
    (hu : TendsCAt 1 uf (fun _ => u) g₀.f x₀) :
    TendsCAt 1 uf (fun _ => F.base u) (F₀.base g₀.f) x₀ :=
  (tendsCAt_id.prodMk hu).andThen (hl.tends hx₀).fst

lemma base (hx₀ : x₀ ∈ R.K) :
    TendsCAt 1 uf (fun _ => F.base g.f) (F₀.base g₀.f) x₀ :=
  hl.base_of hx₀ (hl.start.tends hx₀)

/-- Stability of global bijection. -/
lemma bij_of [CompleteSpace X] {u : Hy (X → Y)} (hc : Ev (Canon R u))
    (hu : ∀ x₀ ∈ R.K, TendsCAt 1 uf (fun _ => u) g₀.f x₀) :
    Ev (BijOn (F.base u) R.K R.K) := by
  have ht := fun x₀ hx₀ => hl.base_of hx₀ (hu x₀ hx₀)
  have hi : Ev (InjOn (F.base u) R.K) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_forall.mpr fun y =>
      ev_imp.mpr fun hy => ev_imp.mpr fun he => ?_
    obtain ⟨x₀, hx₀, nx⟩ := R.compact.exists_near hx
    obtain ⟨y₀, hy₀, ny⟩ := R.compact.exists_near hy
    obtain rfl : x₀ = y₀ := hl.bij.injOn hx₀ hy₀ (tendsto_nhds_unique_of_eventuallyEq
      ((ht _ hx₀).uf_near nx) ((ht _ hy₀).uf_near ny) he)
    obtain ⟨s, hs, hi⟩ := (ht _ hx₀).eventually_injOn le_rfl (hl.inv hx₀)
    filter_upwards [hi, nx.tendsto hs, ny.tendsto hs, he] with i hi hx hy he
    exact hi hx hy he
  have hf : Ev (SurjOn (F.base u) R.K R.K) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨y₀, hy₀, ny⟩ := R.compact.exists_near hy
    obtain ⟨x₀, hx₀, rfl⟩ := hl.bij.surjOn hy₀
    obtain ⟨j, _, _, _, _, hj, _⟩ := (ht _ hx₀).exists_inverse le_rfl (hl.inv hx₀)
    filter_upwards [hl.shell, hc, hy, ev_prod_iff.mp hj _ ny] with i hs hc hy hj
    refine ⟨_, R.mem (j i y), ?_⟩
    change F.p (_, u _) = _
    rw [hc, ← hs.p]
    exact (congrArg R.r hj).trans (R.fix hy)
  filter_upwards [hl.shell, hi, hf] with i hs hi hf using ⟨fun _ hx => hs.mem hx _, hi, hf⟩

lemma global : g₀'.f ∘ F₀.base g₀.f = F₀.q ∘ graph g₀.f :=
  hl.sends.global hl.shell₀ hl.start.canon₀ hl.finish.canon₀

lemma residual {c : ℝ} (hc : 0 < c) :
    Ev (∀ x ∈ R.K, ‖F.dev g'.f x (g.f x)‖ ≤ c * g.w x) := by
  refine hl.w.error (e := fun x => F.dev g'.f x (g.f x)) (fun x₀ hx₀ => ?_) ?_ hc
  · have hq := (tendsCAt_id.prodMk (hl.start.tends hx₀)).andThen (hl.tends hx₀).snd
    have hp := (hl.base hx₀).andThen (hl.finish.tends (hl.bij.mapsTo hx₀))
    refine (hq.sub hp).congr EventuallyEq.rfl (Eventually.of_forall fun x => ?_)
    exact sub_eq_zero.mpr (congrFun hl.global.symm x)
  · rcases hl.cases with ⟨⟨h,-⟩,-⟩ | ⟨p, p', _, _, hp, -, -, he, -⟩
    · exact h.mono fun h x _ hz => (one_ne_zero ((h x).symm.trans hz)).elim
    · filter_upwards [hp.pin, he] with i hp he x _ hz
      rw [hp.w] at hz
      obtain rfl := dist_eq_zero.mp hz
      change (F.total _).2 - g'.f (F.total _).1 = _
      rw [he]
      exact sub_self _

/-! ## The length factor at a pin -/

lemma deriv (hx₀ : x₀ ∈ R.K) :
    fderiv ℝ (F₀.base g₀.f) x₀ = F₀.dp x₀ (g₀.f x₀) (g₀.s x₀) :=
  (F₀.deriv (hl.start.tends hx₀).contDiffAt (hl.tends hx₀).contDiffAt).1.fderiv

omit hl in
private lemma solve {L : X →L[ℝ] X} (hi : L.IsInvertible)
    {M N : X →L[ℝ] Y} (he : M.comp L = N) :
    M = N.comp L.inverse := by
  rw [← he]
  ext
  simp [hi.self_apply_inverse]

lemma secant [CompleteSpace X] {y : Hy X} (hx₀ : x₀ ∈ R.K)
    (nx : Near (𝓝 x₀) x) (ny : Near (𝓝 x₀) y) (hx : Ev (x ∈ R.K)) (hy : Ev (y ∈ R.K))
    {C : ℝ} (hc : F₀.a R g₀ x₀ < C) :
    Ev (dist x y ≤ C * dist (F.base g.f x) (F.base g.f y)) := by
  have ht := hl.base hx₀
  have hm := hl.bij.mapsTo hx₀
  obtain ⟨j, j₀, tj, hj, hj₀, -⟩ := ht.exists_inverse le_rfl (hl.inv hx₀)
  have dj := tj.contDiffAt.differentiableAt one_ne_zero
  have he : j₀ ∘ F₀.base g₀.f =ᶠ[𝓝 x₀] _root_.id := hj₀
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_id, fderiv_comp _ dj (ht.contDiffAt.differentiableAt one_ne_zero)] at h
  have hj' := solve (hl.inv hx₀) h
  have tk : TendsCAt 1 uf (fun i => j i ∘ R.r) (j₀ ∘ R.r) (F₀.base g₀.f x₀) :=
    (R.cd1 hm).tendsCAt.andThen (by rwa [R.fix hm])
  have hb : ‖fderiv ℝ (j₀ ∘ R.r) (F₀.base g₀.f x₀)‖ < C := by
    rw [fderiv_comp, R.fix hm, hj', hl.deriv hx₀]
    · exact hc
    · rwa [R.fix hm]
    · exact (R.cd1 hm).differentiableAt one_ne_zero
  have back {x : Hy X} (nx : Near (𝓝 x₀) x) (hx : Ev (x ∈ R.K)) :
      Ev ((j inferInstance ∘ R.r) (F.base g.f x) = x) := by
    filter_upwards [hl.shell, hx, ev_prod_iff.mp hj _ nx] with i hs hx he
    have hb : F.base g.f x ∈ R.K := hs.mem hx _
    rw [Function.comp_apply, R.fix hb]
    exact he
  filter_upwards [back nx hx, back ny hy, tk.uf_secant (ht.uf_near nx) (ht.uf_near ny) hb]
    with i he₁ he₂ h
  rwa [he₁, he₂] at h

end Leg

namespace Arrow
variable {i : ℕ}

lemma le_powers {a : ℝ} (ha : 0 ≤ a) (hi : 1 ≤ i) (hi' : i ≤ n) :
    a^i ≤ powers n a := by
  rw [powers, ite_eq_right (by omega)]
  rcases le_total 1 a with h|h
  · exact le_max_of_le_right (pow_le_pow_right₀ h hi')
  · apply le_max_of_le_left
    simpa using pow_le_pow_of_le_one ha h hi

lemma pow_le_factor (hi : 1 ≤ i) (hi' : i ≤ n) :
    F₀.a R g₀ x₀ ^ i ≤ F₀.factor R n g₀ g₀' x₀ :=
  le_max_of_le_right (le_powers (norm_nonneg _) hi hi')

lemma a_le_factor (hn : 0 < n) :
    F₀.a R g₀ x₀ ≤ F₀.factor R n g₀ g₀' x₀ :=
  (pow_one _).symm.trans_le (pow_le_factor le_rfl hn)

lemma factor_nonneg : 0 ≤ F₀.factor R n g₀ g₀' x₀ := by
  apply le_max_of_le_right
  unfold powers
  split
  · exact le_rfl
  · exact le_max_of_le_left (norm_nonneg _)

lemma score_nonneg : 0 ≤ F₀.score R n g₀ g₀' x₀ :=
  mul_nonneg (norm_nonneg _) factor_nonneg

end Arrow

private lemma absorb {x y b C e : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (hc : b < C)
    (he : C*b*e ≤ C-b) (h : x ≤ b*(e*x + y)) : x ≤ C*y := by
  apply le_of_mul_le_mul_left _ hb
  rarith [mul_le_mul_of_nonneg_right he hx, mul_le_mul_of_nonneg_left h (hb.trans hc).le]

namespace Leg
variable (hl : Leg R n g g' F g₀ g₀' F₀)
include hl

theorem weight_le [CompleteSpace X] (hx₀ : x₀ ∈ R.K) (nx : Near (𝓝 x₀) x)
    (hx : Ev (x ∈ R.K)) (hh : Near (𝓝 0) h) (hz : Ev (g.tube h x z))
    {C : ℝ} (hc : F₀.factor R n g₀ g₀' x₀ < C) :
    Ev (g.w x ≤ C * g'.w (F.p (x,z))) := by
  have nxz : Near (𝓝 (x₀, g₀.f x₀)) (x,z) :=
    nx.tendsto.prodMk_nhds (hl.start.tube hl.w hh hx₀ nx hz).tendsto
  have ht : TendsCAt 1 uf (fun _ => F.p) F₀.p (x₀,g₀.f x₀) := (hl.tends hx₀).fst
  rcases (hl.w'.nonneg₀ (F₀.base g₀.f x₀)).lt_or_eq with hpos|hz₀
  · exact ((hl.w.near nx).tendsto.eventually_lt
      ((hl.w'.near (ht.uf_near nxz)).tendsto.const_mul C)
      ((div_lt_iff₀ hpos).mp ((le_max_left ..).trans_lt hc))).mono fun _ h => h.le
  rcases hl.cases with ⟨-, -, hw⟩ | ⟨p,p',p₀,p₀',hp,hp',hn,he,he₀⟩
  · exact (zero_ne_one (hz₀.trans (hw _))).elim
  rw [hp'.pin₀.w] at hz₀
  have : p₀ = x₀ := hl.bij.injOn hp.pin₀.mem hx₀
    (he₀.trans (dist_eq_zero.mp hz₀.symm).symm)
  subst p₀
  obtain ⟨b, hb, hb'⟩ := exists_between ((Arrow.a_le_factor hn).trans_lt hc)
  have bpos := (norm_nonneg _).trans_lt hb
  obtain ⟨M,hM⟩ := exists_gt ‖fderiv ℝ F₀.p (x₀,g₀.f x₀)‖
  have nxc : Near (𝓝 (x₀,g₀.f x₀)) (x,g.f x) :=
    nx.tendsto.prodMk_nhds ((hl.start.tends hx₀).uf_near nx).tendsto
  have hsmall : Ev (C*b*(M*h) ≤ C-b) :=
    ((hh.tendsto.const_mul M).const_mul (C*b)).eventually
      (ge_mem_nhds (by simpa using sub_pos.mpr hb'))
  filter_upwards [hp.pin, hp'.pin, he, hz, hsmall, ht.uf_secant nxc nxz hM,
    hl.secant hx₀ nx hp.near hx (hp.pin.mono fun h => h.mem) hb] with i hg hg' he hz hs he₁ he₂
  have he : F.base g.f p = p' := congrArg Prod.fst he
  rw [hg.w, hg'.w]
  rw [he] at he₂
  rw [Gauge.tube, hg.w] at hz
  refine absorb dist_nonneg bpos hb' hs (he₂.trans (mul_le_mul_of_nonneg_left
    ((dist_triangle ..).trans (add_le_add_left (he₁.trans ?_) _)) bpos.le))
  rw [mul_assoc, dist_comm]
  exact mul_le_mul_of_nonneg_left (by simpa [Prod.dist_eq]) ((norm_nonneg _).trans hM.le)

lemma factor_of [CompleteSpace X] (hx₀ : x₀ ∈ R.K) (nx : Near (𝓝 x₀) x) (hx : Ev (x ∈ R.K))
    (ha : Near (𝓝 (F₀.a R g₀ x₀)) (F.a R g x)) :
    Near (𝓝 (F₀.factor R n g₀ g₀' x₀)) (F.factor R n g g' x) := by
  have ht : Near (𝓝 (Arrow.powers n (F₀.a R g₀ x₀))) (Arrow.powers n (F.a R g x)) := by
    unfold Arrow.powers
    split
    · exact tendsto_const_nhds
    · exact ha.tendsto.max (ha.tendsto.pow n)
  rcases (hl.w'.nonneg₀ (F₀.base g₀.f x₀)).lt_or_eq with hpos|hz₀
  · exact ((hl.w.near nx).tendsto.div
      (hl.w'.near ((hl.base hx₀).uf_near nx)).tendsto hpos.ne').max ht.tendsto
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases lt_max_iff.mp ha with h|h
    · rw [Arrow.ratio, ← hz₀, div_zero] at h
      exact Eventually.of_forall fun i => h.trans_le Arrow.factor_nonneg
    · exact (ht.ev (lt_mem_nhds h)).mono fun h => h.trans_le (le_max_right ..)
  · obtain ⟨C,hc,hcb⟩ := exists_between hb
    have hz : Ev (g.tube 0 x (g.f x)) :=
      Eventually.of_forall fun i => by simp [Gauge.tube]
    filter_upwards [ht.ev (gt_mem_nhds ((le_max_right ..).trans_lt hb)), hl.w'.nonneg,
      hl.weight_le hx₀ nx hx tendsto_const_nhds hz hc] with i h hw hb'
    exact max_lt ((div_le_of_le_mul₀ (hw _) (Arrow.factor_nonneg.trans hc.le) hb').trans_lt hcb) h

end Leg

/-! ## Slope algebra and continuity -/

namespace Arrow

section
variable (F : Arrow X Y) (x : X) (z : Y) (S S₀ : X →L[ℝ] Y)

def full := (F.dq x z S).comp (F.dp x z S).inverse

lemma push_sub (hi : (F.dp x z S).IsInvertible) (hi₀ : (F.dp x z S₀).IsInvertible) :
    F.push R x z S - F.push R x z S₀ =
      (F.normal x z (F.full x z S₀)).comp ((S - S₀).comp (F.back R x z S)) := by
  let L := F.full x z S₀
  have he (v) : L (F.dp x z S₀ v) = F.dq x z S₀ v := by
    dsimp only [L]
    rw [full, comp_apply, hi₀.inverse_apply_self]
  ext v
  let b := F.back R x z S v
  have hb : L (F.dp x z S b) = F.push R x z S₀ v := by
    dsimp only [b]
    rw [back, comp_apply, hi.self_apply_inverse]
    rfl
  let M := fderiv ℝ F.q (x,z) - L.comp (fderiv ℝ F.p (x,z))
  have hm : M (b,S₀ b) = 0 := sub_eq_zero.mpr (he b).symm
  rw [sub_apply, ← hb]
  change M (b,S b) = M (0,S b - S₀ b)
  rw [show ((0:X),S b - S₀ b) = (b,S b) - (b,S₀ b) by ext <;> simp, map_sub, hm, sub_zero]

lemma push_dist (hi : (F.dp x z S).IsInvertible) (hi₀ : (F.dp x z S₀).IsInvertible)
    (hb : ‖F.normal x z (F.full x z S₀)‖ * ‖F.back R x z S‖ ≤ 1/2) :
    dist (F.push R x z S) (F.push R x z S₀) ≤ dist S S₀ / 2 := by
  rw [dist_eq_norm, dist_eq_norm, F.push_sub x z S S₀ hi hi₀]
  refine (opNorm_comp_le ..).trans ((mul_le_mul_of_nonneg_left
    (opNorm_comp_le ..) (norm_nonneg _)).trans ?_)
  rarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (S-S₀))]

end
end Arrow

namespace Leg
variable (hl : Leg R n g g' F g₀ g₀' F₀) (hx₀ : x₀ ∈ R.K)
include hl hx₀

lemma idp : (F₀.dp x₀ (g₀.f x₀) (g₀.s x₀)).IsInvertible :=
  hl.deriv hx₀ ▸ hl.inv hx₀

lemma ds : DifferentiableAt ℝ g₀'.f (F₀.base g₀.f x₀) :=
  (hl.finish.tends (hl.bij.mapsTo hx₀)).contDiffAt.differentiableAt one_ne_zero

lemma full :
    F₀.full x₀ (g₀.f x₀) (g₀.s x₀) = g₀'.s (F₀.base g₀.f x₀) := by
  refine (solve (hl.idp hx₀) ?_).symm
  obtain ⟨hp,hq⟩ := F₀.deriv (hl.start.tends hx₀).contDiffAt (hl.tends hx₀).contDiffAt
  rw [← hl.global] at hq
  exact ((hl.ds hx₀).hasFDerivAt.comp x₀ hp).unique hq

lemma push :
    F₀.push R x₀ (g₀.f x₀) (g₀.s x₀) = g₀'.s (F₀.base g₀.f x₀) := by
  change (F₀.full _ _ _).comp _ = _
  rw [hl.full hx₀]
  exact hl.finish.canon₀.deriv (hl.bij.mapsTo hx₀) (hl.ds hx₀)

variable (nxz : Near (𝓝 (x₀,g₀.f x₀)) (x,z))
include nxz

lemma np : Near (𝓝 (F₀.base g₀.f x₀)) (F.p (x,z)) :=
  (hl.tends hx₀).fst.uf_near nxz

lemma nn (nS' : Near (𝓝 (g₀'.s (F₀.base g₀.f x₀))) S') :
    Near (𝓝 (F₀.N g₀ g₀' x₀)) (F.normal x z S') := by
  have hp := nS'.clmComp ((hl.tends hx₀).fst.dnear nxz)
  have hq := (hl.tends hx₀).snd.dnear nxz
  exact Near.clmComp (hq.tendsto.sub hp.tendsto) tendsto_const_nhds

section
variable (nS : Near (𝓝 (g₀.s x₀)) S)
include nS

omit hl hx₀ nxz in
private lemma ng : Near
    (𝓝 ((ContinuousLinearMap.id ℝ X).prod (g₀.s x₀))) ((ContinuousLinearMap.id ℝ X).prod S) := by
  have he (T : X →L[ℝ] Y) : (ContinuousLinearMap.id ℝ X).prod T =
      inl ℝ X Y + (inr ℝ X Y).comp T := by
    ext <;> simp
  simp_rw [he]
  exact tendsto_const_nhds.add (Near.clmComp tendsto_const_nhds nS).tendsto

lemma ndp : Near (𝓝 (F₀.dp x₀ (g₀.f x₀) (g₀.s x₀))) (F.dp x z S) :=
  ((hl.tends hx₀).fst.dnear nxz).clmComp (ng nS)

lemma ndq : Near (𝓝 (F₀.dq x₀ (g₀.f x₀) (g₀.s x₀))) (F.dq x z S) :=
  ((hl.tends hx₀).snd.dnear nxz).clmComp (ng nS)

variable [CompleteSpace X]

lemma invertible : Ev (F.dp x z S).IsInvertible :=
  (hl.ndp hx₀ nxz nS).ev (ContinuousLinearEquiv.isOpen.mem_nhds (hl.idp hx₀))

lemma ni : Near (𝓝 (F₀.dp x₀ (g₀.f x₀) (g₀.s x₀)).inverse) (F.dp x z S).inverse :=
  ((hl.idp hx₀).contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp (hl.ndp hx₀ nxz nS)

lemma nb : Near (𝓝 (F₀.back R x₀ (g₀.f x₀) (g₀.s x₀))) (F.back R x z S) :=
  (hl.ni hx₀ nxz nS).clmComp
    ((R.cd1 (hl.bij.mapsTo hx₀)).tendsCAt.dnear (hl.np hx₀ nxz))

lemma nf : Near (𝓝 (g₀'.s (F₀.base g₀.f x₀))) (F.full x z S) := by
  rw [← hl.full hx₀]
  exact (hl.ndq hx₀ nxz nS).clmComp (hl.ni hx₀ nxz nS)

lemma ns : Near (𝓝 (g₀'.s (F₀.base g₀.f x₀))) (F.push R x z S) := by
  rw [← hl.push hx₀]
  exact (hl.ndq hx₀ nxz nS).clmComp (hl.nb hx₀ nxz nS)

end

omit nxz
variable [CompleteSpace X]

theorem score (nx : Near (𝓝 x₀) x) (hx : Ev (x ∈ R.K)) :
    Near (𝓝 (F₀.score R n g₀ g₀' x₀)) (F.score R n g g' x) := by
  have nxz : Near (𝓝 (x₀,g₀.f x₀)) (x,g.f x) :=
    nx.tendsto.prodMk_nhds ((hl.start.tends hx₀).uf_near nx).tendsto
  have ha := (hl.nb hx₀ nxz ((hl.start.tends hx₀).dnear nx)).tendsto.norm
  have nS' := (hl.finish.tends (hl.bij.mapsTo hx₀)).dnear (hl.np hx₀ nxz)
  exact (hl.nn hx₀ nxz nS').tendsto.norm.mul (hl.factor_of hx₀ nx hx ha).tendsto

end Leg

/-! ## Uniform shallow tests -/

section
variable (R : Retract X) (n : ℕ) (g g' : Gauge X Y) (F : Arrow X Y) (h d B : ℝ)

structure SlopeTest (x : X) (z : Y) (S : X →L[ℝ] Y) : Prop where
  invert : (F.dp x z S).IsInvertible
  back : ‖F.back R x z S‖ ≤ B
  shrink : 0 < n →
    dist (F.push R x z S) (F.push R x z (g.s x)) ≤ dist S (g.s x) / 2
  bunch (S' : _) : g'.slope d (F.p (x,z)) S' → ∀ i ∈ Icc 1 n,
    ‖F.normal x z S'‖ * ‖F.back R x z S‖ ^ i ≤ 1/2

structure TubeTest (x : X) (z : Y) : Prop where
  cd : ContDiffAt ℝ 1 F.total (x,z)
  weight : g.w x ≤ B * g'.w (F.p (x,z))
  vertical (y : Y) (S' : _) : g.tube h x y → g'.slope d (F.p (x,z)) S' →
    ‖F.normal x z S'‖ * g.w x ≤ g'.w (F.p (x,y)) / 2
  slope (S : _) : g.slope d x S → SlopeTest R n g g' F d B x z S

structure Shallow : Prop where
  shell : F.Shell R
  w (x : X) : 0 ≤ g.w x
  w' (x : X) : 0 ≤ g'.w x
  reg : Reg R 1 g'.f
  tube (x : X) (z : Y) : x ∈ R.K → g.tube h x z → TubeTest R n g g' F h d B x z
  bij (u) : Good R g h d u → BijOn (F.base u) R.K R.K

def ErrorSlope : Prop :=
  ∀ x z, x ∈ R.K → g.tube h x z →
    g'.slope (d/2) (F.p (x,z)) (F.push R x z (g.s x))

variable {R n g g' F h d B}
namespace Shallow
variable (hs : Shallow R n g g' F h d B)
include hs

lemma contract : Contract R g g' h d F where
  shell := hs.shell
  w _ := hs.w _
  w' _ := hs.w' _
  cd hx hz := (hs.tube _ _ hx hz).cd
  vertical hx hy hz := (hs.tube _ _ hx hz).vertical _ _ hy

lemma step (hn : 0 < n) (hh : 0 ≤ h) (hd : 0 ≤ d)
    (herr : ∀ x ∈ R.K, ‖F.dev g'.f x (g.f x)‖ ≤ h / 2 / B * g.w x) (hb : 0 < B)
    (he : ErrorSlope R g g' F h d) :
    Step R g g' h d F where
  toContract := hs.contract
  invert hx hz hS := ((hs.tube _ _ hx hz).slope _ hS).invert
  bij := hs.bij _
  height hx hz := by
    refine hs.contract.height hh hd hs.reg hx hz ((herr _ hx).trans
      ((mul_le_mul_of_nonneg_left (hs.tube _ _ hx hz).weight (by positivity)).trans ?_))
    rw [← mul_assoc, div_mul_cancel₀ _ hb.ne']
  slope hx hz hS := by
    have hd' := (((hs.tube _ _ hx hz).slope _ hS).shrink hn).trans
      (div_le_div_of_nonneg_right hS (by norm_num))
    exact (dist_triangle ..).trans ((add_le_add hd' (he _ _ hx hz)).trans (add_halves _).le)

lemma high {C : ℝ} (hc : B ≤ C) (hj : ∀ x z, x ∈ R.K → g.tube h x z →
    ContDiffAt ℝ n F.total (x,z) ∧ jnorm n F.total (x,z) ≤ C) :
    High R g g' h d n C F where
  cd hx hz := (hj _ _ hx hz).1
  jets hx hz := (hj _ _ hx hz).2
  back hx hz hS := ((hs.tube _ _ hx hz).slope _ hS).back.trans hc
  bunch hx hz hS hS' i hi hi' :=
    ((hs.tube _ _ hx hz).slope _ hS).bunch _ hS' i ⟨by omega,hi'⟩

end Shallow
end

lemma near_limited {a B : Hy ℝ} {a₀ : ℝ} (ha : Near (𝓝 a₀) a) (hb : Near atTop B) :
    Ev (a ≤ B) := by
  obtain ⟨c,hc⟩ := exists_gt a₀
  filter_upwards [ha.ev (ge_mem_nhds hc), hb.ev (eventually_ge_atTop c)] with i h h'
  exact h.trans h'

namespace Leg
variable [CompleteSpace X]
variable (hl : Leg R n g g' F g₀ g₀' F₀)
include hl

lemma errorSlope (hh : Near (𝓝 0) h) {c : ℝ} (hc : 0 < c) :
    Ev (ErrorSlope R g g' F h c) := by
  refine ev_forall.mpr fun x => ev_forall.mpr fun z =>
    ev_imp.mpr fun hx => ev_imp.mpr fun hz => ?_
  obtain ⟨x₀,hx₀,nx⟩ := R.compact.exists_near hx
  have nxz : Near (𝓝 (x₀,g₀.f x₀)) (x,z) :=
    nx.tendsto.prodMk_nhds (hl.start.tube hl.w hh hx₀ nx hz).tendsto
  have ht := hl.ns hx₀ nxz ((hl.start.tends hx₀).dnear nx)
  have ht' := (hl.finish.tends (hl.bij.mapsTo hx₀)).dnear (hl.np hx₀ nxz)
  exact (ht.tendsto.dist ht'.tendsto).eventually (ge_mem_nhds
    ((dist_self _).trans_lt (half_pos hc)))

section
variable (hx₀ : x₀ ∈ R.K) (hc : F₀.score R n g₀ g₀' x₀ < 1/2)
  (nxz : Near (𝓝 (x₀,g₀.f x₀)) (x,z))
  (nS : Near (𝓝 (g₀.s x₀)) S)
include hx₀ hc nxz nS

lemma bunch (nS' : Near (𝓝 (g₀'.s (F₀.base g₀.f x₀))) S') :
    Ev (∀ i ∈ Icc 1 n, ‖F.normal x z S'‖ * ‖F.back R x z S‖ ^ i ≤ 1/2) := by
  refine (eventually_all_finite (finite_Icc ..)).mpr fun i hi => ?_
  exact ((hl.nn hx₀ nxz nS').tendsto.norm.mul
    ((hl.nb hx₀ nxz nS).tendsto.norm.pow i)).eventually (ge_mem_nhds
      ((mul_le_mul_of_nonneg_left (Arrow.pow_le_factor hi.1 hi.2) (norm_nonneg _)).trans_lt hc))

lemma slope (hd : Near (𝓝 0) d) {B : Hy ℝ} (hb : Near atTop B) :
    Ev (SlopeTest R n g g' F d B x z S) := by
  have nx : Near (𝓝 x₀) x := continuousAt_fst.tendsto.comp nxz
  have ns := (hl.start.tends hx₀).dnear nx
  have h : Ev (∀ S', g'.slope d (F.p (x,z)) S' → ∀ i ∈ Icc 1 n,
      ‖F.normal x z S'‖ * ‖F.back R x z S‖ ^ i ≤ 1/2) :=
    ev_forall.mpr fun S' => ev_imp.mpr fun hS' => hl.bunch hx₀ hc nxz nS
      (hl.finish.slope hd (hl.bij.mapsTo hx₀) (hl.np hx₀ nxz) hS')
  filter_upwards [hl.invertible hx₀ nxz nS, hl.invertible hx₀ nxz ns,
    near_limited (hl.nb hx₀ nxz nS).tendsto.norm hb,
    hl.bunch hx₀ hc nxz nS (hl.nf hx₀ nxz ns), h] with i hi hi₀ hb hf h
  refine ⟨hi,hb,fun hn => F.push_dist _ _ _ _ hi hi₀ ?_, h⟩
  simpa only [pow_one, Gauge.s] using hf 1 ⟨le_rfl,hn⟩

omit nS in
lemma vertical (nS' : Near (𝓝 (g₀'.s (F₀.base g₀.f x₀))) S')
    (hx : Ev (x ∈ R.K)) (hh : Near (𝓝 0) h) {y : Hy Y} (hy : Ev (g.tube h x y)) :
    Ev (‖F.normal x z S'‖ * g.w x ≤ g'.w (F.p (x,y)) / 2) := by
  have nx : Near (𝓝 x₀) x := continuousAt_fst.tendsto.comp nxz
  obtain ⟨C, hc, hC⟩ : ∃ C, F₀.factor R n g₀ g₀' x₀ < C ∧ ‖F₀.N g₀ g₀' x₀‖ * C < 1/2 := by
    apply Eventually.exists (f := 𝓝[>] (F₀.factor R n g₀ g₀' x₀))
    exact (eventually_mem_nhdsWithin).and
      ((tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id.const_mul _)).eventually (gt_mem_nhds hc))
  filter_upwards [hl.weight_le hx₀ nx hx hh hy hc, hl.w'.nonneg,
    ((hl.nn hx₀ nxz nS').tendsto.norm.mul_const C).eventually (ge_mem_nhds hC)] with i h hw hb
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
  rw [← mul_assoc, ← one_div_mul_eq_div]
  exact mul_le_mul_of_nonneg_right hb (hw _)

end

variable (hc : ∀ x₀ ∈ R.K, F₀.score R n g₀ g₀' x₀ < 1/2)
  (hh : Near (𝓝 0) h) (hd : Near (𝓝 0) d) {B : Hy ℝ} (hb : Near atTop B)
include hc hh hd hb

lemma test (hx : Ev (x ∈ R.K)) (hz : Ev (g.tube h x z)) :
    Ev (TubeTest R n g g' F h d B x z) := by
  obtain ⟨x₀,hx₀,nx⟩ := R.compact.exists_near hx
  have nxz : Near (𝓝 (x₀,g₀.f x₀)) (x,z) :=
    nx.tendsto.prodMk_nhds (hl.start.tube hl.w hh hx₀ nx hz).tendsto
  have hv : Ev (∀ y S', g.tube h x y → g'.slope d (F.p (x,z)) S' →
      ‖F.normal x z S'‖ * g.w x ≤ g'.w (F.p (x,y)) / 2) :=
    ev_forall.mpr fun y => ev_forall.mpr fun S' => ev_imp.mpr fun hy =>
      ev_imp.mpr fun hS' => hl.vertical hx₀ (hc _ hx₀) nxz
        (hl.finish.slope hd (hl.bij.mapsTo hx₀) (hl.np hx₀ nxz) hS') hx hh hy
  have hs : Ev (∀ S, g.slope d x S → SlopeTest R n g g' F d B x z S) :=
    ev_forall.mpr fun S => ev_imp.mpr fun hS => hl.slope hx₀ (hc _ hx₀) nxz
      (hl.start.slope hd hx₀ nx hS) hd hb
  obtain ⟨C,hC⟩ := exists_gt (F₀.factor R n g₀ g₀' x₀)
  filter_upwards [(hl.tends hx₀).cdnear nxz, hl.weight_le hx₀ nx hx hh hz hC, hl.w'.nonneg,
    hb.ev (eventually_ge_atTop C), hv, hs] with i cd hw hn hb hv hs
  exact ⟨cd, hw.trans (mul_le_mul_of_nonneg_right hb (hn _)), hv, hs⟩

theorem shallow : Ev (Shallow R n g g' F h d B) := by
  have ht : Ev (∀ x z, x ∈ R.K → g.tube h x z → TubeTest R n g g' F h d B x z) :=
    ev_forall.mpr fun x => ev_forall.mpr fun z =>
      ev_imp.mpr fun hx => ev_imp.mpr (hl.test hc hh hd hb hx)
  have hi : Ev (∀ u, Good R g h d u → BijOn (F.base u) R.K R.K) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu => hl.bij_of (hu.mono fun hu => hu.canon)
      (fun _ => hl.start.good hl.w hh hd hu)
  filter_upwards [hl.shell, hl.w.nonneg, hl.w'.nonneg, hl.finish.reg, ht, hi]
    with i hs hw hw' hr ht hi using ⟨hs,hw,hw',hr,ht,hi⟩

end Leg

/-! ## Windows about arbitrary centers -/

structure Family (X Y : Type) where
  G : ℝ → Gauge X Y
  A : ℝ → ℝ → Arrow X Y

section
variable (R : Retract X) (n : ℕ) (σ : ℝ)

def Family.score (H : Family X Y) : DC.Fn X :=
  fun s x t => (H.A s t).score R n (H.G s) (H.G t) x

structure Scene (H : Hy (Family X Y)) (τ : Hy ℝ) (H₀ : Family X Y) : Prop where
  leg {s t : Hy ℝ} {s₀ t₀ : ℝ} : Near (𝓝 s₀) s → Near (𝓝 t₀) t →
    Leg R n (H.G (s+τ)) (H.G (t+τ)) (H.A (s+τ) (t+τ)) (H₀.G s₀) (H₀.G t₀) (H₀.A s₀ t₀)
  chains : DC.Chains (fun _ x => x ∈ R.K) (H₀.score R n)
  block (x : X) : x ∈ R.K → ∃ d, 1 ≤ σ*d ∧ H₀.score R n 0 x d < 1/2

structure Fleet (H : Hy (Family X Y)) : Prop where
  sign : |σ| = 1
  all (τ : Hy ℝ) : ∃ H₀, Scene R n σ H τ H₀

/-- Uniform long-step threshold. -/
def Threshold (H : Hy (Family X Y)) (T : ℝ) : Prop :=
  ∀ (τ : Hy ℝ) (H₀ : _), Scene R n σ H τ H₀ →
    ∀ x ∈ R.K, ∀ d, T ≤ σ*d → H₀.score R n 0 x d < 1/2

end

variable {H : Hy (Family X Y)} {τ : Hy ℝ} {H₀ : Family X Y} {σ T : ℝ}

lemma Scene.start (hs : Scene R n σ H τ H₀)
    {t : Hy ℝ} {d₀ : ℝ} (ht : Near (𝓝 d₀) (t-τ)) :
    Leg R n (H.G τ) (H.G t) (H.A τ t) (H₀.G 0) (H₀.G d₀) (H₀.A 0 d₀) := by
  have h : Near (𝓝 (0:ℝ)) 0 := tendsto_const_nhds
  simpa using hs.leg h ht

lemma Scene.self (hs : Scene R n σ H τ H₀) :
    Leg R n (H.G τ) (H.G τ) (H.A τ τ) (H₀.G 0) (H₀.G 0) (H₀.A 0 0) :=
  hs.start (by simp; exact tendsto_const_nhds)

theorem Fleet.threshold [CompleteSpace X] (hf : Fleet R n σ H) :
    ∃ T, 0 < T ∧ Threshold R n σ H T := by
  have hc : DC.Check (fun _ x => x ∈ R.K) (H.score R n) σ := by
    refine DC.check_of_limit fun τ x hx => ?_
    obtain ⟨H₀,hs⟩ := hf.all τ
    obtain ⟨x₀,hx₀,nx⟩ := R.compact.exists_near hx
    exact ⟨H₀.score R n 0 x₀, hs.block x₀ hx₀,
      fun d₀ d hd => (hs.start (by simpa)).score hx₀ nx hx⟩
  obtain ⟨L,M,hL,hM,cert⟩ := hc.cert
  obtain ⟨T,hT,h⟩ := DC.tail_uniform (X := X) hf.sign hL hM.le (show 0 < (1:ℝ)/4 by norm_num)
  refine ⟨T,hT,fun τ H₀ hs x hx d hd =>
    (h ?_ hs.chains 0 x d hx (by simpa)).trans_lt (by norm_num)⟩
  refine DC.cert_of_proxy hf.sign cert τ fun s y u hy _ hu => ?_
  exact (hs.leg tendsto_const_nhds hu).score hy tendsto_const_nhds
    (Eventually.of_forall fun _ => hy)

def laps (σ T : ℝ) : Set ℝ := (σ * ·) '' Icc T (2*T)

lemma laps_compact : IsCompact (laps σ T) :=
  isCompact_Icc.image (continuous_const.mul continuous_id')

lemma laps_nonempty (hT : 0 < T) : (laps σ T).Nonempty :=
  ⟨_, T, ⟨le_rfl, by rarith [hT]⟩, rfl⟩

lemma mem_laps (hσ : |σ| = 1) (a) :
    a ∈ laps σ T ↔ σ*a ∈ Icc T (2*T) := by
  have he (a) : σ*(σ*a) = a := by simpa using span_mv hσ 0 a
  exact ⟨by rintro ⟨x,hx,rfl⟩; rwa [he], fun h => ⟨_, h, he a⟩⟩

lemma laps_inside (hσ : |σ| = 1) (hT : 0 < T) :
    ∃ a, laps σ T ∈ 𝓝 a := by
  obtain ⟨b,hb,hb'⟩ := exists_between (show T < 2*T by rarith [hT])
  refine ⟨σ*b, ?_⟩
  show ∀ᶠ x in 𝓝 (σ*b), x ∈ laps σ T
  simp_rw [mem_laps hσ]
  refine (tendsto_id.const_mul σ).eventually ?_
  rw [show σ*(σ*b) = b by simpa using span_mv hσ 0 b]
  exact Icc_mem_nhds hb hb'

lemma small {q : Hy (ℝ → Prop)} {a : ℝ} (ha : 0 < a)
    (h : ∀ e : Hy ℝ, Near (𝓝[>] 0) e → Ev (q e)) :
    ∃ e, e ∈ Ioc 0 a ∧ Ev (q e) :=
  underspill (Ioc_mem_nhdsGT ha) h

lemma ev_tiny {q : Hy (ℝ → Prop)} {e : Hy ℝ} (he : Near (𝓝 0) e)
    (h : ∀ d : Hy ℝ, Near (𝓝 0) d → Ev (q d)) :
    Ev (∀ d ∈ Icc 0 e, q d) :=
  ev_forall.mpr fun d => ev_imp.mpr fun hd => h d
    (squeeze_zero' (hd.mono fun h => h.1) (hd.mono fun h => h.2) he.tendsto)

namespace Fleet
variable (hf : Fleet R n σ H)
include hf

lemma ev_laps {q : Hy (ℝ → ℝ → Prop)}
    (h : ∀ (s t : Hy ℝ) (d₀ : ℝ), d₀ ∈ laps σ T → Near (𝓝 d₀) (t-s) →
      ∀ H₀, Scene R n σ H s H₀ → Ev (q s t)) :
    Ev (∀ s t, t-s ∈ laps σ T → q s t) := by
  refine ev_forall.mpr fun s => ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  obtain ⟨H₀,hs⟩ := hf.all s
  obtain ⟨d₀,hd₀,nd⟩ := laps_compact.exists_near ht
  exact h s t d₀ hd₀ nd H₀ hs

variable [CompleteSpace X]

theorem shallow (ht : Threshold R n σ H T) :
    ∃ e, 0 < e ∧ Ev (∀ h ∈ Icc 0 e, ∀ d ∈ Icc 0 e,
      ∀ s t, t-s ∈ laps σ T → Shallow R n (H.G s) (H.G t) (H.A s t) h d e⁻¹) := by
  refine underspill (l := 𝓝[>] 0) eventually_mem_nhdsWithin fun e he => ?_
  have hb : Near atTop e⁻¹ := tendsto_inv_nhdsGT_zero.comp he.tendsto
  have ne : Near (𝓝 0) e := he.tendsto.mono_right nhdsWithin_le_nhds
  refine ev_tiny ne fun h hh => ev_tiny ne fun d hd =>
    hf.ev_laps fun s t d₀ hd₀ nd H₀ hs => (hs.start nd).shallow
      (fun x hx => ht s H₀ hs x hx d₀ ((mem_laps hf.sign _).mp hd₀).1) hh hd hb

/-- Arbitrarily small standard widths giving propagation in one step,
eventually, for all laps. -/
theorem ready (ht : Threshold R n σ H T) (hn : 0 < n)
    {a : ℝ} (ha : 0 < a) :
    ∃ h ∈ Ioc 0 a, ∃ d ∈ Ioc 0 a, ∃ B : ℝ,
      Ev (∀ s t, t-s ∈ laps σ T →
        Shallow R n (H.G s) (H.G t) (H.A s t) h d B ∧
        Step R (H.G s) (H.G t) h d (H.A s t)) := by
  obtain ⟨e, he, hs⟩ := hf.shallow ht
  let d := min a e
  have hd : 0 < d := lt_min ha he
  obtain ⟨h, ⟨hh,hhd⟩, he'⟩ : ∃ h ∈ Ioc 0 d,
      Ev (∀ s t, t-s ∈ laps σ T → ErrorSlope R (H.G s) (H.G t) (H.A s t) h d) :=
    small (q := fun h => ∀ s t, t-s ∈ laps σ T → ErrorSlope R (H.G s) (H.G t) (H.A s t) h d) hd fun h hh =>
      hf.ev_laps fun _ _ _ _ nd _ hs =>
        (hs.start nd).errorSlope (hh.tendsto.mono_right nhdsWithin_le_nhds) hd
  have herr : Ev (∀ s t, t-s ∈ laps σ T → ∀ x ∈ R.K,
      ‖(H.A s t).dev (H.G t).f x ((H.G s).f x)‖ ≤ h/2/e⁻¹ * (H.G s).w x) :=
    hf.ev_laps fun _ _ _ _ nd _ hs => (hs.start nd).residual (by positivity)
  have hda : d ≤ a := min_le_left ..
  have hde : d ≤ e := min_le_right ..
  refine ⟨h,⟨hh,hhd.trans hda⟩,d,⟨hd,hda⟩, e⁻¹, ?_⟩
  filter_upwards [hs, he', herr] with i hs he' herr s t ht
  have hs := hs _ ⟨hh.le,hhd.trans hde⟩ _ ⟨hd.le,hde⟩ s t ht
  exact ⟨hs,hs.step hn hh.le hd.le (herr _ _ ht) (by positivity) (he' _ _ ht)⟩

end Fleet

end Geometry.GGT
end

/-!
# Ancient-sheet solver

Regularity and convergence under high-order forcing. The weak-forcing case
has no uniform high-order bound in the comparison. We assume actual periodicity,
to recover an internal uniform bound and get classical regularity.

First: seed construction (smooth approximants to C¹ guides).
-/

namespace Geometry.GGT

open Ultra ContinuousLinearMap
open _root_.Filter _root_.Set
open scoped _root_.ContDiff Topology FastInstances FastInstances.Normed

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma tends_jnorm {ι : Type*} {l : Filter ι} {n : ℕ}
    {u : ι → X → Y} {u₀ : X → Y} {x : ι → X} {x₀ : X}
    (hu : TendsCAt n l u u₀ x₀) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => jnorm n (u i) (x i)) l (𝓝 (jnorm n u₀ x₀)) := by
  induction n with
  | zero =>
    simp_rw [jnorm_zero]
    exact (hu.tendsto_apply hx).norm
  | succ n ih =>
    simp_rw [jnorm_succ]
    exact (ih (hu.of_le (by exact_mod_cast n.le_succ))).max
      ((hu.tendsto_jet _ le_rfl).comp (tendsto_id.prodMk hx)).norm

variable {R : Retract X} {n : ℕ} {B : Hy ℝ} {g : Hy (Gauge X Y)} {g₀ : Gauge X Y}
  {h d : ℝ}

lemma bound_of_limit {u : Hy (X → Y)} {u₀ : X → Y}
    (hu : ∀ x₀ ∈ R.K, TendsCAt n uf (fun _ => u) u₀ x₀) (hb : Near atTop B) :
    Ev (Reg R n u ∧ Bound R n B u) := by
  apply Ev.and
  · refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨x₀, hx₀, nx⟩ := R.compact.exists_near hx
    exact (hu _ hx₀).cdnear nx
  · refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨x₀, hx₀, nx⟩ := R.compact.exists_near hx
    exact near_limited (tends_jnorm (hu _ hx₀) nx) hb

lemma baseBound (R : Retract X) (n : ℕ) (hb : Near atTop B) :
    Ev (BaseBound R n B) := by
  have hx : Ev (∀ x ∈ R.K, ‖x‖ ≤ B) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨_,_,nx⟩ := R.compact.exists_near hx
    exact near_limited nx.tendsto.norm hb
  filter_upwards [hx, hb.ev (eventually_ge_atTop 1),
    bound_of_limit (fun _ hx => (R.cd hx n).tendsCAt) hb] with i hx h1 hr
  exact ⟨h1,fun {x} => hx x, hr.2⟩

omit [NormedSpace ℝ Y] in
private lemma nbound {x y : Y} {d C : ℝ} (h : dist x y ≤ d) (hb : d + ‖y‖ ≤ C) :
    ‖x‖ ≤ C := by
  simpa using (dist_triangle x y 0).trans ((add_le_add_left h _).trans (by simpa using hb))

lemma Slice.tube_bound (hs : Slice R g g₀) (hw : Weight R g g₀)
    (h : ℝ) (hb : Near atTop B) :
    Ev (∀ x ∈ R.K, ∀ z, g.tube h x z → ‖z‖ ≤ B) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨_,hx₀,nx⟩ := R.compact.exists_near hx
  exact (near_limited (((hw.near nx).tendsto.const_mul h).add
    ((hs.tends hx₀).uf_near nx).tendsto.norm) hb).mono fun hb _ hz => nbound hz hb

lemma Slice.low (hs : Slice R g g₀) (hw : Weight R g g₀)
    (h d : ℝ) (hb : Near atTop B) :
    Ev (∀ u, Good R g h d u → Bound R 1 B u) := by
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨_,hx₀,nx⟩ := R.compact.exists_near hx
  filter_upwards [hu,hx,hs.tube_bound hw h hb, near_limited
    (((hs.tends hx₀).dnear nx).tendsto.norm.const_add d) hb] with i hu hx hb₀ hb₁
  rw [jnorm_succ', jnorm_zero]
  exact max_le (hb₀ x hx _ (hu.tube hx)) (nbound (hu.slope hx) hb₁)

/-! ## Seed by approximation -/

section
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ Y] in
private lemma extend_seed {u : X → Y} (hu : Reg R 1 u) :
    ∃ v, ContDiff ℝ 1 v ∧ EqOn v u R.K := by
  let s := interior {x | ContDiffAt ℝ 1 u x}
  have hd : Disjoint sᶜ R.K := disjoint_left.mpr fun x hx h => hx
    (mem_interior_iff_mem_nhds.mpr ((hu x h).eventually (by simp)))
  obtain ⟨b,hz,ho,-⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := 1)
    (modelWithCornersSelf ℝ X) isOpen_interior.isClosed_compl R.compact.isClosed hd
  have hb : ContDiff ℝ 1 b := by simpa using contMDiff_iff_contDiff.mp b.contMDiff
  refine ⟨fun x => b x • u x, contDiff_iff_contDiffAt.mpr (fun x => ?_), fun x hx => ?_⟩
  · by_cases hx : x ∈ s
    · exact hb.contDiffAt.smul (interior_subset hx)
    · refine (contDiffAt_const (c := (0:Y))).congr_of_eventuallyEq ?_
      exact (hz.filter_mono (nhds_le_nhdsSet hx)).mono fun y h => by simp only [h, zero_smul]
  · simp only [(ho.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds, one_smul]

private lemma smooth_seed {u : X → Y} (hu : Reg R 1 u) (hc : Canon R u) :
    ∃ v : ℕ → X → Y, (∀ i, Canon R (v i)) ∧ (∀ i, Reg R ∞ (v i)) ∧
      (∀ x ∈ R.K, TendsCAt 1 atTop v u x) := by
  obtain ⟨w, hw, he⟩ := extend_seed hu
  have he : w ∘ R.r = u := funext fun x => (he (R.mem x)).trans (hc x)
  rw [← he]
  obtain ⟨v,hv,ht,-⟩ := PDE.smoothApprox (n := 1) (f := w) (by simpa)
  rw [WithTop.coe_one] at ht
  refine ⟨fun i => v i ∘ R.r, fun i x => congrArg (v i) (R.fix (R.mem x)),
    fun i x hx => (hv i).contDiffAt.comp _ (R.smooth hx),
    fun x hx => (R.cd1 hx).tendsCAt.andThen (ht _ (mem_univ _))⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
lemma Slice.ev_good (hs : Slice R g g₀) (hw : Weight R g g₀) (hh : 0 < h) (hd : 0 < d)
    {u : Hy (X → Y)} (hc : Ev (Canon R u))
    (ht : ∀ x ∈ R.K, TendsCAt 1 uf (fun _ => u) g₀.f x)
    (hz : Ev (∀ x ∈ R.K, g.w x = 0 → u x = g.f x)) :
    Ev (Good R g h d u) := by
  have he (x) (hx : x ∈ R.K) : TendsCAt 1 uf (fun _ => u - g.f) 0 x := by
    simpa using! (ht x hx).sub (hs.tends hx)
  have hr : Ev (∀ x ∈ R.K, ContDiffAt ℝ 1 u x ∧ g.slope d x (fderiv ℝ u x)) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨_,hx₀,nx⟩ := R.compact.exists_near hx
    refine ((ht _ hx₀).cdnear nx).and ?_
    exact (((ht _ hx₀).dnear nx).tendsto.dist ((hs.tends hx₀).dnear nx).tendsto).eventually
      (ge_mem_nhds ((dist_self _).trans_lt hd))
  filter_upwards [hc, hr, hw.error he (hz.mono fun hz _ hx h => sub_eq_zero.mpr (hz _ hx h)) hh]
    with i hc hr he'
  exact ⟨hc,fun x hx => (hr x hx).1,fun hx => by rw [Gauge.tube, dist_eq_norm]; exact he' _ hx,
    fun hx => (hr _ hx).2⟩

lemma Slice.prepared (hs : Slice R g g₀) (hw : Weight R g g₀) (n : ℕ)
    (hh : 0 < h) (hd : 0 < d) (hb : Near atTop B) :
    Ev (Prepared R g h d n B) := by
  obtain ⟨v,hc,hr,ht⟩ := smooth_seed (fun _ hx => (hs.tends hx).contDiffAt) hs.canon₀
  obtain ⟨p,p₀,hp₀,np,hp⟩ : ∃ (p : Hy X) (p₀ : X), p₀ ∈ R.K ∧ Near (𝓝 p₀) p ∧
      Ev (∀ x, g.w x = 0 → x = p) := by
    rcases hw with ⟨h,-⟩ | ⟨p,p₀,hp⟩
    · exact ⟨R.r 0,_,R.mem _,tendsto_const_nhds,h.mono fun h x he =>
        (one_ne_zero ((h x).symm.trans he)).elim⟩
    · exact ⟨_,_,hp.pin₀.mem,hp.near,hp.pin.mono fun pin x he =>
        dist_eq_zero.mp ((pin.w x).symm.trans he)⟩
  let seed : Hy (ℕ → X → Y) := fun j x => v j x + (g.f p - v j p)
  have npg := (hs.tends hp₀).uf_near np
  have hg (j : Hy ℕ) (hj : Near atTop j) : Ev (Good R g h d (seed j)) := by
    refine hs.ev_good hw hh hd
      (Eventually.of_forall fun i x => congrArg (· + _) (hc j x)) (fun x hx => ?_)
      (hp.mono fun hp x _ he => ?_)
    · simpa using! ((ht x hx).reindex hj.tendsto).add (tendsCAt_const
        (npg.tendsto.sub (((ht _ hp₀).reindex hj.tendsto).uf_near np).tendsto))
    · simp [hp x he, seed]
  obtain ⟨j,-,hj⟩ := underspill (q := fun j => Good R g h d (seed j))
    (eventually_ge_atTop 0) hg
  have hu (x) (hx : x ∈ R.K) : TendsCAt n uf (fun _ => seed j)
      (fun x => v j x + (g₀.f p₀ - v j p₀)) x :=
    ((hr j x hx).tendsCAt.add (tendsCAt_const
      (npg.tendsto.sub ((hr j _ hp₀).continuousAt.tendsto.comp np.tendsto)))).of_le
      (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
  filter_upwards [hs.low hw h d hb, hj, bound_of_limit hu hb] with i hlow hj hr
  exact ⟨fun {u} => hlow u, _, hj, hr⟩

end

/-! ## Full comparison -/

namespace Family
variable (H : Family X Y)
abbrev Input (X Y : Type) := (ℝ × ℝ) × X × Y

def total (z : Input X Y) := (H.A z.1.1 z.1.2).total z.2
def centered (τ : ℝ) (z : Input X Y) := (H.A (z.1.1+τ) (z.1.2+τ)).total z.2
def jet (n : ℕ) (z : Input X Y) := jnorm n (H.A z.1.1 z.1.2).total z.2

def Comp (s t p : ℝ) (z : X × Y) : Prop :=
  (H.A t p).total ((H.A s t).total z) = (H.A s p).total z

def Periodic (P : ℝ) : Prop :=
  Function.Periodic H.G P ∧ ∀ s t, H.A (s+P) (t+P) = H.A s t

end Family

/-- Converging orders required if high comparison, or else just through C¹. -/
def Order (high : Prop) (n m : ℕ) : Prop := m = 1 ∨ (high ∧ m = n)

open Family (Input)

section
variable (R : Retract X) (n : ℕ) (σ : ℝ) (high : Prop)
  (H : Hy (Family X Y)) (τ : Hy ℝ) (H₀ : Family X Y)

structure World : Prop extends Scene R n σ H τ H₀ where
  tends {m : ℕ} : Order high n m → ∀ s t, ∀ x ∈ R.K,
    TendsCAt m uf (fun _ => H.centered τ) H₀.total ((s,t), x, (H₀.G s).f x)
  cd {s t : Hy ℝ} {s₀ t₀ : ℝ} {z : Hy (X × Y)} {x : X} :
    Near (𝓝 s₀) s → Near (𝓝 t₀) t → x ∈ R.K → Near (𝓝 (x,(H₀.G s₀).f x)) z →
    Ev (ContDiffAt ℝ n H.total ((s+τ,t+τ), z))
  comp {s t p : Hy ℝ} {s₀ t₀ p₀ : ℝ} {z : Hy (X × Y)} {x : X} :
    Near (𝓝 s₀) s → Near (𝓝 t₀) t → Near (𝓝 p₀) p →
    x ∈ R.K → Near (𝓝 (x,(H₀.G s₀).f x)) z → Ev (z.1 ∈ R.K) →
    Ev (H.Comp (s+τ) (t+τ) (p+τ) z)

structure Exact (P : Hy ℝ) : Prop where
  sign : |σ| = 1
  periodic : Ev (H.Periodic P)
  steady : Ev (0 < P ∨ high)
  all (τ : Hy ℝ) : ∃ H₀, World R n σ high H τ H₀

end

variable {H : Hy (Family X Y)} {σ : ℝ} {high : Prop} {P : Hy ℝ}

lemma Exact.fleet (he : Exact R n σ high H P) : Fleet R n σ H :=
  ⟨he.sign, fun τ => (he.all τ).imp fun _ h => h.toScene⟩

/-! ## Internal boundedness by periodicity -/

namespace Family

variable (R : Retract X) (H : Family X Y) (n : ℕ) (high : Prop) (W : Set ℝ)

def area (h : ℝ) : Set (Input X Y) :=
  {v | v.1.2 - v.1.1 ∈ W ∧ v.2.1 ∈ R.K ∧ (H.G v.1.1).tube h v.2.1 v.2.2}

structure SpaceTest (e C : ℝ) (s t : ℝ) (z : X × Y) : Prop where
  cd (v) : dist v ((s,t),z) ≤ e → ContDiffAt ℝ n H.total v
  size : ‖z.2‖ ≤ C
  comp (p) : p-t ∈ W → H.Comp s t p z
  jet : high → H.jet n ((s,t),z) ≤ C

def SpaceReady (h e C : ℝ) : Prop :=
  ∀ s t, t-s ∈ W → ∀ x ∈ R.K, ∀ z, (H.G s).tube h x z → SpaceTest H n high W e C s t (x,z)

def JetBound (h C : ℝ) : Prop :=
  ∀ v ∈ H.area R W h, H.jet n v ≤ C

variable {R H n high W}

lemma continuous_jet {v : Input X Y} (hc : ContDiffAt ℝ n H.total v) :
    ContinuousAt (H.jet n) v :=
  tends_jnorm (((tendsCAt_const continuousAt_fst.tendsto).prodMk tendsCAt_id).andThen
    hc.tendsCAt) continuousAt_snd.tendsto

lemma SpaceReady.high_bound {e C : ℝ} (hs : SpaceReady R H n high W h e C) (hhi : high) :
    JetBound R H n W h C :=
  fun _ hv => (hs _ _ hv.1 _ hv.2.1 _ hv.2.2).jet hhi

lemma SpaceReady.bound [FiniteDimensional ℝ Y]
    {e C P : ℝ} (hs : SpaceReady R H n high W h e C)
    (pos : 0 < P) (hp : H.Periodic P) (hw : IsCompact W) (he : 0 < e) :
    ∃ D, JetBound R H n W h D := by
  let I := Icc 0 (0+P)
  let S := {v ∈ H.area R W h | v.1.1 ∈ I}
  have hk : IsCompact (closure S) := by
    have hi : IsCompact I := isCompact_Icc
    refine ((hi.prod ((hw.prod hi).image (continuous_fst.add continuous_snd))).prod
      (R.compact.prod (isCompact_closedBall (0:Y) C))).closure_of_subset ?_
    rintro ⟨⟨s,t⟩,x,z⟩ ⟨⟨ht,hx,hz⟩,hs'⟩
    exact ⟨⟨hs', (t-s,s), ⟨ht,hs'⟩, sub_add_cancel ..⟩, hx, mem_closedBall_zero_iff.mpr
      (hs s t ht x hx z hz).size⟩
  have hc : ContinuousOn (H.jet n) (closure S) := by
    intro v hv
    obtain ⟨w,⟨⟨ht,hx,hz⟩, -⟩, hd⟩ := Metric.mem_closure_iff.mp hv e he
    exact (continuous_jet ((hs _ _ ht _ hx _ hz).cd _ hd.le)).continuousWithinAt
  obtain ⟨D,hD⟩ := hk.bddAbove_image hc
  refine ⟨D, ?_⟩
  rintro ⟨⟨s,t⟩,x,z⟩ ⟨ht,hx,hz⟩
  obtain ⟨m,hm,-⟩ := existsUnique_add_zsmul_mem_Ico pos s 0
  have hv : ((s+m•P,t+m•P),x,z) ∈ S := by
    refine ⟨⟨by simpa, hx, ?_⟩, hm.1,hm.2.le⟩
    simpa only [hp.1.zsmul m s]
  simpa only [Family.jet, Sheet.joint_zsmul hp.2] using
    hD (mem_image_of_mem _ (subset_closure hv))

end Family

/-! ## Stability of spacetime tests -/

namespace World
variable {τ : Hy ℝ} {H₀ : Family X Y} (hw : World R n σ high H τ H₀)
  {t : Hy ℝ} {t₀ : ℝ} (nt : Near (𝓝 t₀) (t-τ))
  {z : Hy (X × Y)} {x₀ : X} (hx₀ : x₀ ∈ R.K)
  (nz : Near (𝓝 (x₀,(H₀.G 0).f x₀)) z)
include hw nt hx₀ nz

lemma thick {e : Hy ℝ} (he : Near (𝓝 0) e) :
    Ev (∀ v, dist v ((τ,t),z) ≤ e → ContDiffAt ℝ n H.total v) := by
  refine ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
  have nv : Near (𝓝 ((0,t₀),(x₀,(H₀.G 0).f x₀))) ((v.1.1-τ,v.1.2-τ),v.2) := by
    refine near_bound (u := ((τ-τ,t-τ),z)) ?_ he ?_
    · simp only [sub_self]
      exact (tendsto_const_nhds.prodMk_nhds nt.tendsto).prodMk_nhds nz.tendsto
    · simpa only [Prod.dist_eq, dist_sub_right] using hv
  have nt' := continuousAt_fst.tendsto.comp nv.tendsto
  simpa using hw.cd (continuousAt_fst.tendsto.comp nt') (continuousAt_snd.tendsto.comp nt')
    hx₀ (continuousAt_snd.tendsto.comp nv.tendsto)

lemma test {e : Hy ℝ} (he : Near (𝓝 0) e) (hb : Near atTop B) {W : Set ℝ} (hW : IsCompact W)
    (hx : Ev (z.1 ∈ R.K)) :
    Ev (H.SpaceTest n high W e B τ t z) := by
  have h0 : Near (𝓝 (0:ℝ)) 0 := tendsto_const_nhds
  have hc : Ev (∀ p, p-t ∈ W → H.Comp τ t p z) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    obtain ⟨a,-,ha⟩ := hW.exists_near hp
    have np : Near (𝓝 (a+t₀)) (p-τ) := by
      simpa [Near] using ha.tendsto.add nt.tendsto
    simpa using hw.comp h0 nt np hx₀ nz hx
  have hj : Ev (high → H.jet n ((τ,t),z) ≤ B) := by
    refine ev_imp.mpr fun hh => ?_
    have ht := ((tendsCAt_const (h0.tendsto.prodMk_nhds nt.tendsto)).prodMk tendsCAt_id).andThen
      (hw.tends (Or.inr ⟨hh.exists.choose_spec,rfl⟩) 0 t₀ _ hx₀)
    simp only [Family.centered, zero_add, sub_add_cancel] at ht
    exact near_limited (tends_jnorm ht nz.tendsto) hb
  filter_upwards [hw.thick nt hx₀ nz he, near_limited (continuousAt_snd.tendsto.comp nz).norm hb,
    hc,hj] with i h b c j using ⟨h,b,c,j⟩

end World

theorem Exact.spaceReady (hex : Exact R n σ high H P)
    {W : Set ℝ} (hW : IsCompact W) :
    ∃ e, 0 < e ∧ Ev (∀ h ∈ Icc 0 e, H.SpaceReady R n high W h e e⁻¹) := by
  refine underspill (l := 𝓝[>] 0) eventually_mem_nhdsWithin fun e he => ?_
  have hb : Near atTop e⁻¹ := tendsto_inv_nhdsGT_zero.comp he.tendsto
  have ne : Near (𝓝 0) e := he.tendsto.mono_right nhdsWithin_le_nhds
  refine ev_tiny ne fun h hh => ev_forall.mpr fun s => ev_forall.mpr fun t =>
    ev_imp.mpr fun ht => ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  obtain ⟨_,hw⟩ := hex.all s
  obtain ⟨_, -, nt⟩ := hW.exists_near ht
  obtain ⟨_,hx₀,nx⟩ := R.compact.exists_near hx
  have nz := hw.self.start.tube hw.self.w hh hx₀ nx hz
  exact hw.test nt hx₀ (nx.tendsto.prodMk_nhds nz.tendsto) ne hb hW hx

/-! ## Assembling runs -/

variable {W : Set ℝ} {T : ℝ}

structure Full (R : Retract X) (n : ℕ) (H : Family X Y) (W : Set ℝ) (h d B : ℝ) : Prop
    extends Run R H.G h d H.A W n B where
  cd : ∀ v ∈ H.area R W h, ContDiffAt ℝ n H.total v

open Family

lemma full_of {H : Family X Y} {e C L B : ℝ}
    (hh : 0 ≤ h) (hw : W.Nonempty) (he : 0 ≤ e) (hp : BaseBound R n B)
    (hg : ∀ s, Prepared R (H.G s) h d n B)
    (ht : ∀ s t, t-s ∈ W → Shallow R n (H.G s) (H.G t) (H.A s t) h d L ∧
      Step R (H.G s) (H.G t) h d (H.A s t))
    (hs : H.SpaceReady R n high W h e C)
    (hl : L ≤ B) (hj : H.JetBound R n W h B) :
    Full R n H W h d B := by
  have hc (v) (hv : v ∈ H.area R W h) :=
    (hs _ _ hv.1 _ hv.2.1 _ hv.2.2).cd v ((dist_self _).trans_le he)
  refine ⟨⟨hh,hw, fun ht' => (ht _ _ ht').2, hp, hg, ?_,
    fun ht hp hx hz => (hs _ _ ht _ hx _ hz).comp _ hp⟩, hc⟩
  exact fun {s t} hst => (ht s t hst).1.high hl fun x z hx hz => by
    have hv : ((s,t),x,z) ∈ H.area R W h := ⟨hst,hx,hz⟩
    have hf : ContDiffAt ℝ n (fun z => ((s,t),z)) (x,z) :=
      contDiffAt_const.prodMk contDiffAt_id
    exact ⟨(hc _ hv).comp _ hf, by simpa only [jet] using hj _ hv⟩

section Build
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem Fleet.prepared (hf : Fleet R n σ H) (hh : 0 < h) (hd : 0 < d)
    (a : ℝ) : ∃ C, a ≤ C ∧ Ev (∀ B : ℝ, C ≤ B →
      BaseBound R n B ∧ ∀ s, Prepared R (H.G s) h d n B) := by
  refine underspill (eventually_ge_atTop a) fun C hc =>
    ev_forall.mpr fun B => ev_imp.mpr fun hb => ?_
  have hb' := tendsto_atTop_mono' uf hb hc.tendsto
  refine (baseBound R n hb').and (ev_forall.mpr fun s => ?_)
  obtain ⟨_,hs⟩ := hf.all s
  exact hs.self.start.prepared hs.self.w n hh hd hb'

theorem Exact.full (hex : Exact R n σ high H P) (hn : 0 < n)
    (hT : 0 < T) (ht : Threshold R n σ H T) {a : ℝ} (ha : 0 < a) :
    ∃ h ∈ Ioc 0 a, ∃ d ∈ Ioc 0 a, ∃ C : ℝ,
      Ev (∃ B, (high → B = C) ∧ Full R n H (laps σ T) h d B) := by
  obtain ⟨e,he,hs⟩ := hex.spaceReady (laps_compact (σ := σ) (T := T))
  obtain ⟨h,⟨hh,hhe⟩,d,⟨hd,hde⟩,L,hr⟩ := hex.fleet.ready ht hn (lt_min ha he)
  obtain ⟨C,hC,hp⟩ := hex.fleet.prepared hh hd (max L e⁻¹)
  refine ⟨h,⟨hh,le_trans hhe (min_le_left ..)⟩,d,⟨hd,le_trans hde (min_le_left ..)⟩,C,?_⟩
  filter_upwards [hs,hr,hp,hex.periodic,hex.steady] with i hs hr hp hper pos
  have hs := hs _ ⟨hh.le,hhe.trans (min_le_right ..)⟩
  obtain ⟨B,hB,hBC,hj⟩ : ∃ B, C ≤ B ∧ (high → B = C) ∧ H.JetBound R n (laps σ T) h B := by
    by_cases hhi : high
    · exact ⟨C, le_rfl, fun _ => rfl, fun _ hv =>
        (hs.high_bound hhi _ hv).trans ((le_max_right ..).trans hC)⟩
    · obtain ⟨D,hD⟩ := hs.bound (pos.resolve_right hhi) hper laps_compact he
      exact ⟨max C D, le_max_left .., fun h => (hhi h).elim,
        fun _ hv => (hD _ hv).trans (le_max_right ..)⟩
  exact ⟨B,hBC,full_of hh.le (laps_nonempty hT) he.le (hp B hB).1 (hp B hB).2 hr hs
    ((le_max_left ..).trans (hC.trans hB)) hj⟩

end Build

/-! ## Spacetime regularity -/

def Parametrizes (I : Set ℝ) (p : ℝ × X → X × Y) (u : ℝ × X → Y) : Prop :=
  ∀ t ∈ I, ∀ x, u (t,(p (t,x)).1) = (p (t,x)).2

lemma parametrizes [CompleteSpace X] {p : Hy (ℝ × X → X × Y)} {p₀ : ℝ × X → X × Y}
    {u : Hy (ℝ × X → Y)} {u₀ : ℝ × X → Y} {t : ℝ} {x : X} {I : Set ℝ}
    {k : ℕ∞ω} (hk : 1 ≤ k)
    (ht : TendsCAt k uf (fun _ => p) p₀ (t,x))
    (hi : (fderiv ℝ (fun x => (p₀ (t,x)).1) x).IsInvertible)
    (hI : I ∈ 𝓝 t)
    (hu : Ev (Parametrizes I p u)) (hu₀ : Parametrizes I p₀ u₀) :
    TendsCAt k uf (fun _ => u) u₀ (t,(p₀ (t,x)).1) := by
  let L (p : ℝ × X → X × Y) (z : ℝ × X) := (z.1,(p z).1)
  have hl : TendsCAt k uf (fun _ => L p) (L p₀) (t,x) :=
    tendsCAt_fst.prodMk ht.fst
  have hc := (ht.fst.contDiffAt.of_le hk).differentiableAt_one
  have hd : (fderiv ℝ (L p₀) (t,x)).IsInvertible := by
    rw [show L p₀ = fun z => (z.1,(p₀ z).1) from rfl,
      differentiableAt_fst.fderiv_prodMk hc, fderiv_fst]
    apply invertible_triangular
    rw [← fderiv_slice2 hc]
    exact hi
  obtain ⟨j,j₀,hj,-,hj₀,he,he₀⟩ := hl.exists_inverse hk hd
  have hb := hj.andThen (hj₀.self_of_nhds ▸ ht.snd)
  have solve {u p} (hu : Parametrizes I p u) {z y : ℝ × X}
      (he : L p y = z) (h : z.1 ∈ I) : (p y).2 = u z := by
    subst z
    exact (hu y.1 h y.2).symm
  have hz : ∀ᶠ z in 𝓝 (L p₀ (t,x)), z.1 ∈ I := continuousAt_fst hI
  refine hb.congr ?_ ((he₀.and hz).mono fun _ h => solve hu₀ h.1 h.2)
  filter_upwards [he, tendsto_fst.eventually hu, tendsto_snd.eventually hz] with z he hu hz
  exact solve hu he hz

lemma target {W : Set ℝ} (hw : ∃ a, W ∈ 𝓝 a) (t : ℝ) :
    ∃ s, {t | t-s ∈ W} ∈ 𝓝 t := by
  obtain ⟨a,ha⟩ := hw
  refine ⟨t-a, (tendsto_id.sub_const (t-a)) ?_⟩
  simpa

variable {k : ℕ}

structure Invariant (R : Retract X) (k : ℕ) (H : Family X Y) (W : Set ℝ) (P : ℝ)
    (U : ℝ → X → Y) : Prop where
  periodic : Function.Periodic U P
  canon (s) : Canon R (U s)
  cd (s) : ∀ x ∈ R.K, ContDiffAt ℝ k (Function.uncurry U) (s,x)
  sends {s t} : t-s ∈ W → ∀ x, U t ((H.A s t).base (U s) x) = (H.A s t).q (x,U s x)
  bij {s t} : t-s ∈ W → BijOn ((H.A s t).base (U s)) R.K R.K
  pin (s) : ∀ x ∈ R.K, (H.G s).w x = 0 → U s x = (H.G s).f x

lemma Full.invariant [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {H : Family X Y} {P C : ℝ} (hf : Full R (k+1) H W h d C) (hk : 1 ≤ k)
    (hp : H.Periodic P) (hw : ∃ a, W ∈ 𝓝 a) {U : ℝ → X → Y}
    (hu : Solution R H.G h d H.A W U) :
    Invariant R k H W P U := by
  have hc := fun s => (hu.good s).canon
  have hs := fun {s t} (ht : t-s ∈ W) => congrFun
    ((hu.sends ht).global (hf.ready ht).shell (hc s) (hc t))
  have hb := fun {s t} (ht : t-s ∈ W) => (hf.ready ht).bij (hu.good s)
  refine ⟨hu.periodic hf.ready hf.lengths hf.nonneg hp.1 hp.2, hc, ?_, hs, hb, ?_⟩
  · intro t y hy
    obtain ⟨s,hI⟩ := target hw t
    have ht : t-s ∈ W := show t ∈ {t | t-s ∈ W} from mem_of_mem_nhds hI
    obtain ⟨x,hx,rfl⟩ := (hb ht).surjOn hy
    let p (v : ℝ × X) := (H.A s v.1).total (v.2,U s v.2)
    have hv : ((s,t),x,U s x) ∈ H.area R W h := ⟨ht,hx,(hu.good s).tube hx⟩
    have cp : ContDiffAt ℝ k p (t,x) :=
      ((hf.cd _ hv).of_le (m := (k : ℕ∞ω)) (by exact_mod_cast k.le_succ)).comp
        (f := fun (v : ℝ × X) => ((s,v.1), v.2, U s v.2)) (t,x)
        ((contDiffAt_const.prodMk contDiffAt_fst).prodMk (contDiffAt_snd.prodMk
          (((hf.closed hk hu s).reg x hx).comp (t,x) contDiffAt_snd)))
    have hparam : Parametrizes {t | t-s ∈ W} p (Function.uncurry U) :=
      fun _ ht => hs ht
    exact (parametrizes (by exact_mod_cast hk) cp.tendsCAt
      ((hf.ready ht).invert_base (hu.good s) hx) hI
      (Eventually.of_forall fun _ => hparam) hparam).contDiffAt
  · intro s x hx hz
    simpa [Gauge.tube,hz] using (hu.good s).tube hx

variable {U : Hy (ℝ → X → Y)}

/-- Spacetime convergence to all models. -/
def Tracks (R : Retract X) (k : ℕ) (σ : ℝ) (high : Prop)
    (H : Hy (Family X Y)) (U : Hy (ℝ → X → Y)) : Prop :=
  ∀ {τ : Hy ℝ} {H₀ : Family X Y}, World R (k+1) σ high H τ H₀ →
    ∀ m, Order high k m → ∀ t y, y ∈ R.K →
      TendsCAt m uf (fun _ (v : ℝ × X) => U (v.1+τ) v.2)
        (fun v => (H₀.G v.1).f v.2) (t,y)

lemma tracks_of_slice [CompleteSpace X] (hk : 1 ≤ k)
    (hu : Ev (Invariant R k H W P U)) (hW : ∃ a, W ∈ 𝓝 a)
    (hs : ∀ {τ : Hy ℝ} {H₀ : Family X Y}, World R (k+1) σ high H τ H₀ →
      ∀ m, Order high k m → ∀ s x, x ∈ R.K →
        TendsCAt m uf (fun _ => U (s+τ)) (H₀.G s).f x) :
    Tracks R k σ high H U := by
  intro τ H₀ hw m hm t y hy
  obtain ⟨s,hI⟩ := target hW t
  have hl := fun t : ℝ => hw.leg (s₀ := s) (t₀ := t) tendsto_const_nhds tendsto_const_nhds
  obtain ⟨x,hx,rfl⟩ := (hl t).bij.surjOn hy
  obtain ⟨j,hj,hm₁,hmj⟩ : ∃ j, Order high (k+1) j ∧ 1 ≤ (m : ℕ∞ω) ∧ (m : ℕ∞ω) ≤ j := by
    rcases hm with rfl | ⟨h,rfl⟩
    · exact ⟨1,Or.inl rfl, by simp, le_rfl⟩
    · exact ⟨_,Or.inr ⟨h,rfl⟩, by exact_mod_cast hk, by exact_mod_cast Nat.le_succ _⟩
  have ht : TendsCAt m uf (fun _ (v : ℝ × X) => ((s,v.1),v.2,U (s+τ) v.2))
      (fun v => ((s,v.1),v.2,(H₀.G s).f v.2)) (t,x) :=
    (tendsCAt_fixed.prodMk tendsCAt_fst).prodMk
      (tendsCAt_snd.prodMk (tendsCAt_snd.andThen (hs hw m hm s x hx)))
  have hp : TendsCAt m uf
      (fun _ (v : ℝ × X) => (H.A (s+τ) (v.1+τ)).total (v.2,U (s+τ) v.2))
      (fun v => (H₀.A s v.1).total (v.2,(H₀.G s).f v.2)) (t,x) :=
    ht.andThen ((hw.tends hj s t x hx).of_le hmj)
  refine parametrizes hm₁ hp ((hl t).inv hx) hI (hu.mono fun hu t' ht' =>
      hu.sends (s := s+τ) (t := t'+τ) (by simpa using ht')) ?_
  exact fun t _ => congrFun (hl t).global

/-! ## Solver -/

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem Exact.solve (hex : Exact R (k+1) σ high H P) (hk : 1 ≤ k) :
    ∃ T, 0 < T ∧ ∃ U : Hy (ℝ → X → Y),
      Ev (Invariant R k H (laps σ T) P U) ∧
      Tracks R k σ high H U := by
  obtain ⟨T,hT,ht⟩ := hex.fleet.threshold
  let W := laps σ T
  obtain ⟨h,⟨hh,-⟩,d,⟨hd,-⟩,C,hc⟩ := hex.full (by omega) hT ht zero_lt_one
  obtain ⟨B,hc⟩ := ev_exists.mp hc
  obtain ⟨U,hu⟩ : ∃ U : Hy (ℝ → X → Y), Ev (Solution R H.G h d H.A W U) :=
    ev_exists.mp (hc.mono fun hc => (hc.2.solve hk).imp fun _ => And.left)
  have hw := laps_inside hex.sign hT
  have hi : Ev (Invariant R k H W P U) := by
    filter_upwards [hex.periodic, hc, hu] with i hp hc hu using hc.2.invariant hk hp hw hu
  refine ⟨T,hT,U,hi,tracks_of_slice hk hi hw ?_⟩
  have snug (a : ℝ) (ha : 0 < a) : Ev (Fit R H.G a a U) := by
    obtain ⟨h',hh',d',hd',_,hc'⟩ := hex.full (by omega) hT ht (lt_min ha (lt_min hh hd))
    filter_upwards [hc, hu, hc'] with i hc hu hc'
    obtain ⟨_,_,hf⟩ := hc'
    obtain ⟨V,hv,-⟩ := hf.solve hk
    obtain ⟨ha',hb'⟩ := le_min_iff.mp hh'.2
    obtain ⟨ha'',hb''⟩ := le_min_iff.mp hd'.2
    rw [hu.unique hc.2.ready hc.2.lengths hh.le hv
      (le_min_iff.mp hb').1 (le_min_iff.mp hb'').2]
    obtain ⟨l,hl⟩ := hf.lengths
    intro s
    exact (hv.good s).mono ha' ha'' (fun _ =>
      (hf.ready (t := l+s) (by simpa using hl)).w)
  obtain ⟨a,na,ha⟩ : ∃ a : Hy ℝ, Near (𝓝 0) a ∧ Ev (Fit R H.G a a U) := by
    by_contra! hn
    obtain ⟨a,ha,hbad⟩ := small (q := fun a => ¬ Fit R H.G a a U) zero_lt_one
      fun a na => ev_not.mpr (hn a (na.tendsto.mono_right nhdsWithin_le_nhds))
    exact ev_not.mp hbad (snug a ha.1)
  intro τ H₀ hw m hm s x hx
  have hl := hw.leg (s₀ := s) (t₀ := s) tendsto_const_nhds tendsto_const_nhds
  have hts := fun {x} hx => hl.start.good hl.w na na
    (ha.mono fun ha => ha (s+τ)) (x₀ := x) hx
  rcases hm with rfl|⟨hhi,rfl⟩
  · simpa using hts hx
  refine ClosedStrong.tends (B := C) ?_ (tendsto_pi_nhds.mpr fun y => ?_) hx
  · filter_upwards [hc,hu] with i hc hu
    rw [← hc.1 hhi]
    exact hc.2.closed hk hu _
  · rw [← hl.start.canon₀ y]
    exact ((hts (R.mem y)).tendsto_apply tendsto_const_nhds).congr'
      (hi.mono fun hi => hi.canon _ y)

end Geometry.GGT

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
