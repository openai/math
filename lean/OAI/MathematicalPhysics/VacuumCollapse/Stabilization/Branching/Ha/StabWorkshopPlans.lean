module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabWorkshopFloor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Estimates used in uniform machine and drum theory

`Machine.Bid`: IVP estimate at a single level, within a budget, on a slab.
`Machine.Plan`: wellposed, with bids at all (standard) levels in reach.
`Machine.Gentle`: pure para machine with controlled frequency costs (the
frequency of detuning itself is *not* charged).
`Drum.Open`: machine and drum operating globally and periodically.
`Drum.Mild`: budget-controlled knobs of this setup.
`Drum.Chill`: a renewal rate estimate within budget at one level pair.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

namespace Machine

/-- Estimate on the erased shop, within budget, on a specified time slab. -/
def Bid (b : Budget) (l : Hy (Machine I)) (c : Hy Shop) (s : ℝ) (a z : Hy ℝ) : Prop :=
  ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (l.Estimate c.erase s a z C)

structure Plan (b : Budget) (l : Hy (Machine I)) (c : Hy Shop) (r : ℝ) (a z : Hy ℝ) :
    Prop where
  order : Ev (a < z)
  aligned : Ev (l.Aligned a)
  span : z - a ≲[b] 1
  ready : Ev (l.Ready c r (Icc a z))
  bid : ∀ s : ℝ, 1 ≤ s → Ev (l.Reaches r s) → Bid b l c s a z

/-- Para knobs with controlled scales. -/
def Soft (b : Budget) (w : Hy (WaveChoice 3)) : Prop :=
  ∃ g p : Hy (ParaCfg 3),
    Ev (w = .para g p) ∧
    (∃ st : Stencil 3, Ev (g.stencil = st)) ∧ (∃ st : Stencil 3, Ev (p.stencil = st)) ∧
    2 ^ g.start ≲[b] 1 ∧ 2 ^ p.start ≲[b] 1

/-- Controlled pure-para operator. Use with regularity. -/
structure Gentle (b : Budget) (l : Hy (Machine I)) (c : Hy Shop) (T : Hy (Set ℝ)) :
    Prop where
  para : Ev l.Para
  soft : Soft b l.choice
  damp : ∃ d : He.Damp, Ev (l.damp = d)
  st : ∃ st : Stencil 3, Ev (c.st = st)
  lc : l.lc ≲g[b, WS 20 0 T] 1

end Machine

namespace Drum

structure Open (D : Drum) (l : Machine I) (c : Shop) : Prop where
  para : l.Para
  ready : l.Ready c Machine.threshold univ
  good : D.Good c
  period : l.Periodic D.period
  period_shop : c.Periodic D.period

structure Mild (b : Budget) (D : Hy Drum) (l : Hy (Machine I)) (c : Hy Shop) :
    Prop where
  operates : Ev (D.Open l c)
  gentle : Machine.Gentle b l c univ
  stencil : ∃ st : Stencil 3, Ev (D.stencil = st)
  scale : 2 ^ (D.n + D.len) ≲[b] 1
  period : ∃ P : ℝ, Ev (D.period = P)
  plan : Machine.Plan b l c Machine.threshold 0 D.period

def Chill (b : Budget) (D : Hy Drum) (l : Hy (Machine I)) (c : Hy Shop)
    (s t : ℝ) : Prop :=
  ∃ α : ℝ, α < 0 ∧ ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (D.Decay l c s t α C)

end Drum

/-! ## Using the budgets -/

namespace Machine

variable {b b' : Budget} {l : Hy (Machine I)} {c : Hy Shop} {T : Hy (Set ℝ)}
  {r r' s : ℝ} {a z : Hy ℝ}

theorem Bid.erase (h : Bid b l c s a z) : Bid b l c.erase s a z := h

theorem Bid.mono (h : Bid b l c s a z) (hb : b ≤ b') : Bid b' l c s a z :=
  h.imp fun _ hc => ⟨hc.1.mono hb, hc.2⟩

theorem Plan.erase (h : Plan b l c r a z) : Plan b l c.erase r a z :=
  ⟨h.order, h.aligned, h.span, by filter_upwards [h.ready] with _ h using h.erase,
   fun s hs he => (h.bid s hs he).erase⟩

theorem Plan.of_le (h : Plan b l c r a z) (ht : threshold ≤ r') (hr : r' ≤ r) :
    Plan b l c r' a z where
  order := h.order
  aligned := h.aligned
  span := h.span
  ready := by filter_upwards [h.ready] with _ h using h.of_le ht hr
  bid s hs he := h.bid s hs (by filter_upwards [he] with _ h using h.mono hr)

theorem Plan.mono (h : Plan b l c r a z) (hb : b ≤ b') : Plan b' l c r a z :=
  ⟨h.order, h.aligned, h.span.mono hb, h.ready, fun s hs he => (h.bid s hs he).mono hb⟩

theorem Gentle.erase (h : Gentle b l c T) : Gentle b l c.erase T :=
  ⟨h.para, h.soft, h.damp, h.st, h.lc⟩

omit [Fintype I] in
theorem Soft.mono {w : Hy (WaveChoice 3)} (h : Soft b w) (hb : b ≤ b') : Soft b' w := by
  obtain ⟨g, p, he, hg, hp, hg', hp'⟩ := h
  exact ⟨g, p, he, hg, hp, hg'.mono hb, hp'.mono hb⟩

theorem Gentle.mono (h : Gentle b l c T) (hb : b ≤ b') : Gentle b' l c T :=
  ⟨h.para, h.soft.mono hb, h.damp, h.st, h.lc.mono hb⟩

theorem Gentle.restrict (h : Gentle b l c T) {T' : Hy (Set ℝ)} (hs : Ev (T' ⊆ T)) :
    Gentle b l c T' :=
  ⟨h.para, h.soft, h.damp, h.st, h.lc.map (by
    filter_upwards [hs] with _ hs _ hg using WS_mono hg hs)⟩

variable {R : Hy ℝ → Hy ℝ → Prop} [GRel R b]
  {f u : Hy (Ground (I → ℝ))} {d : Hy ℝ}

theorem Bid.ws (h : Bid b l c s a z) (hlen : z - a ≲[b] 1)
    (hu : Ev (l.Sol c 20 (Icc a z) f u))
    (hx : GBound R (Phase.gauge s) (u.pair a) d)
    (hm : Ev ((c.force (max s 20) (Icc a z)).mem f))
    (hf : GBound R (WS (s - 1) 0 (Icc a z)) f d) :
    GBound R (Wave s (Icc a z)) u d := by
  obtain ⟨C, hc, he⟩ := h
  obtain ⟨A, hx, ha⟩ := hx
  obtain ⟨B, hf, hb⟩ := hf
  refine ⟨C * (A + (z - a) * B), ?_, ?_⟩
  · filter_upwards [he, hu, hx, hm, hf] with _ he hu hx hm hf
    exact he.of_erase.ws hu hx hm hf
  · have hm : R ((z - a) * B) d := by simpa only [one_mul] using GRel.mul_right hlen hb
    simpa only [one_mul] using GRel.mul_right hc (GRel.add ha hm)

theorem Bid.force (h : Bid b l c s a z) (hlen : z - a ≲[b] 1) (hs : 20 ≤ s)
    (hu : Ev (l.Sol c 20 (Icc a z) f u))
    (hx : GBound R (Phase.gauge s) (u.pair a) d)
    (hf : GBound R (c.force s (Icc a z)) f d) :
    GBound R (Wave s (Icc a z)) u d :=
  h.ws hlen hu hx (by rw [max_eq_left hs]; exact hf.mem)
    (hf.map (.of_forall (fun _ hf => hf.ws)))

theorem Bid.hom (h : Bid b l c s a z)
    (hu : Ev (l.Sol c 20 (Icc a z) 0 u))
    (hx : GBound R (Phase.gauge s) (u.pair a) d) :
    GBound R (Wave s (Icc a z)) u d := by
  obtain ⟨C, hc, he⟩ := h
  obtain ⟨A, hx, ha⟩ := hx
  refine ⟨C * A, ?_, by simpa only [one_mul] using GRel.mul_right hc ha⟩
  filter_upwards [he, hu, hx] with _ he hu hx using he.of_erase.hom hu hx

end Machine

namespace Drum

variable {s s' t t' : ℝ}

section

variable {D : Drum} {l : Machine I} {c : Shop} {α C C' : ℝ}

theorem Good.erase (h : D.Good c) : D.Good c.erase :=
  ⟨h.period, h.out, Shop.inward_empty _⟩

theorem Open.erase (h : D.Open l c) : D.Open l c.erase :=
  ⟨h.para, h.ready.erase, h.good.erase, h.period, Shop.periodic_erase⟩

theorem Open.can (h : D.Open l c) : l.Can c s univ :=
  h.ready.can (.inr h.para)

theorem Open.positive (h : D.Open l c) : 0 < D.period := h.good.period

theorem Decay.weaken (h : D.Decay l c s t α C) (hs : s ≤ s') (ht : t' ≤ t) :
    D.Decay l c s' t' α C :=
  fun n _ _ hm hx => Phase.gauge_of_le (h n hm (Phase.gauge_of_le hx hs)) ht

theorem Decay.of_erase (h : D.Decay l c.erase s t α C) : D.Decay l c s t α C :=
  fun n _ _ hm => h n (Shop.state_mem_erase hm)

theorem Decay.mono (h : D.Decay l c s t α C) (hC : C ≤ C') : D.Decay l c s t α C' := by
  intro n x A hm hx
  refine Phase.gauge_valid.mono (h n hm hx) ?_
  have hA := Phase.gauge_valid.nonneg hx; gcongr

theorem Decay.nonneg (h : D.Decay l c s t α C) : 0 ≤ C := by
  have he := Phase.gauge_valid.nonneg (h 0 Shop.state_valid.zero_mem
    (Phase.gauge_valid.mono Phase.gauge_valid.zero zero_le_one))
  simpa using he

end

variable {b b' : Budget} {D : Hy Drum} {l : Hy (Machine I)} {c : Hy Shop}

theorem Chill.weaken (h : Chill b D l c s t) (hs : s ≤ s') (ht : t' ≤ t) :
    Chill b D l c s' t' := by
  obtain ⟨α, hα, C, hc, hd⟩ := h
  refine ⟨α, hα, C, hc, ?_⟩
  filter_upwards [hd] with _ hd using hd.weaken hs ht

theorem Chill.mono (h : Chill b D l c s t) (hb : b ≤ b') : Chill b' D l c s t := by
  obtain ⟨α, hα, C, hc, hd⟩ := h
  exact ⟨α, hα, C, hc.mono hb, hd⟩

theorem Chill.of_erase (h : Chill b D l c.erase s t) : Chill b D l c s t := by
  obtain ⟨α, hα, C, hc, hd⟩ := h
  exact ⟨α, hα, C, hc, by filter_upwards [hd] with _ hd using hd.of_erase⟩

theorem Mild.erase (h : Mild b D l c) : Mild b D l c.erase :=
  ⟨by filter_upwards [h.operates] with _ h using h.erase,
    h.gentle.erase, h.stencil, h.scale, h.period, h.plan.erase⟩

theorem Mild.mono (h : Mild b D l c) (hb : b ≤ b') : Mild b' D l c :=
  ⟨h.operates, h.gentle.mono hb, h.stencil, h.scale.mono hb, h.period, h.plan.mono hb⟩

end Drum

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
