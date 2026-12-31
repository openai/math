module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Two.FromEscape
import OAI.MathematicalPhysics.NewtonianGravity.Slice

/-!
# Moving to an apocenter cut for Deck

First hop on the seam. Continue to the positive-binding side; the time here
is bounded so is strictly smaller than the wind time, splitting the wind in
two positive pieces. Use periodicity to obtain **one width for all phases**.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer
open Triple Final Metric Filter
open scoped ContDiff Real Topology
noncomputable section
open scoped FastNormed

namespace Landing

abbrev P := ℝ × Port 3
abbrev Q := ℝ × PC 3

def base (β : ℝ) : Port 3 := (0, 0, β)

lemma equator_base (β : ℝ) : Port.equator 3 (base β) = base β :=
  Prod.ext (map_zero (Center.equator 3)) rfl

variable (T : Setup)

def safe (x : P) := T.main.safe 3 T.m T.h x

def outlet : P → RPt 3 := T.main.shore 3 .future T.m T.h

def valid (c : EpochCut) (y : Q) := c.At (Param.ofMass y.1 T.m, y.2)

def post (c : EpochCut) (y : Q) := c.station (Param.ofMass y.1 T.m, y.2)

structure OK : Prop where
  api : EpochAPI
  setup : T.Good
  total : T.m.total = 1
  energy : T.h = -1 / 2
  para : T.main.IsPara

variable {T}

namespace OK

variable (h : OK T)
include h

lemma slice {c y} (hy : valid T c y) :
    SliceAt ∞ T.m T.h (std 3) (post T c) y := by
  have a := (h.api.atDim (.inr rfl)).slice hy
  rw [h.energy, ← Param.mass_ofMass y.1 h.total]
  exact (a.slice.mono (by decide : 1 ≤ (∞ : ℕ∞ω)) le_top :)

/-- Find a hop on the planar seam. -/
lemma plane (β : ℝ) :
    let x : ℝ × Port 2 := (T.spin 1, 0, 0, β)
    T.main.safe 2 T.m T.h x ∧
      ∃ (c : EpochCut) (y : PC 2) (δ : Pair), c.At (T.param 1, y) ∧
        Hop T.m T.h (T.main.shore 2 .future T.m T.h x)
          (c.station (T.param 1, y)) δ ∧ 0 < δ.1 := by
  intro x
  have hj : 0 < T.spin 1 := mul_pos h.setup.σ_pos one_pos
  have em : (T.param 1).mass = T.m := Param.mass_ofMass _ h.total
  have hp : (T.param 1).Valid := ⟨hj, by rw [em]; exact h.setup.pos⟩
  have hs : T.main.safe 2 T.m T.h x :=
    h.setup.seam.safe_phase
      (h.setup.safe_ball.self_of_nhds 0 ((norm_zero).le.trans h.setup.r_pos.le))
      β
  refine ⟨hs, ?_⟩
  rw [← em, h.energy] at hs ⊢
  obtain ⟨c, y, δ, _, hy, he, ht⟩ :=
    (h.api.atDim (.inl rfl)).outlet (.inl rfl) hp (h.para.escape hs .future)
      (Harbor.area_pos hs hj :) (T.main.slice hs .future).regJ_eq
  exact ⟨c, y, δ, hy, he, ht⟩

lemma start (β : ℝ) :
    safe T (T.spin 1, base β) ∧
      ∃ (c : EpochCut) (y : PC 3) (δ : Pair),
        valid T c (T.spin 1, y) ∧ pcRefl y = y ∧
          Hop T.m T.h (outlet T (T.spin 1, base β)) (post T c (T.spin 1, y)) δ ∧
          0 < δ.1 := by
  obtain ⟨hs, c, y, δ, hy, he, ht⟩ := h.plane β
  have hj : 0 < T.spin 1 := mul_pos h.setup.σ_pos one_pos
  have hs' := T.main.safe_incl.mpr ⟨hj.ne', hs⟩
  have v := (h.api.valid_up c (-1 / 2, T.param 1, y)).mpr hy
  have hp := he.plane h.setup.pos
  rw [← T.main.shore_incl hs', ← h.api.station_up hy] at hp
  exact ⟨hs', c, pcUp y, δ, v, pcRefl_up y, hp, ht⟩

end OK

def duration (T : Setup) (p : P) := T.main.duration 3 (T.m, T.h, p)

/-- Continuation from outlet to cut unrolled across the seam. -/
structure Landing where
  c : EpochCut
  f : P → PC 3
  e : P → Pair

structure Fits (T : Setup) (L : Landing) (p : P) : Prop where
  safe : Landing.safe T p
  valid : Landing.valid T L.c (p.1, L.f p)
  hop : Hop T.m T.h (outlet T p) (post T L.c (p.1, L.f p)) (L.e p)
  pos : 0 < (L.e p).1
  smooth : ContDiffAt ℝ ∞ L.f p
  cont : ContinuousAt L.e p

namespace OK

variable (h : OK T)
include h

lemma launch (β : ℝ) :
    ∃ L : Landing, pcRefl (L.f (T.spin 1, base β)) = L.f (T.spin 1, base β) ∧
      ∀ᶠ p in 𝓝 (T.spin 1, base β), Fits T L p := by
  obtain ⟨hs, c, y, δ, hy, hr, hp, ht⟩ := h.start β
  obtain ⟨f, e, ef, ee, hf, he, hhop⟩ :=
    (T.main.slice hs .future).exists_continuation (h.slice hy) hp
  rw [← ef] at hr
  refine ⟨⟨c, f, e⟩, hr, ?_⟩
  have so : IsOpen {p | safe T p} := (T.main.isOpen_safe 3).preimage
    (continuous_const.prodMk (continuous_const.prodMk continuous_id'))
  have vo : IsOpen {q | valid T c q} := ((h.api.atDim (.inr rfl)).open_at c).preimage
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  rw [← ef] at hy
  rw [← ee] at ht
  have g := continuousAt_fst.prodMk hf.continuousAt
  filter_upwards [so.eventually_mem hs, g.eventually (vo.eventually_mem hy), hhop,
      he.continuousAt.fst.eventually (lt_mem_nhds ht), hf.ev, he.ev]
    with _ s v hop t cf ce using ⟨s, v, hop, t, cf, ce.continuousAt⟩

variable {L : Landing} {p : P} (hl : ∀ᶠ r in 𝓝 p, Fits T L r)
include hl

/-- Local injectivity by reverse continuation. -/
lemma inverse : ∃ g : Q → Port 3, ∀ᶠ r in 𝓝 p, g (r.1, L.f r) = r.2 := by
  have lp := hl.self_of_nhds
  have hm := h.setup.pos
  have A := T.main.slice lp.safe .future
  obtain ⟨g, e, eg, ee, hg, he, hhop⟩ :=
    (h.slice lp.valid).exists_continuation A (lp.hop.symm hm (.inr rfl))
  have cf := continuousAt_fst.prodMk lp.smooth.continuousAt
  have cg := hg.continuousAt.tendsto.comp cf
  rw [eg] at cg
  have ce := (he.continuousAt.tendsto.comp cf).sub lp.cont.tendsto.neg
  rw [ee, sub_self] at ce
  have hr := hl.mono fun _ l => l.hop.symm hm (.inr rfl)
  exact ⟨g, (A.unique continuousAt_fst cg continuousAt_snd ce (cf.eventually hhop) hr).1⟩

lemma duration_gt (hb : p.2.2.1 = 0) :
    ∀ᶠ r in 𝓝 p, 0 < r.2.2.1 → (L.e r).1 < duration T r := by
  have lp := hl.self_of_nhds
  obtain ⟨t, ht⟩ := exists_gt (L.e p).1
  have hed := (h.setup.seam.tends lp.safe hb).eventually (eventually_ge_atTop t)
  rw [eventually_nhdsWithin_iff] at hed
  filter_upwards [lp.cont.fst.eventually (gt_mem_nhds ht),
    (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)).eventually hed]
    with _ lt d b using lt.trans_le (d b)

/-- The germ is equivariant by uniqueness. -/
lemma equator (hbase : Port.equator 3 p.2 = p.2) (hr : pcRefl (L.f p) = L.f p) :
    ∀ᶠ r in 𝓝 p, L.f (r.1, Port.equator 3 r.2) = pcRefl (L.f r) := by
  let R : P → P := fun r => (r.1, Port.equator 3 r.2)
  have rp : R p = p := Prod.ext rfl hbase
  have cr : Continuous R :=
    continuous_fst.prodMk ((Port.equator 3).continuous.comp continuous_snd)
  have tr := cr.tendsto p
  rw [rp] at tr
  have lp := hl.self_of_nhds
  have hop1 := (tr.eventually hl).mono fun _ l => l.hop
  have hop2 : ∀ᶠ r in 𝓝 p, Hop T.m T.h (outlet T (R r))
      (post T L.c (r.1, pcRefl (L.f r))) (L.e r) := by
    filter_upwards [hl] with r l
    have e1 : outlet T (R r) = mapR (flipAxis 3 2) (outlet T r) :=
      T.main.shore_equator l.safe .future
    have e2 : post T L.c (r.1, pcRefl (L.f r)) =
        mapR (flipAxis 3 2) (post T L.c (r.1, L.f r)) :=
      (h.api.station_flip l.valid :)
    rw [e1, e2]
    exact l.hop.equator h.setup.pos (.inr rfl)
  have tf := lp.smooth.continuousAt.tendsto
  have te := lp.cont.tendsto
  have tf' := (pcRefl.continuous.tendsto _).comp tf
  rw [hr] at tf'
  have te' := (te.comp tr).sub te
  rw [sub_self] at te'
  exact ((h.slice lp.valid).unique continuousAt_fst (tf.comp tr) tf' te' hop1 hop2).1

end OK

structure Patch where
  L : Landing
  g : Q → Port 3

structure Nice (T : Setup) (W : Patch) (p : P) : Prop extends Fits T W.L p where
  eventually : ∀ᶠ r in 𝓝 p, Fits T W.L r
  left : W.g (p.1, W.L.f p) = p.2
  equator : W.L.f (p.1, Port.equator 3 p.2) = pcRefl (W.L.f p)
  duration_gt : 0 < p.2.2.1 → (W.L.e p).1 < duration T p

lemma OK.patch (h : OK T) (β : ℝ) :
    ∃ W, ∀ᶠ p in 𝓝 (T.spin 1, base β), Nice T W p := by
  obtain ⟨L, hr, hl⟩ := h.launch β
  obtain ⟨g, hg⟩ := h.inverse hl
  refine ⟨⟨L, g⟩, ?_⟩
  filter_upwards [hl, hl.eventually_nhds, hg, h.equator hl (equator_base β) hr,
      h.duration_gt hl rfl] with _ a b c d e using ⟨a, b, c, d, e⟩

/-- Move the input phases into a bounded interval before finding a patch
(uniformity around a compact family). -/
def shift (n : ℤ) (x : Port 3) : Port 3 := (x.1, x.2.1, x.2.2 + 2 * π * n)

lemma OK.uniform (h : OK T) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ u in 𝓝 (1 : ℝ), ∀ β, ∃ W n, ∀ x ∈ ball (base β) η,
      Nice T W (T.spin u, shift n x) := by
  let seg := (fun β => (T.spin 1, base β)) '' Set.Icc 0 (2 * π)
  have hs : IsCompact seg := isCompact_Icc.image (continuous_const.prodMk
    (continuous_const.prodMk (continuous_const.prodMk continuous_id')))
  have hc : seg ⊆ ⋃ W, interior {p | Nice T W p} := by
    rintro _ ⟨β, -, rfl⟩
    obtain ⟨W, hW⟩ := h.patch β
    exact Set.mem_iUnion.mpr ⟨W, mem_interior_iff_mem_nhds.mpr hW⟩
  obtain ⟨η, hη, cov⟩ := lebesgue_number_lemma_of_metric hs (fun _ => isOpen_interior) hc
  have ts : ContinuousAt T.spin 1 := continuousAt_const.mul continuousAt_id
  refine ⟨η, hη, ?_⟩
  filter_upwards [ts (ball_mem_nhds _ hη)] with u hu β
  obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico Real.two_pi_pos β 0).exists
  rw [zero_add, zsmul_eq_mul, mul_comm (n : ℝ)] at hn
  obtain ⟨W, hW⟩ := cov _ ⟨_, Set.Ico_subset_Icc_self hn, rfl⟩
  refine ⟨W, n, fun x hx => interior_subset (hW ?_)⟩
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨hu, ?_⟩
  simpa only [mem_ball, Prod.dist_eq, base, shift, dist_add_right] using hx

namespace Prep

variable (T : Setup) (u : ℝ) (n : ℤ)

def ins (x : Port 3) : P := (T.spin u, shift n x)

lemma smooth (x : Port 3) : ContDiffAt ℝ ∞ (ins T u n) x :=
  contDiffAt_const.prodMk (contDiffAt_fst.prodMk
    (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.add contDiffAt_const)))

def deck (W : Patch) : Deck where
  cut := W.L.c
  chart x := W.L.f (ins T u n x)
  first x := W.L.e (ins T u n x)
  rest x := -W.L.e (ins T u n x) + (duration T (ins T u n x), 0)

lemma after_eq (k : ℤ) (x : Port 3) :
    after T k x =
      (x.1, x.2.1,
        ((shift n x).2.2 - Wind.phase T.par (shift n x).2.1) + 2 * π * ((-k - n : ℤ) : ℝ)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [after, shift, Int.cast_sub, Int.cast_neg]
  rw [mul_sub, mul_neg]
  abel

variable {T u n} (h : OK T) {x : Port 3} {W : Patch}
include h

lemma first {L : Landing} (hf : Fits T L (ins T u n x)) :
    safe T (T.spin u, x) ∧
      Hop T.m T.h (outlet T (T.spin u, x)) (post T L.c (T.spin u, L.f (ins T u n x)))
        (L.e (ins T u n x)) := by
  have hs : T.main.safe 3 T.m T.h (T.spin u, x) :=
    (h.setup.seam.safe_phase hf.safe x.2.2 :)
  refine ⟨hs, ?_⟩
  have he : outlet T (ins T u n x) = outlet T (T.spin u, x) :=
    (h.setup.seam.periodic hs .future n :)
  rw [← he]
  exact hf.hop

lemma rest (hw : Nice T W (ins T u n x)) (hb : 0 < x.2.1) (k : ℤ) :
    Hop T.m T.h (post T W.L.c (T.spin u, W.L.f (ins T u n x)))
      (T.main.shore 3 .past T.m T.h (T.spin u, after T k x))
      ((deck T u n W).rest x) := by
  rw [after_eq T n, h.setup.seam.periodic (h.setup.seam.safe_phase hw.safe _)]
  have w := (h.setup.seam.wind hw.safe hb).hop
  have hm := h.setup.pos
  exact ((hw.hop.symm hm (.inr rfl)).trans w hm (.inr rfl) :)

lemma props (hw : Nice T W (ins T u n x)) (hb : 0 < x.2.1) :
    (deck T u n W).At T u x := by
  obtain ⟨hs, hh⟩ := first h hw.toFits
  have cs := smooth T u n x
  have cf := hw.smooth.fun_comp x cs
  have ce := hw.cont.comp cs.continuousAt
  refine ⟨hs, hw.valid, cf, hw.equator, ?_, hh, (rest h hw hb :), hw.pos, ?_, ce, ?_⟩
  · have hops := (cs.continuousAt.eventually hw.eventually).mono fun _ l => (first h l).2
    exact ((T.main.slice hs .future).preserves cf.continuousAt (h.slice hw.valid) ce hops :)
  · exact ((sub_pos.mpr (hw.duration_gt hb)).trans_eq
      ((sub_eq_add_neg _ _).trans (add_comm _ _)) :)
  · have ct := (h.setup.seam.continuousAt hw.safe hb).comp
      (f := fun x => (T.m, T.h, ins T u n x))
      (continuousAt_const.prodMk (continuousAt_const.prodMk cs.continuousAt))
    exact (ce.neg.add (ct.prodMk (continuousAt_const (y := (0 : ℝ)))) :)

end Prep

end Landing
open Landing

public theorem deckSpec : DeckSpec := by
  intro api T hT hm he hp
  have h : OK T := ⟨api, hT, hm, he, hp⟩
  obtain ⟨η, hη, hev⟩ := h.uniform
  refine ⟨η, hη, hev.mono fun u hu β => ?_⟩
  obtain ⟨W, n, hw⟩ := hu β
  refine ⟨Prep.deck T u n W, ?_, fun x hx => Prep.props h (hw x hx.1) hx.2⟩
  intro x hx y hy e
  have es : shift n x = shift n y :=
    (hw x hx.1).left.symm.trans
      ((congrArg (fun z => W.g (T.spin u, z)) e).trans (hw y hy.1).left)
  exact Prod.ext (congrArg Prod.fst es :) (Prod.ext (congrArg (·.2.1) es :)
    (add_right_cancel (congrArg (·.2.2) es :)))

end
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer
