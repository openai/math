module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Observation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FBI.FifthPurifyFBI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewSmooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFWindows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFDetect
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFGaussian
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord

/-!
# FBI lens at the maximal bad test

Supposing failure, fix coordinates at a worst candidate.
Arrange compact supports; put the problem in the form of
Gaussian-window estimates (for now, of the field; `Freeze` also
does this for the output of the operator).

Coordinates z=(x,κ) with residual frequency rκ. Here r is
the residual scale at our fixed candidate; the full frequency
has scale s≥r because a high carrier has larger frequency
than the residual under consideration. We test the demodulated
field, so the operator also changes in these coordinates.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify

set_option autoImplicit false
open scoped Accelerate FastAdditive EstAuto
open MeasureTheory Filter Topology

@[expose] public section
open scoped Dominance

/-- Data at a maximal bad test. -/
structure Lens (α ι : Type) [Fintype ι] [DecidableEq ι] extends Frame α ι where
  m : Test
  target : Node α
  b : ℝ
  h : ℝ
  w : toFrame.Worst m target b h
  a : ℝ
  mag : K.Mag a target.ξ

abbrev Phase := Ray.Phase 4

theorem found {α ι : Type} [Fintype ι] [DecidableEq ι]
    {f : Frame α ι} {m : Test} (s : f.Pass m) (hn : ¬ f.Located m) :
    Nonempty (Lens α ι) := by
  obtain ⟨z, b, h, w⟩ := s.worst hn
  obtain ⟨a, ha⟩ := w.upper.modt.mag (by dominance [s.bad_lo w.core w.bad])
  exact ⟨⟨f, m, z, b, h, w, a, ha⟩⟩

namespace Lens
open scoped Est EvRW Price VDom
variable {α ι : Type} [Fintype ι] [DecidableEq ι] (L : Lens α ι)

local notation "d" => L.m.d
local notation "q" => L.target.q
local notation "x₀" => L.target.x

/-- FBI scale (residual frequency size). -/
abbrev r : ℋ ℝ := L.K.val ^ L.a
attribute [price_unfold] r

/-- Center in lens coordinates. -/
def o : ℋ Phase := (x₀, L.r⁻¹ • L.target.ξ)

theorem r_pos : Ev (0 < L.r) := by dominance

/-- Useful cost inequalities relating coordinates and resolutions. -/
theorem numbers :
    0.01 ≤ d ∧ d ≤ 0.30 ∧
    0.05 ≤ L.a ∧ L.m.target ≤ L.a ∧ L.a ≤ L.cap L.m ∧ L.cap L.m ≤ L.M ∧
    3*d + 0.02 ≤ L.a ∧
    d+0.01 ≤ L.m.width ∧ L.m.width ≤ L.a - d - 0.015 ∧ 0.02 ≤ L.m.width ∧
    2 ≤ L.M := by
  have hm := L.w.freq
  have hl : L.m.target ≤ L.a := by dominance [L.mag, L.w.bad_lo L.w.core L.w.bad]
  have hu : L.a ≤ L.cap L.m := by dominance [L.mag, L.w.sharp L.w.toCandidate]
  revert hl hu
  cases L.m <;> dsimp [Test.d, Test.target, Game.cap, Test.width] <;>
    intro hl hu <;> price

variable {x y κ : ℋ (X 4)} {z z' : ℋ Phase}

def node (z : ℋ Phase) : Node α :=
  ⟨q, z.1, L.r • z.2⟩

theorem center_node : L.node L.o = L.target := by
  have : (fun [Cur] => L.r • L.o.2) = (fun [Cur] => L.target.ξ) := by
    funext i
    exact smul_inv_smul₀ (Real.rpow_pos_of_pos L.K.pos _).ne' _
  rw [node, this]
  rfl

/-- Frequency annulus. -/
structure Ann (κ : ℋ (X 4)) : Prop where
  lo : L.K.Lo (-5e-7) κ
  hi : L.K.Bd 5e-7 κ

theorem center_mag : L.K.Mag 0 L.o.2 := by
  dsimp only [o]
  dominance [L.mag]

theorem center_ann : L.Ann L.o.2 :=
  ⟨by dominance [L.center_mag], by dominance [L.center_mag]⟩

/-- Phase perturbation within the kick tolerance. -/
abbrev Near (z' z : ℋ Phase) : Prop :=
  L.K.Bd (-d-0.0001) (z'-z)

theorem node_lo (h : L.Ann z.2) :
    L.K.Lo (L.a - 5e-7) (L.node z).ξ := by
  dsimp only [node]
  dominance [h.lo]

theorem node_upper (h : L.Ann z.2) :
    L.K.Bd (L.cap L.m + 0.0005) (L.node z).ξ := by
  dsimp only [node]
  dominance [h.hi, L.numbers]

theorem near_kick (h : L.Ann z.2) (hx : L.domain.has z.1) (hn : L.Near z' z) :
    L.Kick L.m (L.node z) (L.node z') := by
  refine L.w.small_kick hx (hn.fst.mono (by price)) ?_
  have hlo := L.node_lo h
  dsimp only [node] at hlo ⊢
  simp only [← smul_sub]
  have : L.K.Bd (-d-0.0001) (z'.2-z.2) := hn.snd
  dominance only [this, hlo]

/-! ## Compact truncation -/

def box : ℋ (Set (X 4)) :=
  L.buffer L.m ∩ Metric.closedBall x₀ (L.K.val ^ (1e-5 : ℝ))

def shade : ℋ (X 4 → ℝ) :=
  fog L.box (L.K.val ^ (-0.0015 : ℝ))

/-- Truncated demodulation. -/
def v : ℋ (X 4 → ι → ℂ) :=
  fun y => L.shade y • L.signal q y

theorem box_center : Ev (x₀ ∈ L.box) :=
  (L.w.sub L.w.core).and (by vdom)

section

variable {n : ℕ} {K : Scale} {S : ℋ (Set (X n))} {a : ℝ} {t : ℋ (X n)}

theorem fog_cases :
    Ev (fog S (K.val ^ (-a)) =ᶠ[𝓝 t] 0) ∨
    ∃ u : ℋ (X n), Ev (u ∈ S) ∧ K.Bd (-a) (t-u) := by
  by_cases h : Ev (fog S (K.val ^ (-a)) =ᶠ[𝓝 t] 0)
  · exact .inl h
  have : Ev (∃ u ∈ S, dist t u < 2*K.val^(-a)) := by
    evt [Ev.not_iff.mpr h] with h'
    exact near_of_mem_tsupport_fog (Real.rpow_pos_of_pos K.pos _)
      (by simpa only [← notMem_tsupport_iff_eventuallyEq, not_not] using h')
  obtain ⟨u, hu, hb⟩ := Ev.exists_and.mp this
  exact .inr ⟨u, hu, by vdom [hb]⟩

theorem fog_ok :
    K.Sym a 0 (fog S (K.val ^ (-a))) t := by
  est [fog_sym K.g (δ := K.val ^ (-a)) (by dominance) S t]

theorem fog_one {u : ℋ (X n)} {b : ℝ} (hu : Ev (u ∈ S)) (h : K.Bd b (t-u)) (hb : b < -a) :
    Ev (fog S (K.val ^ (-a)) =ᶠ[𝓝 t] 1) := by
  have : Ev (dist t u ≤ K.val ^ (-a)) := by vdom [h, hb]
  evt [hu, this]
  exact fog_eventually_one (Real.rpow_pos_of_pos K.pos _) hu this

end

private theorem v_cases (x : ℋ (X 4)) :
    Ev (L.v =ᶠ[𝓝 x] 0) ∨ ∃ y : ℋ (X 4), Ev (y ∈ L.box) ∧ L.K.Bd (-0.0015) (x-y) := by
  refine Or.imp_left (fun h : Ev (L.shade =ᶠ[𝓝 x] 0) => ?_) fog_cases
  evt [h]
  filter_upwards [h] with y hy
  simp [v, hy]

theorem v_sym (x : ℋ (X 4)) : L.K.Sym L.M L.peak L.v x := by
  rcases L.v_cases x with h | ⟨y, hy, h⟩
  · exact .congr (.zero ..) h
  · have hx := L.w.margin (Ev.and_iff.mp hy).1 (h.mono (by price))
    unfold v
    have hf : L.K.Sym 0.0015 0 L.shade x := fog_ok
    est [L.w.signal_sym hx L.w.allowed.mem, L.w.freq]

theorem v_germ (hx : Ev (x ∈ L.box)) (h : L.K.Bd (-0.002) (y-x)) :
    Ev (L.v =ᶠ[𝓝 y] L.signal q) := by
  have e : Ev (L.shade =ᶠ[𝓝 y] 1) := fog_one hx h (by price)
  evt [e]
  filter_upwards [e] with t ht
  simp [v, ht]

/-! ## Gaussian sampling -/

variable {F : ℋ (X 4 → ι → ℂ)}

theorem v_field : L.K.FieldOK L.v := fun x => jet_sym (L.v_sym x)

theorem v_support :
    Ev (Function.support L.v ⊆ Metric.closedBall x₀ (L.K.val ^ (0.0001 : ℝ))) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  rcases L.v_cases x with e | ⟨y, hy, hxy⟩
  · exact (Ev.not_iff.mp hx (e.mono fun e => e.self_of_nhds)).elim
  · vdom [hxy, (Ev.and_iff.mp hy).2]

theorem v_supp : L.K.SuppMod L.v := by
  intro x y hx hy
  vdom [Ev.forall_imp.mp L.v_support x hx, Ev.forall_imp.mp L.v_support y hy]

/-- An isotropic resolution like the Gaussian one or the original test:
its entire cell fits in our tolerance. -/
private def Fits (N : ℋ (Fin 4 → ℝ)) : Prop :=
  L.K.Res N ∧ ∃ p, d+0.01 ≤ p ∧ p ≤ L.a-d-0.01 ∧ ∀ i, L.K.Mag p (N i)

private theorem gauss_fits : L.Fits (fun _ => √L.r) := by
  have hm : L.K.Mag (L.a/2) (√L.r) := by dominance
  have := L.numbers
  exact ⟨.of_mag (fun _ => by dominance only) (fun _ => L.a/2) (fun _ => hm),
    L.a/2, by price, by price, fun _ => hm⟩

private theorem res_fits : L.Fits (L.res L.m) := by
  have := L.numbers
  exact ⟨L.res_ok L.m, L.m.width, by price, by price, fun _ => L.K.pow_mag _⟩

private theorem cell {N : ℋ (Fin 4 → ℝ)} (hn : L.Fits N)
    (hx : L.K.XNear N z.1 z'.1) (hξ : L.K.FNear N (L.r • z.2) (L.r • z'.2)) :
    L.K.Bd (-d-0.01) (z'-z) := by
  obtain ⟨-, p, hp, hp', hm⟩ := hn
  refine (((Scale.xNear_mag hm).mp hx.symm).mono (by price)).prodMk ?_
  have h := (Scale.fNear_mag hm).mp hξ.symm
  simp only [← smul_sub] at h
  dominance

private theorem zoom {N M : ℋ (Fin 4 → ℝ)} {t : ℝ} (hn : L.Fits N) (hm : L.Fits M)
    (hf : L.K.FieldOK F) (h : L.K.HitLo N F z.1 (L.r • z.2) t) :
    ∃ y : ℋ Phase, L.K.Bd (-d-0.01) (y-z) ∧
      L.K.HitLo M F y.1 (L.r • y.2) (t-4*L.M) := by
  have hv : L.K.Bd (4*L.M) (Axes.vol N / Axes.vol (N+M)) := by
    obtain ⟨hn, p, hp, -, hn'⟩ := hn
    obtain ⟨hm, p', -, hp', hm'⟩ := hm
    have hc : ∀ i, L.K.Mag (max p p') ((N+M) i) := by
      intro i
      dsimp
      dominance only [hn' i, hm' i, hn.pos i, hm.pos i]
    dominance [vol_four hn', vol_four hc, L.numbers]
  obtain ⟨y, ξ, hy, hξ, hh⟩ := h.rezoom hn.1 hm.1 (fun _ _ x _ => hf x) hv
  have e [Cur] : L.r • L.r⁻¹ • ξ = ξ :=
    smul_inv_smul₀ (Real.rpow_pos_of_pos L.K.pos _).ne' _
  exact ⟨(y, L.r⁻¹ • ξ), L.cell hn hy (by simp only [e]; exact hξ), by simp only [e]; exact hh⟩

/-- Large window observation forces a hit, with small shifts and loss. -/
theorem sample {t : ℝ} (hf : L.K.FieldOK F) (hs : L.K.SuppMod F)
    (h : L.K.Lo t (FBI.window L.r F z)) :
    ∃ y : ℋ Phase, L.K.Bd (-d-0.01) (y-z) ∧
      L.K.HitLo (L.res L.m) F y.1 (L.r • y.2) (t-4*L.M) :=
  L.zoom L.gauss_fits L.res_fits hf
    (Scale.hitLo_of_gaussian h L.r_pos (L.K.pow_mag _) hf hs)

def Tv : ℋ (Phase → ι → ℂ) := FBI.window L.r L.v

/-- Ball where mass detected. -/
def disk : ℋ (Set Phase) :=
  Metric.closedBall L.o (L.K.val ^ (-d-0.002))

theorem center_hit : L.K.HitLo (L.res L.m) L.v x₀ L.target.ξ L.b := by
  refine L.w.hit.change fun _ hy => ?_
  evt [L.v_germ L.box_center ((Frame.res_near hy).mono (by price [L.numbers]))] with e
  exact e.self_of_nhds.symm

/-- Conversely, mass lower bound from the hit at the center. -/
theorem mass :
    L.K.Lo (2*L.b-20*L.M) (∫ z in L.disk, ‖L.Tv z‖^2) := by
  have h : L.K.HitLo (L.res L.m) L.v x₀ (L.r • L.o.2) L.b := by
    change L.K.HitLo _ _ _ (L.node L.o).ξ _
    rw [L.center_node]
    exact L.center_hit
  obtain ⟨y, hy, hg⟩ := L.zoom (z := L.o) L.res_fits L.gauss_fits L.v_field h
  refine (hg.gaussian_mass L.r_pos (L.K.pow_mag _) L.v_field L.v_supp
    (D := L.disk) (.all measurableSet_closedBall) (.all Metric.isBounded_closedBall) ?_).mono
    (by price [L.numbers])
  intro z hx hf
  unfold disk
  have h := (L.cell L.gauss_fits hx hf).sub_tri hy
  vdom [h]

/-! ## Anchors: tracking allowed support

We must remain on the allowed support of our label. For these
purposes we'll use a neighborhood of an internal set of anchors.
On the one hand the label is allowed at the anchors (thanks to the
masked test rule). On the other hand bright observations in the
neighborhood that are Before the center yield anchors themselves, so
there we needn't worry about hitting the edge of the neighborhood.
-/

/-- Observable threshold. -/
abbrev bright : ℝ := L.b - 200*L.M

def anchors : ℋ (Set (X 4)) :=
  {x | x ∈ L.box ∧
    (x = x₀ ∨
      (L.c.mask q x = 1 ∧ ∃ κ, ‖κ‖ ≤ L.K.val ^ (1e-6 : ℝ) ∧
        L.K.val ^ (L.bright-1) ≤ ‖L.Tv (x, κ)‖))}

theorem anchor_center : Ev (x₀ ∈ L.anchors) := by
  evt [L.box_center] with h
  exact ⟨h, .inl rfl⟩

theorem anchor_box (h : Ev (x ∈ L.anchors)) : Ev (x ∈ L.box) :=
  (Ev.and_iff.mp h).1

def Safe (x : ℋ (X 4)) : Prop :=
  ∃ y : ℋ (X 4), Ev (y ∈ L.anchors) ∧ L.K.Bd (-0.002) (x-y)

def Inner (x : ℋ (X 4)) : Prop :=
  ∃ y : ℋ (X 4), Ev (y ∈ L.anchors) ∧ L.K.Bd (-0.003) (x-y)

theorem inner_anchor (h : Ev (x ∈ L.anchors)) : L.Inner x :=
  ⟨x, h, .sub_diag⟩

structure Zone (z : ℋ Phase) : Prop where
  inner : L.Inner z.1
  ann : L.Ann z.2

theorem zone_center : L.Zone L.o :=
  ⟨L.inner_anchor L.anchor_center, L.center_ann⟩

variable {L}

theorem Inner.safe (h : L.Inner x) : L.Safe x := by
  obtain ⟨z, hz, b⟩ := h
  exact ⟨z, hz, b.mono (by price)⟩

theorem Zone.safe (h : L.Zone z) : L.Safe z.1 := h.inner.safe

theorem Inner.near (h : L.Inner x) (e : L.K.Bd (-0.003) (y-x)) : L.Inner y := by
  obtain ⟨z, hz, b⟩ := h
  exact ⟨z, hz, e.sub_tri b⟩

theorem Safe.near (h : L.Safe x) (e : L.K.Bd (-0.002) (y-x)) : L.Safe y := by
  obtain ⟨z, hz, b⟩ := h
  exact ⟨z, hz, e.sub_tri b⟩

theorem Zone.stable (h : L.Zone z) (e : L.K.Bd (-0.003) (z'-z)) : L.Zone z' :=
  ⟨h.inner.near e.fst, by constructor <;> vdom [e, h.ann.lo, h.ann.hi]⟩

theorem Zone.near (h : L.Zone z) (e : L.Near z' z) : L.Zone z' :=
  h.stable (e.mono (by price [L.numbers]))

theorem Safe.germ (h : L.Safe x) : Ev (L.v =ᶠ[𝓝 x] L.signal q) := by
  obtain ⟨z, hz, b⟩ := h
  exact L.v_germ (L.anchor_box hz) b

theorem Safe.dom (h : L.Safe x) : L.domain.has x := by
  obtain ⟨z, hz, b⟩ := h
  exact L.w.margin (Ev.and_iff.mp (L.anchor_box hz)).1 (b.mono (by price))

private theorem sample_v {t : ℝ} (hs : L.Safe z.1) (h : L.K.Lo t (L.Tv z)) :
    ∃ y : ℋ Phase, L.K.Bd (-d-0.01) (y-z) ∧
      L.K.HitLo (L.res L.m) (L.signal q) y.1 (L.r • y.2) (t-4*L.M) := by
  obtain ⟨y, e, h⟩ := L.sample L.v_field L.v_supp h
  refine ⟨y, e, h.change fun x hx => ?_⟩
  have hs' : L.Safe x := hs.near (by vdom [e.fst, Frame.res_near hx, L.numbers])
  exact hs'.germ.mono fun e => e.self_of_nhds

private theorem anchor_allowed (hx : Ev (x ∈ L.anchors)) :
    L.K.Allowed L.c q x := by
  have hs := (L.inner_anchor hx).safe
  rcases hmode : L.m with _ | _
  · evrw [L.w.low hmode]
    exact L.w.carrier.low _ hs.dom
  obtain ⟨hb, h⟩ := Ev.and_iff.mp hx
  rcases Ev.or_iff.mp h with e | h
  · evrw [e]; exact L.w.allowed
  obtain ⟨hm, h⟩ := Ev.and_iff.mp h
  obtain ⟨κ, hbκ, h⟩ := Ev.exists_and.mp h
  have hlo : L.K.Lo (L.bright-1) (L.Tv (x, κ)) := by dominance only [h]
  obtain ⟨y, e, hh⟩ := sample_v (z := (x, κ)) hs hlo
  have hx' : L.core .coarse x := by
    apply L.w.nest
    rw [← hmode]
    exact (Ev.and_iff.mp hb).1
  rw [hmode] at hh
  have hc : L.cap L.m = 0.92 := by rw [hmode]; rfl
  have hκ : L.K.Bd 1e-6 y.2 := by vdom [e, hbκ, L.numbers]
  have hy : L.K.XNear (L.res .fine) y.1 x :=
    (Scale.xNear_mag (fun _ => L.K.pow_mag _)).mpr
      (e.fst.mono (by dsimp only [Test.width]; price [L.numbers]))
  exact (L.w.masked_fine (L.w.prior hmode) hx' L.w.allowed.mem .sub_diag
    (by dominance only [hm]) (hh.move (L.res_ok _) hy (.refl _)).hit
    (by dominance only [hc, hκ, L.numbers])).1

theorem Safe.allowed (h : L.Safe x) : L.K.Allowed L.c q x := by
  have hd := h.dom
  obtain ⟨y, hy, b⟩ := h
  exact L.w.carrier.stable _ _ _ (L.inner_anchor hy).safe.dom hd (anchor_allowed hy)
    (b.mono (by price))

theorem Zone.admissible (h : L.Zone z) :
    L.Admissible L.m (L.node z) :=
  ⟨L.w.low, h.safe.dom, h.safe.allowed,
    (L.node_lo h.ann).mono (by price [L.numbers]), (L.node_upper h.ann).mono (by price)⟩

/-- Nodes before the target. -/
structure Earlier (L : Lens α ι) (z : ℋ Phase) : Prop extends L.Zone z where
  before : L.Before L.m (L.node z) L.target

theorem earlier_center (L : Lens α ι) : L.Earlier L.o :=
  ⟨L.zone_center, by rw [L.center_node]; exact .refl⟩

namespace Earlier

theorem near (h : L.Earlier z) (e : L.Near z' z) : L.Earlier z' := by
  have hz := h.toZone.near e
  exact ⟨hz, (Frame.Before.kick (L.near_kick hz.ann hz.safe.dom e.sub_flip)).trans h.before⟩

theorem site (h : L.Earlier z) : L.Site L.m (L.node z) :=
  ⟨(L.w.bad_before h.before L.w.core L.w.bad).1, h.safe.allowed, L.w.low, L.node_upper h.ann⟩

theorem location (h : L.Earlier z) : L.K.Bd 0 (z.1-x₀) := by
  obtain ⟨H, hH⟩ := L.w.lag_bound L.w.core L.w.bad
  have ha := hH _ h.before
  have hb := h.before.lag (show (-1:ℝ) < 0 by price)
  dsimp only [Frame.Lag, Node.time, node] at ha hb
  have hs := L.w.tail h.safe.dom
  have hs' := L.w.tail (L.w.dom L.w.core)
  have ht : L.K.Bd 0 (z.1 0 - x₀ 0) := by
    vdom +defeq [ha, hb, L.K.log_mag]
  have hs'' : L.K.Bd 0 (X.tail z.1 - X.tail x₀) := by dominance
  suffices L.K.Bd 0 (X.cons ((z.1-x₀) 0) (X.tail (z.1-x₀))) by
    simpa only [X.cons_tail] using this
  exact ht.cons hs''

private theorem bound {t : ℝ} (h : L.Earlier z) (ht : L.K.Lo t (L.Tv z)) :
    t ≤ L.b+6*L.M ∧
    (L.Lag (L.node z) L.target (3*L.h/4) → t ≤ L.b-800*L.M) := by
  obtain ⟨y, e, hit⟩ := sample_v h.safe ht
  have h' := h.near (e.mono (by price))
  obtain ⟨h₁, h₂⟩ := L.w.bound
    ⟨h'.site, (L.w.bad_before h'.before L.w.core L.w.bad).2, hit⟩ h'.before
  refine ⟨by price [L.w.freq], fun lag => ?_⟩
  have hy := Frame.lag_small (u := L.node y) (v := L.node z) (f := L.toFrame)
    (show -L.h/4 < 0 by price [L.w.pos]) (show (-0.001:ℝ) < 0 by price)
    (e.fst.sub_flip.mono (by price [L.numbers]))
  price [h₂ ((hy.trans lag).mono (by price)), L.w.freq]

theorem tv_bound (h : L.Earlier z) : L.K.Bd (L.b+10*L.M) (L.Tv z) := by
  by_contra hn
  have hl : L.K.Lo (L.b+10*L.M) (L.Tv z) := by dominance
  price [(bound h hl).1, L.w.freq]

theorem not_too_early (h : L.Earlier z) (hl : L.K.Lo L.bright (L.Tv z)) :
    Ev (x₀ 0 - z.1 0 < 3*L.h/4 * Real.log L.K.val) := by
  simp only [← not_le, Ev.not_iff]
  intro e
  have hb := (bound h hl).2 e
  dsimp only [bright] at hb
  price [L.w.freq]

theorem anchor (h : L.Earlier z) (hl : L.K.Lo L.bright (L.Tv z)) :
    Ev (z.1 ∈ L.anchors) := by
  have hb : Ev (z.1 ∈ L.box) :=
    (L.w.sub h.site.core).and (by vdom [h.location])
  have hk : Ev (‖z.2‖ ≤ L.K.val ^ (1e-6:ℝ)) := by dominance [h.ann.hi]
  evt [hb, hk, L.w.carrier.mask _ _ h.safe.dom h.safe.allowed,
    hl (L.bright-1) (by price)] with hb hk hm hl
  exact ⟨hb, .inr ⟨hm.self_of_nhds, z.2, hk, hl⟩⟩

end Earlier
end Lens

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify
