module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutView
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsGeom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.FourthEngineJetSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsStationDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform

/-!
# The paper and ink lemmas for the interior

Moderate or negligible estimates on jets at points of a given domain
(the "paper"). The geometry lets us test negligible error of the
approximate PDEs just at the level of values, and even just where we have
agreement of the extended host with the local one as germs (`Bay`), before
interpolating to negligible estimates on jets over the whole domain.

See `Seal.interp`. We also prepare the ink algebra that will power
`Machine`, including the rule for FIR readers and for pointwise
evaluation of regular expressions in `ER.Inp`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance EvRW

open ER Wedge Ribbon Function Filter Topology
open scoped Accelerate FastAdditive

/-! ## Geometry of the paper -/

/-- Test domain, not necessarily internal. -/
abbrev Paper := ℋ (X 4) → Prop

section
variable [Epoch]

/-- Two sheets for PDE accuracy. Low budget of derivatives on the
whole wedge; also, with flag true, no derivative limit but restrict to the
macroscopic sky. -/
def Leaf (k : ℋ Knob) : Bool → Paper
  | false => EuInside k
  | true => fun x => EuInside k x ∧ Sky x

def limit : Bool → ℕ∞
  | false => kPage
  | true => ⊤

theorem Leaf.inside {k : ℋ Knob} {x : ℋ (X 4)} {a : Bool} (m : Leaf k a x) :
    EuInside k x := by
  cases a
  · exact m
  · exact m.1

theorem leaf_size {k : ℋ Knob} {x : ℋ (X 4)} {a : Bool} (m : Leaf k a x) :
    Resolution x (limit a) := by
  cases a
  · exact .page x
  · exact .inr m.2

def PatchSafe : Prop :=
  ∃ r : ℝ, 0 < r ∧ Ev (∀ x ∈ readPatch, ∀ z, Nearby z →
    Metric.closedBall x r ⊆ Source.chart z '' ((drum 95).wedge ∩ (drum 95).punct))

abbrev yard [Cur] (k : Knob) : Set (X 4) :=
  chartInvOn k ⁻¹' (drum 95).wedge

variable [Climate] [Ladder]

theorem Seal.leaf_macro {k : ℋ Knob} (h : Seal k) {x : ℋ (X 4)}
    (m : EuMacro k x) (a : Bool) : Leaf k a x := by
  cases a
  · exact m.1
  · exact ⟨m.1, h.sky m⟩

namespace Seal
variable {k : ℋ Knob} (h : Seal k) {x : ℋ (X 4)}
include h

theorem round (x : ℋ (X 4)) : Ev (chartOn k (chartInvOn k x) = x) :=
  h.picture.book.right.mono fun z => z x

theorem tube (m : EuInside k x) : Ev (x ∈ Cyl.tube 0.3) := by
  obtain ⟨_, a⟩ := Climate.rim.point
  have e : Ev (95 + rimDelta ≤ 100) := Climate.rim.delta_slack (by norm_num)
  evt [a, h.picture.book.near, e, m, h.round x] with a n e m r
  have b := a.pair a.station_near n _ lv95 _ lv100 (by norm_num) (.inr e)
  apply (a.work _ lv100).small
  rw [← (a.play n _ lv100).full]
  exact ⟨_, Drum.DrumSet.wedge.subset_full (b.wedge m), r⟩

theorem image_chart :
    Ev (Set.image (chartOn k) = Set.preimage (chartInvOn k)) := by
  evt [h.picture.book.left, h.picture.book.right] with l r
  exact Set.image_eq_preimage_of_inverse l r

/-- The read patch is both deep inside the lab domain and far from the axis. -/
theorem patch (b : PatchSafe) (m : Ev (x ∈ readPatch)) : EuMacro k x := by
  obtain ⟨r, hr, e⟩ := b
  -- Test against the point on the ray; its image misses the ball.
  let q : ℋ (X 4) := X.cons (x 0) Cyl.focus
  have d : Ev (x ∈ yard k ∧ r ≤ dist x (chartOn k q)) := by
    evt [e, m, h.picture.book.near, h.image_chart, h.picture.book.left] with e m n j l
    have sub : Metric.closedBall x r ⊆ chartInvOn k ⁻¹' ((drum 95).wedge ∩ (drum 95).punct) := by
      rw [← j]
      exact e _ m _ n
    refine ⟨(sub (Metric.mem_closedBall_self hr.le)).1, ?_⟩
    rw [dist_comm]
    refine le_of_not_ge fun hq => (sub hq).2 ?_
    rw [show chartInvOn k (chartOn k q) = q from l q]
    exact X.tail_cons _ _
  obtain ⟨mx, l⟩ := Ev.and_iff.mp d
  have far : K.Lo 0 (dist x (chartOn k q)) := by dominance only [hr, l]
  have high := (Climate.rim.off_chart h.picture.book.near x).mp far
  exact ⟨mx, high.norm⟩

theorem patch_bay (b : PatchSafe) (m : Ev (x ∈ readPatch)) : Bay k x :=
  ((h.sky (h.patch b m)).inland (h.picture.clear.at_ _)).mem

/-- The lab domain has cones of fixed width. -/
theorem yard_cones : ∃ r : ℝ, 0 < r ∧ Ev (Aug.HCones (yard k) r) := by
  obtain ⟨C, c, a⟩ := Climate.rim.point_pos
  refine ⟨C⁻¹, inv_pos.mpr c, ?_⟩
  evt [a, h.picture.book.near, h.image_chart] with a n eq
  rw [yard, ← eq]
  exact ((a.drum lv95).inward _ n).hCones .wedge

theorem bay (m : Ev (x ∈ interior (yard k))) : Bay k x := by
  have c : Ev (ContinuousAt (chartOn k) (chartInvOn k x)) :=
    ((h.picture.clear.at_ _).drift .fwd).uc.continuous
  unfold Bay
  evt [m, c, h.round x, h.picture.book.left, wedge95_subset] with m c e l s
  rw [mem_interior_iff_mem_nhds] at m ⊢
  rw [← e] at m
  refine mem_of_superset (c.preimage_mem_nhds m) fun y hy => s ?_
  rw [← l y]
  exact hy

variable {a : Bool} {w : ℋ (ℝ → ℝ)}

omit h [Ladder] in
theorem drift_leaf (hw : K.g.LocalEnv w) (m : Leaf k a x)
    {y : ℋ (X 4)} (my : EuInside k y) (f : Fleck y x) :
    Leaf k a y ∧ K.g.Dom (w (y 0)) (w (x 0)) := by
  refine ⟨?_, hw.near (by dominance only [(f.coord 0).not_lo])⟩
  cases a
  · exact my
  · exact ⟨my, m.2.near f⟩

/-- Cones for interpolation at scale `(H^5 * K^b)⁻¹`.
Membership in `Sky` doesn't interfere since we're moving power-small
distances. -/
theorem rich (a : Bool) (hw : K.g.LocalEnv w) {b : ℝ} (hb : 0 < b) :
    K.g.Rich (fun _ => H.val ^ 5 * K.val ^ b) (Leaf k a) (fun x => w (x 0)) := by
  obtain ⟨r, hr, cones⟩ := h.yard_cones
  have e : Ev ((H.val ^ 5 * K.val ^ b)⁻¹ ≤ r) := by dominance only [hr, hb]
  refine Gauge.rich_cone (by dominance only) ?_
  intro x m
  obtain ⟨v, hv⟩ := Ev.exists_iff.mp (cones.mono fun c => c.common x)
  obtain ⟨hv, d⟩ := Ev.and_iff.mp hv
  refine ⟨v, r, by dominance only [hv], Ev.const_iff.mpr hr, by dominance only [hr], ?_⟩
  intro u hu t ht
  have i : Ev (x + t • u ∈ yard k) := by
    evt [m.inside, hu, d, ht, e] with mx hu d ht e
    rcases ht.1.eq_or_lt with z | z
    · rwa [← z, zero_smul, add_zero]
    exact interior_subset (d _ rfl _ (subset_closure mx) (by simpa using hr.le)
      _ hu _ ⟨z, ht.2.trans e⟩)
  apply drift_leaf hw m i
  have bd : Ev (‖u‖ ≤ r+1) := by
    evt [hv, hu]
    simpa using (dist_triangle u v 0).trans (add_le_add hu (by simpa using hv : dist v 0 ≤ 1))
  obtain ⟨l, t'⟩ := Ev.and_iff.mp ht
  unfold Fleck
  simp only [add_sub_cancel_left, norm_smul]
  dominance only [hb, l, t', bd]

/-- Push value estimates out to the edges. -/
theorem density {F : Type} [NormedAddCommGroup F] {f : ℋ (X 4 → F)}
    (hw : K.g.LocalEnv w) (m : Leaf k a x) (hf : Ev (ContinuousAt f x))
    (b : ℝ) (val : ∀ y : ℋ (X 4), Leaf k a y → Bay k y →
      K.g.Dom (f y) (K.val ^ b * w (y 0))) :
    K.g.Dom (f x) (K.val ^ b * w (x 0)) := by
  have e : Ev (∃ y ∈ interior (yard k),
      dist y x < K.val⁻¹ ∧ dist (f y) (f x) < K.val ^ b * w (x 0)) := by
    obtain ⟨r, hr, cones⟩ := h.yard_cones
    evt [hf, m.inside, cones, hw.pos] with hf mx c p
    have d : ∃ᶠ y in 𝓝 x, y ∈ interior (yard k) := by
      rw [← mem_closure_iff_frequently, (c.lip hr).closure_interior]
      exact subset_closure mx
    have pos : 0 < K.val ^ b * w (x 0) := mul_pos (Real.rpow_pos_of_pos K.pos b) (p _)
    exact (d.and_eventually (inter_mem (Metric.ball_mem_nhds _ (inv_pos.mpr K.pos))
      (hf (Metric.ball_mem_nhds _ pos)))).exists
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp e
  obtain ⟨my, hy⟩ := Ev.and_iff.mp hy
  obtain ⟨d, g⟩ := Ev.and_iff.mp hy
  simp only [dist_eq_norm] at d g
  obtain ⟨l, step⟩ := drift_leaf hw m
    (show Ev (y ∈ yard k) from my.mono fun i => interior_subset i)
    (by unfold Fleck; dominance only [d])
  have z := (val y l (h.bay my)).trans (b := K.val ^ b * w (x 0)) (by dominance only [step])
  have err : K.g.Dom (f y - f x) (K.val ^ b * w (x 0)) := by dominance only [g]
  simpa using z.sub err

end Seal

end

/-! ## Ink -/

inductive Tone | gray | white
open Tone

abbrev Tone.budget : Tone → Filter ℝ
  | gray => atTop
  | white => ⊤

theorem Tone.shift (c : Tone) (r : ℝ) :
    Tendsto (fun b => b-r) c.budget c.budget := by
  cases c
  · exact tendsto_atTop_add_const_right _ _ tendsto_id
  · exact tendsto_top

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For changing between functions that agree as germs on the paper. -/
abbrev Swap (D : Paper) (f g : ℋ (X 4 → E)) :=
  ∀ ⦃x : ℋ (X 4)⦄, D x → Ev (f =ᶠ[𝓝 x] g)

variable [Epoch]

/-- A cost per derivative (needed to work at all-orders regularity). -/
abbrev pace : ℋ (Fin 4 → ℝ) := fun _ => H.val ^ 5

/-- Moderate (gray) or negligible (white), through the indicated order,
relative to the time weight `w`. Gray: all large enough budgets work;
white: all budgets work. -/
def Ink (c : Tone) (D : Paper) (n : ℕ∞) (w : ℋ (ℝ → ℝ)) (f : ℋ (X 4 → E)) :=
  ∀ᶠ b in c.budget, ∀ ⦃x : ℋ (X 4)⦄, D x → K.g.Sym n f x pace (K.val ^ b * w (x 0))

variable {c : Tone} {D D' : Paper} {n n' : ℕ∞} {w : ℋ (ℝ → ℝ)}
  {f g f' g' : ℋ (X 4 → E)} {x : ℋ (X 4)}

theorem gray_of (b : ℝ)
    (p : ∀ ⦃x : ℋ (X 4)⦄, D x → K.g.Sym n f x pace (K.val ^ b * w (x 0))) :
    Ink gray D n w f :=
  (eventually_ge_atTop b).mono fun _ l _ m => (p m).mono (by dominance! only [l])

theorem white_of
    (p : ∀ ⦃x : ℋ (X 4)⦄, D x → ∀ b : ℝ, K.g.Sym n f x pace (K.val ^ b * w (x 0))) :
    Ink c D n w f :=
  Eventually.of_forall fun b _ m => p m b

namespace Ink

theorem zero : Ink c D n w (0 : ℋ (X 4 → E)) := white_of (fun _ _ _ => Gauge.Sym.zero)

theorem faint (h : Ink white D n w f) (m : D x) (a : ℝ) :
    K.g.Sym n f x pace (K.val ^ a * w (x 0)) :=
  (eventually_top.mp h) a m

variable (h : Ink c D n w f)
include h

theorem forget : Ink gray D n w f :=
  h.filter_mono (by cases c; exact le_rfl; exact le_top)

theorem moderate :
    ∃ b : ℝ, ∀ ⦃x : ℋ (X 4)⦄, D x → K.g.Sym n f x pace (K.val ^ b * w (x 0)) :=
  Eventually.exists h.forget

theorem uc (m : D x) : UCAt n f x := by
  obtain ⟨_, p⟩ := h.moderate
  exact (p m).uc

theorem lower (l : n' ≤ n) : Ink c D n' w f :=
  Eventually.mono h fun _ p _ m => (p m).lower l

theorem restrict (s : ∀ ⦃x : ℋ (X 4)⦄, D' x → D x) : Ink c D' n w f :=
  Eventually.mono h fun _ p _ m => p (s m)

theorem congr (e : Swap D g f) : Ink c D n w g :=
  Eventually.mono h fun _ p _ m => (p m).congr (e m)

theorem clm (L : E →L[ℝ] F) : Ink c D n w (fun y => L (f y)) :=
  Eventually.mono h fun _ p _ m => (p m).clm L

theorem prodMk {g : ℋ (X 4 → F)} (k : Ink c D n w g) :
    Ink c D n w (fun y => (f y, g y)) := by
  filter_upwards [h, k] with _ p q _ m
  exact (p m).prodMk (q m)

theorem neg : Ink c D n w (-f) := Eventually.mono h fun _ p _ m => (p m).neg

theorem add (k : Ink c D n w g) : Ink c D n w (f+g) := by
  filter_upwards [h, k] with _ p q _ m
  exact (p m).add (q m)

theorem sub (k : Ink c D n w g) : Ink c D n w (f-g) := by
  simpa only [← sub_eq_add_neg] using h.add k.neg

theorem grad (l : n'+1 ≤ n) : Ink c D n' w (grad4 f) := by
  obtain ⟨r, hr⟩ : K.Modt (H.val ^ 5) := by dominance only
  refine ((c.shift r).eventually h).mono fun _ p x m => ?_
  apply Gauge.Sym.pi
  exact fun i => ((p m).pd i l).mono (by unfold pace; dominance only [hr])

omit h
variable {op : ℋ (X 4 → E →L[ℝ] F)}

theorem eval (k : Ink gray D n 1 op) (h : Ink c D n w f) :
    Ink c D n w (fun y => op y (f y)) := by
  obtain ⟨b, p⟩ := k.moderate
  exact ((c.shift b).eventually h).mono fun _ r _ m =>
    ((p m).eval (r m)).mono (by simp only [Pi.one_apply]; dominance only)

theorem eval_left (k : Ink c D n 1 op) (h : Ink gray D n w f) :
    Ink c D n w (fun y => op y (f y)) := by
  obtain ⟨b, p⟩ := h.moderate
  exact ((c.shift b).eventually k).mono fun _ r _ m =>
    ((r m).eval (p m)).mono (by simp only [Pi.one_apply]; dominance! only)

end Ink

@[ev_congr]
theorem ink_ev (e : Ev (f = g)) : Ink c D n w f ↔ Ink c D n w g :=
  ⟨fun h => h.congr fun _ _ => e.mono fun i => .of_eq i.symm,
   fun h => h.congr fun _ _ => e.mono fun i => .of_eq i⟩

/-- White can pay even for the powers of the pace. -/
theorem Ink.pale (h : Ink white D n w f) (m : D x) (a : ℝ) :
    K.g.Sym n f x 1 (K.val ^ a * w (x 0)) :=
  Evap.absorb (r := H.val ^ 5) (by dominance only) (h.faint m) a

theorem Ink.dry (h : Ink white D n 1 f) (m : D x) : Evap n f x :=
  Evap.of_power fun a => by simpa using! h.pale m a

theorem white_of_dry (h : ∀ ⦃x : ℋ (X 4)⦄, D x → Evap n f x) :
    Ink c D n 1 f :=
  white_of fun _ m a => by
    simp only [Pi.one_apply, mul_one]
    exact ((h m).power a).cost (fun _ => by unfold pace; dominance only)

/-- Negligible at the indicated weight. Typically used for values. -/
def Ghost (r : ℋ ℝ) (y : ℋ E) := ∀ b : ℝ, K.g.Dom y (K.val ^ b * r)

namespace Ghost
omit [NormedSpace ℝ E] [Epoch]
variable {r s : ℋ ℝ} {y z : ℋ E}

theorem zero : Ghost r (0 : ℋ E) := fun _ => by dominance only

theorem congr (h : Ghost r y) (e : Ev (z = y)) : Ghost r z := by
  intro b
  evrw [e]
  exact h b

theorem add (h : Ghost r y) (k : Ghost r z) : Ghost r (y+z) := fun b => (h b).add (k b)

theorem sub (h : Ghost r y) (k : Ghost r z) : Ghost r (y-z) := fun b => (h b).sub (k b)

theorem neg (h : Ghost r y) : Ghost r (-y) := by simpa using zero.sub h

theorem mono (h : Ghost r y) (a : ℝ) (p : K.g.Dom r (K.val ^ a * s)) : Ghost s y :=
  fun b => (h (b-a)).trans (by dominance! only [p])

theorem unit : Ghost 1 y ↔ K.Negl y := by
  simp only [Ghost, Scale.Negl, Scale.bd_iff_dom, mul_one]

end Ghost

theorem Ink.ghost (h : Ink white D n w f) (m : D x) : Ghost (w (x 0)) (f x) :=
  fun b => (h.faint m b).val

/-- Negligible values on test set + one extra gray order ⇒ white
on the whole leaf. -/
theorem Seal.interp [Climate] [Ladder] {k : ℋ Knob} (h : Seal k) {a : Bool}
    (hw : K.g.LocalEnv w) (u : Ink gray (Leaf k a) (n+1) w f)
    (val : ∀ ⦃x : ℋ (X 4)⦄, Leaf k a x → Bay k x → Ghost (w (x 0)) (f x)) :
    Ink white (Leaf k a) n w f := by
  obtain ⟨b, p⟩ := u.moderate
  refine white_of fun x m t =>
    .of_iso_cost (b := H.val ^ 5) ((p m).lower le_self_add).uc fun l hl _ => ?_
  -- To estimate jets of length L with budget t: use values at budget
  -- t - d * L, interpolating with L+1 derivatives on scale
  -- (pace * K^d)⁻¹. The extra K^d from the last derivative covers the
  -- budget gap b - t.
  obtain ⟨d, hd⟩ := exists_gt (max 0 (b - t))
  obtain ⟨hd, gap⟩ := max_lt_iff.mp hd
  have ha : (l.length + 1 : ℕ) ≤ n+1 := by simpa using add_le_add_left hl 1
  have jet : K.g.Sym (l.length + 1 : ℕ) f x (fun _ => H.val ^ 5 * K.val ^ d)
      (w (x 0) * K.val ^ (t - d * l.length)) := by
    refine (h.rich a hw hd).sym (fun y hy => ?_) m
    refine ⟨⟨(p hy).uc _ ha, ?_⟩, ?_⟩
    · intro s hs
      refine ((p hy).bound s (hs.symm ▸ ha)).trans ?_
      simp only [List.map_const', List.prod_replicate, hs]
      dominance only [gap]
    · simpa only [mul_comm] using
        h.density hw hy (p hy).uc.continuous (t - d * l.length) (fun _ m' bay => val m' bay _)
  exact (jet.bound_iso l (by simp)).trans (by dominance only)

/-! ### Paired fields -/

/-- Paired fields satisfying the given tone and also negligibly close. -/
structure DuoInk (c : Tone) (D : Paper) (n : ℕ∞) (w : ℋ (ℝ → ℝ))
    (f g : ℋ (X 4 → E)) : Prop where
  lhs : Ink c D n w f
  rhs : Ink c D n w g
  diff : Ink white D n w (f-g)

theorem Ink.twin (h : Ink c D n w f) : DuoInk c D n w f f :=
  ⟨h, h, by simp only [sub_self]; exact Ink.zero⟩

namespace DuoInk

variable (h : DuoInk c D n w f g)
include h

theorem lower (l : n' ≤ n) : DuoInk c D n' w f g :=
  ⟨h.lhs.lower l, h.rhs.lower l, h.diff.lower l⟩

theorem congr (e : Swap D f' f) (e' : Swap D g' g) : DuoInk c D n w f' g' :=
  ⟨h.lhs.congr e, h.rhs.congr e', h.diff.congr (fun _ m => by
    evt [e m, e' m] with a b; exact a.sub b)⟩

theorem clm (L : E →L[ℝ] F) :
    DuoInk c D n w (fun y => L (f y)) (fun y => L (g y)) :=
  ⟨h.lhs.clm L, h.rhs.clm L, (h.diff.clm L).congr (fun _ _ => by
    exact .all (Eventually.of_forall fun y => (map_sub L _ _).symm))⟩

theorem prodMk {a b : ℋ (X 4 → F)} (k : DuoInk c D n w a b) :
    DuoInk c D n w (fun y => (f y, a y)) (fun y => (g y, b y)) :=
  ⟨h.lhs.prodMk k.lhs, h.rhs.prodMk k.rhs, h.diff.prodMk k.diff⟩

theorem add (k : DuoInk c D n w f' g') : DuoInk c D n w (f+f') (g+g') :=
  (h.prodMk k).clm (ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _)

theorem neg : DuoInk c D n w (-f) (-g) := h.clm (-ContinuousLinearMap.id ℝ E)

theorem grad (l : n'+1 ≤ n) : DuoInk c D n' w (grad4 f) (grad4 g) := by
  refine ⟨h.lhs.grad l, h.rhs.grad l, (h.diff.grad l).congr ?_⟩
  have j : (1 : ℕ∞) ≤ n := le_add_self.trans l
  intro x m
  evt [h.diff.uc m 1 j, h.rhs.uc m 1 j] with a b
  filter_upwards [a.ev_nat, b.ev_nat] with y d e
  have z := grad4_add d e
  rw [sub_add_cancel] at z
  exact sub_eq_iff_eq_add.mpr z

omit h in
theorem eval {p q : ℋ (X 4 → E →L[ℝ] F)}
    (s : DuoInk gray D n 1 p q) (h : DuoInk c D n w f g) :
    DuoInk c D n w (fun y => p y (f y)) (fun y => q y (g y)) :=
  ⟨s.lhs.eval h.lhs, s.rhs.eval h.rhs,
    ((s.lhs.eval h.diff).add (s.diff.eval_left h.rhs.forget)).congr
      (fun _ _ => .all (Eventually.of_forall fun y => by simp))⟩

end DuoInk

/-! ## The lab -/

abbrev rule : ℋ Law := station.law .inner

/-- A test domain suitable for compiling the operators in the PDEs;
importantly we can read the FIR channels staying on this domain. Includes
the station/channel guarantees. -/
structure Lab (D : Paper) : Prop extends StationFIR where
  tube ⦃x : ℋ (X 4)⦄ : D x → Ev (x ∈ Cyl.tube 1)
  patch_in ⦃x : ℋ (X 4)⦄ : Ev (x ∈ readPatch) → D x

theorem Seal.lab [Climate] [Ladder] {k : ℋ Knob} (h : Seal k) (s : StationFIR)
    (b : PatchSafe) (a : Bool) : Lab (Leaf k a) :=
  ⟨s, fun x m => (h.tube m.inside).mono (fun a =>
    (show Cyl.rad x ≤ 0.3 from a).trans (by norm_num)), fun _ t => h.leaf_macro (h.patch b t) a⟩

omit [Epoch] in
theorem one_step : K.g.StepEnv 1 :=
  ⟨⟨by simp, fun _ => by dominance! only⟩, fun _ => by dominance! only⟩

theorem Lab.patch_ev {P : ℋ (X 4 → Prop)} (s : Lab D)
    (h : ∀ ⦃x : ℋ (X 4)⦄, D x → Ev (P x)) : Ev (∀ x ∈ readPatch, P x) :=
  Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun m => h (s.patch_in m)

theorem Ink.patch_cts (h : Ink c D n w f) (s : Lab D) :
    Ev (ContinuousOn f readPatch) :=
  s.patch_ev fun _ m => (h.uc m).continuous.mono fun p => p.continuousWithinAt

section
variable {L : ℋ ((X 4 → E) → X 4 → F)}

/-- FIR reader preserves the tone and gains arbitrary regularity. -/
theorem Ink.letter (h : Ink c D n w f) (s : Lab D) (hw : K.g.StepEnv w)
    (reader : FIR K Δ readPatch L) : Ink c D ⊤ w (L f) := by
  refine Eventually.mono h fun _ p x _ => Gauge.Sym.cost (reader.sym ?_) ?_
  · intro y m
    refine (p (s.patch_in (m.mono fun z => z.1))).val.trans ?_
    have t := hw.past (t := x 0) (s := y 0) (m.mono fun z => z.2.2)
    dominance! only [t]
  · intro i
    simp only [Pi.one_apply]
    unfold pace; dominance only

theorem letter_add (reader : FIR K Δ readPatch L)
    (hf : Ev (ContinuousOn f readPatch)) (hg : Ev (ContinuousOn g readPatch)) :
    Ev (L (f+g) = L f + L g) := by
  evt [reader.exact, hf, hg] with r a b
  funext x
  exact (r.germ_add (x := x) (a.mono fun _ m => m.1) (b.mono fun _ m => m.1)).self_of_nhds

theorem DuoInk.letter (h : DuoInk c D n w f g) (s : Lab D) (hw : K.g.StepEnv w)
    (reader : FIR K Δ readPatch L) : DuoInk c D ⊤ w (L f) (L g) :=
  ⟨h.lhs.letter s hw reader, h.rhs.letter s hw reader,
    (h.diff.letter s hw reader).congr (fun _ _ => by
      evt [letter_add reader (h.diff.patch_cts s) (h.rhs.patch_cts s)] with d
      rw [sub_add_cancel] at d
      exact EventuallyEq.of_eq (sub_eq_iff_eq_add.mpr d))⟩

end

namespace Lab
variable (s : Lab D)
include s

theorem base_ink : Ink gray D ⊤ 1 rule.base.a := by
  refine gray_of 0 fun x m => ?_
  simp only [Pi.one_apply, mul_one, Real.rpow_zero]
  have h (j : ℕ) : K.g.Sym j rule.base.a x pace 1 := by
    have t : K.g.Sym j rule.base.a x (fun _ => 1) 1 := by
      simpa [View.of] using! s.base j x (s.tube m)
    exact t.cost fun _ => by unfold pace; dominance only
  exact ⟨fun j _ => (h j).uc j le_rfl,
    fun l _ _ => (h l.length).bound l le_rfl⟩

theorem pre_uc (p : ℋ TenF) (m : D x) : UCAt ⊤ (rule.pre p).a x := by
  intro j hj
  evt [s.base_ink.uc m j hj, s.ia.exact] with b a
  exact b.add (CAt.lower (a.cd p).contDiffAt le_top)

theorem off_lam : Ev (∀ p, (rule.pre p).lam = 0) := by
  evt [s.lam] with e
  intro p; funext; simp [rule, Law.pre, e]

theorem off_f : Ev (∀ p, (rule.pre p).f = 0) := by
  evt [s.f, s.cap] with a b
  intro p; simp [rule, Law.pre, a, b]

end Lab

/-! ### Metrics and regular expressions -/

/-- Metric estimates: temporal safety and unit size at our pace cost. -/
structure Court (D : Paper) (n : ℕ∞) (p : ℋ TenF) : Prop where
  glass ⦃x : ℋ (X 4)⦄ : D x → ordinary.Safe Glass (p x)
  bound ⦃x : ℋ (X 4)⦄ : D x → K.g.Sym n p x pace 1

structure Courts (D : Paper) (n : ℕ∞) (p q : ℋ TenF) : Prop where
  lhs : Court D n p
  rhs : Court D n q
  diff : Ink white D n 1 (p-q)

variable {p q : ℋ TenF}

theorem Court.cv (h : Court D n p) (m : D x) : ∃ a, Cv (p x) a ∧ Temporal (unpack a) := by
  obtain ⟨_, t, c⟩ := (h.glass m).exists_cv
  exact ⟨_, c, t⟩

theorem Court.ink (h : Court D n p) : Ink gray D n 1 p :=
  gray_of 0 fun _ m => by simpa using h.bound m

theorem Court.twin (h : Court D n p) : Courts D n p p :=
  ⟨h, h, h.ink.twin.diff⟩

theorem Court.lower (h : Court D n p) (l : n' ≤ n) : Court D n' p :=
  ⟨h.glass, fun _ m => (h.bound m).lower l⟩

theorem Court.restrict (h : Court D n p) (s : ∀ ⦃x : ℋ (X 4)⦄, D' x → D x) :
    Court D' n p :=
  ⟨fun _ m => h.glass (s m), fun _ m => h.bound (s m)⟩

theorem Court.temp (h : Court D n p) (m : D x) : Ev (Temporal (tensor p x)) :=
  (h.glass m).mem

theorem Courts.lower (h : Courts D n p q) (l : n' ≤ n) : Courts D n' p q :=
  ⟨h.lhs.lower l, h.rhs.lower l, h.diff.lower l⟩

theorem Courts.pair (h : Courts D n p q) : DuoInk gray D n 1 p q :=
  ⟨h.lhs.ink, h.rhs.ink, h.diff⟩

section
variable {t u : ℋ Frozen} [FiniteDimensional ℝ F] {op : Inp ℝ → F}

theorem Court.eval_data (h : Court D n p) (b : Ink gray D n 1 (t.input p)) :
    ∀ᶠ δ : ℝ in atTop, ∀ ⦃x : ℋ (X 4)⦄, D x →
      Inp.JetSym K.g n (t.input p) x pace (K.val ^ δ) := by
  filter_upwards [b, eventually_ge_atTop 0] with δ hδ l x m
  exact ⟨by dominance only [l], by simpa using hδ m, h.bound m, h.cv m⟩

theorem Court.eval (h : Court D n p) (b : Ink gray D n 1 (t.input p)) (r : Inp.VReg op) :
    Ink gray D n 1 (fun x => op (t.input p x)) := by
  obtain ⟨N, y⟩ := r.taylor (X 4)
  obtain ⟨a, d⟩ := (h.eval_data b).exists
  exact gray_of (a*N) fun x m => (y.single (d m)).mono
    (by simp only [Pi.one_apply]; dominance only)

/-- A regular expression acting on fields of inputs (metric bundle of
jets and data) preserves moderateness and agreement modulo white.
Metric held to the higher standard of `Court`; we can thus apply
`Inp.VReg.taylor` with cost a uniform polynomial in the input budget
factor `K^δ`. -/
theorem Courts.eval (h : Courts D n p q)
    (b : DuoInk gray D n 1 (t.input p) (u.input q)) (r : Inp.VReg op) :
    DuoInk gray D n 1 (fun x => op (t.input p x)) (fun x => op (u.input q x)) := by
  refine ⟨h.lhs.eval b.lhs r, h.rhs.eval b.rhs r, white_of ?_⟩
  obtain ⟨N, y⟩ := r.taylor (X 4)
  obtain ⟨a, l, j⟩ := ((h.lhs.eval_data b.lhs).and (h.rhs.eval_data b.rhs)).exists
  intro x m s
  have z : K.Negl (p x - q x) := Ghost.unit.mp (h.diff.ghost m)
  have v : Cv (p x - q x) 0 :=
    (show Fleck (p x) (q x) from by unfold Fleck; dominance only [z]).cv
  exact (y.diff (j m) (l m) v (b.diff.faint m (s - a * N))).mono
    (by simp only [Pi.one_apply]; dominance! only)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio
