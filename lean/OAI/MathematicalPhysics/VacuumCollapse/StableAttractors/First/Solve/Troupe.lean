module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Label
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.ParadeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.StripMix
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Circuit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveFreeze
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveLift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Annulus

/-!
# Solver multipliers on slow cycles

* `Circuit`: a `Cyclic` family and anchor thresholds. Thus continuous
  families of frames of small error (local formulation; total norm), with profiles
  labeled along strips by a `Parade`. Use the frame's own metric also
  as anchor metric. Small reduced error.
* `Circuit.troupe`: choose multiplier prescription yielding a `Stage`
  at any parameter sequence, with control also as parameter changes
  (`Shift`). For the high part interpolate between frozen symbols
  (`Weave`, using the same two-strip scheme as for frames in our
  Cycle implementation). For low part apply `Lift.loop`.
* `Troupe.continue`: to show parameter continuity it suffices to
  estimate changes given `Shift` at an infinitesimal scale.
* `Troupe.performance`: thus scores as needed in [V] D.

Downstream `Eff`, `MusicAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

-- Price notation: ¤ and ¤[hs] for price only (optional ¤{ids} to unfold).

open scoped Budget

@[expose] public section
noncomputable section

open scoped Dominance Price
open scoped FastGear

open Red Filter Topology
open scoped Matrix.Norms.Elementwise

/-! ## Weaving stationary symbols -/

namespace Weave

open StripMix

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℝ} {k : ℕ}

/-- Interpolate symbols on log-radius strips. -/
def warp (p : Y → Loc → E) (y : ℤ → Y) (z : Loc) : E :=
  StripMix.mix (octave z.1) (fun i => p (y i) z)

lemma octave_fst {z : Loc} (hz : z ∈ phase) : CAt ⊤ (fun x : Loc => octave x.1) z :=
  ContDiffAt.comp z (octave_reg hz.1) contDiffAt_fst

lemma warp_shift {p : Y → Loc → E} (h : ∀ t, Conic true 1 m (p t))
    (y : ℤ → Y) (i : ℤ) (z : Loc) (hz : z.1 ≠ 0) :
    rebase (2 ^ i) (warp p y) z = warp p (fun j => y (j + i)) z := by
  simp only [rebase, warp, octave_shift hz i, mix_shift,
    fun t => (h t).stat rfl ((2 : ℝ) ^ i) (by positivity), add_comm i]

lemma warp_conic {p : Y → Loc → E} (h : ∀ t, Conic true 1 m (p t))
    {y : ℤ → Y} (hy : Function.Periodic y (k : ℤ)) :
    Conic false k m (warp p y) := by
  refine ⟨?_, ?_, nofun, ?_⟩
  · intro z hz
    exact (mix_cv (u := fun i => p (y i)) (fun i => CvJet.fixed ((h (y i)).smooth z hz) cv_const)
      cv_const (octave_fst hz)).reg
  · intro ξ x
    rcases eq_or_ne x 0 with rfl | ne
    · rw [smul_zero]
    · have l := warp_shift h y (k : ℤ) (x, ξ) ne
      rw [zpow_natCast, hy.funext] at l
      exact l
  · intro z hz t ht
    simp only [warp, StripMix.mix, fun b => (h b).homo z hz t ht, smul_add, smul_comm (t ^ m)]

def weave (p : Y → Coat) (y : ℤ → Y) : Coat :=
  (warp (fun t => (p t).b) y,
   warp (fun t => (p t).lift) y,
   fun s => warp (fun t => (p t).S s) y)

lemma style {I : Set ℝ} {p : Y → Coat} (h : ∀ t, Coat.Style true 1 I (p t))
    {y : ℤ → Y} (hy : Function.Periodic y (k : ℤ)) :
    Coat.Style false k I (weave p y) := by
  have b : (weave p y).b = warp (fun t => (p t).b) y := rfl
  have lft : (weave p y).lift = warp (fun t => (p t).lift) y := rfl
  have test (s) : (weave p y).S s = warp (fun t => (p t).S s) y := rfl
  refine ⟨warp_conic (fun t => (h t).b_reg) hy,
    warp_conic (fun t => (h t).lift_reg) hy,
    fun s hs => warp_conic (fun t => (h t).S_reg s hs) hy,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [test, warp, fun b => (h b).S_zero z hz, mix_const]
  · intro z hz
    simp only [b, warp, StripMix.mix, fun a => (h a).b_odd z hz, smul_neg, neg_add]
  · intro s hs z hz
    simp only [test, warp, fun b => (h b).S_even s hs z hz]
  · intro z hz i l
    simp only [lft, warp, StripMix.mix, Matrix.add_apply, Matrix.smul_apply, star_add,
      star_smul, star_trivial, fun b => (h b).flip z hz]
  · intro z hz i l
    simp only [lft, warp, StripMix.mix, Matrix.add_apply, Matrix.smul_apply,
      fun b => (h b).sym z hz i l]

variable [MetricSpace Y] {p : Y → Loc → E} {y y' : ℋ (ℤ → Y)} {t : Y}

/-- If labels settle around a moving strip, recentered symbols
converge (through all orders). -/
lemma warp_cv_rebase (h : ParamLip p) (g : ∀ t, Conic true 1 m (p t))
    (i : ℋ ℤ) (hy : ∀ j : ℤ, Cv (y (j + i)) t) :
    PhaseCv (rebase (2 ^ i) (warp p y)) (p t) := by
  intro z hz w hw
  refine (mix_cv (fun j => h.cv (fun t => (g t).smooth) (hy j) z hz w hw) hw
    (octave_fst hz)).congr ?_ (Eventually.of_forall fun u => (mix_const _ _).symm)
  evt [ev_phase hw hz] with r
  filter_upwards [isOpen_phase.mem_nhds r] with u hu
  exact warp_shift g y i u hu.1

/-- Symbol control if all label changes are bounded by a given infinitesimal scale. -/
lemma warp_light [CompactSpace Y] (h : ParamLip p) (g : ∀ t, Conic true 1 m (p t))
    {d : ℋ ℝ} (hd : Cv d 0) (l : Ev (∀ j, dist (y j) (y' j) ≤ d)) :
    Light (warp p y' - warp p y) d := by
  intro x hx
  obtain ⟨i, _, n, c⟩ := Annulus.probe one_lt_two hx
  refine ⟨2 ^ i, _, Ev.all (zpow_pos (by norm_num) _), n, c, ?_⟩
  change PhaseSize (rebase (2 ^ i) (warp p y') - rebase (2 ^ i) (warp p y)) d
  intro z hz w hw
  have test (j : ℤ) : ordinary.Sym ⊤
      (p (y' (j + i)) - p (y (j + i))) w (fun _ => 1) d := by
    obtain ⟨_, _, v⟩ := exists_cv_mem (x := y (j + i)) isCompact_univ (Ev.all trivial)
    have b : ordinary.Dom (dist (y (j + i)) (y' (j + i))) d := by
      dominance only [show Ev (dist (y (j + i)) (y' (j + i)) ≤ d) from l.mono fun a => a _,
        show Ev (0 ≤ dist (y (j + i)) (y' (j + i))) from Ev.all dist_nonneg]
    exact h.size (fun t => (g t).smooth) v (v.congr_dist (b.cv_zero hd)) b z hz w hw
  -- Only the two neighboring indices on a neighborhood.
  let j := ⌊octave z.1⌋
  have a := wgt_reg j (octave_fst hz)
  have v := (CvJet.fixed (contDiffAt_const (c := (1 : ℝ)) |>.sub a) hw).sym.smul (test j)
  have r := v.add ((CvJet.fixed a hw).sym.smul (test (j + 1)))
  simp only [one_mul] at r
  apply r.congr
  have e := (octave_fst hz).continuousAt.eventually (mix_local (F := E) (octave z.1))
  evt [ev_phase hw hz, hw.eventually e.eventually_nhds] with r a
  filter_upwards [isOpen_phase.mem_nhds r, a] with u hu q
  simp only [Pi.sub_apply, warp_shift g _ i u hu.1]
  simp only [warp, j, q, smul_sub, add_sub_add_comm]

end Weave

/-! ## Anchor setup and errors -/

@[price_unfold] def ridge (n : ℕ) := n + 500

def moor (e d : ℝ) (u : Frame) : Anchor := ⟨e, d, u.g⟩

def refill (e d : ℝ) (u : Frame) := fill (moor e d u).ref u.cell

structure Circuit (n : ℕ) (e d : ℝ) (k : ℋ ℕ) (D : Set (X 4))
    (x : ℋ (X 4 → Frame)) : Prop extends Cyclic n k D x where
  hi : 10000 ≤ n
  hk : Ev (0 < k)
  pos : 0 < e
  cone : e ≤ lip
  gap : e < d
  lt : d < 1

variable {n : ℕ} {e d : ℝ} {k : ℋ ℕ} {D : Set (X 4)}
  {x : ℋ (X 4 → Frame)} {t : ℋ (X 4)}

namespace Circuit

variable (h : Circuit n e d k D x) (ht : Ev (t ∈ D))

include h ht

/-- Both refilling error and reduced error are small, by reduction
bounds applied to the small local frame error. Thus we have a camp. -/
lemma miss :
    Camp (ridge n) false k (moor e d (x t)) (x t).cell ∧
    Gear.o k (ridge n) (refill e d (x t) - x t, T (moor e d (x t)).ref (x t).cell) 1 := by
  obtain ⟨b, room, moored⟩ := h.stable (m := ridge n) h.hk ht ¤ le_rfl h.pos h.gap h.lt
  have allowed : Ev ((x t).Allowed false e) := by
    evt [h.reg, ht] with a ht
    exact (a t ht).2.lower h.cone
  have f : Fleet (ridge n) k false (moor e d (x t)) (x t).cell :=
    (moored.c_port ¤).c_fleet b.fst (allowed.mono fun a => a.1) (fun _ => room)

  refine and_iff_right_of_imp (fun small => ?_) |>.mpr ?_
  · exact ⟨f, b.fst, (small.fst.uloc h.hk).big.lhs b⟩
  apply (h.err t ht).upgrade
  intro r err
  obtain ⟨u, v⟩ := f.gap b.has allowed (err.snd.snd.lower ¤)
  have gauge := err.snd.fst.lower (t := (ridge n : ℝ) + 1) ¤
  have z := f.base.Z_bound ¤ ¤ le_rfl (gauge.lower ¤).has gauge
  rw [add_sub_cancel_right] at z
  exact u.prod (v.lhs ((err.fst.lower ¤).add z))

lemma drift {t' : ℋ (X 4)} {a : ℋ ℝ} {s : ℕ} (hs : s ≤ ridge n)
    (l : Gear.O k (10 * n + 50000) (x t' - x t) a) :
    Drift k s (moor e d (x t)) (moor e d (x t')) (x t).cell a :=
  ⟨Ev.all ⟨rfl, rfl⟩, .inl ⟨((l.uloc h.hk).fst.fst.lower ¤{fuel}[hs]),
    (h.miss ht).2.fst.flip.fst.snd.snd.snd.lower ¤[hs]⟩⟩

end Circuit

/-! ## Frozen profiles -/

variable {K : Set Panel} {u : Panel → Frame} {y : ℋ (X 4 → ℤ → Panel)}

namespace Parade

variable (p : Parade n k D x K u y)
include p

lemma path (ht : Ev (t ∈ D)) : Ev (Lift.Labels K k (y t)) := by
  evt [p.labels, ht] with l ht
  exact l t ht

lemma freeze (h : Circuit n e d k D x) (ht : Ev (t ∈ D))
    (i : ℋ ℤ) {z : Panel} (hz : z ∈ K) (c : Cv (y t i) z) :
    Gear.Freeze (10 : ℕ∞) (Gear.scale (2 ^ i) (refill e d (x t))) (u z) := by
  have v := p.strip t ht i z hz c
  have r := (p.usable z hz).has 0
  have b := (h.bounded t ht).patch i
  have l : (ridge n : ℝ) ≤ 10 * n + 50000 := ¤
  refine Gear.StripLim.freeze (m := 10) ?_ ((h.miss ht).1.filled.patch i).has
    (r.lower l) ¤
  apply (v.lower (b.has.mono Gear.Has.punc) r l).change
    ((b.lower l).has.mono Gear.Has.punc) (r.lower l)
  exact (((h.miss ht).2.fst.uloc h.hk).patch i).congr (Ev.all (Gear.scale_sub ..))

lemma garb {I : Set ℝ} (keys : Keys I) (hi : ∀ s ∈ I, s ≤ ridge n) :
    ∃ P, Garb true 1 I (fun z : K => (u z).g) (fun z : K => (u z).g) P := by
  apply css_garb keys (ridge n) hi
  · intro z
    have a := p.usable z z.2
    exact ⟨(a.has 1).fst.fst.lower ¤, a.temporal, a.css.fst.fst,
      gentle_lower a.gentle ¤⟩
  · apply Gear.continuousOn_of_tiny
    intro z _ w c _
    have v := p.cont.toTiny (fun z e => (p.usable z e).has 1) z.2
      (c.post continuous_subtype_val.continuousAt) (Ev.all w.2)
    exact v.fst.fst.lower ¤

open Weave

variable {I : Set ℝ} {P : K → Coat}

/-- Interpolating stationary coats from the library (`Garb`) at
the labels. Preserves the affine symbol laws; after recentering
to any annulus we still have a good limiting coat. (`tie` just
converts to label subtype.) -/
lemma peak (h : Circuit n e d k D x) (ht : Ev (t ∈ D))
    {tie : Panel → K} (tied : ∀ z ∈ K, (tie z).val = z)
    (G : Garb true 1 I (fun z : K => (u z).g) (fun z => (u z).g) P) :
    Peak (ridge n) false I k (moor e d (x t)) (x t).cell
      (weave P (tie ∘ y t)) := by
  refine ⟨(h.miss ht).1, ⟨G.toKeys, ?_, ?_⟩, ¤⟩
  · evt [p.path ht] with r
    exact style (fun z => (G.good z).toStyle) fun j => congrArg tie (r j).2
  · intro v hv
    obtain ⟨i, w, l, c⟩ := Annulus.probe one_lt_two hv
    obtain ⟨z, hz, b⟩ := exists_cv_mem p.compact ((p.path ht).mono fun r => (r i).1)
    have f := (p.freeze h ht i hz b).fst.fst.frost
    have step (j : ℤ) : Cv (tie (y t (j + i))) ⟨z, hz⟩ :=
      tendsto_subtype_rng.mpr ((StripMix.cv_shift (p.slow t ht) b j).congr'
        (show Ev (y t (j + i) = (tie (y t (j + i))).val) from
          (p.path ht).mono fun r => (tied _ (r _).1).symm))
    refine ⟨2 ^ i, w, Ev.all (zpow_pos (by norm_num) _), l, c, _, _, _,
      G.tb ⟨z, hz⟩, G.tg ⟨z, hz⟩, ?_, _, _, G.good ⟨z, hz⟩⟩
    exact ⟨f, f,
      warp_cv_rebase G.b (fun z => (G.good z).b_reg) i step,
      warp_cv_rebase G.lift (fun z => (G.good z).lift_reg) i step,
      fun s hs => warp_cv_rebase (G.S s hs) (fun z => (G.good z).S_reg s hs) i step⟩

lemma near (hk : Ev (0 < k)) (ht : Ev (t ∈ D)) {a : ℋ ℝ} (ha : Ev (0 < a)) :
    Ev (∀ᶠ t' in 𝓝[D] t, ∀ i, dist (y t' i) (y t i) ≤ a) := by
  evt [p.labels, p.label_cont, hk, ht, ha] with l c hk ht ha
  have z : ∀ᶠ t' in 𝓝[D] t, ∀ i ∈ Set.Ico (0 : ℤ) k, dist (y t' i) (y t i) ≤ a :=
    (eventually_all_finite (Set.finite_Ico ..)).mpr fun i _ =>
      (c i t ht).eventually (Metric.closedBall_mem_nhds _ ha)
  filter_upwards [self_mem_nhdsWithin, z] with t' ht' b i
  have per : Function.Periodic (fun j => dist (y t' j) (y t j)) (k : ℤ) := by
    intro j; simp only [(l t' ht' j).2, (l t ht j).2]
  obtain ⟨j, hj, e⟩ := per.exists_mem_Ico₀ ¤[hk] i
  exact e.trans_le (b j hj)

end Parade

/-! ## Solving the challenge -/

/-- A circuit with successful prescriptions. `lip` in `load` means
that commands from the low lift even meet the original cone restriction,
which may be stricter than for the reduction.

`shift`: at any parameter we can ensure control of multiplier changes
at any desired scale (positive infinitesimal) by making the parameter
change sufficiently small, in the sense of **internal** neighborhoods.
This will let us prove genuine continuity on the parameter set. -/
structure Troupe (n : ℕ) (e d : ℝ) (k : ℋ ℕ) (D : Set (X 4))
    (x : ℋ (X 4 → Frame)) (I : Set ℝ)
    (p : ℋ (X 4 → Coat)) (L : ℋ (X 4 → LiftOp)) : Prop
    extends Circuit n e d k D x where
  stage {t : ℋ (X 4)} : Ev (t ∈ D) →
    Stage (ridge n) false I k (moor e d (x t)) (x t).cell (p t) (L t)
  load {t : ℋ (X 4)} : Ev (t ∈ D) → Load (ridge n) false k lip (L t)
  shift {t : ℋ (X 4)} {a : ℋ ℝ} :
    Ev (t ∈ D) → Cv a 0 → Ev (0 < a) →
    ∃ U : ℋ (Set (X 4)), Ev (U ∈ 𝓝[D] t) ∧
      ∀ t' : ℋ (X 4), Ev (t' ∈ D) → Ev (t' ∈ U) →
        ∀ j, j ≤ ridge n → Shift j k (p t) (L t) (p t') (L t') a

open Weave

variable {I : Set ℝ}

theorem Circuit.troupe (h : Circuit n e d k D x) (keys : Keys I)
    (hi : ∀ s ∈ I, s ≤ ridge n) :
    ∃ p L, Troupe n e d k D x I p L := by
  obtain ⟨K, u, y, g⟩ := h.parade
  by_cases hK : Nonempty K
  swap
  · have no {t : ℋ (X 4)} (ht : Ev (t ∈ D)) : False :=
      hK (Ev.const_iff.mp ((g.path ht).mono fun r => ⟨_, (r 0).1⟩))
    exact ⟨0, 0, h, fun ht => (no ht).elim, fun ht => (no ht).elim, fun ht => (no ht).elim⟩
  let tie : Panel → K := Function.invFun Subtype.val
  have tied z (hz : z ∈ K) : (tie z).val = z := Function.invFun_eq ⟨⟨z, hz⟩, rfl⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp g.compact
  -- High library and interpolation
  obtain ⟨P, b⟩ := g.garb keys hi
  let p : ℋ (X 4 → Coat) := fun t => weave P (tie ∘ y t)
  -- Low challenge and answer (gluing slow masks with stationary solvers)
  obtain ⟨A, F, ε, hε, c, hc, r⟩ := challenge (fun _ => k) (fun t => moor e d (x t))
    (fun t => (x t).cell) p (Sat.ev (fun t => t ∈ D)) (fun _ ht => g.peak h ht tied b)
  obtain ⟨H, C, Cpos, l⟩ :=
    Lift.loop (n := ridge n) A F hε h.hi ¤ g.compact g.usable g.cont
  let L : ℋ (X 4 → LiftOp) := fun t => H k (y t)

  have low {t : ℋ (X 4)} (ht : Ev (t ∈ D)) : Load (ridge n) false k lip (L t) := by
    apply load_cost Cpos
    evt [h.hk, g.path ht] with a b
    exact l.cost k a _ b
  refine ⟨p, L, h, ?_, low, ?_⟩
  -- Meeting the challenge for all parameters, by freezing
  · intro t ht
    have lo := (low ht).lower le_rfl (Ev.all h.cone)
    have peak := g.peak h ht tied b
    refine ⟨peak, lo, c, hc, r t ht _ lo ?_⟩
    apply l.cert k (refill e d (x t)) (x t).g (y t) h.hk peak.temporal
      (peak.filled.has.mono fun a => a.periodic.prod a.fst.fst.periodic)
      (g.path ht) (g.slow t ht)
    intro i z hz w
    have v := (g.freeze h ht i hz w).lower (show (5 : ℕ∞) ≤ 10 by decide)
    exact v.prod v.fst.fst
  -- For control at a given scale, keep all label changes within it
  · intro t a ht ha pos
    refine ⟨_, g.near h.hk ht pos, ?_⟩
    intro t' ht' w j hj
    have wt : Ev (∀ i, dist ((tie ∘ y t) i) ((tie ∘ y t') i) ≤ a) := by
      evt [w, g.path ht, g.path ht'] with w q q'
      intro i
      simp only [Function.comp_apply, Subtype.dist_eq, tied _ (q i).1, tied _ (q' i).1]
      exact dist_comm .. |>.trans_le (w i)
    refine ⟨pos.mono le_of_lt,
      warp_light b.b (fun z => (b.good z).b_reg) ha wt,
      warp_light b.lift (fun z => (b.good z).lift_reg) ha wt, ?_⟩
    intro f hf
    refine ⟨C, Cpos, ?_⟩
    evt [w, g.path ht, g.path ht', h.hk, hf] with w q q' hk hf
    rw [← mul_assoc]
    exact (l.lip k hk _ q' _ q a w f hf).lower ¤[hj]

variable {p : ℋ (X 4 → Coat)} {L : ℋ (X 4 → LiftOp)}

/-- To show continuity, it suffices to control changes when the input
frame changes subleadingly and we have multiplier control (`Shift`)
at an infinitesimal scale `a`. Need a bound linear in that scale; can
also lose a factor `C` independent of the scale. -/
lemma Troupe.continue {F : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Gear.Lawful F]
    {z : ℋ (X 4 → F)} {s : ℝ} {j : ℕ}
    (h : Troupe n e d k D x I p L) (hj : j ≤ ridge n) (C : ℋ ℝ)
    (g : ∀ (t t' : ℋ (X 4)) (a : ℋ ℝ), Ev (t ∈ D) → Ev (t' ∈ D) → Cv a 0 →
      Gear.o k (10 * n + 50000) (x t' - x t) a →
      Shift j k (p t) (L t) (p t') (L t') a →
      Gear.O k s (z t' - z t) (a * C)) :
    Ev (Gear.ContinuousOn k s z D) := by
  unfold Gear.ContinuousOn
  simp only [Metric.tendsto_nhds, Ev.forall_iff, Ev.imp_iff]
  intro t ht ε he
  -- Pick such a scale beating ε even after the loss.
  obtain ⟨u, cu, v⟩ := exists_pos_cv_zero
  let a : ℋ ℝ := u * ε / (ε + |C|)
  have pos : Ev (0 < a) := by evt [he, v]; unfold a; positivity
  have c : Cv a 0 := Soft.cv (by unfold a; dominance only [cu.soft, he])
  have l : Soft (a * C) ε := by unfold a; dominance only [cu.soft, he]
  obtain ⟨U, hu, shift⟩ := h.shift ht c pos
  -- Thus enough to restrict to U and have frame distance ≤ a².
  have test : Ev (∀ t' ∈ D, t' ∈ U →
      Gear.Bd k (10 * n + 50000) (x t' - x t) (a * a) → Gear.norm k s (z t' - z t) < ε) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro t' ht' near r
    have w := g t t' a ht ht' c
      ((Gear.pace_big (T := true) r).tiny_mul c (pos.mono le_of_lt)) (shift t' ht' near j hj)
    exact (l.left w.norm_dom).lt (he.mono le_of_lt)
  evt [test, ht, pos, hu, h.cont, h.reg] with test ht pos hu co reg
  filter_upwards [self_mem_nhdsWithin, hu, (co t ht).eventually (ge_mem_nhds (mul_pos pos pos))]
    with t' ht' near r
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (Gear.norm_nonneg ..)]
    using test t' ht' near ⟨(reg t' ht').1.sub (reg t ht).1, r⟩

/-! ## Export to D11 -/

theorem Troupe.performance {m : ℕ} {J : Set ℝ}
    (h : Troupe n e d k D x I p L) (l : m ≤ ridge n) (sub : J ⊆ I)
    (hi : ∀ s ∈ J, s + 50 ≤ ridge n)
    {c : ℋ ℝ} (large : Huge c) :
    Ev (∃ u, Performance m k c (fun t => (x t).cell)
      (fun t => (moor e d (x t)).ref) D J u) := by
  let M : ℋ (X 4 → Met →ₗ[ℝ] Cell) := fun t => route k (p t) (L t)
  have cont : Ev (∀ f, Has k 30 f →
      Gear.ContinuousOn k 30 (fun t => (M t f).g) D ∧
      Gear.ContinuousOn k m (fun t => (M t f).cmd) D) := by
    refine Ev.forall_imp.mpr fun f hf => Ev.and ?_ ?_
    all_goals
      refine h.continue le_rfl (Mn k 30 f) ?_
      intro t t' a ht ht' _ _ shift
      have b := shift.delta30 ¤ (h.stage ht).toCrest (h.stage ht').toCrest hf
    · exact b.1
    · exact b.2.lower ¤[l]
  have good : Ev (∀ t ∈ D, ∃ b S R,
      Plays m k c (x t).cell (moor e d (x t)).ref J ⟨M t, b, S, R⟩) :=
    Ev.forall_imp.mpr fun _ ht => (h.stage ht).scored (h.load ht) l sub hi large
  evt [cont, good]
  choose! b S R h using good
  exact ⟨fun t => ⟨M t, b t, S t, R t⟩, h, fun _ f => (cont _ f).2, fun _ f => (cont _ f).1⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
