module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal.ThirdPacketBurstCoalData
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal.Hour -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW

-- internal

/-!
# Lit pulse estimates

Here: assembly. Given per-pulse results
* `Ember`: qualitative, deep estimates
* `Pitch`: CP estimates on the flash through variation (key to `charges`)

we sum over the watch list (captures all contributing terms, locally
at each time), thus identify variations of sums. In particular, the
change in first variation from adding the extra term for displacement,
after splice cutoff, is CP too (exact formula; cutoff is identically
1 where this contribution lives).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

open scoped Tactic.Generic

-- begin internal

namespace Coal

open Packet ER Packet.Pour Stitch Wedge Function Filter Topology Set
open scoped Accelerate

variable [Epoch] [Ladder] [Loom] {γ R : ℋ ℝ} {i : ℋ BID} {s : ℋ Coal}

/-- A stack of pulses ready for play, with background hypotheses.
Internal; also used in `Strike`, in particular `Stack.record_eq`. -/
def Stack (γ R : ℋ ℝ) (f : ℋ (BID → Coal)) :=
  ∀ i : ℋ BID, Born i → Fuel γ R i (f i)

/-- Extra slope. -/
def trail (s : Coal) (j : Fin 2) : CLight :=
  s.extra (Pi.single j 1)

def sing [Cur] (f : BID → X 2 → CLight) (q : X 2) (x : X 4) : Ten ℝ :=
  fold fun i => realPair (f i q x)

/-- A family summable through the plot with the watch list. -/
structure Voice (f : ℋ (BID → X 2 → CLight)) : Prop where
  supp (i : ℋ BID) : Born i → Ev (∀ q x, f i q x ≠ 0 → x 0 ∈ (birth i).season)
  uc (i : ℋ BID) : Born i → ∀ x : ℋ (X 4), UCAt ⊤ (uncurry (f i)) (0, x)

omit [Epoch] [Ladder] [Loom] in
theorem slice_plot {f : X 2 → CLight} {x : X 4} {k}
    (hf : CAt k (uncurry f) (0, x)) :
    CAt k (fun q => f q x) 0 :=
  hf.comp 0 (f := fun q => (q, x)) (contDiffAt_id.prodMk contDiffAt_const)

omit [Ladder] [Loom] in
theorem all_birth {P : ℋ (BID → Prop)}
    (h : ∀ i : ℋ BID, Born i → Ev (P i)) :
    Ev (∀ i : BID, i.2 ∈ origins → P i) :=
  Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr (h i)

namespace Voice
variable {f : ℋ (BID → X 2 → CLight)} (h : Voice f)
include h

theorem sums : Ev (∀ q x t, |x 0 - t| ≤ 1 →
    sing f q x = ∑ i ∈ watch t, realPair (f i q x)) := by
  have supp : Ev (∀ i : BID, i.2 ∈ origins → ∀ q x, f i q x ≠ 0 → x 0 ∈ (birth i).season) :=
    all_birth h.supp
  evt [supp, Loom.roster.cover, fold_watch (E := Ten ℝ)] with supp cover fw
  intro q x t hx
  refine fw t _ fun j hj ne => cover j hj _ _ hx (Or.inl (supp j hj q x ?_))
  exact fun bad => ne (by rw [bad, realPair_apply, map_zero])

theorem reg (n : ℕ) (x : ℋ (X 4)) :
    Ev (∀ i ∈ watch (x 0), CAt n (uncurry (f i)) (0, x)) := by
  refine Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => h.uc i ?_ x n le_top
  evt [Loom.roster.keys, hi] with hk hi
  exact hk _ _ hi

theorem sing_uc (x : ℋ (X 4)) : UCAt ⊤ (uncurry (sing f)) (0, x) := by
  intro n _
  evt [h.reg n x, h.sums] with reg hs
  have g : CAt n (fun z : X 2 × X 4 => ∑ i ∈ watch (x 0), realPair (f i z.1 z.2)) (0, x) :=
    ContDiffAt.sum fun i hi => (reg i hi).clm pairCLM
  refine g.congr ?_
  have ht : ContinuousAt (fun z : X 2 × X 4 => |z.2 0 - x 0|) (0, x) := by fun_prop
  filter_upwards [ht.eventually (gt_mem_nhds (a := 1) (by simp))] with z hz
  exact hs _ _ _ hz.le

theorem cut_record (v : List (Fin 2)) :
    Ev (∀ x, record v (sing f) x = ∑ i ∈ watch (x 0), realPair (slice v (f i) x)) := by
  refine Ev.forall_iff.mpr fun x => ?_
  evt [h.sums, h.reg v.length x] with hs reg
  have e : (fun q => sing f q x) = fun q => ∑ i ∈ watch (x 0), pairCLM (f i q x) :=
    funext fun q => hs q x (x 0) (by simp)
  unfold record
  rw [e, pds_sum v (f := fun i q => pairCLM (f i q x))
    (fun i hi => (slice_plot (reg i hi)).clm pairCLM)]
  exact Finset.sum_congr rfl (fun i hi => pds_clm pairCLM v (slice_plot (reg i hi)))

end Voice

namespace Fuel
open scoped Dominance EvRW Price
variable (h : Fuel γ R i s)
include h

omit [Ladder] [Loom] in
theorem trail_spec (j : Fin 2) :
    CPAt (birth i) (Source.m rates) (fun t => Real.exp (γ * t)) (s.trail j) ∧
      Ev (∀ z, s.extra (Pi.single j z) = z • s.trail j) := by
  obtain ⟨f, he, hf⟩ := h.extra
  have e : Ev (∀ z, s.extra (Pi.single j z) = z • f j) := by
    evt [he]
    intro z
    simp [he, Pi.single_apply]
  have te : Ev (s.trail j = f j) := by evt [e]; simpa [trail] using e 1
  evrw [te]
  exact ⟨hf j, e⟩

/-- How adding the extra changes the first variation. On the parameter line
write as scalar times a regular term; no advective derivative needed. -/
theorem diff (j : Fin 2) (x : ℋ (X 4)) :
    Ev (slice [j] (s.fire i) x - slice [j] (s.cool.fire i) x = s.trail j (rear i x)) := by
  obtain ⟨cp, e⟩ := h.trail_spec j
  let ax : ℋ (X 2 → X 4) := fun q => (s.stage q).labInv (birth i).center x
  have ul : UCAt ⊤ (s.trail j ∘ ax) 0 := by
    by_cases ht : Ev (x 0 ∈ chunk (birth i))
    · have hot := Loom.kiln.hot (h.lit (t := x 0) (by
        evt [ht, chunk_season h.born] with ht reach
        exact Or.inl (reach ht)))
      refine uc_then (f := ax) ?_ (cp.sym h.born _).uc
      exact (inv_uc (x := x) hot _).comp (x := 0) (f := fun q => (q, x))
        (UCAt.of_ev (Ev.all (contDiffAt_id.prodMk contDiffAt_const)))
    · refine (UCAt.const 0).congr ?_
      evt [Ev.not_iff.mpr ht, cp.supp] with ht supp
      exact Eventually.of_forall fun q => not_ne_iff.mp fun ne => ht (supp (ax q) ne).2
  evt [(h.burn.fire x).ev_one le_top, (h.dry.burn.fire x).ev_one le_top, ul.diff le_top,
    e, h.anchor] with hf hg hl e ha
  refine (line_diff (j := j) (slice_plot hf).diff1 (slice_plot hg).diff1 hl ?_).trans ?_
  · refine Eventually.of_forall fun z => ?_
    simp [fire_eq, smoke, flame, cool, e, ax]
  · simp [rear, ax, ha.1]

/-- Splice cutoff doesn't change this contribution. -/
theorem chip_trail (j : Fin 2) (x : ℋ (X 4)) :
    Ev (Splice.chip x • s.trail j (rear i x) = s.trail j (rear i x)) := by
  by_cases hz : Ev (s.trail j (rear i x) = 0)
  · evt [hz]; rw [hz, smul_zero]
  let y : ℋ (X 4) := chartInv x
  have hb : Ev (rear i x ∈ cpBody (birth i)) := by
    evt [(h.trail_spec j).1.supp, Ev.not_iff.mpr hz] with supp ne
    exact supp _ ne
  have lane := Loom.lanes.lane (y := y) h.born (by evt [hb]; exact hb.1)
  have sm := ((Loom.roster.timed h.born).span (t := y 0)
    (by evt [hb]; exact chunk_span _ hb.2)).2
  have v : K.g.Dom ((drum 100).v y) ((birth i).d (y 0)) := by
    refine lane.size.mono_left (Ev.all ?_)
    intro
    exact (le_max_right _ _).trans (le_abs_self _)
  have v1 : Ev (|K.val ^ (0.4 * p) * (drum 100).v y| ≤ 1) := by dominance only [sm, v]
  have r1 : Ev (|K.val ^ (0.4 * p) * (drum 100).ρ y| ≤ 1) := by dominance only [sm, lane.radius]
  evt [v1, r1]
  have key {a : ℝ} (ha : |a| ≤ 1) : Splice.bell a = 1 :=
    Real.smoothTransition.one_of_one_le (by price only [ha])
  rw [Splice.chip, Splice.cutoff, key v1, key r1, mul_one, one_smul]

omit [Ladder] [Loom] in
theorem base :
    Ev (s.fire i 0 = hearth.fire (birth i) (letter i) 0 ∧
      s.flash i 0 = hearth.flash (birth i) (letter i) 0) := by
  obtain ⟨_, e, _⟩ := h.extra
  evt [h.anchor, e] with ha e
  unfold fire flash
  have ex : s.extra 0 = 0 := by simpa using e 0
  rw [ha.1, ha.2, ex]
  exact ⟨rfl, rfl⟩

end Fuel

namespace Stack
variable {f : ℋ (BID → Coal)} (h : Stack γ R f)
include h

omit [Ladder] [Loom] in
theorem dry : Stack γ R (fun i => (f i).cool) :=
  fun i hi => (h i hi).dry

theorem fires : Voice (fun i => (f i).fire i) :=
  ⟨fun _ hi => (h _ hi).burn.season, fun _ hi => (h _ hi).burn.fire⟩

theorem flashes : Voice (fun i => (f i).flash i) := by
  refine ⟨fun i hi => ?_, fun _ hi => (h _ hi).burn.flash⟩
  evt [(h _ hi).burn.slot, chunk_season hi] with ht hr
  exact fun q x ne => hr (ht q x ne)

omit [Ladder] [Loom] h in
theorem fold_eq [Cur] {u w : BID → Ten ℝ} (e : ∀ i, i.2 ∈ origins → u i = w i) :
    fold u = fold w := by
  refine tsum_congr fun i => ?_
  split
  · exact e i ‹_›
  · rfl

theorem base : Ev (flare f 0 = Ep.flare ∧
    burst f 0 = fun x => fold fun i => realPair (hearth.fire (birth i) (letter i) 0 x)) := by
  have e : Ev (∀ i : BID, i.2 ∈ origins →
      (f i).fire i 0 = hearth.fire (birth i) (letter i) 0 ∧
      (f i).flash i 0 = hearth.flash (birth i) (letter i) 0) :=
    all_birth fun _ hi => (h _ hi).base
  evt [e, front_rear] with e inv
  constructor
  · funext x
    refine fold_eq fun i hi => ?_
    change realPair ((f i).flash i 0 x) =
      realPair (hearth.flash (birth i) (letter i) 0 (front i (rear i x)))
    rw [(e i hi).2, inv]
  · funext x
    refine fold_eq fun i hi => ?_
    rw [(e i hi).1]

/-- Flash samples assemble to the fixed-coordinate plot derivative of the flare. -/
theorem record_eq (v : List (Fin 2)) {w : ℋ (BID → ℝ → ℝ)} {r : ℝ}
    (hs : Sings r w (fun i => (f i).sample i v)) :
    Ev (record v (flare f) = chorus (fun i => (f i).sample i v)) := by
  evt [h.flashes.cut_record v, hs.now, front_rear] with e fsum inv
  funext x
  rw [fsum]
  refine (e x).trans (Finset.sum_congr rfl fun i _ => ?_)
  change realPair _ = realPair (slice v ((f i).flash i) (front i (rear i x)))
  rw [inv]

theorem change (j : Fin 2) :
    CPDisp (fun t => Real.exp (γ * t)) (fun x => Splice.chip x •
      (record [j] (burst f) x - record [j] (burst (fun i => (f i).cool)) x)) := by
  have hs : Sings (Source.m rates) (fun _ t => Real.exp (γ * t)) (fun i => (f i).trail j) :=
    fun _ hi => ((h _ hi).trail_spec j).1
  refine ⟨fun i => (f i).trail j, ?_, hs⟩
  have he : Ev (∀ i : BID, i.2 ∈ origins → ∀ x,
      Splice.chip x • (realPair (slice [j] ((f i).fire i) x) -
        realPair (slice [j] ((f i).cool.fire i) x)) =
          verse (birth i) ((f i).trail j) x) := by
    refine all_birth fun i hi => Ev.forall_iff.mpr fun x => ?_
    evt [(h _ hi).diff j x, (h _ hi).chip_trail j x] with d c
    rw [realPair_apply, realPair_apply, ← map_sub, d, ← map_smul, c]
    rfl
  evt [h.fires.cut_record [j], h.dry.fires.cut_record [j], hs.now, he, Loom.roster.keys]
    with e e' s he keys
  funext x
  unfold burst
  unfold sing at e e'
  rw [e, e', s, ← Finset.sum_sub_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => he i (keys _ _ hi) x

end Stack

theorem assembled : SupplyKit := by
  refine ⟨nominal, fun hw hi h => Fuel.burn ⟨h, hi, hw⟩, ?_⟩
  intro γ R f hw hf
  let h : Stack γ R f := fun i hi => ⟨hf i hi, hi, hw⟩
  refine ⟨fun i hi => (h.dry i hi).toReady, h.base, ?_,
    fun x => ⟨h.fires.sing_uc x, h.flashes.sing_uc x⟩, ?_, h.change⟩
  · evt [h.fires.sums, h.flashes.sums] with f g
    exact fun q x t ht => ⟨f q x t ht, g q x t ht⟩
  · intro v hv
    have hs : Sings (Source.m rates - 1)
        (fun _ t => Real.exp (γ * t) ^ v.length * K.val ^ (100 * p))
        (fun i => (f i).sample i v) :=
      fun _ hi => Hour.rolls (h _ hi) v hv
    exact ⟨fun i => (f i).sample i v, h.record_eq v hs, hs⟩

end Coal

-- end internal

/-- Burner and supply estimates, nominal and through variation. -/
public theorem getSupplyKit : Usually Coal.SupplyKit := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have mk := demand% Coal.loom
    have : Coal.Loom := mk
    exact Coal.assembled

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
