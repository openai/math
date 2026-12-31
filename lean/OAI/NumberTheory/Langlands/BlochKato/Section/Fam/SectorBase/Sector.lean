module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Angle
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.Concave.MoreauSlope

/-!
# A binary optimizer retains its full strength on an invariant sector
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open _root_.Filter Topology S7
open scoped ENNReal

namespace SectorBase

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {S : Desk L} {p : L → Prop} {i : Bool}
variable (g : SectorBase S p i)

include g

private lemma cuts {X} (hx : sector p X) {n} (C : FlagChain L n) (hs : C.Samples X) (k) :
    p (C.cut k) := by
  rcases hs k with e | e | ⟨t,e⟩ | ⟨t,e⟩
  · exact e.symm ▸ g.bot
  · exact e.symm ▸ g.top
  · exact e ▸ hx t
  · rw [← e]
    let := Ranked.metricSpace L
    exact g.closed.mem_of_tendsto (X.tendsto_ge_right _) (.of_forall hx)

omit g in
private lemma point {n} (C : FlagChain L n) (hc : ∀ k, p (C.cut k)) {s} :
    sector p (C.point s) := by
  intro t
  rw [FlagChain.ge_point]
  exact hc _

private lemma prox {X} (hx : sector p X) {t} (ht : 0 < t) : sector p (S.P t X) := by
  unfold Desk.P
  exact ((g.kernel.prox hx ht).2).symm ▸ (g.kernel.prox hx ht).1

private lemma cell {x y} (h : x ≤ y) (ox : S.ok x) (oy : S.ok y) (hx : p x) (hy : p y) :
    cellFuel (fun x => p x ∧ S.ok x) (S.d none) h =
    cellFuel S.ok (S.d none) h := by
  let f (z : RankIcc h) := S.d none z.val - S.d none x
  have (t : ℝ) : rawProfit (fun z => p z.val ∧ S.ok z.val) f t =
      rawProfit (fun z => S.ok z.val) f t := by
    obtain ⟨z,a,b,c,d,k⟩ := g.calls h hx hy ox oy t
    let z' : RankIcc h := ⟨z,a,b⟩
    have e (q : RankIcc h → Prop) (qz : q z') (ok : ∀ w, q w → S.ok w.val) :
        rawProfit q f t = f z' - t * rk z' := by
      let v := (fun w : Subtype q => f w.val - t * rk w.val)
      have upper (w : Subtype q) : v w ≤ v ⟨z',qz⟩ := by
        change S.d none w.val.val - _ - t * (rk w.val.val - rk x) ≤
          S.d none z - _ - t * (rk z - rk x)
        linarith [k _ w.val.lower w.val.upper (ok _ w.prop)]
      let : Nonempty (Subtype q) := ⟨⟨z',qz⟩⟩
      exact (ciSup_le upper).antisymm (le_ciSup ⟨_, Set.forall_mem_range.mpr upper⟩ _)
    exact (e _ ⟨c,d⟩ (fun _ => And.right)).trans (e _ d (fun _ => id)).symm
  unfold cellFuel fuel fuelKernel
  unfold f at this
  simp_rw [this]

-- Point rounding bounds the loss by running the slope inequality
-- at the rounded point (not estimating a modulus of continuity).
private lemma approx (n : S.Notice) {X} (hx : sector p X) {ε : ℝ} (he : 0 < ε) :
    ∃ Y, sector p Y ∧ Test S.neat Y ∧ dist Y X < ε ∧
      (X ∈ S.φ.dom → S.φ X ≤ wage (S.d none) Y + ε) := by
  obtain ⟨t,ht,dt⟩ := (eventually_mem_nhdsWithin.and
    (Metric.tendsto_nhds.mp (n.small X) (ε/2) (by positivity))).exists
  change 0 < t at ht
  let Z := S.P t X
  let b := dist X Z / t
  have bn : 0 ≤ b := by unfold b; positivity
  obtain ⟨m,C,s,anti,samp,e⟩ := n.round Z (ε := min (ε/2) (ε / (1+b))) (by positivity)
  have rz := n.first ht X
  obtain ⟨neat,fuel⟩ := n.cuts rz C samp
  have test : Test S.neat (C.point s) :=
    ⟨C.finiteStep_point s, point C neat⟩
  have bound := (n.slope none test bn).mpr (((n.raw none).slope
    C (fun k => n.neat_ok (neat k)) anti bn).mpr fuel)
  have d := lt_min_iff.mp e
  refine ⟨_, point C (g.cuts (g.prox hx ht) C samp),test,?_,fun h => ?_⟩
  · exact lt_of_le_of_lt (dist_triangle _ Z _) (by change dist Z X < _ at dt; linarith [d.1])
  rw [n.pixel none test]
  refine ((S.φ.le_M_self ht h).trans (S.φ.M_le_val_prox ht X)).trans ?_
  change S.φ Z ≤ S.φ (C.point s) + ε
  exact sub_le_iff_le_add'.mp ((bound.le rz.mem).trans (by
    change b * dist (C.point s) Z ≤ _
    linarith [(lt_div_iff₀ (by positivity)).mp d.2, dist_nonneg (x := C.point s) (y := Z)]))

theorem angle (n : S.Notice) : Angle S p i where
  toSectorBase := g
  grid C hc hp := by
    apply Finset.sum_congr rfl
    exact fun j _ => g.cell _ (hc _) (hc _) (hp _) (hp _)
  sector_closed := by
    convert (S.val (!i)).isClosed 0 using 1
    ext X
    constructor
    · intro h
      have m := g.kernel.off.mp h
      exact ⟨m.1,m.2.ge⟩
    · rintro ⟨h,o⟩
      exact g.kernel.off.mpr ⟨h,(g.kernel.off_le h).antisymm o⟩
  cuts hx := g.cuts hx
  point C hc _ _ := point C hc
  prox hx := g.prox hx
  slope {X} hx b := by
    constructor
    · exact fun h => ⟨h.mem,h.nonneg,fun Y _ y =>
        by rw [dist_comm]; exact sub_le_iff_le_add'.mp (h.le y)⟩
    rintro ⟨h,hb,k⟩
    refine Concave.slopeLe_iff.mpr ?_
    intro t ht
    have le := k _ (g.prox hx ht) (n.first ht X).mem
    have gap := n.gap ht X h
    rw [dist_comm] at le
    rw [dist_self] at gap
    rw [div_le_iff₀ ht]
    change dist X (S.P t X) ≤ _
    by_contra! d
    have gt := lt_of_le_of_lt (mul_nonneg hb ht.le) d
    linarith [mul_lt_mul_of_pos_left d gt,mul_le_mul_of_nonneg_left le ht.le]
  axis hx b := by
    rw [Concave.slopeLe_iff, Concave.slopeLe_iff]
    exact forall_congr' fun t => forall_congr' fun ht => by rw [(g.kernel.prox hx ht).2]
  close := g.approx n

end SectorBase

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
