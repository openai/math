module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Fit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Shatter
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Pane.Displace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Pane.Feedback
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Legal

/-!
Absorption on arrival. A gate may use coordinates at their endpoints;
patch it to a legal one without price loss.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

namespace Pane

variable (P : Pane) (M : Osc p L) (f : Frame s) (G : Gate s p L) (d : Penalty) (c : Caps)

private def pieces : Patch G :=
  fun l t i e ↦ M.fromChart G.time l (P.shard M e.a e.b (chartVal M G l t i e.y e.x))

private abbrev reborn : Gate s p L :=
  (P.plug f M d c G).make (P.pieces M G)

variable {P M G f}

private theorem chart_next (hm : M.Valid) (l) (t : G.I) (i y x) :
    chartVal M (P.reborn M f G d c) l t i y x =
      let e := (P.plug f M d c G).path i y x
      P.shard M e.a e.b (chartVal M G l t i e.y e.x) :=
  hm.lower.chart_from _

private theorem fit_next [Finite L] (hm : M.Valid)
    (time : P.At M G.time)
    (src : G.src.At G.time) (dst : G.dst.At G.time) (eq : G.src.grade = G.dst.grade)
    (uses : UsesSet M G (M.active G.time ∪ P.bank)) (tame : Tame s G.range)
    {w} (hw : P.Budget M d w) {cost} (hg : FitsChart M G f w cost)
    {r} (ctl : Controlled M G r) :
    Fit M (P.reborn M f G d c) f r cost := by
  obtain ⟨src',dst',eq'⟩ := P.plug_ports f M d c G time src dst eq
  refine ⟨⟨src',dst',eq',?_,?_⟩, (fitsChart_iff hm ..).mp ?_, ?_⟩
  · change UsesSet M (P.reborn M f G d c) (M.active G.time)
    unfold UsesSet at *
    filter_upwards [uses] with i hi l t y x
    erw [chart_next _ _ hm]
    exact P.shard_uses M _ _ (hi l t _ _)
  · apply (tame_chartRange_iff hm).mp
    apply (P.tame_shard M ((tame_chartRange_iff hm).mpr tame)).subset
    rintro i _ ⟨l,t,y,x,rfl⟩
    erw [chart_next _ _ hm]
    exact ⟨_,_,_,⟨l,t,_,_,rfl⟩,rfl⟩
  · intro C hC
    filter_upwards [hg C hC] with i hi l t y x
    erw [chart_next _ _ hm, plug_fee, fee]
    exact (shard_gauss hw f i (hi l t _ _) _ _).mono (by exact (by ring : _ = _).le)
  · unfold Controlled at *
    filter_upwards [ctl] with i hi l l' e t y x
    erw [chart_next _ _ hm,chart_next _ _ hm]
    dsimp only
    erw [hi l l' e]

theorem old_bound {i} {Y X} (hy : Fits f M.dom c.2 i Y) (hx : Fits f M.dom c.1 i X)
    {o} (ho : o ∈ P.bank) :
    P.oldIx Y X o ≤ P.old c o * f.k i := by
  rw [oldIx,keep_apply,ite_eq_left ho,old]
  split
  · exact hx.le _
  · exact hy.le _

private theorem bridge_next (hm : M.Valid) (h : P.bank ⊆ M.dom)
    (time : P.At M G.time) (T : Stamp s p N L)
    (B : ℕ) (big : P.bank.sup (P.old c) + B * f.m ≤ P.cap)
    (deg : ∀ᶠ i in s.U, ∀ Q ∈ chartRange M G i, Q.totalDegree ≤ B * s.K i) :
    P.Bridge f M d c T (P.pieces M G) (f.entriesGate M c T G) := by
  intro l t g
  filter_upwards [deg,f.mul_k] with i hi he y x
  let Q := chartVal M G l g i y.2 x.2
  let Y := f.foot M.dom c.2 i y.1.1
  let X := f.foot M.dom c.1 i x.1.1
  have eq : M.fromChart G.time l Q = G.val l g i y.2 x.2 := hm.lower.from_chart _
  change M.extract l Y X (T.tile l t i y.1.2 x.1.2 * G.val l g i y.2 x.2) = _
  rw [← eq]
  refine displace f hm h time l _ i Y X Q ?_
  intro o ho
  refine le_trans ?_ (Nat.mul_le_mul_right _ big)
  rw [add_mul, mul_assoc, he]
  apply Nat.add_le_add _ (hi Q ⟨l,g,y.2,x.2,rfl⟩)
  exact (old_bound c (fits ..) (fits ..) ho).trans
    (Nat.mul_le_mul_right _ (Finset.le_sup ho))

theorem absorb [Process] [Finite L] {D : ProbeData.{1}}
    {u : Reader s (QpBar p) N D} (law : u.Law (localBudget f p))
    (hm : M.Valid) {T : Stamp s p N L} (ht : T.Legal M)
    (h : P.bank ⊆ M.dom) (time : P.At M G.time)
    (src : G.src.At G.time) (dst : G.dst.At G.time) (eq : G.src.grade = G.dst.grade)
    (uses : UsesSet M G (M.active G.time ∪ P.bank)) (tame : Tame s G.range)
    {w} (hw : P.Budget M d w) {cost} (hg : FitsChart M G f w cost)
    {r} (ctl : Controlled M G r) :
    Valid (localBudget f p) (f.src M d c T ⊗ᵦ G.src) (f.dst M d c T ⊗ᵦ G.dst)
      (T.tag ⊗ₜₛ G.tag) (f.entriesGate M c T G) ∧
    ∃ H : Gate s p L, H.time = G.time ∧ Fit M H f r cost ∧
      f.capGate u M d c T G ≤ f.dampGate u M d T H := by
  obtain ⟨B,hB⟩ := ((tame_chartRange_iff hm).mpr tame).degree
  let W := { P with cap := P.bank.sup (P.old c) + B * f.m }
  have hw' : W.Budget M d w := ⟨hw.away,hw.row,hw.power⟩
  have hf := fit_next (P := W) d c hm time src dst eq uses tame hw' hg ctl
  obtain ⟨a,b⟩ := (bridge_next (P := W) d c hm h time T B le_rfl hB).feedback
    law hm ht h hf.1
  exact ⟨a,W.reborn M f G d c,rfl,hf,b⟩

end Pane
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
