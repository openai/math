module

public import OAI.NumberTheory.BSD.C11.A.Center.Ready
public import OAI.NumberTheory.BSD.C05.Energy.Grad.API
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Static
import OAI.NumberTheory.BSD.C11.A.Center.Static
import OAI.NumberTheory.BSD.C05.Energy.Limit.TailEnergy

/-!
# Ready after grading the calibrated sequence

Across stages the shape and number of sheet copies stay fixed.
Thus we use the `Static` package and leverage fourth moments and
calibration/variance decay on the whole shape. Coercivity gives the
vanishing and tail control we need for matrix-degree and Bridge limits.
-/

namespace OAI.NumberTheory.BSD.C11
open ShaFiniteness HeckeWeil.AR Paints QHerm Filter Topology
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

namespace RawW.Good

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
    [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol]
    {R : RawW C} {a : ℝ} {β : Set.Ioc (0:ℝ) 1}

section
variable {w : Shape (Fin 2)} {k : ℕ} {L : ℕ → Type 1} [∀ n, RankLat (L n)]
    {raw ctr : ∀ n, QDegree w.axis (L n)} {fee : ℕ → QCol w.axis → ℝ}
    {e : ℕ → (qPaint w.axis β).Euler}
variable (h : R.Good a β)
    (hs : ∀ n, (R.P n).Static β w k (raw n) (ctr n) (fee n) (e n))
include h hs

private lemma vanishing :
    Tendsto e wFilter (𝓝 0) ∧
      ∀ {W : ℕ → (qPaint w.axis β).Swatch} {X}, (∀ n, 0 ≤ W n) →
        Tendsto W wFilter (𝓝 X) →
        Tendsto (fun n => (((ctr n).real β).view (W n)).energy) wFilter (𝓝 0) := by
  refine (MatrixDegree.tendsto_zero_of_peg
    (fun n => (hs n).shifted) ?_ ?_).imp id (fun ht _ _ hw hW => ht hw hW.norm.isBoundedUnder_le)
  · rintro ⟨⟨⟩,r,u⟩
    have hb := ((h.wordVar w r).const_mul (k : ℝ)).div_const 2
    rw [mul_zero, zero_div] at hb
    exact squeeze_zero
      (fun n => ((hs n).shifted.finite ((qPaint w.axis β).peg_nonneg _)).energy_nonneg)
      (fun n => by rw [QDegree.view_real_peg]; exact (hs n).upper r)
      hb
  · rintro ⟨⟨⟩,r,u⟩ ⟨⟨⟩,s,v⟩ z hz
    exact ((h.wordCalib w k r s).eventually
      (le_mem_nhds (neg_lt_zero.mpr hz))).mono fun n hn => hn.trans ((hs n).lower ..)

private lemma light {v : ℕ → QCol w.axis} {x} (hv : Tendsto v wFilter (𝓝 x)) :
    Tendsto (fun n => fee n (v n)) wFilter (𝓝 0) ∧
    Tendsto (fun n => ((ctr n).probe (v n)).energy) wFilter (𝓝 0) ∧
    ∀ n, ((ctr n).probe (v n)).Finite := by
  have ht : Tendsto (fun n => qTest β (v n)) wFilter (𝓝 (qTest β x)) :=
    ((continuous_qTest β).tendsto x).comp hv
  simp_rw [← (hs _).diag, ← QDegree.view_real_qTest β]
  exact ⟨Paints.Biform.tendsto (h.vanishing hs).1 ht ht,
    (h.vanishing hs).2 (fun _ => qTest_nonneg β _) ht,
    fun n => (hs n).shifted.finite (qTest_nonneg β _)⟩

private lemma vanishing_const {W} (hw : 0 ≤ W) :
    Tendsto (fun n => (((ctr n).real β).view W).energy) wFilter (𝓝 0) :=
  (h.vanishing hs).2 (fun _ => hw) tendsto_const_nhds

private lemma ctr_fit :
    MatrixDegree.Fit wFilter (fun n => (ctr n).real β) 0 where
  ei := ⟨e, (h.vanishing hs).1, .of_forall fun n => (hs n).shifted⟩
  bdd := ⟨1, (qPaint w.axis β).pd_one,
    (h.vanishing_const hs (qPaint w.axis β).one_nonneg).isBoundedUnder_le⟩

private lemma safe {W} (hw : 0 ≤ W) :
    Degree.Safe wFilter (fun n => ((raw n).real β).view W) := by
  obtain ⟨B,hB⟩ := h.wordFourth w (wash W)
  refine (Degree.Safe.of_energy_zero
    (.of_forall fun n => (hs n).shifted.finite hw) (h.vanishing_const hs hw)).of_fourth
      (fun n j => k * (R.P n).wordWt w j)
      (fun n j => ⟪wash W,(R.P n).wordShift w j⟫)
      (C := k * B)
      (.of_forall fun n j => mul_nonneg (Nat.cast_nonneg k) ((R.P n).wordWt_nonneg w j)) ?_
      (.of_forall fun n _ hz => (hs n).tail hw hz.le)
  exact .of_forall fun n => by
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hB n) (Nat.cast_nonneg k)

private lemma bounded_energy {W} (hw : 0 ≤ W) :
    (wFilter : Filter ℕ).IsBoundedUnder (· ≤ ·)
      (fun n => (((raw n).real β).view W).energy) := by
  obtain ⟨B,hB⟩ := (h.safe hs hw).exists_bound (.of_forall fun n => (hs n).size.le)
  exact ⟨B, hB.mono fun _ hn => hn.energy_le⟩

private lemma bounded_euler :
    (wFilter : Filter ℕ).IsBoundedUnder (· ≤ ·)
      (fun n => ‖((R.P n).euler w k).asEuler β‖) := by
  refine (MatrixDegree.bounded_of_peg
    (fun n => (hs n).original)
    (fun _ => h.bounded_energy hs ((qPaint w.axis β).peg_nonneg _)) ?_).1
  rintro ⟨⟨⟩,r,u⟩ ⟨⟨⟩,s,v⟩
  rw [funext fun n => Biform.asEuler_peg β r s u v ((R.P n).euler w k)]
  exact h.euler_ge w k r s

private lemma raw_fit :
    ∃ f, MatrixDegree.Fit wFilter (fun n => (raw n).real β) f := by
  let u := wFilter.map fun n => ((R.P n).euler w k).asEuler β
  obtain ⟨B,hB⟩ := h.bounded_euler hs
  rw [eventually_map] at hB
  obtain ⟨f,-,hf⟩ := (isCompact_closedBall 0 B).ultrafilter_le_nhds' u
    (hB.mono fun _ hn => mem_closedBall_zero_iff.mpr hn)
  exact ⟨f, ⟨_,hf,.of_forall fun n => (hs n).original⟩,
    1,(qPaint w.axis β).pd_one,h.bounded_energy hs (qPaint w.axis β).one_nonneg⟩
end

variable [DraftAPI] [GradeTheory] (h : R.Good a β) (g : R.Grades) (hg : g.Good)
include h hg

private lemma static (n) (w : Word (R.P n).Y (Fin 2)) (t : Sheet w.obj) :
    ∃ e, (R.P n).Static β w (Nat.card t.idx)
      (((g.raw n).col w).d t) (((g.ctr n).col w).d t) ((R.P n).lightFee β w t) e :=
  (h.stage n).static (hg.raw n) (hg.ctr n) w t

private lemma air {B : Stage} [B.Tensor] {Y : B.Obj}
    (w : AirWord (fun n => (R.P n).Y) Y (Fin 2)) (p : Page w.hiObj w.loObj) :
    ∃ e : ℕ → (qPaint w.axis β).Euler, ∀ n, (R.P n).Static β w (Nat.card p.idx)
      (((g.raw n).col (w.hi n)).d (p.hi n)) (((g.ctr n).col (w.hi n)).d (p.hi n))
      ((R.P n).lightFee β (w.hi n) (p.hi n)) (e n) :=
  Classical.skolem.mp fun n => h.static g hg n (w.hi n) (p.hi n)

private lemma finish : g.Ready β where
  raw_fit w p :=
    let ⟨_,hs⟩ := h.air g hg w p
    h.raw_fit hs
  ctr_fit w p :=
    let ⟨_,hs⟩ := h.air g hg w p
    h.ctr_fit hs
  raw_safe w p _ hx :=
    let ⟨_,hs⟩ := h.air g hg w p
    h.safe hs hx
  ctr_energy w p _ hx :=
    let ⟨_,hs⟩ := h.air g hg w p
    h.vanishing_const hs hx
  light w p _ _ hv :=
    let ⟨_,hs⟩ := h.air g hg w p
    h.light hs hv
  raw_ei n w t :=
    let ⟨_,hs⟩ := h.static g hg n w t
    hs.original
  euler_bounded w k := by
    choose e hs using fun n =>
      h.static g hg n (w.word _) (.copies _ (Fin k))
    rw [← Nat.card_fin k]
    exact h.bounded_euler (w := w) (k := Nat.card (Fin k)) hs

end RawW.Good

public theorem readyAPI [GradeTheory] [DraftAPI] : ReadyAPI where
  ready h g hg := h.finish g hg

end OAI.NumberTheory.BSD.C11
