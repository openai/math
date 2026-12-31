module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Pad
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative.Read
import OAI.NumberTheory.Langlands.BLine.PSH

/-!
# Relative stages on positive perturbations of the chamber

Here are the schedule and license for a Stage on an actual chamber.
Any disk direction at each present vertex is permitted. We check the generic
ramp hypotheses for a family returning to its frozen values in the
sense of `Beta.Chamber.Returns`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Relative

open BLine Filter Set Topology
open Beta (C Params Chamber)

variable {p : ℕ} [Fact p.Prime] {a : Params p} (D : Chamber a)

/-- Chamber perturbations with positive lift, domains and readout directions. -/
structure Schedule where
  δ : ℕ → ℝ
  small (n) : δ n ∈ Ioc 0 a.margin
  tendsto : Tendsto δ atTop (𝓝 0)
  U : ℕ → Set (BLine (C p))
  isOpen (n) : IsOpen (U n)
  lower (n) : D.box.trunk ⊆ U n
  upper (n) : U n ⊆ D.pad (δ n)
  disk : ℕ → ↥D.box.bd → Disk (C p)
  direction (n v) : (disk n v).g = v.val

namespace Schedule

variable {D} (P : Schedule D)
variable {A : Ac.{0}} [Tensor A] [Rows A] {S : LMS A}
  (T : ℕ → Theater (C p) S)

@[expose] def stage : Stage (C p) S where
  b := D.box
  x := a.center
  H
    | none => a.centerHeight
    | some v => extend D.H v
  T := T
  disk := P.disk

theorem good [IsAlgClosed (C p)] (u : ∀ n, (T n).U = P.U n)
    (v : ∀ n, (T n).Valid) (e : ∀ n c, (T n).study.Expandable c)
    (a₀ : ∀ n, (T n).Pass) (r : ∀ n, (T n).Rich) :
    (P.stage T).Good where
  sep := D.sep
  inside := D.center_mem
  height
    | none => a.center_pos.le
    | some q => D.bd_nonneg _ q.property
  harmonic := by
    have i := D.box.trunk_subset D.center_mem
    calc
      _ = D.box.avg (extend D.H) (pt a.center) := by
            apply D.box.avg_congr
            intro y hy
            unfold Stage.extendVertex
            change y ∈ (P.stage T).b.bd at hy
            rw [dite_eq_left hy]
            rfl
      _ = D.H a.center :=
        (D.harm.extend_eq_sum i).symm.trans (D.harm _ i).extend_pt
      _ = _ := D.center_H
  valid := v
  sub n := show D.box.trunk ⊆ (T n).U from u n ▸ P.lower n
  expandable n c _ _ := e n c
  vertex := P.direction
  pass := a₀
  film := r

theorem height [IsAlgClosed (C p)] (u : ∀ n, (T n).U = P.U n) :
    Height (P.stage T) (fun _ => D.H) where
  center _ := D.center_H
  bd _ v := (D.harm v (D.box.bd_subset v.property)).tendsto
  harm n := by
    intro x hx
    have m : x ∈ D.pad (P.δ n) := P.upper n (u n ▸ hx)
    rw [Beta.Chamber.pad, ite_eq_right (P.small n).1.ne'] at m
    exact m.1

@[expose] def width (n : ℕ) := D.lift (P.δ n)

lemma width_pos [IsAlgClosed (C p)] (n) {z} (hz : pt z ∈ P.U n) : 0 < P.width n z :=
  D.pad_pos (P.upper n hz)

lemma center_mem (n) : pt a.center ∈ P.U n :=
  P.lower n D.center_mem

lemma width_center :
    Tendsto (fun n => P.width n a.center) atTop (𝓝 a.centerHeight) := by
  simpa only [add_zero, ← D.center_H] using!
    (tendsto_const_nhds (x := D.H a.center)).add P.tendsto

lemma tendsto_vertex (v : (P.stage T).Vertex) :
    Tendsto Prod.snd ((P.stage T).readout v) v.val.cn := by
  intro s hs
  exact ((P.stage T).eventually_readout).mpr (.of_forall fun _ =>
    mem_of_superset hs fun _ h _ => h)

lemma width_vertex [IsAlgClosed (C p)] (v : (P.stage T).Vertex) :
    Tendsto (fun i => P.width i.1 i.2) ((P.stage T).readout v) (𝓝 (extend D.H v)) := by
  have k : Tendsto Prod.fst ((P.stage T).readout v) atTop :=
    fun _ hs => ((P.stage T).eventually_readout).mpr
      (mem_of_superset hs fun _ h => by simp only [mem_ofPred]; exact .of_forall fun _ _ => h)
  simpa only [add_zero] using!
    ((D.harm _ (D.box.bd_subset v.property)).tendsto.comp (P.tendsto_vertex T v)).add
      (P.tendsto.comp k)

section Returns

variable [IsAlgClosed (C p)] {X : Type*} [TopologicalSpace X]
  {y : C p → ℝ → X} {r : ℤ → ℝ → X}
  (h : D.Returns y r) (c : ∀ k, a.Allowed k → ContinuousOn (r k) (Ici 0))
include h c

lemma center : Tendsto (fun n => y a.center (P.width n a.center))
    atTop (𝓝 (D.frozen r none)) := by
  have l := (tendsto_nhdsWithin_iff (s := Ici 0)).mpr ⟨P.width_center,
    (.of_forall fun n => (P.width_pos n (P.center_mem n)).le)⟩
  exact ((c _ (.inl rfl) _ a.center_pos.le).tendsto.comp l).congr
    (fun n => (h.center _ (P.width_pos n (P.center_mem n)).le).symm)

lemma vertex (v : (P.stage T).Vertex)
    (g : (P.stage T).Good) (u : ∀ n, (T n).U = P.U n) :
    Tendsto (fun i => y i.2 (P.width i.1 i.2)) ((P.stage T).readout v)
      (𝓝 (D.frozen r (some v))) := by
  have mv : ∀ᶠ i in (P.stage T).readout v, pt i.2 ∈ P.U i.1 :=
    (g.on v).mono fun i hi => u _ ▸ hi
  have l := (tendsto_nhdsWithin_iff (s := Ici 0)).mpr ⟨P.width_vertex T v,
    (mv.mono fun _ hi => (P.width_pos _ hi).le)⟩
  apply ((c _ (D.k_allowed v.property) _
    (D.bd_nonneg _ v.property)).tendsto.comp l).congr'
  filter_upwards [mv,
    (P.tendsto_vertex T v).eventually (D.near_cn v.property)] with i hi nh
  exact (h.near_lift (P.small _).2 (P.upper _ hi) v.property nh).symm

end Returns

/-- Any returning ramp yields the passive factor, given the mass bound. -/
theorem track [IsAlgClosed (C p)] {B : Row A} {m : ℝ}
    {y : C p → ℝ → S B} {r : ℤ → ℝ → S B}
    (g : (P.stage T).Good)
    (u : ∀ n, (T n).U = P.U n)
    (h : D.Returns y r)
    (c : ∀ k, a.Allowed k → ContinuousOn (r k) (Ici 0))
    (b : ∀ z t, 0 ≤ t → y z t ∈ Icc 0 (shift 0 t))
    (mark : ∀ n, Jensen.MarkOn S (T n).U ((T n).gens (T n).U)
      (fun z => y z (P.width n z)))
    (mass : ∀ q, B.dim * (displacement 0 (D.frozen r q)).real (Ioi 0) ≤ m) :
    Track (P.stage T) (D.frozen r) (P.stage T).H m 0 := by
  refine Track.passive (u := fun i => y i.2 (P.width i.1 i.2)) g ?_ ?_ ?_
    (fun n => (mark n).signed _)
    (.of_tendsto tendsto_const_nhds (P.center h c))
    (fun v => .of_tendsto (P.vertex T h c v g u) tendsto_const_nhds)
  · rintro (_ | v)
    · exact (h.center _ a.center_pos.le).symm.le.trans (b _ _ a.center_pos.le).2
    · obtain ⟨z, hz⟩ := (D.near_cn v.property).exists
      have j := D.bd_nonneg _ v.property
      have k := le_add_of_nonneg_right (a := extend D.H v.val)
        (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) a.margin_pos.le)
      exact (h.near v.property hz _ ⟨j, k⟩).symm.le.trans (b z _ j).2
  · intro q
    rw [sub_self]
    exact mass _
  · intro n
    refine ⟨(mark n).reg, fun v hv => ⟨extend (P.width n) v + 1, ?_⟩⟩
    have w : v ∈ P.U n := u n ▸ hv
    have hw : HarmAt v (P.width n) := D.harm_pad _ _ (P.upper n w)
    filter_upwards [(tendsto_pt_cn v).eventually ((P.isOpen n).eventually_mem w),
      hw.tendsto.eventually (gt_mem_nhds (lt_add_one _))] with z hz k
    have t := P.width_pos n hz
    obtain ⟨l, r⟩ := b z _ t.le
    refine ⟨le_trans ?_ l, r.trans (shift_mono_right _ k.le)⟩
    simpa using shift_mono_right (0 : S B) (neg_nonpos.mpr (t.trans k).le)

end Schedule

section Horizontal

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]

/-- At any box vertex we can pick a horizontal readout disk (for any finite list of
harmonic heights/parameters): inside the box, on which the harmonic data eventually
take exactly their vertex values. We can also stay in generic directions (additional
finite poles). Intended use: at inner vertices in the terminal constancy hypotheses. -/
theorem horizontal (b : Box K) {x} (hx : x ∈ b.bd) {ι : Type} [Fintype ι]
    (f : ι → K → ℝ) (hf : ∀ i, HarmAt x (f i)) (t : Finset K) :
    ∃ e : Disk K, e.g = x ∧ e.opened ⊆ b.set ∧
      (∀ a ∈ t, ∀ y ∈ e.opened, y a = x a) ∧
      ∀ i, ∀ᶠ z in x.cn, pt z ∈ e.opened → f i z = extend (f i) x := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d : Disk K, d.g = x := by
    rcases b.mem_bd.mp hx with h | ⟨_, _, h⟩
    · exact ⟨_, h.symm⟩
    · exact ⟨_, h⟩
  choose s m c pos germ using hf
  let poles := insert b.outer.c
    ((b.holes.image Disk.c) ∪ (t ∪ Finset.univ.biUnion s))
  obtain ⟨a, r, l⟩ := d.free_center poles
  let e := { d with c := a }
  have eq {y} (hy : y ∈ e.opened) (p) (hp : p ∈ poles) : y p = d.g p := by
    rw [← l p hp]
    apply eval_of_lt_dist
    rw [l p hp]
    exact lt_of_lt_of_le (show y a < d.r from hy) (le_max_right _ _)
  refine ⟨e, gauss_congr r.le, ?_, fun p hp y hy => eq hy _ (by simp [poles, hp]), ?_⟩
  · intro y hy
    have g := b.bd_subset hx
    refine ⟨(eq hy _ (Finset.mem_insert_self ..)).trans_le g.1, fun k hk => ?_⟩
    have hm : k.c ∈ b.holes.image Disk.c := Finset.mem_image_of_mem _ hk
    exact (g.2 k hk).trans_eq (eq hy _ (by
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hm))).symm
  · intro i
    rw [(eventually_extend_repr (pos i) (germ i)).self_of_nhds]
    filter_upwards [germ i] with z hz
    intro h
    rw [hz]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [show dist z p = _ from eq h p (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩))))]

end Horizontal
end Relative
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
