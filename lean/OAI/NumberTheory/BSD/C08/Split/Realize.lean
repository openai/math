module
public import OAI.NumberTheory.BSD.C08.Split.Represented
public import OAI.NumberTheory.BSD.C08.Split.SyncGap
public import OAI.NumberTheory.BSD.C04.RLim.Basic
import OAI.NumberTheory.BSD.C08.Split.Lift
import OAI.NumberTheory.BSD.C08.Split.JointTriangle
import OAI.NumberTheory.BSD.C08.Slot.TransferLabel
import OAI.NumberTheory.BSD.C08.Slot.TransferOps
import OAI.NumberTheory.BSD.C06.Split.Slot
import OAI.NumberTheory.BSD.C06.Split.TransportLabel
import OAI.NumberTheory.BSD.Prob.Label.UltraMass
import OAI.NumberTheory.BSD.Cat.NVol

/-!
# Realizing the cocycle

Once represented by commuting edge tests, we can represent by
genuine cocycles using synchronization. We show defect tends
to zero (test on nearly-worst-case triangles); and use commuting
comparison of the corrected cocycle with the original test.
Weak convergence of laws is used in both steps.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C08.Split
open ShaFiniteness Stage Filter MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [MetricSpace K] [MeasurableSpace K] [BorelSpace K]
variable [CompactSpace K] [IsTopologicalGroup K]

private abbrev defect (t : (K × K) × K) : ℝ := dist (t.1.1 * t.1.2) t.2

section
variable {L : Type*} [HeckeWeil.AR.RankLat L] {x y z : Label L K}

private theorem exact_defect (h : Label.MulRel x y z) :
    ∫ t, defect t ∂(x.triple y z).law = 0 := by
  have h₁ := h.comm.has_triple₁ h.comm_left h.comm_right
  have h₂ := h.comm.has_triple₂ h.comm_left h.comm_right
  have h₃ := h.comm.has_triple₃ h.comm_left h.comm_right
  rw [← integral_zero _ _ (μ := (x.triple y z).law)]
  apply integral_congr_ae
  rw [Label.ae_law]
  exact ((h₁.mul h₂ h).ae_eq h₃).mono fun _ he => dist_eq_zero.mpr he

omit [Group K] [IsTopologicalGroup K] in
private theorem equal_of_integral (hc : x.Comm y)
    (h : ∫ t, dist t.1 t.2 ∂(x.pair y).law ≤ 0) :
    x = y := by
  have hi : Integrable (fun t => dist t.1 t.2) (x.pair y).law :=
    (continuous_fst.dist continuous_snd).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => dist_nonneg) hi).mp
    (h.antisymm (integral_nonneg fun _ => dist_nonneg))
  rw [Label.ae_law] at he
  exact hc.has_fst.eq_of_ae hc.has_snd (he.mono fun _ ht => dist_eq_zero.mp ht)

end

variable {D : Stage} [D.Full]

private theorem cut_nontrivial {A : D.Obj} (hA : A.vol = 1) : Nontrivial A.Cut :=
  ⟨⊤, ⊥, fun h => one_ne_zero <| by rw [← hA, ← Obj.len_top, h, HeckeWeil.AR.len_bot]⟩

variable [D.Tensor] [D.TensorVol]

section
variable {V W : D.Obj}
private abbrev Slots (V W A : D.Obj) := TestSlots V W A (Fin 3) (Fin 3)

private theorem exists_slots (hV : V.vol = 1) (hW : W.vol = 1) :
    ∃ (A : D.Obj) (_ : Slots V W A), A.vol = 1 :=
  have h := (Slot.joint_single (fun _ : Fin 3 => V)).sum_tens
    (Slot.joint_single (fun _ : Fin 3 => W))
  ⟨_, ⟨_, _, h⟩, by simp [hV, hW]⟩

variable (R : Label ((V ⊗ₒ V) ⊗ₒ W).Cut K)

private abbrev error {A : D.Obj} (s : Slots V W A) :=
  ∫ t, defect t ∂(s.triangle R).law

omit [BorelSpace K] [IsTopologicalGroup K] in
private theorem worst (hV : V.vol = 1) (hW : W.vol = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : D.Obj) (s : Slots V W A), A.vol = 1 ∧ DefectLE R (error R s + ε) := by
  let E : Set ℝ := {r | ∃ (A : D.Obj) (s : Slots V W A), A.vol = 1 ∧ r = error R s}
  have hn : E.Nonempty := by
    obtain ⟨A, s, hA⟩ := exists_slots hV hW
    exact ⟨_, A, s, hA, rfl⟩
  have hb : BddAbove E := by
    let d := Metric.diam (Set.univ : Set K)
    use d
    rintro _ ⟨A, s, hA, rfl⟩
    have := cut_nontrivial hA
    calc
      _ ≤ ∫ _t, d ∂(s.triangle R).law :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => dist_nonneg) (integrable_const d)
          (Eventually.of_forall fun _ => Metric.dist_le_diam_of_mem isCompact_univ.isBounded
            (Set.mem_univ _) (Set.mem_univ _))
      _ = d := by simp
  obtain ⟨_, ⟨A, s, hA, rfl⟩, h⟩ := exists_lt_of_lt_csSup hn (sub_lt_self _ hε)
  exact ⟨A, s, hA, fun A' hA' s' =>
    (le_csSup hb ⟨A', s', hA', rfl⟩).trans (sub_le_iff_le_add.mp h.le)⟩

end

variable {I : Type} {u : Ultrafilter I}
variable {D' : Stage} [D'.Full]
variable {Q : Transport (fun _ : I => D) D'} [Q.Exact]

omit [D.Tensor] [D.TensorVol] in
private theorem tendsto_expectation (hQ : Q.Ultra u)
    {T : Type} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    {A : I → D.Obj} {a : D'.Obj} {l : Q.Link A a} (ha : a.vol = 1)
    {X : ∀ i, Label (A i).Cut T} {x : Label a.Cut T} (h : l.relLabel X x)
    {f : T → ℝ} (hf : Continuous f) :
    Tendsto (fun i => ∫ t, f t ∂(X i).law) u (𝓝 (∫ t, f t ∂x.law)) :=
  have := cut_nontrivial ha
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (h.relUltra.tendsto_law (l.cutLimit hQ.toLimit))
    (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)

variable [D'.Tensor] [D'.TensorVol] [Q.Monoidal]

section

variable (hQ : Q.Ultra u)
variable {V W : I → D.Obj} {v w : D'.Obj} {m : Q.Link V v} {n : Q.Link W w}
variable {R : ∀ i, Label ((V i ⊗ₒ V i) ⊗ₒ W i).Cut K} {z : Label (v ⊗ₒ v).Cut K}
variable (hV : ∀ i, (V i).vol = 1) (hW : ∀ i, (W i).vol = 1)
variable (hz : z.IsCocycle) (hR : ∀ i, IsEdgeTest (R i))
variable (hr : ((m.tens m).tens n).relLabel R ((Slot.left _ w).label z))
include hQ hV hW hz hR hr

private theorem tends_error {A : I → D.Obj} (hA : ∀ i, (A i).vol = 1)
    (s : ∀ i, Slots (V i) (W i) (A i)) :
    Tendsto (fun i => error (R i) (s i)) u (𝓝 0) := by
  obtain ⟨a, l, ha⟩ := get_link hQ hA
  have hv := limit_vol hQ.toLimit m hV
  have hw := limit_vol hQ.toLimit n hW
  choose p hp using fun j => hQ.exists_relSlot m l (fun i => (s i).v j)
    (by rw [hv]; exact one_pos)
  have hj := hQ.relSlot_joint hp (fun i => (s i).joint_v)
  have hread (i j k : Fin 3) (hij : i ≠ j) :
      l.relLabel (fun t => (s t).read (R t) i j k hij) ((hj.pair i j hij).label z) := by
    obtain ⟨e, he⟩ := hQ.exists_relSlot ((m.tens m).tens n) l
      (fun t => (s t).edge i j k hij) (by simp [hv, hw])
    have eq : e.comp (.left _ _) = hj.pair i j hij :=
      (he.comp ((m.tens m).relSlot_left n)).congr_eq
        ((hp i).pair (hp j) _ _) (fun t => (s t).edge_comp_left ..)
    rw [← eq, Slot.comp_label]
    exact he.label hr
  have h₁ := hread 0 1 0 (by decide)
  have h₂ := hread 1 2 1 (by decide)
  have h₃ := hread 0 2 2 (by decide)
  have hc (t) := hR t (hA t) (s t)
  have hc₁₂ (t) := hc t 0 1 0 1 2 1 (by decide) (by decide) (by decide)
  have hl := (h₁.pair h₂ hc₁₂).pair h₃ fun t =>
    (hc₁₂ t).pair_comm (hc t _ _ _ _ _ _ _ _ (by decide)) (hc t _ _ _ _ _ _ _ _ (by decide))
  rw [← exact_defect (hz.joint p hj 0 1 2 (by decide) (by decide) (by decide))]
  exact tendsto_expectation hQ ha hl (f := defect) (by unfold defect; fun_prop)

variable [UFree u]

private theorem defect_bound :
    ∃ δ : I → ℝ, Tendsto δ u (𝓝 0) ∧ (∀ i, 0 < δ i) ∧ ∀ i, DefectLE (R i) (δ i ^ 2) := by
  obtain ⟨d, hd⟩ : ∃ d : I → ℕ, Tendsto d u atTop := UFree.exists_tendsto
  obtain ⟨r, _, hr0, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose A s hA h using fun i => worst (R i) (hV i) (hW i) (hr0 (d i))
  have hlim := (tends_error hQ hV hW hz hR hr hA s).add (ht.comp hd)
  have hlim' := hlim.sqrt
  rw [add_zero, Real.sqrt_zero] at hlim'
  have hpos (i) : 0 < error (R i) (s i) + r (d i) :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ => dist_nonneg) (hr0 _)
  exact ⟨fun i => √(error (R i) (s i) + r (d i)), hlim',
    fun i => Real.sqrt_pos.mpr (hpos i), fun i => by rw [Real.sq_sqrt (hpos i).le]; exact h i⟩

variable [D.TensorFlat] [HasTower D]
variable [_root_.OAI.NumberTheory.BSD.C08.Split.SyncGap]

private theorem correct (hK : IsUnitary K) : Represented Q z := by
  obtain ⟨δ, ht, hδ, hd⟩ := defect_bound hQ hV hW hz hR hr
  choose Y p q Z hY hcomp hZ hc hi using fun i =>
    SyncGap.synchronize hK (hV i) (hW i) (R i) (hR i) (δ i) (hδ i) (hd i)
  have hv := limit_vol hQ.toLimit m hV
  have hw := limit_vol hQ.toLimit n hW
  obtain ⟨y, l, hy⟩ := get_link hQ hY
  obtain ⟨b, hb⟩ := hQ.exists_relSlot m l p (by rw [hv]; exact one_pos)
  obtain ⟨e, he⟩ := hQ.exists_relSlot ((m.tens m).tens n) (l.tens l) q (by simp [hv, hw])
  refine ⟨Y, y, l, b, Z, by rw [hy]; exact one_pos, hZ, ?_⟩
  have heq : e.comp (.left _ _) = b.tens b :=
    (he.comp ((m.tens m).relSlot_left n)).congr_eq (hb.tens hb) hcomp
  have hright := he.label hr
  rw [← Slot.comp_label, heq] at hright
  obtain ⟨t, hleft⟩ := (l.tens l).exists_relLabel Z
  have him := tendsto_expectation hQ (by simp [hy]) (hleft.pair hright hc)
    (continuous_fst.dist continuous_snd)
  have heq' := equal_of_integral (hleft.comm hright hc)
    ((le_of_tendsto_of_tendsto' him (ht.const_mul 10000) hi).trans_eq (mul_zero _))
  rwa [← heq']

end

variable {x : D'.Obj} {z : Label (x ⊗ₒ x).Cut K}

omit [BorelSpace K] [CompactSpace K] [IsTopologicalGroup K] [D.TensorVol] in
public theorem represented_of_slot {v : D'.Obj} (p : Slot x v)
    (h : Represented Q ((p.tens p).label z)) :
    Represented Q z := by
  obtain ⟨Y, y, l, b, Z, hy, hZ, h⟩ := h
  exact ⟨Y, y, l, b.comp p, Z, hy, hZ, by rwa [Slot.tens_comp, Slot.comp_label]⟩

variable [UFree u] [D.TensorFlat] [HasTower D]
variable [_root_.OAI.NumberTheory.BSD.C08.Split.SyncGap]

public theorem realize (hQ : Q.Ultra u) (hK : IsUnitary K) (hz : z.IsCocycle)
    (h : TestRepresented Q z) :
    Represented Q z := by
  obtain ⟨V, W, v, w, m, n, p, R, hV, hW, hR, hr⟩ := h
  rw [Slot.comp_label] at hr
  exact represented_of_slot p (correct hQ hV hW (hz.slot p) hR hr hK)

end OAI.NumberTheory.BSD.C08.Split
