module
public import OAI.NumberTheory.BSD.C08.Split.Measure
public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal
public import OAI.NumberTheory.BSD.C06.Split.Defs
import OAI.NumberTheory.BSD.C08.Split.Lift
import OAI.NumberTheory.BSD.C08.Split.JointTriangle
import OAI.NumberTheory.BSD.C06.Split.Slot
import OAI.NumberTheory.BSD.C08.Slot.TransferOps
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore
import OAI.NumberTheory.BSD.Cat.NVol

/-!
# The seven-point condition

Suppose the outcomes of our finite projective measurements on pairs
realize the colors of a cocycle in the limit, with the displayed
values a δ-approximation. Then eventually we have Good7.

Indeed, append a root vertex and jointly read the spokes (edges
from the root). This determines all the others, with values of
the required form. Thus in the limit on seven vertices, the joint
assignments with this property cover.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C08.Split
open ShaFiniteness Stage HeckeWeil.AR

variable {K : Type} [Group K] [MetricSpace K] {L : ℕ}
variable {C : Stage} [C.Full] [C.Tensor]
variable {T A : C.Obj}

/-- The cut tested in Good7. -/
private def sevenCut (U : Fin L → (T ⊗ₒ T).Cut) (val : Fin L → K) (δ : ℝ)
    (s : Fin 7 → Slot T A) (hs : Slot.Joint s) : A.Cut :=
  ⨆ y, ⨆ (_ : Compatible val δ y), ⨅ e : E7,
    (hs.pair e.1.1 e.1.2 e.2).cut (U (y e))

private abbrev canonical (U : Fin L → (T ⊗ₒ T).Cut) (val : Fin L → K) (δ : ℝ)
    [C.TensorVol] : (Obj.tensor fun _ : Fin 7 => T).Cut :=
  sevenCut U val δ (Slot.single _) (Slot.joint_single _)

section
variable [C.TensorVol] [C.TensorFlat]

private theorem good_canonical (hT : T.vol = 1)
    (M : Measurement (T ⊗ₒ T) L K) {δ α : ℝ}
    (h : 1 - α ≤ len (canonical (fun j => (M.p j).range) M.val δ)) :
    Good7 M δ α := by
  intro A hA s hs
  let p := Slot.join s hs
  let σ := Slot.joint_single (fun _ : Fin 7 => T)
  have hp : p.aux.vol = 1 := by simpa [hA,hT] using p.vol.symm
  have he (i j) (hij : i ≠ j) : p.comp (σ.pair i j hij) = hs.pair i j hij := by
    apply Slot.ext_lr <;> simp [p]
  refine h.trans_eq ?_
  rw [← mul_one (len _), ← hp, ← p.len_cut]
  simp only [canonical, sevenCut, Slot.cut_iSup, Slot.cut_iInf, ← Slot.comp_cut, he]

variable [MeasurableSpace K] [StandardBorelSpace K] [MeasurableMul₂ K] [MeasurableInv K]

omit [C.TensorFlat] [MetricSpace K] in
/-- After appending a root, all directed edges are represented
simultaneously as ratios. -/
private theorem ratio
    (z : Label (T ⊗ₒ T).Cut K) (hz : z.IsCocycle)
    (s : Fin 7 → Slot T A) (hs : Slot.Joint s) :
    ∃ w : Label (T ⊗ₒ A).Cut (Fin 7 → K), ∀ i j (h : i ≠ j),
      w.Has (((Slot.right T A).comp (hs.pair i j h)).label z)
        (fun u => (u i)⁻¹ * u j) := by
  let t (i) := (Slot.id T).tens (s i)
  let u (i) := (t i).label z
  have ht (i j) (h : i ≠ j) :
      Label.MulRel (u i) (((Slot.right T A).comp (hs.pair i j h)).label z) (u j) := by
    let p := ((Slot.id T).tens (hs.pair i j h)).comp (.iso (T.assoc T T))
    have h₁ : p.comp (Slot.edge12 ..) = t i := by
      apply Slot.ext_lr <;> simp [p,t]
    have h₂ : p.comp (Slot.edge23 ..) = (Slot.right T A).comp (hs.pair i j h) := by
      apply Slot.ext_lr <;> simp [p]
    have h₃ : p.comp (Slot.edge13 ..) = t j := by
      apply Slot.ext_lr <;> simp [p,t]
    simpa only [h₁,h₂,h₃] using hz.triangle.in_slot p
  have hc : Label.Compatible u := by
    intro i j
    rcases eq_or_ne i j with rfl | ne
    · exact Label.comm_self _
    · exact (ht i j ne).comm_left
  refine ⟨Label.joint u, fun i j hij => ?_⟩
  rw [(ht i j hij).right_eq]
  exact ((hc.has i).pair (hc.has j)).map (measurable_fst.inv.mul measurable_snd)

private theorem seven_full (hT : 0 < T.vol) (hA : 0 < A.vol)
    (z : Label (T ⊗ₒ T).Cut K) (hz : z.IsCocycle)
    (s : Fin 7 → Slot T A) (hs : Slot.Joint s)
    {f : K → Fin L} {val : Fin L → K} {δ : ℝ}
    (hf : Measurable f) (hval : ∀ x, dist (val (f x)) x ≤ δ)
    {U : Fin L → (T ⊗ₒ T).Cut} (hU : ∀ j, z.ev (f ⁻¹' {j}) ≤ U j) :
    sevenCut U val δ s hs = ⊤ := by
  obtain ⟨w,hw⟩ := ratio z hz s hs
  let b (u : Fin 7 → K) (e : E7) := f ((u e.1.1)⁻¹ * u e.1.2)
  let r := Slot.right T A
  apply r.cut_injective (by rw [TensorVol.vol_tens]; exact mul_pos hT hA)
  rw [r.cut_top]
  apply top_unique
  have cov : Set.univ = ⋃ y : Set.range b, b ⁻¹' {y.val} := by
    exact (Set.eq_univ_of_forall fun u => Set.mem_iUnion.mpr ⟨⟨b u, u,rfl⟩,rfl⟩).symm
  rw [← w.ev_univ, cov, w.ev_iUnion]
  simp only [sevenCut, Slot.cut_iSup, Slot.cut_iInf, ← Slot.comp_cut]
  apply iSup_le
  rintro ⟨y, u,rfl⟩
  have hy : Compatible val δ (b u) := ⟨u, fun _ => hval _⟩
  refine le_iSup₂_of_le (b u) hy (le_iInf fun e => ?_)
  let p := r.comp (hs.pair e.1.1 e.1.2 e.2)
  refine le_trans ?_ (p.cut_mono (hU (b u e)))
  rw [← Slot.ev_label, (hw _ _ _).ev (hf (measurableSet_singleton _))]
  exact w.ev_mono fun u' h => congrFun (h : b u' = b u) e

end

end OAI.NumberTheory.BSD.C08.Split

namespace OAI.NumberTheory.BSD.C08.Split
open ShaFiniteness Stage HeckeWeil.AR Filter
open scoped Topology

variable {K : Type} [Group K] [MetricSpace K]
variable {I : Type} {C D : Stage}
variable [C.Full] [C.Tensor] [C.TensorVol]
variable [D.Full] [D.Tensor] [D.TensorVol]
variable {P : Transport (fun _ : I => C) D} [P.Exact] [P.Monoidal]
variable {T : I → C.Obj} {t : D.Obj} {L : ℕ}

private theorem transfer_canonical (l : P.Link T t)
    (W : ∀ i, Fin L → (T i ⊗ₒ T i).Cut) (val : Fin L → K) (δ : ℝ) :
    (Transport.Link.tensor (fun _ : Fin 7 => l)).relCut
      (fun i => canonical (W i) val δ)
      (canonical (fun j => (l.tens l).cut (fun i => W i j)) val δ) := by
  unfold canonical sevenCut
  apply Transport.Link.rel_iSup; intro y
  apply Transport.Link.rel_iSup; intro _
  apply Transport.Link.rel_iInf; intro e
  refine Transport.Link.relSlot.cut ?_ ((l.tens l).rel_cut _)
  exact (Transport.Link.relSlot_single (fun _ : Fin 7 => l) e.1.1).pair
    (Transport.Link.relSlot_single (fun _ : Fin 7 => l) e.1.2) _ _

variable [C.TensorFlat] [D.TensorFlat]
variable [MeasurableSpace K] [StandardBorelSpace K] [MeasurableMul₂ K] [MeasurableInv K]

public theorem eventually_good7 {u : Ultrafilter I} (h : P.Limit u) (l : P.Link T t)
    (hT : ∀ i, (T i).vol = 1)
    (M : ∀ i, Measurement (T i ⊗ₒ T i) L K) (z : Label (t ⊗ₒ t).Cut K) (hz : z.IsCocycle)
    {f : K → Fin L} {val : Fin L → K} {δ α : ℝ}
    (hf : Measurable f) (hval : ∀ x, dist (val (f x)) x ≤ δ)
    (hv : ∀ i, (M i).val = val)
    (hU : ∀ j, z.ev (f ⁻¹' {j}) ≤ (l.tens l).cut (fun i => ((M i).p j).range))
    (hα : 0 < α) :
    ∀ᶠ i in (u : Filter I), Good7 (M i) δ α := by
  have ht := limit_vol h l hT
  have ha : (Obj.tensor (fun _ : Fin 7 => t)).vol = 1 := by simp [ht]
  let W := fun i j => ((M i).p j).range
  have he : canonical (fun j => (l.tens l).cut (fun i => W i j)) val δ = ⊤ :=
    seven_full (by rw [ht]; exact one_pos) (by rw [ha]; exact one_pos)
      z hz _ (Slot.joint_single _) hf hval hU
  have hlim := h.tendsto_len_one (transfer_canonical l W val δ)
  rw [he, Obj.len_top, ha] at hlim
  filter_upwards [hlim.eventually (le_mem_nhds (sub_lt_self 1 hα))] with i hi
  apply good_canonical (hT i)
  rw [hv]
  exact hi

end OAI.NumberTheory.BSD.C08.Split
