module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.CarrierLayer
public import OAI.NumberTheory.Langlands.CutLimit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MinObjective

/-!
# Penalized choice of invariant carriers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open _root_.Filter
open scoped Topology

/-- Least minimizer of a nonnegative continuous submodular cost on a
cut interval. -/
lemma Ivl.exists_least_minimizer {S : Space} (I : Ivl S)
    (f : Cut S → ℝ)
    (hn : ∀ x, I.Has x → 0 ≤ f x) (hc : ContinuousOn f (Set.Icc I.lo I.hi))
    (hs : ∀ x y, I.Has x → I.Has y → f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y) :
    ∃ x, I.Has x ∧ (∀ y, I.Has y → f x ≤ f y) ∧ ∀ y, I.Has y → f y ≤ f x → x ≤ y := by
  have mem (x : RankIcc I.le) : I.Has x.val := ⟨x.2,x.3⟩
  have hc' : Continuous (fun x : RankIcc I.le => f x.val) :=
    hc.comp_continuous (RankIcc.isometry_val I.le).continuous mem
  have h : MinObjective (fun x : RankIcc I.le => ENNReal.ofReal (f x.val)) := by
    refine ⟨(ENNReal.continuous_ofReal.comp hc').lowerSemicontinuous, ?_⟩
    intro x y
    rw [← ENNReal.ofReal_add (hn _ (mem (x ⊔ y))) (hn _ (mem (x ⊓ y))),
        ← ENNReal.ofReal_add (hn _ (mem x)) (hn _ (mem y))]
    exact ENNReal.ofReal_le_ofReal (hs _ _ (mem x) (mem y))
  obtain ⟨x,hx,hleast⟩ := h.exists_least
  change ENNReal.ofReal (f x.val) = ⨅ y : RankIcc I.le, ENNReal.ofReal (f y.val) at hx
  refine ⟨x.val,(mem x),fun y hy => (ENNReal.ofReal_le_ofReal_iff (hn _ hy)).mp ?_,?_⟩
  · rw [hx]
    exact iInf_le (fun y : RankIcc I.le => ENNReal.ofReal (f y.val)) ⟨y,hy.1,hy.2⟩
  · intro y hy hle
    let z : RankIcc I.le := ⟨y,hy.1,hy.2⟩
    change x ≤ z
    apply hleast
    exact le_antisymm ((ENNReal.ofReal_le_ofReal hle).trans_eq hx) (iInf_le _ z)

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]
variable {Q : Chart G ι} {W : Chart G ι → Cut S} {e : ℝ}

namespace CGrid

open Langlands

variable (g : A.CGrid e W Q.width)
include g

lemma core (hm : A.Mobile) :
    ∃ k, A.Inv Q k ∧
      (∀ y, A.Carrier e W Q y → k ≤ y) ∧
      ∀ ε : ℝ, 0 < ε → ∃ y, A.Carrier e W Q y ∧ y.gap k < ε := by
  let C := {y | A.Carrier e W Q y}
  have hn : C.Nonempty := ⟨_,g.hi rfl⟩
  obtain ⟨k,hk⟩ : ∃ k, IsGLB C k :=
    Ranked.exists_isLUB (α := (Cut S)ᵒᵈ) C hn ⟨(⊥ : Cut S),fun y _ => show (⊥ : Cut S) ≤ y from bot_le⟩
  have hmem : (A.obj Q).Has k :=
    ⟨hk.2 (fun _ hy => (Carrier.has hy).1), hk.1 (g.hi rfl)⟩
  refine ⟨k, ⟨hmem,?_⟩,hk.1,?_⟩
  · intro u a ha
    have hcar {y} (hy : y ∈ C) : a.rev.image (u • y) ∈ C :=
      g.image (Q:=u • Q) rfl rfl ha.rev (g.smul u rfl hy)
    have lower : u⁻¹ • a.image k ≤ k := by
      refine hk.2 fun y hy => ?_
      have h := Cut.image_mono_right (R:=a) (hk.1 (hcar hy))
      rw [ha.iso.image_rev_image (Carrier.has (g.smul u rfl hy))] at h
      simpa using Cut.smul_mono u⁻¹ h
    apply Ivl.eq_of_le_of_size_ge (I := A.obj (u • Q))
    · simpa using Cut.smul_mono u lower
    · rw [ha.iso.size_image hmem,← hm.smul_obj,Ivl.size_smul]
  · intro ε hε
    have : Nonempty C := hn.to_subtype
    have : IsCodirectedOrder C :=
      ⟨fun x y => ⟨⟨_,g.inf rfl x.property y.property⟩,show _ ≤ x.val from inf_le_left,show _ ≤ y.val from inf_le_right⟩⟩
    have ht := InfConvergenceClass.tendsto_coe_atBot_isGLB k C hk
    have ht' : Tendsto (fun y : C => y.val.gap k) atBot (𝓝 0) := by
      rw [← Cut.gap_eq_zero.mpr (le_refl k)]
      exact ht.cut_gap tendsto_const_nhds
    obtain ⟨y,hy⟩ := (ht'.eventually (gt_mem_nhds hε)).exists
    exact ⟨y,y.property,hy⟩

end CGrid

/-- A family of raw support costs. Carriers make these vanish
asymptotically; invariance of costs is required even before the limit. -/
structure CarrierCost (A : Slots G ι S) (e : ℝ) (W : Chart G ι → Cut S) (Q : Chart G ι)
    (c : ZIdx → Cut S → ℝ) : Prop where
  nonneg (i x) : (A.obj Q).Has x → 0 ≤ c i x
  cont (i) : ContinuousOn (c i) (Set.Icc (A.obj Q).lo (A.obj Q).hi)
  submod (i x y) : (A.obj Q).Has x → (A.obj Q).Has y →
    c i (x ⊔ y) + c i (x ⊓ y) ≤ c i x + c i y
  symm (i) (g : Sym) {a} : A.HIso Q (g • Q) a → ∀ x, (A.obj Q).Has x →
    c i (g⁻¹ • a.image x) = c i x
  lim (x) : A.Carrier e W Q x → Tendsto (c · x) thinU.f (𝓝 0)

namespace CarrierCost

variable (hm : A.Mobile) {c : ZIdx → Cut S → ℝ} (h : A.CarrierCost e W Q c)
include hm h

lemma exists_min (i) {k} (hk : A.Inv Q k) :
    ∃ x, A.Inv Q x ∧
      ∀ y, (A.obj Q).Has y → c i x + x.gap k ≤ c i y + y.gap k := by
  obtain ⟨x,hx,hmin,hle⟩ := (A.obj Q).exists_least_minimizer
    (fun x => c i x + x.gap k) (fun x hx => add_nonneg (h.nonneg i x hx) (Cut.gap_nonneg ..))
    ((h.cont i).add (Cut.continuous_gap.comp (continuous_id.prodMk continuous_const)).continuousOn)
    (by
      intro x y hx hy
      rw [add_add_add_comm]
      have hs : (x ⊔ y).gap k + (x ⊓ y).gap k ≤ x.gap k + y.gap k := by
        simpa using! (gap_sup_add_gap_inf x y k k)
      exact (add_le_add (h.submod i x y hx hy) hs).trans_eq (add_add_add_comm ..))
  refine ⟨x,⟨hx,?_⟩,hmin⟩
  intro g a ha
  have hy : (A.obj Q).Has (g⁻¹ • a.image x) := by
    simpa only [hm.smul_obj,inv_smul_smul] using (ha.hom.rel.has_image x).smul g⁻¹
  have eq : (g⁻¹ • a.image x).gap k = x.gap k := by
    rw [← Cut.gap_smul g,smul_inv_smul,← hk.image g ha,ha.iso.gap_image hx hk.has]
  have le := hle _ hy (by rw [h.symm i g ha x hx,eq])
  symm
  apply Ivl.eq_of_le_of_size_ge (I := A.obj (g • Q))
  · simpa using Cut.smul_mono g le
  · rw [ha.iso.size_image hx,← hm.smul_obj,Ivl.size_smul]

/-- For raw costs as above one can extend vanishing to a sequence of
invariant cuts. They live near the lower envelope of all carriers.
Compared with the regular-system method this allows synthesis directly in
the ambient system. -/
lemma optimize (d : A.CGrid e W Q.width) :
    ∃ k, A.Inv Q k ∧ (∀ y, A.Carrier e W Q y → k ≤ y) ∧
    ∃ X : ZIdx → Cut S, (∀ i, A.Inv Q (X i)) ∧
      Tendsto (fun i => c i (X i)) thinU.f (𝓝 0) ∧
      Tendsto (fun i => (X i).gap k) thinU.f (𝓝 0) := by
  obtain ⟨k,hk,hle,hk'⟩ := d.core hm
  choose X hX hmin using fun i => h.exists_min hm i hk
  have hn i := h.nonneg i _ (hX i).has
  have ht : Tendsto (fun i => c i (X i) + (X i).gap k) thinU.f (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun ε hε => .of_forall fun i =>
      hε.trans_le (add_nonneg (hn i) (Cut.gap_nonneg ..)), fun ε hε => ?_⟩
    obtain ⟨y,hy,hy'⟩ := hk' ε hε
    filter_upwards [(h.lim _ hy).eventually (gt_mem_nhds (sub_pos.mpr hy'))] with i hi
    exact (hmin i y hy.has).trans_lt (lt_sub_iff_add_lt.mp hi)
  refine ⟨_,hk,hle,_,hX,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hn
      (fun _ => le_add_of_nonneg_right (Cut.gap_nonneg ..))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => Cut.gap_nonneg ..) (fun i => le_add_of_nonneg_left (hn i))

end CarrierCost

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
