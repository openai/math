module

public import OAI.AlgebraicGeometry.Langlands.Betti.SmoothMV.VAPI
import OAI.AlgebraicGeometry.Langlands.Betti.Boom
import OAI.AlgebraicGeometry.Langlands.Betti.Tiny
import OAI.AlgebraicGeometry.Langlands.Betti.Port.Compact

/-! Support centrality along compact submanifolds. -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Boom

open Form TopologicalSpace Topology Set Filter

variable {X Z : Type}
    [TopologicalSpace X] [PlotSpace X] [Nice X]
    [TopologicalSpace Z] [PlotSpace Z] [Nice Z]
    {f : X → Z}

lemma stalk (h : Holo f) (hf : IsEmbedding f) (x : X) :
    (wire h).QINear {f x} := by
  constructor
  · intro i U a y b
    obtain ⟨V,v,e,⟨p⟩⟩ := Flight.basis (W:=U) (a rfl)
    refine ⟨V,e,singleton_subset_iff.mpr v,?_⟩
    have k : Function.Injective (((wire h).app V).H i) :=
      Flight.tiny_inj (holoVia h V) ⟨x,v⟩ p.tiny i
    exact k (by rw [(wire h).natH,b,map_zero,map_zero])
  · intro i U a y
    obtain ⟨V,v,e,⟨p⟩⟩ := Flight.basis (W:=pre h.continuous U) (x:=x) (a rfl)
    obtain ⟨s,hs,w⟩ := hf.isInducing.isOpen_iff.mp V.isOpen
    let W := U ⊓ (⟨s,hs⟩ : Opens Z)
    have eq : pre h.continuous W = V := SetLike.coe_injective <| by
      change _ ∩ f ⁻¹' s = _
      rw [w]
      exact inter_eq_self_of_subset_right e
    refine ⟨W,inf_le_left,singleton_subset_iff.mpr (show x ∈ pre h.continuous W by rwa [eq]),?_⟩
    exact Flight.tiny_surj (holoVia h W) (by rw [eq]; exact p.tiny) i _

lemma near [CompactSpace X] (h : Holo f) (hf : IsEmbedding f) {i} (a : H Z i)
    (ha : pullH h i a = 0) :
    ∃ U : Opens Z, range f ⊆ U ∧ pullH (show Holo (Subtype.val : U → Z) from holo_val) i a = 0 := by
  have e := (wire h).qiNear_compact (good continuous_id) (good h.continuous)
    (isCompact_range h.continuous) (by rintro _ ⟨x,rfl⟩; exact stalk h hf x)
  have top : Holo (Subtype.val : (⊤ : Opens Z) → Z) := holo_val
  have btm : Holo (Subtype.val : pre h.continuous ⊤ → X) := holo_val
  have z : pullH (holoVia h ⊤) i (pullH top i a) = 0 :=
    (pullH_comp ..).symm.trans ((pullH_comp h btm a).trans (by rw [ha,map_zero]))
  obtain ⟨U,l,k,b⟩ := e.inj i (U:=⊤) (subset_univ _) (pullH top i a) z
  exact ⟨U,k,(pullH_comp top (holo l) a).trans b⟩

lemma banish {K : Set Z} (k : IsClosed K) {U : Opens Z} (s : K ⊆ U)
    {i} {a : H Z i}
    (ha : pullH (show Holo (Subtype.val : U → Z) from holo_val) i a = 0) :
    ∃ b hb, cls b hb = a ∧ b.supp ⊆ Kᶜ := by
  obtain ⟨a,ac,rfl⟩ := exists_cls a
  have l := localIso_val U.isOpen
  rw [pullH_cls,cls_eq_zero] at ha
  obtain ⟨z,hz⟩ := ha
  obtain ⟨w,e⟩ := extend_near l Subtype.val_injective k (fun _ hx => ⟨⟨_,s hx⟩,rfl⟩) z
  have c : Cocycle i (proj i (d w)) := ⟨proj_mem_grade ..,proj_d_zero (d_d _) _⟩
  refine ⟨_,ac.sub c,?_,?_⟩
  · rw [cls_sub ac c]
    suffices cls _ c = 0 by rw [this,sub_zero]
    rw [cls_eq_zero]
    cases i with
    | zero => rw [proj_zero_d]; exact ⟨_,map_zero _⟩
    | succ n => exact ⟨_,(proj_d ..).symm⟩
  · intro x hx j
    have t : ∀ᶠ y in 𝓝 x, Agree (a - proj i (d w)) 0 y := by
      filter_upwards [U.isOpen.mem_nhds (s j), eventually_eventually_nhds.mpr (e x j)]
        with y hy ey
      have hd : Agree (d w) a y := by
        apply (agree_pull l.holo (l.isoAt (x:=⟨y,hy⟩))).mp
        rw [pull_d, ← hz]
        exact agree_d ((continuous_subtype_val.continuousAt.eventually ey).mono fun u h => h u rfl)
      have p : Agree (proj i (d w)) (proj i a) y := hd.paint _
      rw [proj_eq ac.grade] at p
      simpa using (agree_refl a y).sub p
    obtain ⟨_,h,n⟩ := mem_closure_iff_nhds.mp hx _ t
    exact n h

public lemma central [CompactSpace X] (h : Holo f) (hf : IsClosedEmbedding f)
    {i j k} (e : i+j=k) {a : H Z i} {b : H Z j}
    (ha : pullH (holo_val (P:=fun z => z ∉ range f)) i a = 0)
    (hb : pullH h j b = 0) :
    (H Z).cup e a b = 0 := by
  obtain ⟨U,s,k'⟩ := near h hf.isEmbedding b hb
  obtain ⟨b,bc,rfl,sb⟩ := banish hf.isClosed_range s k'
  obtain ⟨a,ac,rfl,sa⟩ := banish (U:=⟨_,hf.isClosed_range.isOpen_compl⟩)
    b.closed_supp sb ha
  rw [cup_cls e ac bc,← cls_zero Z k]
  refine cls_congr (eq_of_agree fun z => off_supp ?_)
  exact fun hz => sa (supp_mul_left _ _ hz) (supp_mul_right _ _ hz)

end OAI.AlgebraicGeometry.Langlands.Betti.Boom
