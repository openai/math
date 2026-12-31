module

public import OAI.NumberTheory.Langlands.LocalArc
import OAI.NumberTheory.Langlands.MotionRational

/-!
# Changing local arcs from the rational field
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open Set _root_.Topology Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {v : Place ℚ} {P : Prolong K (.id ℚ) v}
  {w : Place E} {Q : Prolong K ι' w}

lemma arc_compare (b c : LocalArc P Q) {I : Type} (d : I → Q.D)
    {S : Set (I → P.D)} (hS : IsClosed S)
    (hb : ∀ x : P.D, (fun i => x * b.map (d i) * x⁻¹) ∈ S) :
    (fun i => c.map (d i)) ∈ S := by
  let F := ZF.subtype K (.id ℚ)
  let g (f : I → P.D) (i : I) := F (f i)
  have hg : IsEmbedding g := IsEmbedding.piMap (f := fun _ : I => F ∘ (Subtype.val : P.D → _))
    (fun _ => (ZF.subtype_isOpenEmbedding _ _).isEmbedding.comp IsEmbedding.subtypeVal)
  obtain ⟨T,hT,rfl⟩ := hg.isClosed_iff.mp hS
  let A (k : K) (i : I) := (1,k) * F (b.map (d i)) * (1,k)⁻¹
  have ha : Continuous A := by unfold A; fun_prop
  have eq : g (fun i => c.map (d i)) = A (c.a.k * b.a.k⁻¹) := by
    funext i
    have e : ((1,c.a.k * b.a.k⁻¹) : TimeGroup K) = (1,c.a.k) * (1,b.a.k)⁻¹ :=
      Prod.ext (by simp) rfl
    simp only [g,F,A,LocalArc.coe_map,MotionArc.subtype_map,e]
    group
  rw [mem_preimage,eq]
  apply PlacePt.transport_induction (PlacePt.mul_mem_transport c.carries
    (PlacePt.inv_mem_transport b.carries)) (fun k => A k ∈ T) (hT.preimage ha)
  intro z hz
  obtain ⟨y,hy⟩ := ZF.subtype_surjective K (.id ℚ) z
  let x : P.D := ⟨y,show F y • P.pt = P.pt by simpa [F,hy]⟩
  have : g (fun i => x * b.map (d i) * x⁻¹) = A z.2 := by
    funext i
    change F (y * b.map (d i) * y⁻¹) = (1, z.2) * F (b.map (d i)) * (1,z.2)⁻¹
    unfold F
    rw [map_mul,map_mul,map_inv,hy]
    exact Prod.ext (by simp [mul_comm]) rfl
  rw [← this]
  exact hb x

lemma arc_compare_iff (b c : LocalArc P Q) (d : Q.D)
    {S : Set P.D} (hS : IsClosed S) (hn : ∀ x y : P.D, y ∈ S → x * y * x⁻¹ ∈ S) :
    b.map d ∈ S ↔ c.map d ∈ S := by
  have h (b c : LocalArc P Q) (hb : b.map d ∈ S) : c.map d ∈ S :=
    arc_compare b c (fun _ : Unit => d) (hS.preimage (continuous_apply ()))
      (fun x => hn _ _ hb)
  exact ⟨h b c,h c b⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
