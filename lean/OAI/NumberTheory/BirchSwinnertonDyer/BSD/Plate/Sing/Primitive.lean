module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Dry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Product

/-!
# Pull from an abelian group

Additive in the map, even with supports to enforce dry pull.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

open _root_.Topology Topology Filter

variable {E X : Type} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
    [OpenLC E] [PathConnectedSpace E] [TopologicalSpace X]
variable {F : Filter X}
variable {M : Type} [AddCommGroup M]
variable (a : Betti E M)

private theorem plus :
    sip (continuous_fst.add continuous_snd)
      (show Tendsto (fun x : E × E => x.1 + x.2) (𝓝 0) (𝓝 0) by
        simpa using! (continuous_fst.add continuous_snd).tendsto (0 : E × E)) M a =
    sip continuous_fst (continuous_fst.tendsto 0) M a +
    sip continuous_snd (continuous_snd.tendsto 0) M a := by
  apply kι_nhds_inj
  rw [map_add,kι_sip,kι_sip,kι_sip]
  rw [bPull_split (0 : E) (0 : E) ((bPull ..).deg₀ (DG.deg_part ..)),
    bPull_bPull (continuous_id.prodMk continuous_const),
    bPull_bPull (continuous_const.prodMk continuous_id)]
  congr 2
  · rw [bPull_congr _ continuous_id M ?_, bPull_id]; rfl
    exact fun _ => add_zero _
  · rw [bPull_congr _ continuous_id M ?_, bPull_id]; rfl
    exact fun _ => zero_add _

private def vanishing (F : Filter X) : AddSubgroup (X → E) where
  carrier := {f | Continuous f ∧ Tendsto f F (𝓝 0)}
  zero_mem' := ⟨continuous_const,tendsto_const_nhds⟩
  add_mem' h k := ⟨h.1.add k.1, by simpa using! h.2.add k.2⟩
  neg_mem' h := ⟨h.1.neg, by simpa using! h.2.neg⟩

private def sipping : vanishing (E := E) F →+ (KCo F M).H :=
  AddMonoidHom.mk' (fun f => sip f.property.1 f.property.2 M a) (by
    intro f g
    have hc := f.property.1.prodMk g.property.1
    have ht := f.property.2.prodMk_nhds g.property.2
    have h := congrArg (kPull hc ht M).H (plus a)
    erw [map_add, kPull_sip, kPull_sip, kPull_sip] at h
    exact h)

theorem sip_zsmul {g f : X → E} (cg : Continuous g) (tg : Tendsto g F (𝓝 0))
    (cf : Continuous f) (tf : Tendsto f F (𝓝 0)) (z : ℤ) (h : g = z • f) :
    sip cg tg M a = z • sip cf tf M a := by
  let g' : vanishing (E := E) F := ⟨g, cg, tg⟩
  let f' : vanishing (E := E) F := ⟨f, cf, tf⟩
  change sipping a g' = z • sipping a f'
  rw [← map_zsmul, show g' = z • f' from Subtype.ext h]

theorem sip_sum {ι : Type} [Fintype ι] {g : X → E} {f : ι → X → E}
    (cg : Continuous g) (tg : Tendsto g F (𝓝 0))
    (cf : ∀ i, Continuous (f i)) (tf : ∀ i, Tendsto (f i) F (𝓝 0))
    (h : ∀ x, g x = ∑ i, f i x) :
    sip cg tg M a = ∑ i, sip (cf i) (tf i) M a := by
  let g' : vanishing (E := E) F := ⟨g, cg, tg⟩
  let f' i : vanishing (E := E) F := ⟨f i, cf i, tf i⟩
  change sipping a g' = ∑ i, sipping a (f' i)
  rw [← map_sum]
  congr 1
  ext x
  simp [g', f', h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
