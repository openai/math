module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Geo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Stable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Detect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Stable

/-! # Mixed Hodge structures encoded on a geometric mesh -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open scoped TensorProduct
open ExtQ Mesh Function

namespace Hodge
variable {V W Z : Type}
  [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
  [Module ℂ V] [Module ℂ W] [Module ℂ Z]
variable {H : Hodge V} {K : Hodge W} {L : Hodge Z}

theorem Stable.op_mem {s} (hs : H.Stable s) (h : H.Good)
    {a : ℤ → ℤ → ℂ} (ha : ∀ n p, a n p ≠ 0) (x) :
    H.op a x ∈ s ↔ x ∈ s := by
  refine ⟨fun hx => ?_, fun h => hs.op a h⟩
  have hi : H.op a⁻¹ ∘ₗ H.op a = .id :=
    h.op_comp_id fun n p => inv_mul_cancel₀ (ha n p)
  rw [← show (H.op a⁻¹ ∘ₗ H.op a) x = x from DFunLike.congr_fun hi x]
  exact hs.op a⁻¹ hx

theorem Stable.pulse_mem {s} (hs : H.Stable s) (h : H.Good) (p x) :
    H.pulse p x ∈ s ↔ x ∈ s := by
  cases p
  · exact hs.op_mem h signal_ne_zero x
  · exact (show H.swap.Stable s from ⟨hs.swap_op, hs.op⟩).op_mem h.swap signal_ne_zero x
  · exact hs.op_mem h parity_ne_zero x

end Hodge

namespace Cord
variable {R V : Type} [CommRing R] {b : V → R →+* Qbar}
  {X Y Z : Cord (geo b)} {v : V}
variable {H : Hodge (ℂ ⊗[ℚ] X v)} {K : Hodge (ℂ ⊗[ℚ] Y v)} {L : Hodge (ℂ ⊗[ℚ] Z v)}

theorem MH.loop_apply (hx : X.MH v H) (p x) :
    X.fly (.loop p) x = H.pulse p x :=
  DFunLike.congr_fun (hx.loop p) x

theorem MH.filtered_iff (hx : X.MH v H) (hy : Y.MH v K) {f} :
    H.Filtered K f ↔ ∀ p x, f (X.fly (.loop p) x) = Y.fly (.loop p) (f x) := by
  rw [Hodge.filtered_iff_pulse hx.good hy.good]
  simp_rw [hx.loop_apply, hy.loop_apply]

theorem Hom.filtered {f} (hf : X.Hom Y f) (hx : X.MH v H) (hy : Y.MH v K) :
    H.Filtered K ((f v).baseChange ℂ) :=
  (hx.filtered_iff hy).mpr fun _ => hf.comm _

theorem MH.unique (hx : X.MH v H) {H'} (hx' : X.MH v H') : H = H' := by
  apply Hodge.ext_of_into
  · exact (hx.filtered_iff hx' (f := LinearMap.id)).mpr fun _ _ => rfl
  · exact (hx'.filtered_iff hx (f := LinearMap.id)).mpr fun _ _ => rfl

theorem MH.product_comm (hx : X.MH v H) (hy : Y.MH v K) (hz : Z.MH v L)
    {f} (hf : H.Product K L f) (p x y) :
    f (X.fly (.loop p) x) (Y.fly (.loop p) y) = Z.fly (.loop p) (f x y) := by
  rw [hx.loop_apply, hy.loop_apply, hz.loop_apply]
  exact hf.pulse hx.good hy.good hz.good p x y

theorem MH.stable_iff (hx : X.MH v H) {s} :
    H.Stable s ↔ ∀ p x, X.fly (.loop p) x ∈ s ↔ x ∈ s := by
  simp_rw [hx.loop_apply]
  refine ⟨fun hs => hs.pulse_mem hx.good, fun h => ?_⟩
  exact hx.good.stable_iff_signal.mpr ⟨fun x => (h .F x).mpr, fun x => (h .G x).mpr⟩

theorem Stable.mh {s} (hs : X.Stable s) (hx : X.MH v H) :
    H.Stable ((s v).baseChange ℂ) :=
  hx.stable_iff.mpr fun _ => hs.mem _

theorem Hom.mh_inj {f} (hf : X.Hom Y f) (hy : Y.MH v K) (hg : H.Good)
    (hm : H.Filtered K ((f v).baseChange ℂ)) (hi : Injective (f v)) :
    X.MH v H where
  good := hg
  loop p := by
    refine LinearMap.ext fun x => (BC.injective_bc ℂ).mpr hi ?_
    rw [LinearEquiv.coe_coe, hf.comm, hy.loop_apply, hm.pulse hg hy.good]

theorem MH.comap (hy : Y.MH v K) {f} (hf : X.Hom Y f) (hi : Injective (f v)) :
    X.MH v (K.comap ((f v).baseChange ℂ)) := by
  refine hf.mh_inj hy (hy.good.comap_of_stable _ ((BC.injective_bc ℂ).mpr hi) ?_)
    (K.filtered_comap _) hi
  rw [← BC.bc_range]
  exact hf.range.mh hy

theorem Hom.mh_surj {f} (hf : X.Hom Y f) (hx : X.MH v H) (hg : K.Good)
    (hm : H.Filtered K ((f v).baseChange ℂ)) (hs : Surjective (f v)) :
    Y.MH v K where
  good := hg
  loop p := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x,rfl⟩ := (BC.surjective_bc ℂ).mpr hs y
    rw [LinearEquiv.coe_coe, ← hf.comm, hx.loop_apply, hm.pulse hx.good hg]

theorem MH.map (hx : X.MH v H) {f} (hf : X.Hom Y f) (hs : Surjective (f v)) :
    Y.MH v (H.map ((f v).baseChange ℂ)) := by
  refine hf.mh_surj hx (hx.good.map_of_stable _ ((BC.surjective_bc ℂ).mpr hs) ?_)
    (H.filtered_map _) hs
  rw [← BC.bc_ker]
  exact hf.ker.mh hx

section
variable {A B : Cord meshQ}

theorem MH.eq {H} (h : A.MH () H) : A.hodge = H := h.chosen.unique h

theorem Honest.good (ha : A.Honest) : A.hodge.Good := ha.mh.good

theorem Hom.filteredQ {f} (hf : A.HomQ B f) (ha : A.Honest) (hb : B.Honest) :
    A.hodge.Filtered B.hodge (f.baseChange ℂ) :=
  hf.filtered ha.mh hb.mh

end

end Cord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
