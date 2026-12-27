module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Support
public import OAI.NumberTheory.BirchSwinnertonDyer.TransportCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

/-!
# Pull with supports controlled by a point

Degree one classes (on spaces locally contractible in the sense
`OpenLC`) have canonical representatives in cohomology supported away
from a single point. For a map tending to this point off compacta,
this defines a pull in degree one landing in compact cohomology.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
open Function Set _root_.Topology Topology Filter

variable {E : Type} [TopologicalSpace E] {e : E}
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

theorem mem_KSub_nhds {a : Co E M} :
    a ∈ KSub (𝓝 e) M ↔ zeroNear e a :=
  mem_KSub.trans ⟨fun h => h.self_of_nhds, (isOpen_zeroNear a).mem_nhds⟩

/-- With no compact component compact cohomology has no degree zero. -/
theorem compact_vanishes_zero [LocallyPathConnectedSpace E]
    (h : ∀ x : E, ¬ IsCompact (connectedComponent x)) :
    (CompactBetti E M).Vanishes 0 := by
  intro a ha
  obtain ⟨b,c,d,rfl⟩ := ha.exists_cl
  let i := kι (cocompact E) M
  have z : i b = 0 := by
    apply atPt_ext (i.deg₀ d) (DG.deg_zero ..)
    intro x
    rw [map_zero]
    obtain ⟨y, hy, ey⟩ : ∃ y ∈ connectedComponent x, y ∉ supp (i b) := by
      by_contra! hh
      exact h x ((supp_compact b).of_isClosed_subset isClosed_connectedComponent hh)
    rw [← pathComponent_eq_connectedComponent, mem_pathComponent_iff] at hy
    rw [← bAtPt_cl _ _ (i.cycle c), bAtPt_eq hy, bAtPt_cl]
    exact (notMem_supp.mp ey).atPt
  obtain rfl : b = 0 := Subtype.ext z
  simp

variable [OpenLC E]

private lemma dry_local {a : Co E M} (h : zeroNear e ((Co E M).d a))
    (p : atPt e a = 0) :
    ∃ b, zeroNear e (a - (Co E M).d b) := by
  obtain ⟨s,⟨he,o,c⟩,k⟩ := (OpenLC.basis e).mem_iff.mp ((isOpen_zeroNear _).mem_nhds h)
  let r := res s M
  have z : (Co s M).Cycle (r a) :=
    (r.d_apply₀ _).trans ((res_eq_zero o).mpr (fun _ x => k x))
  have hp : (Co s M).cl (r a) z = 0 := by
    apply (bAtPt_bijective _ _ (⟨e,he⟩ : s)).injective
    rw [bAtPt_cl,map_zero]
    exact (atPt_pull ..).trans p
  obtain ⟨b,hb⟩ := (DG.cl_eq_zero _).mp hp
  obtain ⟨b,rfl⟩ := res_surjective s M b
  refine ⟨b,zeroNear_iff.mpr ⟨s,o.mem_nhds he,?_⟩⟩
  rw [map_sub,← r.d_apply₀,hb,sub_self]

theorem kι_nhds_inj (e : E) (M : Type) [AddCommGroup M] :
    Injective (kι (𝓝 e) M).H := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a
  obtain ⟨a,h,rfl⟩ := DG.exists_cl _ a
  rw [DG.Hom.H_cl,DG.cl_eq_zero,DG.cl_eq_zero]
  rintro ⟨b,hb⟩
  let c := b - cnst E M (atPt e b)
  have hc : (Co E M).d c = a := by
    unfold c
    rw [ map_sub, (cycle_cnst ..).eq, sub_zero]
    exact hb
  have p : atPt e c = 0 := by simp [c,atPt_cnst]
  obtain ⟨d,hd⟩ := dry_local (by rw [hc]; exact mem_KSub_nhds.mp a.prop) p
  refine ⟨⟨_,mem_KSub_nhds.mpr hd⟩,Subtype.ext ?_⟩
  show (Co E M).d (c - (Co E M).d d) = _
  simp [hc]

private lemma exists_dry (e : E) (a : Betti E M) :
    ∃ b, (kι (𝓝 e) M).H b = (Betti E M).part 1 a := by
  obtain ⟨c,h,r⟩ := DG.exists_cl _ ((Betti E M).part 1 a)
  have p : atPt e c = 0 := by
    rw [← bAtPt_cl _ _ h,r,bAtPt_part,_root_.ite_eq_right (by decide)]
  obtain ⟨d,hd⟩ := dry_local (by rw [h.eq]; exact .zero) p
  let b : KCo (𝓝 e) M := ⟨_,mem_KSub_nhds.mpr hd⟩
  have hb : (KCo (𝓝 e) M).Cycle b := Subtype.ext (h.sub (DG.cycle_d ..))
  refine ⟨DG.cl _ b hb, ?_⟩
  rw [DG.Hom.H_cl, ← r]
  exact (DG.cl_sub h (DG.cycle_d ..)).trans (by simp)

/-- Degree one projection with support off the point. -/
def dry (e : E) (M : Type) [AddCommGroup M] :
    Betti E M →+ (KCo (𝓝 e) M).H where
  toFun a := (exists_dry e a).choose
  map_add' a b := kι_nhds_inj e M (by
    rw [map_add (kι (𝓝 e) M).H,(exists_dry ..).choose_spec,(exists_dry ..).choose_spec,
      (exists_dry ..).choose_spec,map_add])
  map_zero' := kι_nhds_inj e M (by rw [(exists_dry ..).choose_spec,map_zero,map_zero])

variable (e)

theorem kι_dry (a : Betti E M) :
    (kι (𝓝 e) M).H (dry e M a) = (Betti E M).part 1 a :=
  (exists_dry ..).choose_spec

theorem deg_dry (a : Betti E M) :
    (KCo (𝓝 e) M).H.Deg 1 (dry e M a) :=
  (kι _ M).H.deg_of (j := 1) (kι_nhds_inj ..) (by rw [kι_dry]; exact DG.deg_part ..)

theorem dry_kι (a : (KCo (𝓝 e) M).H) :
    dry e M ((kι (𝓝 e) M).H a) = (KCo (𝓝 e) M).H.part 1 a :=
  kι_nhds_inj e M (by rw [kι_dry,DG.Hom.part_apply,sub_zero])

theorem dry_part (a : Betti E M) :
    dry e M ((Betti E M).part 1 a) = dry e M a :=
  kι_nhds_inj e M (by rw [kι_dry,kι_dry,(DG.deg_part ..).eq])

theorem dry_bCoeff (u : M →+ N) (a : Betti E M) :
    dry e N (bCoeff E u a) = (kCoeff _ u).H (dry e M a) :=
  kι_nhds_inj e N (by rw [kι_dry,kι_kCoeff_H,kι_dry,DG.Hom.part_apply,sub_zero])

variable {e} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → E} {F : Filter X} (hf : Continuous f) (ht : Tendsto f F (𝓝 e))

/-- Pull degree one to supports controlled by `F`. -/
@[expose] def sip (hf : Continuous f) (ht : Tendsto f F (𝓝 e)) (M : Type) [AddCommGroup M] :
    Betti E M →+ (KCo F M).H :=
  (kPull hf ht M).H.toAddMonoidHom.comp (dry e M)

theorem kι_sip (a : Betti E M) :
    (kι F M).H (sip hf ht M a) = bPull hf M ((Betti E M).part 1 a) :=
  (kι_kPull_H ..).trans (by rw [kι_dry])

theorem deg_sip (a : Betti E M) :
    (KCo F M).H.Deg 1 (sip hf ht M a) :=
  (kPull ..).H.deg₀ (deg_dry ..)

theorem sip_kι (a : (KCo (𝓝 e) M).H) :
    sip hf ht M ((kι _ M).H a) = (kPull hf ht M).H ((KCo _ M).H.part 1 a) :=
  congrArg (kPull hf ht _).H (dry_kι ..)

theorem sip_part (a : Betti E M) :
    sip hf ht M ((Betti E M).part 1 a) = sip hf ht M a :=
  congrArg (kPull hf ht _).H (dry_part ..)

theorem kPull_sip {G : Filter Y} {g : Y → X}
    (hg : Continuous g) (hv : Tendsto g G F) (a : Betti E M) :
    (kPull hg hv M).H (sip hf ht M a) = sip (hf.comp hg) (ht.comp hv) M a :=
  kPull_kPull_H ..

theorem sip_bCoeff (u : M →+ N) (a : Betti E M) :
    sip hf ht N (bCoeff E u a) = (kCoeff _ u).H (sip hf ht M a) :=
  (congrArg (kPull hf ht _).H (dry_bCoeff ..)).trans (kPull_kCoeff_H ..)

theorem sip_smul {R : Type} [CommRing R] [Module R M] (r : R) (a : Betti E M) :
    sip hf ht M (r • a) = r • sip hf ht M a := by
  rw [← bCoeff_scale,sip_bCoeff,kCoeff_scale_H]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
