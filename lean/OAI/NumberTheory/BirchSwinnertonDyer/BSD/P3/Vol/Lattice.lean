module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ClosedImage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.HaarDet


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


variable {X Y Z : P.RAb}

/-! ## Exact presentation of a quotient -/

theorem pair_iff_part (f : X ⟶ Y) (g : Y ⟶ Z) :
    ExactPair f g ↔ (⊤ : X.Part).image f = (⊥ : Z.Part).preimage g := by
  refine ⟨fun h => (exact_iff_part _).mp h.exact, fun e => ?_⟩
  have hz : f ≫ g = 0 := by
    refine hom_ext _ _ (fun {U} x => ?_)
    have hx : ((⊤ : X.Part).image f).has (f x) := Part.mem_image _ trivial
    rw [e] at hx
    exact hx
  exact ⟨hz,(exact_iff_part _).mpr e⟩

theorem ses_sub_iff (S : Subobject X) (q : X ⟶ Y) [Epi q] :
    IsSES S.arrow q ↔ S = kernelSubobject q := by
  refine ⟨fun h => ?_,fun e => ⟨?_, inferInstance,inferInstance⟩⟩
  · simpa [imageSubobject_mono] using image_exact h.toExactPair
  rw [pair_iff_part, ← Subobject.part_kernel, ← e]
  rfl

theorem cokernel_iso {f : X ⟶ Y} {g : Y ⟶ Z} [Epi g] (s : ExactPair f g) :
    ∃ e : Z ≅ cokernel f, g ≫ e.hom = cokernel.π f :=
  ⟨_,s.isCokernel.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _) .one⟩

theorem ses_image {f : X ⟶ Y} {g : Y ⟶ Z} [Epi g] (s : ExactPair f g) :
    IsSES (imageSubobject f).arrow g :=
  (ses_sub_iff _ _).mpr (image_exact s)

theorem ses_fourth {A V B : P.RAb}
    {i : X ⟶ Y} {j : Y ⟶ Z} {k : X ⟶ Z}
    {q : Y ⟶ A} {p : Z ⟶ V} {r : Z ⟶ B}
    (h₁ : IsSES i q) (h₂ : IsSES j r) (h₃ : IsSES k p)
    (hk : i ≫ j = k) :
    ∃ a : A ⟶ V, ∃ b : V ⟶ B, IsSES a b ∧ q ≫ a = j ≫ p ∧ p ≫ b = r := by
  have hz : i ≫ j ≫ p = 0 := by rw [← Category.assoc,hk,h₃.zero]
  have hz' : k ≫ r = 0 := by rw [← hk, Category.assoc,h₂.zero,comp_zero]
  let a := h₁.desc _ hz
  let b := h₃.desc _ hz'
  have ha : q ≫ a = j ≫ p := h₁.g_desc _ hz
  have hb : p ≫ b = r := h₃.g_desc _ hz'
  have := h₁.epi
  have := h₃.epi
  have := h₂.mono
  have : Epi (p ≫ b) := hb.symm ▸ h₂.epi
  have h1 := (pair_iff_part _ _).mp h₁.toExactPair
  have h2 := (pair_iff_part _ _).mp h₂.toExactPair
  have h3 := (pair_iff_part _ _).mp h₃.toExactPair
  refine ⟨a,b,⟨?_,?_,epi_of_epi p b⟩,ha,hb⟩
  · rw [pair_iff_part, ← Part.image_top q, ← Part.image_comp, ha,
      Part.image_comp,h2,← hb, Part.preimage_comp, Part.image_preimage_of_epi]
  · refine (ExactPair.mono_iff (f := (0 : X ⟶ A)) ?_).mpr rfl
    rw [pair_iff_part, ← Part.image_preimage_of_epi ((⊥ : V.Part).preimage a) q,
      ← Part.preimage_comp, ha, Part.preimage_comp, ← h3, ← hk, Part.image_comp,
      Part.preimage_image_of_mono, h1, Part.image_preimage_of_epi]
    exact bot_unique (Part.image_le_iff_le_preimage.mpr (fun _ _ _ => rfl))

variable [P.Saturated]

/-! ## Lattice normalization -/

namespace LCLattice

variable {S T : Subobject X}

theorem of_sub (hX : LC X) (hS : LCDiscrete (S : P.RAb)) {q : X ⟶ Y}
    (s : IsSES S.arrow q) (hY : LCCompact Y) : LCLattice S := by
  have := s.epi
  obtain ⟨e,-⟩ := cokernel_iso s.toExactPair
  exact ⟨hX,hS,hY.iso e⟩

theorem ses (hS : LCLattice S) : LC.SES S.arrow (cokernel.π S.arrow) :=
  hS.lc.ses_sub S hS.closed

theorem origin_sub (hS : LCLattice S) {q : X ⟶ Y} (s : IsSES S.arrow q) :
    latticeOrigin S = counting (S : P.RAb) + probability Y - defect S.arrow q := by
  have := s.epi
  obtain ⟨e,he⟩ := cokernel_iso s.toExactPair
  have hY := hS.compact.iso e.symm
  have h := (hS.lc.ses hY.lc s).defect_naturality hS.ses
    (𝟙 _) (𝟙 _) e.hom (by simp) (by simp [he])
  rw [hS.lc.logDet_id, hS.ses.left.logDet_id, hY.logDet] at h
  unfold latticeOrigin
  linarith

variable {i : Y ⟶ X} [Mono i] {q : X ⟶ Z}

omit [P.Saturated] in
private theorem aux (s : IsSES i q) : IsSES (Subobject.mk i).arrow q := by
  have := s.epi
  rw [ses_sub_iff, ← image_exact s.toExactPair,imageSubobject_mono]

theorem mk_iff (s : IsSES i q) :
    LCLattice (Subobject.mk i) ↔ LC X ∧ LCDiscrete Y ∧ LCCompact Z := by
  have := s.epi
  let e := Subobject.underlyingIso i
  obtain ⟨c,-⟩ := cokernel_iso (aux s).toExactPair
  exact ⟨fun h => ⟨h.lc,h.discrete.iso e,h.compact.iso c.symm⟩,
    fun ⟨hx,hy,hz⟩ => of_sub hx (hy.iso e.symm) (aux s) hz⟩

theorem origin_mk (h : LCLattice (Subobject.mk i)) (s : IsSES i q) :
    latticeOrigin (Subobject.mk i) = counting Y + probability Z - defect i q := by
  rw [h.origin_sub (aux s)]
  obtain ⟨hx,hy,hz⟩ := (mk_iff s).mp h
  have hh := (hx.ses hz.lc s).defect_naturality (hx.ses hz.lc (aux s))
    (Subobject.underlyingIso i).inv (𝟙 _) (𝟙 _)
    (by rw [Subobject.underlyingIso_arrow,Category.comp_id]) (by simp)
  rw [hx.logDet_id, hy.logDet, hz.lc.logDet_id] at hh
  linarith

theorem closed_of_le (hT : LCLattice T) (hST : S ≤ T) : LCClosed S := by
  have ht : LCClosed (Subobject.mk T.arrow) := by simpa using hT.closed
  have hc := (hT.lc.closed_image_comp_iff (S.ofLE T hST) T.arrow ht).mpr
    (hT.discrete.closed _)
  rwa [Subobject.ofLE_arrow, imageSubobject_mono, Subobject.mk_arrow] at hc

theorem of_le_iff (hT : LCLattice T) (hST : S ≤ T) :
    LCLattice S ↔ LCFinite (cokernel (S.ofLE T hST)) := by
  obtain ⟨a,b,h,-,-⟩ := ses_fourth (.cokernel _) (.cokernel _) (.cokernel _)
    (Subobject.ofLE_arrow hST)
  have e := ((show LC _ from hT.closed_of_le hST).ses hT.compact.lc h).compact
  rw [lcFinite_iff]
  exact ⟨fun hS => ⟨hT.discrete.of_epi (cokernel.π _), (e.mp hS.compact).1⟩,
    fun hf => ⟨hT.lc, hT.discrete.of_mono (S.ofLE T hST), e.mpr ⟨hf.2,hT.compact⟩⟩⟩

theorem of_ge (hS : LCLattice S) (hST : S ≤ T) (hd : LCDiscrete (T : P.RAb))
    (hc : LCClosed T) : LCLattice T := by
  obtain ⟨a,b,h,-,-⟩ := ses_fourth (.cokernel _) (.cokernel _) (.cokernel _)
    (Subobject.ofLE_arrow hST)
  have := h.epi
  exact ⟨hS.lc,hd,hS.compact.of_epi hc b⟩

theorem origin_of_le (hS : LCLattice S) (hT : LCLattice T) (hST : S ≤ T) :
    latticeOrigin T =
      latticeOrigin S + (cokernel (S.ofLE T hST)).entropy.toReal := by
  obtain ⟨a,b,h,ha,hb⟩ := ses_fourth (.cokernel _) (.cokernel _) (.cokernel _)
    (Subobject.ofLE_arrow hST)
  have hf := (hT.of_le_iff hST).mp hS
  have s₁ := hT.discrete.lc.ses hf.lc (.cokernel _)
  have s₄ := hS.compact.lc.ses hT.compact.lc h
  have e := defect_assoc s₁ hT.ses hS.ses s₄ (Subobject.ofLE_arrow hST) ha hb
  rw [s₁.counting_defect hT.discrete,s₄.probability_defect hS.compact] at e
  unfold latticeOrigin
  linarith [hf.counting_sub]

private theorem push_spec (hS : LCLattice S) (f : X ⟶ Y) [IsIso f] :
    LCLattice (S.push f) ∧ latticeOrigin (S.push f) = latticeOrigin S - logDet f := by
  unfold Subobject.push
  rw [imageSubobject_mono]
  let i := S.arrow ≫ f
  let q := inv f ≫ cokernel.π S.arrow
  have wi : 𝟙 _ ≫ i = S.arrow ≫ f := Category.id_comp _
  have wq : f ≫ q = cokernel.π S.arrow ≫ 𝟙 _ := by simp [q]
  have s : IsSES i q :=
    (IsSES.cokernel _).of_iso (.refl _) (asIso f) (.refl _) wi wq
  have hY := hS.lc.iso (asIso f)
  have h := (mk_iff s).mpr ⟨hY,hS.discrete,hS.compact⟩
  refine ⟨h,?_⟩
  have e := hS.ses.defect_naturality (hY.ses hS.compact.lc s) _ _ _ wi wq
  rw [hS.ses.left.logDet_id, hS.compact.lc.logDet_id] at e
  rw [h.origin_mk s, latticeOrigin]
  linarith

theorem push (hS : LCLattice S) (f : X ⟶ Y) [IsIso f] :
    LCLattice (S.push f) := (hS.push_spec f).1

theorem origin_push (hS : LCLattice S) (f : X ⟶ Y) [IsIso f] :
    latticeOrigin (S.push f) = latticeOrigin S - logDet f :=
  (hS.push_spec f).2

theorem index (hS : LCLattice S) (f : X ⟶ X) [IsIso f] (hle : S.push f ≤ S) :
    logDet f = (cokernel ((S.push f).ofLE S hle)).entropy.toReal := by
  linarith [(hS.push f).origin_of_le hS hle,hS.origin_push f]

end LCLattice

/-! ## Forms with LC target -/

variable {f : X ⟶ Y}

namespace IsLCForm

theorem lattice (hf : IsLCForm f) : LCLattice (imageSubobject f) :=
  .of_sub hf.tgt (hf.src.imageSub f) (ses_image (.cokernel f)) hf.coker

theorem of_lattice (hX : LCDiscrete X) (hk : LCFinite (kernel f))
    (hl : LCLattice (imageSubobject f)) : IsLCForm f := by
  obtain ⟨e,-⟩ := cokernel_iso (ses_image (.cokernel f)).toExactPair
  exact ⟨hX,hl.lc,hk,hl.compact.iso e.symm⟩

theorem iff_lattice [Mono f] : IsLCForm f ↔ LCLattice (Subobject.mk f) := by
  rw [LCLattice.mk_iff (.cokernel f)]
  exact ⟨fun h => ⟨h.tgt,h.src,h.coker⟩, fun ⟨hy,hx,hc⟩ =>
    ⟨hx,hy,.of_isZero (isZero_kernel_of_mono f),hc⟩⟩

theorem isForm (hf : IsLCForm f) (hY : FiniteBan Y) : IsForm f where
  src := hf.src
  tgt := hY
  kernel' _ h := hf.ker.iso ((limit.isLimit _).conePointUniqueUpToIso h)
  cokernel' _ h := hf.coker.iso ((colimit.isColimit _).coconePointUniqueUpToIso h)

end IsLCForm

omit [P.Saturated] in
theorem ses_factor (f : X ⟶ Y) :
    IsSES (kernel.ι f) (factorThruImageSubobject f) :=
  ⟨(exactPair_comp_mono_iff (imageSubobject f).arrow).mp
    (by simpa using ExactPair.kernel f), inferInstance, inferInstance⟩

namespace IsLCForm

theorem finite_src_iff (hf : IsLCForm f) : LCFinite X ↔ LCCompact Y := by
  rw [lcFinite_iff, (hf.src.lc.ses hf.lattice.discrete.lc (ses_factor f)).compact,
      hf.lattice.ses.compact]
  simp [hf.src, hf.ker.compact, hf.lattice.compact]

/-- On a compact target the integral normalization adds the
source length to probability normalization. -/
theorem integral_of_compact (hf : IsLCForm f) (hY : LCCompact Y) :
    integralOrigin f = probability Y + X.entropy.toReal := by
  have hX := hf.finite_src_iff.mpr hY
  have hi := hX.of_epi (factorThruImageSubobject f)
  have e : X.entropy = (kernel f).entropy + (imageSubobject f : P.RAb).entropy :=
    entropy_exact (ses_factor f).shortExact
  rw [integralOrigin, latticeOrigin, hf.lattice.ses.probability_defect hY,
    e, ENNReal.toReal_add hf.ker hi, ← hi.counting_sub]
  ring

theorem integral_of_isZero (hf : IsLCForm f) (hY : IsZero Y) :
    integralOrigin f = X.entropy.toReal := by
  rw [hf.integral_of_compact (.of_isZero hY), probability, volR, vol_of_isZero hY]
  simp

variable {X' Y' : P.RAb} {g : X' ⟶ Y'}

theorem iso (hf : IsLCForm f) (i : X ≅ X') (j : Y ≅ Y')
    (w : f ≫ j.hom = i.hom ≫ g) : IsLCForm g :=
  ⟨hf.src.iso i,hf.tgt.iso j,
    hf.ker.iso (kernel.mapIso _ _ i j w),
    hf.coker.iso (cokernel.mapIso _ _ i j w)⟩

theorem logDet (hf : IsLCForm f) (a : X ⟶ X') (b : Y ⟶ Y')
    [IsIso a] [IsIso b] (w : f ≫ b = a ≫ g) :
    logDet b = integralOrigin f - integralOrigin g := by
  have e : (imageSubobject f).push b = imageSubobject g := by
    apply Subobject.part_injective
    rw [Subobject.part_push, Subobject.part_image, ← Part.image_comp, w,
      Part.image_comp, Part.image_top, Subobject.part_image]
  rw [integralOrigin, integralOrigin, entropy_iso (kernel.mapIso f g (asIso a) (asIso b) w),
    ← e, hf.lattice.origin_push b]
  ring

end IsLCForm

omit [P.Saturated] in
theorem integralOrigin_mono (f : X ⟶ Y) [Mono f] :
    integralOrigin f = latticeOrigin (Subobject.mk f) := by
  rw [integralOrigin,imageSubobject_mono,
    entropy_eq_zero.mpr (isZero_kernel_of_mono f),ENNReal.toReal_zero,add_zero]

namespace IsForm

theorem iff_isLCForm : IsForm f ↔ IsLCForm f ∧ FiniteBan Y :=
  ⟨fun h => ⟨h.isLCForm,h.tgt⟩,fun h => h.1.isForm h.2⟩

theorem iff_kernel_cokernel : IsForm f ↔
    LCDiscrete X ∧ FiniteBan Y ∧ LCFinite (kernel f) ∧ LCCompact (cokernel f) :=
  ⟨fun h => ⟨h.src,h.tgt,h.ker,h.coker⟩,fun ⟨hx,hy,hk,hc⟩ =>
    IsLCForm.isForm ⟨hx,hy.lc,hk,hc⟩ hy⟩

theorem lattice (hf : IsForm f) : LCLattice (imageSubobject f) :=
  hf.isLCForm.lattice

theorem of_lattice (hX : LCDiscrete X) (hY : FiniteBan Y)
    (hk : LCFinite (kernel f)) (hl : LCLattice (imageSubobject f)) : IsForm f :=
  (IsLCForm.of_lattice hX hk hl).isForm hY

end IsForm

theorem IsLatticeMap.iff_lattice [Mono f] :
    IsLatticeMap f ↔ LCLattice (Subobject.mk f) ∧ FiniteBan Y := by
  rw [IsLatticeMap, IsForm.iff_isLCForm, IsLCForm.iff_lattice,
    and_iff_left (inferInstance : Mono f)]

theorem LCLattice.isLatticeMap {S : Subobject Y} (hS : LCLattice S) (hY : FiniteBan Y) :
    IsLatticeMap S.arrow :=
  IsLatticeMap.iff_lattice.mpr ⟨by simpa, hY⟩

theorem IsForm.image_latticeMap (hf : IsForm f) :
    IsLatticeMap (imageSubobject f).arrow :=
  hf.lattice.isLatticeMap hf.tgt

theorem IsForm.image_isLatticeMap (hf : IsForm f) :
    IsLatticeMap (image.ι f) :=
  IsLatticeMap.iff_lattice.mpr ⟨hf.lattice,hf.tgt⟩

/-! ## Capacity characterizations -/

/-- On a compact group any increasing exhaustion has vanishing cost. -/
theorem LCCompact.exhaustion (hX : LCCompact X)
    {ι : Type*} [Preorder ι] [Nonempty ι] {S : ι → X.Part}
    (hs : Monotone S) (he : (⨆ i, S i) = ⊤) :
    Tendsto (fun i => h ⊤ (S i)) atTop (𝓝 0) := by
  have t := tendsto_vol_iSup hs
  rw [he] at t
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  let m := vol (⊤ : X.Part)
  have hm : EFin m := hX.finiteVol
  have e : m < m + (ε : EReal) := by
    rw [← not_le]
    conv_rhs => rhs; rw [← add_zero m]
    rw [hm.add_le]
    simpa using hε
  filter_upwards [(hm.tendsto_add t tendsto_const_nhds).eventually
    (lt_mem_nhds e)] with i hi
  by_contra! hn
  change m < vol (S i) + ↑ε at hi
  rw [add_comm] at hi
  exact hi.not_ge ((add_le_add (by exact_mod_cast hn.le) le_rfl).trans
    ((hX.lc.pad_sub ⊤ (S i)).trans (vol_mono le_top)))

namespace Gauge

variable {B : Gauge X}

omit [P.Saturated] in
private theorem hdis (S : Subobject X) (V : X.Part) :
    h (S.part ⊓ V) ⊥ = h (V.preimage S.arrow) ⊥ := by
  rw [← h_image_of_mono _ _ S.arrow, Part.image_preimage, Part.image_bot]
  rfl

omit [P.Saturated] in
theorem h_compact (S : Subobject X) (V : X.Part) :
    h ⊤ (S.part + V) = h ⊤ (V.image (cokernel.π S.arrow)) := by
  have e : (0 : (cokernel S.arrow).Part).preimage (cokernel.π S.arrow) = S.part := by
    change Part.preimage ⊥ _ = _
    rw [← Subobject.part_kernel, ker_coker_sub]
  rw [← Part.image_top (cokernel.π S.arrow),h_image,Part.preimage_image,e,add_comm]

theorem compact_limit (B : Gauge X) (S : Subobject X)
    (hs : LCCompact (cokernel S.arrow)) :
    Tendsto (fun r => h ⊤ (S.part + B.ball r)) atTop (𝓝 0) := by
  simp only [h_compact]
  refine hs.exhaustion (fun _ _ h => Part.image_mono _ (B.ball_mono h)) ?_
  rw [← Part.image_iSup,B.exhaust,Part.image_top]

namespace IsLC

theorem discrete_iff (hB : B.IsLC) {r : ℝ} (hr : 0 < r) :
    LCDiscrete X ↔ h (B.ball r) ⊥ ≠ ⊤ := by
  rw [hB.lc.discrete_iff]
  exact ⟨fun h => hB.h_ball_pos h r, vol_ne_bot_of_h (hB.finiteVol hr).ne_bot⟩

theorem compact_iff (hB : B.IsLC) {r : ℝ} (hr : 0 < r) :
    LCCompact X ↔ h ⊤ (B.ball r) ≠ ⊤ :=
  ⟨fun h => h.h_ne_top (hB.finiteVol hr).ne_bot _,
    fun h => hB.lc.compact_iff.mpr (vol_ne_top_of_h (hB.finiteVol hr).ne_top h)⟩

theorem discrete_sub_iff (hB : B.IsLC) {S : Subobject X} (hc : B.IsClosed S)
    {r : ℝ} (hr : 0 < r) :
    LCDiscrete (S : P.RAb) ↔ h (S.part ⊓ B.ball r) ⊥ ≠ ⊤ := by
  rw [hdis]
  exact (hB.subgroup S hc).discrete_iff hr

theorem compact_quot_iff (hB : B.IsLC) {S : Subobject X} (hc : B.IsClosed S)
    {r : ℝ} (hr : 0 < r) :
    LCCompact (cokernel S.arrow) ↔ h ⊤ (S.part + B.ball r) ≠ ⊤ := by
  rw [h_compact]
  exact (hB.quotient (cokernel.π _) (by rwa [ker_coker_sub])).compact_iff hr

theorem lattice_iff (hB : B.IsLC) (S : Subobject X) :
    LCLattice S ↔ B.IsClosed S ∧
      (∃ r > 0, h (S.part ⊓ B.ball r) ⊥ ≠ ⊤) ∧
      (∃ r > 0, h ⊤ (S.part + B.ball r) ≠ ⊤) := by
  constructor
  · intro h
    have hc := (hB.isClosed_iff _).mpr h.closed
    exact ⟨hc,⟨_,zero_lt_one,(hB.discrete_sub_iff hc zero_lt_one).mp h.discrete⟩,
      ⟨_,zero_lt_one,(hB.compact_quot_iff hc zero_lt_one).mp h.compact⟩⟩
  · rintro ⟨hc,⟨_,hr,h⟩,_,hs,g⟩
    exact ⟨hB.lc,(hB.discrete_sub_iff hc hr).mpr h,(hB.compact_quot_iff hc hs).mpr g⟩

end IsLC
end Gauge

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
