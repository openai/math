module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Bundles

/-!
# Basic flag degree laws

`Deg.fd` on admissible flags: linearity, shift and dilation
(here `OAI.NumberTheory.HeckeWeil.AR.shift` shifts flag scores, not the operation `Deg.shift`
shifting scalar slopes). Simple regular flags are admissible.
Scalar concavity on those, using `OAI.NumberTheory.ShaFiniteness.spread`.

Typical use:
```
open BSD SF HW.AR
variable {L : Type*} [RankLat L] {d : Deg L ℝ} (h : d.EBase)
include h in
example {x : F L} (hx : d.FinReg x) (t : ℝ) :
    d.fd (shift x t) = d.fd x + t * d.deg ⊤ :=
  h.fd_shift (h.adm hx) t
```
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {L V W : Type*} [RankLat L]
variable {d e : Deg L V} {x y : F L}

section FinReg

lemma FinReg.reg (hx : d.FinReg x) (t : ℝ) : d.Reg (cut x t) := hx.mem t

-- Keep FinReg wrapper for dot notation
lemma FinReg.shift (hx : d.FinReg x) (a : ℝ) : d.FinReg (OAI.NumberTheory.HeckeWeil.AR.shift x a) :=
  SimpleOn.shift hx a

lemma FinReg.dil (hx : d.FinReg x) (a : ℝ) : d.FinReg (dil a x) :=
  SimpleOn.dil hx a

lemma FinReg.top (hx : d.FinReg x) : d.Reg ⊤ := hx.top_mem

lemma FinReg.bot (hx : d.FinReg x) : d.Reg ⊥ := hx.bot_mem

lemma FinReg.transfer (hx : d.FinReg x) {d' : Deg L W}
    (h : ∀ ⦃U⦄, d.Reg U → d'.Reg U) : d'.FinReg x :=
  ⟨hx.simple, fun t => h (hx.reg t)⟩

lemma finReg_congr {d' : Deg L W} (h : ∀ U, d.Reg U ↔ d'.Reg U) :
    d.FinReg x ↔ d'.FinReg x :=
  ⟨fun hx => hx.transfer fun _ => (h _).mp, fun hx => hx.transfer fun _ => (h _).mpr⟩

@[simp] lemma finReg_map (g : V → W) :
    (d.map g).FinReg x ↔ d.FinReg x := .rfl

@[simp] lemma finReg_add [Add V] : (d + e).FinReg x ↔ d.FinReg x ∧ e.FinReg x :=
  ⟨fun hx => ⟨hx.transfer fun _ h => h.1, hx.transfer fun _ h => h.2⟩,
    fun h => ⟨h.1.simple, fun t => ⟨h.1.reg t, h.2.reg t⟩⟩⟩

lemma Same.finReg (h : d.Same e) : d.FinReg x ↔ e.FinReg x :=
  finReg_congr h.iff

namespace EBase

variable [Add V] [Zero V] [LE V] (h : d.EBase)
include h

lemma isSublattice : IsSublattice {a | d.Reg a} where
  supClosed := fun _ hs _ ht => h.sup hs ht
  infClosed := fun _ hs _ ht => h.inf hs ht

lemma finReg_zero : d.FinReg 0 := by
  refine ⟨simple_zero, fun t => ?_⟩
  rw [cut_zero]
  split
  · exact h.top
  · exact h.bot

lemma finReg_anchor (a : ℝ) : d.FinReg (anchor a) := h.finReg_zero.shift _

lemma finReg_indic {U : L} (hr : d.Reg U) : d.FinReg (indic U) := by
  refine ⟨simple_ind _, fun t => ?_⟩
  rw [indic, cut_ind]
  split_ifs
  · exact h.top
  · exact hr
  · exact h.bot

lemma finReg_cadd (hx : d.FinReg x) (hy : d.FinReg y) : d.FinReg (cadd x y) :=
  hx.cadd hy h.isSublattice

lemma finReg_chord (hx : d.FinReg x) (hy : d.FinReg y) (t : I) : d.FinReg (chord x y t) :=
  hx.chord hy h.isSublattice _

end EBase

end FinReg

section

variable [NormedAddCommGroup V] [NormedAddCommGroup W]

lemma slab_add (d e : Deg L V) (x : F L) :
    (d + e).slab x = fun t => d.slab x t + e.slab x t := by
  funext t
  have h (U) : (d + e).deg U = d.deg U + e.deg U := rfl
  simp only [slab, h]
  split <;> abel

lemma slab_eq (hb : d.deg ⊥ = 0) (x : F L) (t : ℝ) :
    d.slab x t = d.deg (cut x t) - d.deg (cut (0 : F L) t) := by
  rw [slab, cut_zero]
  split
  · rfl
  · rw [hb]

lemma integrable_slab (hb : d.deg ⊥ = 0) (hx : Simple x) : Integrable (d.slab x) := by
  obtain ⟨a,b,hab⟩ := hx.capped
  have hi : IntegrableOn (d.slab x) (Ioc (min a 0) (max b 0)) volume := by
    rw [funext (slab_eq hb x)]
    exact Integrable.sub (hx.cutFunc.map d.deg).integrable_of_isFiniteMeasure
      ((simple_zero (X := F L)).cutFunc.map d.deg).integrable_of_isFiniteMeasure
  refine hi.integrable_of_forall_notMem_eq_zero ?_
  intro t ht
  change InCap a b x at hab
  rcases not_and_or.mp ht with hl|hr
  · obtain ⟨ha,ht0⟩ := le_min_iff.mp (not_lt.mp hl)
    rw [slab, ite_eq_left ht0, hab.cut_top ha, sub_self]
  · obtain ⟨hb',ht0⟩ := max_lt_iff.mp (not_le.mp hr)
    rw [slab, ite_eq_right ht0.not_ge, hab.cut_bot hb', hb, sub_self]

lemma FinReg.adm_of_bot (hx : d.FinReg x) (hb : d.deg ⊥ = 0) : d.Adm x :=
  ⟨.of_forall hx.reg, integrable_slab hb hx.simple⟩

lemma Adm.add (hd : d.Adm x) (he : e.Adm x) : (d + e).Adm x :=
  ⟨hd.ae.and he.ae, by rw [slab_add]; exact hd.integrable.add he.integrable⟩

lemma Adm.slab_congr (hx : d.Adm x)
    (he : ∀ ⦃U⦄, d.Reg U → d.deg U = e.deg U)
    (ht : d.deg ⊤ = e.deg ⊤) : d.slab x =ᵐ[volume] e.slab x := by
  filter_upwards [hx.ae] with t ht'
  rw [slab, slab, he ht', ht]

lemma Adm.transfer (hx : d.Adm x)
    (h : ∀ ⦃U⦄, d.Reg U → e.Reg U)
    (he : ∀ ⦃U⦄, d.Reg U → d.deg U = e.deg U)
    (ht : d.deg ⊤ = e.deg ⊤) : e.Adm x :=
  ⟨hx.ae.mono (fun _ hu => h hu), hx.integrable.congr (hx.slab_congr he ht)⟩

lemma Same.adm (h : d.Same e) (ht : d.Reg ⊤) : d.Adm x ↔ e.Adm x :=
  ⟨fun hx => hx.transfer (fun _ => (h.iff _).mp) (fun _ => h.eq) (h.eq ht),
    fun hx => hx.transfer (fun _ => (h.iff _).mpr)
      (fun _ hu => (h.eq ((h.iff _).mpr hu)).symm) (h.eq ht).symm⟩

lemma slab_shift (hb : d.deg ⊥ = 0) (x : F L) (a : ℝ) :
    d.slab (OAI.NumberTheory.HeckeWeil.AR.shift x a) = fun t => d.slab x (t - a) + d.slab (anchor a) t := by
  funext t
  rw [slab_eq hb, slab_eq hb, slab_eq hb, cut_shift, anchor, cut_shift]
  abel

lemma slab_dil (d : Deg L V) {a : ℝ} (ha : 0 < a) (x : F L) :
    d.slab (dil a x) = fun t => d.slab x (t/a) := by
  funext t
  simp only [slab, cut_dil ha, div_le_iff₀ ha, zero_mul]

lemma Adm.shift_of_bot (hx : d.Adm x) (hb : d.deg ⊥ = 0) (a : ℝ) :
    d.Adm (OAI.NumberTheory.HeckeWeil.AR.shift x a) where
  ae := by
    simp_rw [cut_shift]
    exact (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae hx.ae
  integrable := by
    rw [slab_shift hb]
    exact (hx.integrable.comp_sub_right a).add (integrable_slab hb (simple_anchor _))

lemma Adm.dil_pos (hx : d.Adm x) {a : ℝ} (ha : 0 < a) :
    d.Adm (dil a x) where
  ae := by
    simp_rw [cut_dil ha, div_eq_inv_mul]
    exact (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero ha.ne')).ae hx.ae
  integrable := by
    rw [slab_dil d ha]
    exact hx.integrable.comp_div ha.ne'

namespace EBase

variable [LE V] (h : d.EBase)
include h

lemma adm (hx : d.FinReg x) : d.Adm x := hx.adm_of_bot h.deg_bot

lemma adm_zero : d.Adm 0 := h.adm h.finReg_zero

lemma adm_indic {U : L} (hr : d.Reg U) : d.Adm (indic U) :=
  h.adm (h.finReg_indic hr)

lemma adm_shift (hx : d.Adm x) (a : ℝ) : d.Adm (OAI.NumberTheory.HeckeWeil.AR.shift x a) :=
  hx.shift_of_bot h.deg_bot a

lemma adm_dil (hx : d.Adm x) (a : ℝ) : d.Adm (dil a x) := by
  rcases le_or_gt a 0 with ha|ha
  · rw [dil_nonpos ha]; exact h.adm_zero
  · exact hx.dil_pos ha

end EBase

variable [NormedSpace ℝ V] [NormedSpace ℝ W]

lemma slab_map (d : Deg L V) (φ : V →L[ℝ] W) (x : F L) :
    (d.map φ).slab x = fun t => φ (d.slab x t) := by
  funext t
  simp only [slab, map_sub, apply_ite φ, map_zero]
  rfl

lemma Adm.map (hx : d.Adm x) (φ : V →L[ℝ] W) : (d.map φ).Adm x :=
  ⟨hx.ae, by rw [slab_map]; exact φ.integrable_comp hx.integrable⟩

lemma Adm.fd_congr (hx : d.Adm x)
    (he : ∀ ⦃U⦄, d.Reg U → d.deg U = e.deg U)
    (ht : d.deg ⊤ = e.deg ⊤) : d.fd x = e.fd x :=
  integral_congr_ae (hx.slab_congr he ht)

lemma FinReg.fd_congr (hx : d.FinReg x)
    (he : ∀ ⦃U⦄, d.Reg U → d.deg U = e.deg U) : d.fd x = e.fd x := by
  refine integral_congr_ae (.of_forall fun t => ?_)
  rw [slab, slab, he (hx.reg t), he hx.top]

lemma fd_add (hd : d.Adm x) (he : e.Adm x) : (d + e).fd x = d.fd x + e.fd x := by
  rw [fd, slab_add, integral_add hd.integrable he.integrable]
  rfl

lemma fd_zero_of_bot (hb : d.deg ⊥ = 0) : d.fd 0 = 0 := by
  simp [fd, slab_eq hb]

lemma fd_dil_of_bot (hb : d.deg ⊥ = 0) {a : ℝ} (ha : 0 ≤ a) (x : F L) :
    d.fd (dil a x) = a • d.fd x := by
  rcases ha.eq_or_lt with ha0|ha'
  · rw [← ha0, dil_nonpos le_rfl, fd_zero_of_bot hb, zero_smul]
  rw [fd, slab_dil d ha', Measure.integral_comp_div, abs_of_nonneg ha]
  rfl

variable [CompleteSpace V] [CompleteSpace W]

lemma fd_map_of_integrable (hx : Integrable (d.slab x)) (φ : V →L[ℝ] W) :
    (d.map φ).fd x = φ (d.fd x) := by
  rw [fd, slab_map, φ.integral_comp_comm hx]
  rfl

lemma Adm.fd_map (hx : d.Adm x) (φ : V →L[ℝ] W) : (d.map φ).fd x = φ (d.fd x) :=
  fd_map_of_integrable hx.integrable _

lemma fd_eq_spread (d : Deg L ℝ) (x : F L) : d.fd x = spread d.deg x := rfl

lemma fd_indic_of_bot (hb : d.deg ⊥ = 0) (U : L) : d.fd (indic U) = d.deg U := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun φ => ?_
  rw [← fd_map_of_integrable (integrable_slab hb (simple_ind _)) φ, fd_eq_spread]
  exact spread_ind (X := F L)
    (show (d.map φ).deg ⊥ = 0 from (congrArg φ hb).trans (map_zero φ)) U

lemma fd_anchor_of_bot (hb : d.deg ⊥ = 0) (a : ℝ) :
    d.fd (anchor a) = a • d.deg ⊤ := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun φ => ?_
  rw [← fd_map_of_integrable (integrable_slab hb (simple_anchor _)) φ, fd_eq_spread, map_smul]
  exact spread_anchor (show (d.map φ).deg ⊥ = 0 from (congrArg φ hb).trans (map_zero φ)) a

lemma Adm.fd_shift_of_bot (hx : d.Adm x) (hb : d.deg ⊥ = 0) (a : ℝ) :
    d.fd (OAI.NumberTheory.HeckeWeil.AR.shift x a) = d.fd x + a • d.deg ⊤ := by
  rw [fd, slab_shift hb, integral_add (hx.integrable.comp_sub_right a)
    (integrable_slab hb (simple_anchor _)), integral_sub_right_eq_self, ← fd_anchor_of_bot hb]
  rfl

namespace EBase

section

variable [LE V] (h : d.EBase)
include h

omit [CompleteSpace V] in
lemma fd_zero : d.fd 0 = 0 := fd_zero_of_bot h.deg_bot

omit [CompleteSpace V] in
lemma fd_dil {a : ℝ} (ha : 0 ≤ a) (x : F L) : d.fd (dil a x) = a • d.fd x :=
  fd_dil_of_bot h.deg_bot ha x

lemma fd_indic (U : L) : d.fd (indic U) = d.deg U := fd_indic_of_bot h.deg_bot U

lemma fd_anchor (a : ℝ) : d.fd (anchor a) = a • d.deg ⊤ := fd_anchor_of_bot h.deg_bot a

lemma fd_shift (hx : d.Adm x) (a : ℝ) :
    d.fd (OAI.NumberTheory.HeckeWeil.AR.shift x a) = d.fd x + a • d.deg ⊤ :=
  hx.fd_shift_of_bot h.deg_bot a

end

variable {d : Deg L ℝ} (h : d.EBase)
include h

lemma le_fd_cadd (hx : d.FinReg x) (hy : d.FinReg y) :
    d.fd x + d.fd y ≤ d.fd (cadd x y) :=
  hx.le_spread_cadd hy h.isSublattice h.deg_bot (fun _ hu _ hv => h.supermod hu hv)

lemma le_fd_chord (hx : d.FinReg x) (hy : d.FinReg y) (t : I) :
    (1 - (t : ℝ)) * d.fd x + t * d.fd y ≤ d.fd (chord x y t) :=
  hx.le_spread_chord hy h.isSublattice h.deg_bot (fun _ hu _ hv => h.supermod hu hv) t

end EBase

end

section

variable {d e : Deg L ℝ}

lemma Adm.fd_mono (hx : d.Adm x) (hx' : e.Adm x)
    (he : ∀ ⦃U⦄, d.Reg U → d.deg U ≤ e.deg U)
    (ht : d.deg ⊤ = e.deg ⊤) : d.fd x ≤ e.fd x := by
  refine integral_mono_ae hx.integrable hx'.integrable ?_
  filter_upwards [hx.ae] with t ht'
  rw [slab, slab, ht]
  gcongr
  exact he ht'

end

@[simp] lemma finReg_zero_degree [Zero V] : (0 : Deg L V).FinReg x ↔ Simple x :=
  ⟨fun h => h.simple, fun h => ⟨h, fun _ => trivial⟩⟩

@[simp] lemma slab_zero_degree [AddCommGroup V] (x : F L) :
    (0 : Deg L V).slab x = 0 := by
  funext t
  change 0 - (if t ≤ 0 then 0 else 0) = (0 : V)
  simp

@[simp] lemma adm_zero_degree [NormedAddCommGroup V] (x : F L) : (0 : Deg L V).Adm x :=
  ⟨.of_forall (fun _ => trivial), by simp⟩

@[simp] lemma fd_zero_degree [NormedAddCommGroup V] [NormedSpace ℝ V] (x : F L) :
    (0 : Deg L V).fd x = 0 := by simp [fd]

lemma EBase.zero [Add V] [Zero V] [Preorder V] : (0 : Deg L V).EBase where
  bot := trivial
  top := trivial
  inf _ _ := trivial
  sup _ _ := trivial
  deg_bot := rfl
  supermod _ _ := le_rfl

lemma EBase.map [Add V] [Zero V] [Preorder V] [Add W] [Zero W] [Preorder W]
    (h : d.EBase) (g : V → W)
    (hzero : g 0 = 0) (hadd : ∀ a b, g (a + b) = g a + g b)
    (hmono : Monotone g) : (d.map g).EBase where
  bot := h.bot
  top := h.top
  inf := h.inf
  sup := h.sup
  deg_bot := (congrArg g h.deg_bot).trans hzero
  supermod hx hy := by
    change g _ + g _ ≤ g _ + g _
    rw [← hadd, ← hadd]
    exact hmono (h.supermod hx hy)

lemma EBase.add [AddCommMonoid V] [PartialOrder V] [IsOrderedAddMonoid V]
    (h : d.EBase) (k : e.EBase) : (d + e).EBase where
  bot := ⟨h.bot, k.bot⟩
  top := ⟨h.top, k.top⟩
  inf hx hy := ⟨h.inf hx.1 hy.1, k.inf hx.2 hy.2⟩
  sup hx hy := ⟨h.sup hx.1 hy.1, k.sup hx.2 hy.2⟩
  deg_bot := by
    change d.deg ⊥ + e.deg ⊥ = _
    rw [h.deg_bot, k.deg_bot, add_zero]
  supermod {x y} hx hy := by
    change d.deg x + e.deg x + (d.deg y + e.deg y)
      ≤ d.deg (x ⊓ y) + e.deg (x ⊓ y) + (d.deg (x ⊔ y) + e.deg (x ⊔ y))
    rw [add_add_add_comm, add_add_add_comm (d.deg (x ⊓ y)) (e.deg (x ⊓ y))]
    exact add_le_add (h.supermod hx.1 hy.1) (k.supermod hx.2 hy.2)

end OAI.NumberTheory.BSD.RADCOM.Deg
