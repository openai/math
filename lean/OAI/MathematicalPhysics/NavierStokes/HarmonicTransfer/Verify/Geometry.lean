module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Verify.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Verify.Stitch
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Single-layer verification: geometry

The physical partition, its common boundary, one-sided density.
-/

open OAI.Analysis.AsymptoticField SmoothRepresentative
open OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Verify

open Set Filter Function
open Analysis.AsymptoticField Endpoint
open scoped Topology FastCol

abbrev cell {X : Type} [Norm X] (a : ℝ) : Set X := {v | ‖v‖ ≤ Real.exp a}

theorem cell_mono {X : Type} [Norm X] {a b} (h : a ≤ b) :
    (cell a : Set X) ⊆ cell b := fun _ hx => hx.trans (Real.exp_le_exp.mpr h)

theorem cell_zero {X : Type} [NormedAddCommGroup X] {C} : (0 : X) ∈ cell C :=
  norm_zero.trans_le (Real.exp_pos _).le

variable [Scale]
variable {T : 𝓡} {C R : ℝ} {d : Trial}
variable {t : 𝓡} {a : AsymptoticVector3}

/-- Bundle numerical hypotheses. -/
structure Good (T : 𝓡) (C R : ℝ) (d : Trial) : Prop extends Valid T C R d where
  pos : 0 < C
  room : 1000 * C < R

abbrev ST := 𝓡 × AsymptoticVector3
abbrev dom (T : 𝓡) (R : ℝ) := times T ×ˢ region R

abbrev thin (R : ℝ) := cyl R (Ioo 0 1)

theorem jetSnd {p : ST} : PositiveOrderJetBound (cell C) Prod.snd p (cell C) :=
  positiveOrderJetBound_snd cell_zero (fun v hv => (norm_snd_le v).trans hv)

namespace Trial
variable (d)
abbrev coreSet := core d.X d.ε
abbrev slabDom (R : ℝ) := d.I ×ˢ d.slab R
abbrev path := along (uncurry d.Y)
def wet (T : 𝓡) (R : ℝ) := d.path '' (times T ×ˢ layer R)
def dry (T : 𝓡) (R : ℝ) : Set ST :=
  {p | p.1 ∈ times T ∧ p.2 ∈ d.vacuum R p.1}
end Trial

theorem regular_rad : Regular rad := by unfold rad; fun_prop
theorem ni_rad : NearlyInternal rad := regular_rad.ni

theorem openRegion : OpenRep (region R) := by
  simpa only [region, Metric.ball, dist_zero_right] using OpenRep.ball
    (0 : AsymptoticVector3) (Real.exp R)

theorem openCyl {J} (hj : OpenRep J) : OpenRep (cyl R J) :=
  openRegion.inter (hj.preimage ni_rad)

theorem openTimes : OpenRep (times T) := .Ioo ..

theorem openI : OpenRep d.I := .Ioo ..

theorem openDom : OpenRep (dom T R) := openTimes.prod openRegion

theorem openSlab : OpenRep (d.slab R) := openCyl (.Ioo ..)

theorem openSlabDom : OpenRep (d.slabDom R) := openI.prod openSlab

theorem thinLayer : thin R ⊆ layer R := fun _ h => ⟨h.1, Ioo_subset_Icc_self h.2⟩

theorem faceLayer : faces R ⊆ layer R := by
  intro x hx
  refine ⟨hx.1, show rad x ∈ Icc 0 1 from ?_⟩
  have : rad x = 0 ∨ rad x = 1 := hx.2
  rcases this with e | e <;> simp [e]

theorem face_not_thin (ha : a ∈ faces R) : a ∉ thin R := by
  intro hi
  have : rad a = 0 ∨ rad a = 1 := ha.2
  exact this.elim hi.2.1.ne' hi.2.2.ne

theorem layer_not_thin (ha : a ∈ layer R) (he : a ∉ thin R) : a ∈ faces R := by
  refine ⟨ha.1, ?_⟩
  rcases ha.2.1.eq_or_lt with h | h
  · exact .inl h.symm
  exact .inr (ha.2.2.eq_or_lt.resolve_right fun g => he ⟨ha.1, h, g⟩)

theorem region_add {a b : AsymptoticVector3} (ha : a ∈ region R)
    (hb : b ∈ region R) : a + b ∈ region R :=
  um_add_lt ha hb

namespace Good

variable (h : Good T C R d)
include h

theorem lt : C < R := by linarith [h.pos, h.room]

theorem region_of (ha : a ∈ cell C) : a ∈ region R :=
  ha.trans_lt (Real.exp_lt_exp.mpr h.lt)

theorem wider : layer R ⊆ d.slab R := fun _ ha =>
  ⟨ha.1, lt_of_lt_of_le (neg_neg_of_pos h.width) ha.2.1,
    ha.2.2.trans_lt (lt_add_of_pos_right _ h.width)⟩

theorem finalI (ht : t ∈ times T) : t ∈ d.I := (h.final ht).1

theorem slab (ht : t ∈ times T) (ha : a ∈ layer R) : (t, a) ∈ d.slabDom R :=
  ⟨h.finalI ht, h.wider ha⟩

theorem shift (ht : t ∈ d.I) (ha : a ∈ d.slab R) :
    d.Y t a - a ∈ cell C :=
  (h.chart.jet (t, a) ⟨ht, ha⟩).bound [] (by simp)

theorem region_path (ht : t ∈ d.I) (ha : a ∈ layer R) : d.Y t a ∈ region R := by
  simpa only [sub_add_cancel] using region_add (h.region_of (h.shift ht (h.wider ha))) ha.1

theorem regY : RegularOn (uncurry d.Y) (d.slabDom R) := by
  simpa only [sub_add_cancel] using! h.chart.reg.add RegularOn.id.snd

theorem regPath : RegularOn d.path (d.slabDom R) :=
  RegularOn.id.fst.prod h.regY

theorem jetY {p} (hp : p ∈ d.slabDom R) :
    PositiveOrderJetBound (cell (-C)) (uncurry d.Y) p (cell C) := by
  simpa only [sub_add_cancel] using! (h.chart.jet p hp).map.add
    (jetSnd.mono (cell_mono (neg_le_self h.pos.le))) (fun _ hx _ hy => um_add hx hy)

theorem fiber {p} (hp : p ∈ d.slabDom R) : FiberJet (Real.exp C) (uncurry d.Y) p :=
  ⟨Real.one_le_exp h.pos.le, by rw [← Real.exp_neg]; exact h.jetY hp,
    by rw [← Real.exp_neg]; exact h.jac _ hp.1 _ hp.2⟩

theorem image {S} (ho : OpenRep S) (hs : S ⊆ d.slabDom R) : OpenRep (d.path '' S) :=
  OpenRep.image_of_reg ho (h.regPath.mono hs) (fun _ hp => (h.fiber (hs hp)).bij)

theorem inj : InjOn d.path (d.slabDom R) := by
  rintro ⟨t, x⟩ hx ⟨s, y⟩ hy e
  have : t = s := congrArg Prod.fst e
  subst s
  congr
  exact h.injective _ hx.1 hx.2 hy.2 (congrArg Prod.snd e)

/-! ## Partition -/

theorem faceVac (ht : t ∈ d.I) (ha : a ∈ faces R) : d.Y t a ∈ d.vacuum R t := by
  refine ⟨h.region_path ht (faceLayer ha), ?_⟩
  rintro ⟨b, hb, e⟩
  have := h.injective _ ht (h.wider (thinLayer hb)) (h.wider (faceLayer ha)) e
  subst b
  exact face_not_thin ha hb

theorem seam : d.wet T R ∩ d.dry T R = d.path '' (times T ×ˢ faces R) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨p, hp, rfl⟩, hd⟩
    exact ⟨p, ⟨hp.1, layer_not_thin hp.2 fun g => hd.2.2 ⟨_, g, rfl⟩⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p, ⟨hp.1, faceLayer hp.2⟩, rfl⟩, hp.1, h.faceVac (h.finalI hp.1) hp.2⟩

theorem strictWet :
    dom T R \ d.dry T R = d.path '' (times T ×ˢ thin R) := by
  apply Subset.antisymm
  · rintro ⟨t, x⟩ ⟨hp, hd⟩
    have : x ∈ d.Y t '' thin R := not_not.mp fun hn => hd ⟨hp.1, hp.2, hn⟩
    obtain ⟨a, ha, rfl⟩ := this
    exact ⟨(t, a), ⟨hp.1, ha⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨hp.1, h.region_path (h.finalI hp.1) (thinLayer hp.2)⟩, fun g =>
      g.2.2 ⟨_, hp.2, rfl⟩⟩

-- Relative closedness, despite working only up to radius R.
-- A potential preimage of x has to be x+b with b in a fixed KSet K.
-- Conversely we can test every such b: x+b is still in the region.
private theorem strictDry : OpenRep (dom T R \ d.wet T R) := by
  obtain ⟨K, hK, hlo, hhi⟩ := exists_kSet_between_balls
    (0 : AsymptoticVector3) (Real.exp_lt_exp.mpr h.lt)
  let shift (q : ST × AsymptoticVector3) : ST := (q.1.1, q.1.2 + q.2)
  let U : Set (ST × AsymptoticVector3) :=
    {q | rad (shift q).2 ∉ Icc 0 1} ∪
      ((shift ⁻¹' d.slabDom R) ∩ {q | uncurry d.Y (shift q) - q.1.2 ≠ 0})
  have hU : OpenRep U := by
    have hn : NearlyInternal shift := by unfold shift; fun_prop
    apply OpenRep.union
    · exact kSet_Icc.cSet.openRep_compl.preimage (ni_rad.after hn.snd)
    · exact (openSlabDom.preimage hn).inter_preimage
        ((h.regY.ni.comp (hn.mono (subset_univ _)) (mapsTo_preimage _ _)).sub
          NearlyInternalOn.id.fst.snd) (OpenRep.compl_singleton 0)
  have he : dom T R \ d.wet T R = dom T R ∩ {p | ∀ b ∈ K, (p, b) ∈ U} := by
    apply Subset.antisymm
    · rintro p ⟨hp, hn⟩
      refine ⟨hp, fun b hb => or_iff_not_imp_left.mpr fun g => ?_⟩
      have ha : p.2 + b ∈ layer R :=
        ⟨region_add hp.2 (mem_ball_zero_iff.mp (hhi hb)), not_not.mp g⟩
      exact ⟨h.slab hp.1 ha, fun e =>
        hn ⟨(p.1, p.2 + b), ⟨hp.1, ha⟩, Prod.ext rfl (sub_eq_zero.mp e)⟩⟩
    · rintro p ⟨hp, hu⟩
      refine ⟨hp, ?_⟩
      rintro ⟨⟨t, a⟩, ⟨ht, ha⟩, rfl⟩
      let b := a - d.Y t a
      have hb : b ∈ K := by
        apply hlo
        rw [show b = -(d.Y t a - a) from (neg_sub ..).symm, mem_closedBall_zero_iff, norm_neg]
        exact h.shift (h.finalI ht) (h.wider ha)
      have hs : d.Y t a + b = a := add_sub_cancel ..
      rcases hu b hb with e | e
      · exact e (show rad (d.Y t a + b) ∈ Icc 0 1 by rw [hs]; exact ha.2)
      · exact e.2 (show d.Y t (d.Y t a + b) - d.Y t a = 0 by rw [hs, sub_self])
  rw [he]
  exact openDom.inter (OpenRep.forall_compact hK hU)

theorem split : Split (dom T R) (d.wet T R) (d.dry T R) := by
  refine ⟨?_, h.strictDry, ?_, openDom.isOpen⟩
  · apply Subset.antisymm
    · rintro p (⟨q, hq, rfl⟩ | hp)
      · exact ⟨hq.1, h.region_path (h.finalI hq.1) hq.2⟩
      · exact ⟨hp.1, hp.2.1⟩
    · intro p hp
      apply or_iff_not_imp_right.mpr
      intro hn
      have : p ∈ dom T R \ d.dry T R := ⟨hp, hn⟩
      rw [h.strictWet] at this
      obtain ⟨q, hq, rfl⟩ := this
      exact ⟨q, ⟨hq.1, thinLayer hq.2⟩, rfl⟩
  · rw [h.strictWet]
    exact h.image (openTimes.prod (openCyl (.Ioo ..)))
      (fun _ hp => h.slab hp.1 (thinLayer hp.2))

end Good

/-! ## Density from both sides -/

theorem drad (w) :
    dirDerivWithin univ w rad a = 2 * (a 0 * w 0 + a 1 * w 1) := by
  unfold rad
  chain_cd
  norm_num
  ring

theorem radius (ha : a ∈ faces R) : 1 ≤ a 0 ^ 2 + a 1 ^ 2 :=
  sub_nonneg.mp (faceLayer ha).2.1

theorem drad_ne (ha : a ∈ faces R) : dirDerivWithin univ a rad a ≠ 0 := by
  rw [drad, ← sq, ← sq]
  exact mul_ne_zero (by norm_num) (zero_lt_one.trans_le (radius ha)).ne'

private theorem around (ha : a ∈ faces R) :
    (∃ᶠ b in 𝓝 a, rad b ∈ Ioo 0 1) ∧ (∃ᶠ b in 𝓝 a, rad b ∉ Icc 0 1) := by
  have hm : map rad (𝓝 a) = 𝓝 (rad a) := by
    apply (regular_rad.regAt univ_mem).hasStrictFDerivAt.map_nhds_eq_of_surj
    refine LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero (fun e => drad_ne ha ?_))
    rw [dirDerivWithin_univ]
    exact DFunLike.congr_fun e a
  have eq (J) : (∃ᶠ b in 𝓝 a, rad b ∈ J) ↔ rad a ∈ closure J := by
    rw [mem_closure_iff_frequently, ← hm, frequently_map]
  refine ⟨(eq _).mpr ?_, (eq (Icc 0 1)ᶜ).mpr ?_⟩
  · rw [closure_Ioo zero_ne_one]; exact (faceLayer ha).2
  · rw [closure_compl, interior_Icc]; exact fun e => face_not_thin ha ⟨ha.1, e⟩

def Trial.rim (d : Trial) := rad ⁻¹' (Iio d.ε ∪ Ioi (1 - d.ε))
def Trial.collar (d : Trial) (T : 𝓡) (R : ℝ) :=
  d.path '' (times T ×ˢ (thin R ∩ d.rim))

theorem openRim : OpenRep d.rim :=
  ((OpenRep.Iio _).union (.Ioi _)).preimage ni_rad

theorem rim_out (ha : a ∈ d.rim) : a ∉ d.coreSet :=
  fun g => ha.elim (fun h => h.not_ge g.2.1) (fun h => h.not_ge g.2.2)

theorem collar_wet : d.collar T R ⊆ d.wet T R :=
  image_mono (fun _ hp => ⟨hp.1, thinLayer hp.2.1⟩)

namespace Good

variable (h : Good T C R d)
include h

theorem collarOpen : IsOpen (d.collar T R) :=
  (h.image (openTimes.prod ((openCyl (.Ioo ..)).inter openRim))
    (fun _ hp => h.slab hp.1 (thinLayer hp.2.1))).isOpen

theorem rim_face (ha : a ∈ faces R) : a ∈ d.rim := by
  have hp := (cpowN_pos _).trans_le h.buffer.1
  have : rad a = 0 ∨ rad a = 1 := ha.2
  change rad a < _ ∨ _ < rad a
  rcases this with e | e <;> rw [e]
  · exact .inl hp
  · exact .inr (sub_lt_self _ hp)

private theorem through (ht : t ∈ times T) (ha : a ∈ layer R) :
    ContinuousAt (fun b => d.path (t, b)) a :=
  (h.fiber (h.slab ht ha)).joint.reg.holdLeft.diff.continuousAt

theorem collarDense {p} (hp : p ∈ d.wet T R ∩ d.dry T R) :
    ∃ᶠ y in 𝓝 p, y ∈ d.collar T R := by
  rw [h.seam] at hp
  obtain ⟨⟨t, a⟩, ⟨ht, ha⟩, rfl⟩ := hp
  apply (h.through ht (faceLayer ha)).tendsto.frequently
  have he : ∀ᶠ b in 𝓝 a, b ∈ region R ∩ d.rim :=
    (openRegion.inter openRim).isOpen.mem_nhds ⟨ha.1, h.rim_face ha⟩
  exact ((around ha).1.and_eventually he).mono fun b hb =>
    ⟨(t, b), ⟨ht, ⟨hb.2.1, hb.1⟩, hb.2.2⟩, rfl⟩

theorem dryDense {p} (hp : p ∈ d.dry T R) :
    ∃ᶠ y in 𝓝 p, ∀ᶠ z in 𝓝 y, z ∈ d.dry T R := by
  have hd := h.split.swap.subset hp
  suffices hf : ∃ᶠ y in 𝓝 p, y ∈ dom T R \ d.wet T R by
    refine hf.mono fun y hy => ?_
    filter_upwards [h.split.left.isOpen.mem_nhds hy] with z hz
    exact (h.split.union.symm.subset hz.1).resolve_left hz.2
  by_cases hw : p ∈ d.wet T R
  · have he : p ∈ d.wet T R ∩ d.dry T R := ⟨hw, hp⟩
    rw [h.seam] at he
    obtain ⟨⟨t, a⟩, ⟨ht, ha⟩, rfl⟩ := he
    have htend := (h.through ht (faceLayer ha)).tendsto
    apply htend.frequently
    have hev : ∀ᶠ b in 𝓝 a, b ∈ d.slab R ∧ d.path (t, b) ∈ dom T R :=
      inter_mem (openSlab.isOpen.mem_nhds (h.wider (faceLayer ha)))
        (htend (openDom.isOpen.mem_nhds hd))
    refine ((around ha).2.and_eventually hev).mono fun b hb => ⟨hb.2.2, ?_⟩
    rintro ⟨q, hq, e⟩
    have : q = (t, b) := h.inj (h.slab hq.1 hq.2) ⟨h.finalI ht, hb.2.1⟩ e
    subst q
    exact hb.1 hq.2.2
  · exact fun hn => hn.self_of_nhds ⟨hd, hw⟩

theorem origin (ht : t ∈ times T) : ∀ᶠ z in 𝓝 (t, 0), z ∈ d.dry T R := by
  have h₀ : (t, 0) ∈ dom T R \ d.wet T R := by
    refine ⟨⟨ht, h.region_of cell_zero⟩, ?_⟩
    rintro ⟨q, hq, e⟩
    have he : d.Y q.1 q.2 = 0 := congrArg Prod.snd e
    have := h.outside _ hq.1 _ hq.2
    rw [he, zero_dotProduct] at this
    exact (by norm_num : (0 : 𝓡) < 1 / 2).not_ge this
  filter_upwards [h.split.left.isOpen.mem_nhds h₀] with z hz
  exact (h.split.union.symm.subset hz.1).resolve_left hz.2

end Good

/-! ## Finite labels -/

theorem rad_bound (ha : rad a ≤ 1) : ‖a 0‖ ≤ 1 ∧ ‖a 1‖ ≤ 1 := by
  have aux (x : 𝓡) (he : x ^ 2 ≤ 2) : ‖x‖ ≤ 1 := by
    have h := norm_mono (sq_nonneg _) he
    rw [norm_pow, norm_ofNat_col] at h
    nlinarith only [h]
  unfold rad at ha
  exact ⟨aux _ (by linarith [sq_nonneg (a 1)]), aux _ (by linarith [sq_nonneg (a 0)])⟩

namespace Good

variable (h : Good T C R d)
include h

theorem label_bound (ha : a ∈ labels d.X) : a ∈ cell C := by
  obtain ⟨h₀, h₁⟩ := rad_bound ha.2.2.le
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro i
  cases i using cases_fin_three
  · exact h₀.trans (Real.one_le_exp h.pos.le)
  · exact h₁.trans (Real.one_le_exp h.pos.le)
  · have := norm_mono (abs_nonneg _) (ha.1.le.trans h.length.2)
    rwa [norm_abs_eq_norm, norm_cpowN] at this

theorem labelled (ha : a ∈ labels d.X) : a ∈ layer R :=
  thinLayer ⟨h.region_of (h.label_bound ha), ha.2⟩

theorem particle_jet (ht : t ∈ times T) (ha : a ∈ labels d.X) :
    JetBound (cell (-C)) (uncurry d.Y) (t, a) (Real.exp C) := by
  apply (h.jetY (h.slab ht (h.labelled ha))).cjet
  simpa only [sub_add_cancel] using! um_add
    (h.shift (h.finalI ht) (h.wider (h.labelled ha))) (h.label_bound ha)

end Good

end HarmonicTransfer.Verify

end

end OAI.MathematicalPhysics.NavierStokes
