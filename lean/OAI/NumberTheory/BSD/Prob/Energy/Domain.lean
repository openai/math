module

public import OAI.NumberTheory.BSD.Prob.Energy.Closed
import OAI.NumberTheory.BSD.Prob.Energy.Graph
import OAI.NumberTheory.ShaFiniteness.Flags.Spread
import OAI.NumberTheory.BSD.Prob.Degree.Ops

/-!
# Operations and the regular flag domain

* Shift/scale
* Lattice operations for relatively usc finite degrees
* Concavity on chords for closed finite degrees
* Splitting regularity at a sum of two degrees
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open MeasureTheory Set Filter HeckeWeil.AR ShaFiniteness
open scoped unitInterval Topology

variable {L : Type*} [RankLat L] (D : Degree L)
variable {P Q : F L} {b : ℝ} {x : L}

variable {D}

lemma Regular.dil (hp : D.Regular P) (a : ℝ) : D.Regular (dil a P) := by
  rcases le_or_gt a 0 with ha|ha
  · rw [dil_nonpos ha]; exact D.simple_zero.regular
  constructor
  · filter_upwards [(Measure.quasiMeasurePreserving_smul volume
      (inv_ne_zero ha.ne')).ae hp.reg] with t ht
    rwa [cut_dil ha, div_eq_inv_mul]
  · have e : layer D.d (HeckeWeil.AR.dil a P) = fun t => layer D.d P (t/a) := by
      ext t
      simp [layer, cut_dil ha, div_le_iff₀ ha]
    rw [e]
    exact hp.int.comp_div ha.ne'

private lemma layer_shift_eq (D : Degree L) (P : F L) (a : ℝ) :
    layer D.d (HeckeWeil.AR.shift P a) =
      fun t => layer D.d P (t-a) + layer D.d (anchor a : F L) t := by
  ext t
  simp only [layer_eq (X := F L) D.d_bot, anchor, cut_shift]
  abel

lemma Regular.shift (hp : D.Regular P) (a : ℝ) : D.Regular (HeckeWeil.AR.shift P a) := by
  constructor
  · simp only [cut_shift]
    exact (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae hp.reg
  · rw [layer_shift_eq]
    exact (hp.int.comp_sub_right a).add (D.simple_anchor a).regular.int

lemma Regular.spread_shift (hp : D.Regular P) (a : ℝ) :
    D.spread (HeckeWeil.AR.shift P a) = D.spread P + a * D.d ⊤ := by
  rw [← spread_anchor]
  unfold spread ShaFiniteness.spread
  rw [layer_shift_eq, integral_add (hp.int.comp_sub_right a) (D.simple_anchor a).regular.int,
    integral_sub_right_eq_self]

/-! ## Lattice operations -/

private lemma split_integrable {E : Degree L} (h : D.Finite) (k : E.Finite)
    (hp : ∀ᵐ t ∂volume, D.reg (cut P t))
    (hq : ∀ᵐ t ∂volume, E.reg (cut Q t))
    (mh : AEMeasurable (layer D.d P) volume)
    (mk : AEMeasurable (layer E.d Q) volume)
    {f : ℝ → ℝ} (hf : Integrable f)
    (hl : f ≤ᵐ[volume] fun t => layer D.d P t + layer E.d Q t) :
    D.Regular P ∧ E.Regular Q := by
  constructor
  · refine h.regular_of_le hp mh
      (hf.sub (@integrable_layer_pair (F L) inferInstance _ Q E.probe)) ?_
    filter_upwards [hq, hl] with t ht hlt
    exact sub_le_iff_le_add.mpr (hlt.trans (add_le_add le_rfl (k.supports.layer_le ht)))
  · refine k.regular_of_le hq mk
      (hf.sub (@integrable_layer_pair (F L) inferInstance _ P D.probe)) ?_
    filter_upwards [hp, hl] with t ht hlt
    exact sub_le_iff_le_add'.mpr (hlt.trans (add_le_add (h.supports.layer_le ht) le_rfl))

lemma Regular.layer_inf_sup (hp : D.Regular P) (hq : D.Regular Q) :
    ∀ᵐ t ∂volume, layer D.d P t + layer D.d Q t ≤
      layer D.d (P ⊓ Q) t + layer D.d (P ⊔ Q) t := by
  filter_upwards [hp.reg,hq.reg] with t ht hu
  simp only [layer, cut_inf, cut_sup, sub_add_sub_comm, sub_le_sub_iff_right]
  exact D.supermod ht hu

lemma Regular.spread_inf_sup (hp : D.Regular P) (hq : D.Regular Q)
    (hi : D.Regular (P ⊓ Q)) (hs : D.Regular (P ⊔ Q)) :
    D.spread P + D.spread Q ≤ D.spread (P ⊓ Q) + D.spread (P ⊔ Q) := by
  unfold spread ShaFiniteness.spread
  rw [← integral_add hp.int hq.int, ← integral_add hi.int hs.int]
  exact integral_mono_ae (hp.int.add hq.int) (hi.int.add hs.int) (hp.layer_inf_sup hq)

lemma Regular.inf_sup (hp : D.Regular P) (hq : D.Regular Q)
    (hc : D.RegularUSC) (h : D.Finite) :
    D.Regular (P ⊓ Q) ∧ D.Regular (P ⊔ Q) := by
  have hi : ∀ᵐ t ∂volume, D.reg (cut (P ⊓ Q) t) := by
    filter_upwards [hp.reg,hq.reg] with t ht hu; rw [cut_inf]; exact D.reg_inf ht hu
  have hs : ∀ᵐ t ∂volume, D.reg (cut (P ⊔ Q) t) := by
    filter_upwards [hp.reg,hq.reg] with t ht hu; rw [cut_sup]; exact D.reg_sup ht hu
  exact split_integrable h h hi hs (hc.aemeasurable_layer hi) (hc.aemeasurable_layer hs)
    (hp.int.add hq.int) (hp.layer_inf_sup hq)

/-! ## Concavity -/

private lemma cadd_mem_closure (hp : D.Regular P) (hq : D.Regular Q) :
    (cadd P Q, D.spread P + D.spread Q) ∈ closure D.flagHypo := by
  obtain ⟨f,hf,hft,hfu⟩ := hp.approx
  obtain ⟨g,hg,hgt,hgu⟩ := hq.approx
  apply mem_closure_of_tendsto
    ((hft.cadd hgt).prodMk_nhds (hfu.add hgu))
  exact .of_forall fun n =>
    ⟨((hf n).cadd (hg n)).regular, (hf n).le_spread_cadd (hg n)⟩

lemma Closed.regular_cadd (hc : D.Closed) (h : D.Finite)
    (hp : D.Regular P) (hq : D.Regular Q) :
    D.Regular (cadd P Q) ∧ D.spread P + D.spread Q ≤ D.spread (cadd P Q) :=
  (hc.isClosed_flagHypo h).closure_subset (cadd_mem_closure hp hq)

lemma RegularUSC.regular_cadd (hc : D.RegularUSC) (h : D.Finite)
    (hp : D.Regular P) (hq : D.Regular Q)
    (hr : ∀ᵐ t ∂volume, D.reg (cut (cadd P Q) t)) :
    D.Regular (cadd P Q) ∧ D.spread P + D.spread Q ≤ D.spread (cadd P Q) :=
  h.of_mem_closure_flagHypo hc (hr.mono fun _ => hc.extd) (cadd_mem_closure hp hq)

lemma Closed.regular_chord (hc : D.Closed) (h : D.Finite)
    (hp : D.Regular P) (hq : D.Regular Q) (t : I) :
    D.Regular (chord P Q t) ∧
      (1-(t : ℝ))*D.spread P + t*D.spread Q ≤ D.spread (chord P Q t) := by
  rw [chord_eq_cadd, ← spread_dil D _ (sub_nonneg.mpr t.2.2), ← spread_dil D _ t.2.1]
  exact hc.regular_cadd h (hp.dil _) (hq.dil _)

lemma RegularUSC.regular_chord (hc : D.RegularUSC) (h : D.Finite)
    (hp : D.Regular P) (hq : D.Regular Q) (t : I)
    (hr : ∀ᵐ s ∂volume, D.reg (cut (chord P Q t) s)) :
    D.Regular (chord P Q t) ∧
      (1-(t : ℝ))*D.spread P + t*D.spread Q ≤ D.spread (chord P Q t) := by
  rw [chord_eq_cadd] at hr
  rw [chord_eq_cadd, ← spread_dil D _ (sub_nonneg.mpr t.2.2), ← spread_dil D _ t.2.1]
  exact hc.regular_cadd h (hp.dil _) (hq.dil _) hr

/-! ## Splitting -/

structure IsSum (D E S : Degree L) : Prop where
  reg (x : L) : S.reg x ↔ D.reg x ∧ E.reg x
  d {x : L} : S.reg x → S.d x = D.d x + E.d x

namespace IsSum

variable {E S : Degree L} (h : IsSum D E S)
include h

lemma layer_eq {t : ℝ} (ht : S.reg (cut P t)) :
    layer S.d P t = layer D.d P t + layer E.d P t := by
  simp only [layer, h.d ht, h.d S.reg_top]
  split <;> ring

lemma simple : S.Simple P ↔ D.Simple P ∧ E.Simple P := by
  constructor
  · intro hP
    exact ⟨⟨hP.simple,fun t => ((h.reg _).mp (hP.reg t)).1⟩,
      ⟨hP.simple,fun t => ((h.reg _).mp (hP.reg t)).2⟩⟩
  · rintro ⟨hD,hE⟩
    exact ⟨hD.simple,fun t => (h.reg _).mpr ⟨hD.reg t,hE.reg t⟩⟩

lemma regular (hD : D.Regular P) (hE : E.Regular P) : S.Regular P := by
  have hr : ∀ᵐ t ∂volume, S.reg (cut P t) :=
    (hD.reg.and hE.reg).mono fun _ => (h.reg _).mpr
  exact ⟨hr,(hD.int.add hE.int).congr (hr.mono fun _ ht => (h.layer_eq ht).symm)⟩

lemma spread_eq (hD : D.Regular P) (hE : E.Regular P) :
    S.spread P = D.spread P + E.spread P := by
  unfold spread ShaFiniteness.spread
  rw [← integral_add hD.int hE.int]
  exact integral_congr_ae ((h.regular hD hE).reg.mono fun _ => h.layer_eq)

lemma regular_iff (hD : D.Finite) (hE : E.Finite) (hc : D.RegularUSC) :
    S.Regular P ↔ D.Regular P ∧ E.Regular P := by
  refine ⟨fun hP => ?_,fun k => h.regular k.1 k.2⟩
  have hr := hP.reg.mono fun _ => (h.reg _).mp
  have hm := hc.aemeasurable_layer (hr.mono fun _ => And.left)
  have hm' : AEMeasurable (layer E.d P) volume :=
    (hP.int.aemeasurable.sub hm).congr (hP.reg.mono fun t ht => by
      rw [Pi.sub_apply,h.layer_eq ht,add_sub_cancel_left])
  exact split_integrable hD hE (hr.mono fun _ => And.left)
    (hr.mono fun _ => And.right) hm hm' hP.int
    (hP.reg.mono fun _ ht => (h.layer_eq ht).le)

lemma growth {c : ℝ} (hD : D.Growth b) (hE : E.Growth c) : S.Growth (b+c) := by
  intro P hP
  obtain ⟨h₁,h₂⟩ := h.simple.mp hP
  rw [h.spread_eq h₁.regular h₂.regular, add_mul]
  exact add_le_add (hD _ h₁) (hE _ h₂)

lemma finite (hD : D.Finite) (hE : E.Finite) : S.Finite :=
  (h.growth hD.growth hE.growth).finite

lemma supports (hD : D.Supports P) (hE : E.Supports Q) : S.Supports (cadd P Q) := by
  intro R hR
  obtain ⟨h₁,h₂⟩ := h.simple.mp hR
  rw [h.spread_eq h₁.regular h₂.regular]
  exact (add_le_add (hD _ h₁) (hE _ h₂)).trans (pair_cadd ..)

lemma energy_le (hD : D.Finite) (hE : E.Finite) :
    S.energy ≤ D.energy + E.energy + pair D.probe E.probe := by
  have e := (h.supports hD.supports hE.supports).bound.energy_le
  rw [size_sq_cadd, hD.size_sq, hE.size_sq] at e
  linarith

end IsSum

/-! ## Degree rescaling -/

lemma simple_scale (a : ℝ) :
    (D.scale a).Simple P ↔ D.Simple P :=
  ⟨fun h => ⟨h.simple,h.reg⟩, fun h => ⟨h.simple,h.reg⟩⟩

lemma layer_scale (D : Degree L) (P : F L) (a : ℝ) :
    layer (D.scale a).d P = fun t => max a 0 * layer D.d P t := by
  ext t
  simp only [layer,d_scale_eq]
  split <;> ring

lemma spread_scale (D : Degree L) (P : F L) (hb : 0 ≤ b) :
    (D.scale b).spread P = b * D.spread P := by
  unfold spread ShaFiniteness.spread
  rw [layer_scale, integral_const_mul, max_eq_left hb]

lemma Regular.scale (hp : D.Regular P) (a : ℝ) : (D.scale a).Regular P :=
  ⟨hp.reg, by rw [layer_scale]; exact hp.int.const_mul _⟩

lemma regular_scale (hb : 0 < b) : (D.scale b).Regular P ↔ D.Regular P := by
  refine ⟨fun h => ?_, fun h => h.scale b⟩
  rw [← D.scale_inv_scale hb]
  exact h.scale _

lemma Supports.scale (h : D.Supports P) (hb : 0 ≤ b) :
    (D.scale b).Supports (dil b P) := by
  intro Q hQ
  rw [spread_scale D _ hb, pair_dil_left hb]
  exact mul_le_mul_of_nonneg_left (h _ ((simple_scale b).mp hQ)) hb

lemma Finite.scale (h : D.Finite) (hb : 0 ≤ b) : (D.scale b).Finite :=
  (h.supports.scale hb).finite

lemma finite_scale (hb : 0 < b) : (D.scale b).Finite ↔ D.Finite := by
  refine ⟨fun h => ?_, fun h => h.scale hb.le⟩
  rw [← D.scale_inv_scale hb]
  exact h.scale (by positivity)

lemma obj_scale_dil (D : Degree L) (P : F L) (hb : 0 ≤ b) :
    (D.scale b).obj (dil b P) = b^2 * D.obj P := by
  rw [obj,obj,spread_scale D _ hb,spread_dil D _ hb,size_dil hb]
  ring

lemma Finite.energy_scale (h : D.Finite) (hb : 0 ≤ b) :
    (D.scale b).energy = b^2 * D.energy := by
  apply le_antisymm
  · refine (h.supports.scale hb).bound.energy_le.trans ?_
    rw [size_dil hb, mul_pow, h.size_sq]; exact le_of_eq (by ring)
  · obtain ⟨f,hf,ht⟩ := h.exists_seq
    apply le_of_tendsto' (ht.const_mul (b^2))
    intro n
    rw [← obj_scale_dil D _ hb]
    exact (h.scale hb).bound _ ((simple_scale b).mpr ((hf n).dil b))

lemma Finite.probe_scale (h : D.Finite) (hb : 0 ≤ b) :
    (D.scale b).probe = dil b D.probe := by
  refine ((h.supports.scale hb).eq_probe ?_).symm
  rw [h.energy_scale hb,size_dil hb,mul_pow,h.size_sq]
  exact le_of_eq (by ring)

lemma Maximizer.scale (h : D.Maximizer P) (hb : 0 ≤ b) :
    (D.scale b).Maximizer (dil b P) := by
  refine ⟨(h.regular.dil b).scale b,?_⟩
  rw [obj_scale_dil D _ hb,h.obj_eq,← h.finite.energy_scale hb]
  exact (h.finite.scale hb).bound

lemma Bound.scale (h : D.Bound b) {c : ℝ} (hc : 0 ≤ c) :
    (D.scale c).Bound (c^2 * b) := by
  rw [bound_iff, h.finite.energy_scale hc]
  exact ⟨h.finite.scale hc,mul_le_mul_of_nonneg_left h.energy_le (sq_nonneg _)⟩

end OAI.NumberTheory.BSD.Degree
