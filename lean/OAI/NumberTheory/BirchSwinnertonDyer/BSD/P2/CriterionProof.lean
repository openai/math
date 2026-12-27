module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Energy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Apron
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Pad
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.PolyBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Subdivision
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Loss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Criterion for sharpness

See [Criterion](Criterion.lean) for the statement. After some width and
approximation results we show how weak tightness implies full
tightness and universal thresholds. We prove necessity of PCrit
for sharpness. Finally we prove the sufficient criterion, showing
how PCrit implies weak tightness and thus sharpness.
-/


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section
namespace BSD.P2
open SharedCat _root_.CategoryTheory CategoryTheory Topology Filter

namespace Rx


private lemma apart_aux {p q : Profile} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ z, p z = 0 ∨ q z = 0) : p ⊓ q = 0 :=
  le_antisymm (fun z => min_le_iff.mpr ((h z).imp Eq.le Eq.le)) (le_inf hp hq)

public theorem clear_of_decayNorm_proof (F : Level) :
    ∃ (k : ℕ) (M : ℝ), 0 ≤ M ∧
      ∀ (P : Rx) (D : Pole × Pole), P.seam.Smooth → P.seam.AtLevel F →
        P.mu + M * P.seam.decayNorm (1/4) k < D.1.width →
        P.nu + M * P.seam.decayNorm (1/4) k < D.2.width →
        P.Clear D := by
  obtain ⟨k,M,hM,h⟩ := apron_of_decayNorm F
  exact ⟨k,M,hM,fun P D hp hf hx hy => (h P D hp hf hx hy).clear⟩

public theorem eventually_clear_proof (P : Rx) (hp : P.seam.Smooth) :
    ∀ᶠ D in wideRects, P.Clear D :=
  (eventually_apron P hp).mono fun _ h => h.clear

public theorem clear_list_proof {ι : Type*} [Fintype ι] (p : ι → Profile)
    (hp : ∀ i, (p i).Smooth) (C : ℝ) :
    ∀ᶠ D in wideRects, ∀ (P : Rx) (c : ι → ℝ),
      (∀ i, |c i| ≤ C) →
      P.seam = ∑ i, (c i) • p i →
      P.x.width ≤ C → P.y.width ≤ C →
      P.Clear D :=
  (apron_list p hp C).mono fun _ h P c hc he hx hy => (h P c hc he hx hy).clear

/-- Positive interpolation and cutoff. Padded correction beyond both
supports, with small first mass. -/
private lemma exists_correction {p q : Profile}
    (hp0 : 0 ≤ p) (hp : p.Smooth) (hcp : p.Compact)
    (hq0 : 0 ≤ q) (hcq : q.Compact)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ l : Profile, 0 ≤ l ∧ l.Smooth ∧ l.Compact ∧
      p ⊓ l = 0 ∧ q ⊓ l = 0 ∧ l.mu ≤ δ ∧ (p+l).energy ≤ ε := by
  obtain ⟨M,hM⟩ := hcp
  obtain ⟨N,hN⟩ := hcq
  let s : Seam := ⟨p,hp⟩
  let r := (-s).pad δ (max M N)
  have hr : 0 ≤ r := (-s).pad_nonneg _ _
  have hen : (s + r).energy = 0 := Seam.energy_eq_zero.mpr (by
    rw [add_comm,← sub_neg_eq_add]; exact (-s).pad_nulls ..)
  obtain ⟨T,hT⟩ := (s.tendsto_energy_add_cut r).eventually
    (ge_mem_nhds (hen.trans_lt he)) |>.exists
  let l := r.cut T
  have hl : 0 ≤ l.toProfile := Seam.cut_nonneg hr T
  have hle : l.toProfile ≤ r.toProfile := Seam.cut_le hr T
  have hs (z) (hz : l z ≠ 0) : max M N < |z.t| :=
    ((lt_add_one _).trans_le (Seam.pad_support (show r z ≠ 0 from
      ((lt_of_le_of_ne (hl z) hz.symm).trans_le (hle z)).ne'))).trans_le (le_abs_self _)

  refine ⟨_,hl,l.smooth,r.cut_compact T,
    apart_aux hp0 hl ?_,apart_aux hq0 hl ?_,
    (Profile.mu_mono hle).trans ((-s).pad_mu _ _ hd),hT⟩
  · intro z; by_contra! e
    exact (hs z e.2).not_ge ((hM z e.1).trans (le_max_left ..))
  · intro z; by_contra! e
    exact (hs z e.2).not_ge ((hN z e.1).trans (le_max_right ..))

end Rx


namespace PairSheet

/-- Compact cutoff approximation and eventual simultaneous clearance. -/
private structure CutApprox (p : Profile) (q : ℝ → Profile) : Prop where
  nonneg (t) : 0 ≤ q t
  smooth (t) : (q t).Smooth
  compact (t) : (q t).Compact
  le (t) : q t ≤ p
  mono : Monotone q
  test {x y} : p.Qual x y → ∃ t, (q t).Qual x y
  poly (D) : Tendsto (fun t => (Rx.ofSeam (q t)).B D) atTop (𝓝 ((Rx.ofSeam p).B D))
  clear : ∀ᶠ D in wideRects, ∀ t, (Rx.ofSeam (q t)).Clear D

private lemma cut_test (p : Seam) {x y : Tick} (h : p.Qual x y) :
    ∃ t, (p.cut t).Qual x y := by
  have hc : Continuous (fun z : TimeAxis × TimeAxis => |(z.1/z.2).t|) := by fun_prop
  obtain ⟨T,hT⟩ := ((x.isCompact_box y).image hc).bddAbove
  obtain ⟨ε,he,h⟩ := h
  refine ⟨T,ε,he,fun u hu v hv => ?_⟩
  rw [Profile.thick,p.cut_eq (hT ⟨(u,v),⟨hu,hv⟩,rfl⟩)]
  exact h _ hu _ hv


private lemma exists_cut {p : Profile} (hp0 : 0 ≤ p) (hp : p.Smooth) :
    ∃ q, CutApprox p q := by
  let s : Seam := ⟨p,hp⟩
  have hs : 0 ≤ s := hp0
  have le t : (s.cut t).toProfile ≤ p := Seam.cut_le hs t
  refine ⟨fun t => (s.cut t).toProfile, ?_⟩
  refine ⟨Seam.cut_nonneg hs,fun t => (s.cut t).smooth,s.cut_compact,le,
    Seam.cut_mono hs,cut_test s,?_,?_⟩
  · intro D
    simp only [Rx.B_ofSeam]
    exact ((tendsto_const_nhds.sub s.tendsto_mu_cut).mul
      (tendsto_const_nhds.sub s.tendsto_nu_cut)).sub s.tendsto_energy_cut
  obtain ⟨F,hF⟩ := p.level
  obtain ⟨k,M,hM,h⟩ := Rx.clear_of_decayNorm_proof F
  let m := P1.cutCost k * p.decayNorm (1/4) k
  have hd : s.HasDecay (1/4) := hp.hasDecay (by norm_num)
  filter_upwards [eventually_widths_gt (p.mu + M*m) (p.nu + M*m)] with D hw
  intro t
  have hm := mul_le_mul_of_nonneg_left (Seam.cut_norm hd t k) hM
  apply h _ D (s.cut t).smooth (Seam.cut_atLevel (p := s) hF t)
  · rw [Rx.mu_ofSeam]
    exact (add_le_add (Profile.mu_mono (le t)) hm).trans_lt hw.1
  · rw [Rx.nu_ofSeam]
    exact (add_le_add (Profile.nu_mono (le t)) hm).trans_lt hw.2


namespace CutApprox

variable {p : Profile} {q : ℝ → Profile}

private lemma wide (h : CutApprox p q) {D} (hw : (Rx.ofSeam p).Wide D) (t) :
    (Rx.ofSeam (q t)).Wide D := hw.of_le ⟨h.le t,le_rfl⟩

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
attribute [local instance 2000] Preorder.smallCategory
variable (W : PairSheet C)

private lemma vanish (h : CutApprox p q) (D) :
    W.vanish D p = ⨅ t, W.vanish D (q t) := by
  apply le_antisymm (le_iInf fun t => W.vanish_antitone D (h.le t))
  apply le_vanish.mpr
  intro x y he
  obtain ⟨t,ht⟩ := h.test he
  exact iInf_le_of_le t (W.vanish_le_test D ht)

private lemma tendsto (h : CutApprox p q) (D) :
    Tendsto (fun t => size (W.vanish D (q t))) atTop (𝓝 (size (W.vanish D p))) := by
  rw [h.vanish W D]
  exact continuous_size.continuousAt.tendsto.comp
    (tendsto_atTop_iInf ((W.vanish_antitone D).comp_monotone h.mono))

end CutApprox
end PairSheet
end BSD.P2
end



noncomputable section

namespace BSD.P2.PairSheet
open _root_.CategoryTheory CategoryTheory SharedCat Topology Filter

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
attribute [local instance 2000] Preorder.smallCategory
variable {W : PairSheet C} {r : ℝ} {D E : Pole × Pole} {P Q : Rx}

/-- Intermediate hypotheses: the length formula for null seams,
pullback, and excess tending to zero for compact seams. -/
private structure WeakTight (W : PairSheet C) (r : ℝ) : Prop where
  lengths : W.HasLengths r
  nullLength {p : Profile} : 0 ≤ p → p.Smooth → p.IsNull →
    ∀ D, size (W.vanish D p) = r * ((D.1.width - p.mu)⁺ * (D.2.width - p.nu)⁺)
  pullback {p : Profile} : 0 ≤ p → p.Smooth →
    ∀ {D E} (le : D ≤ E), (W.vanish E p).pull (W.incl le) = W.vanish D p
  tendsto {p : Profile} : 0 ≤ p → p.Smooth → p.Compact →
    Tendsto (fun D => size (W.vanish D p) - r * (Rx.ofSeam p).B D) wideRects (𝓝 0)


private theorem IsTight.weak (h : W.IsTight r) : W.WeakTight r where
  lengths := h.lengths
  nullLength := h.nullLength
  pullback hp hs _ _ := h.pullback hp hs
  tendsto hp hs hc := tendsto_const_nhds.congr' ((h.eventualLength hp hs hc).mono
    (fun _ e => (sub_eq_zero.mpr e).symm))

omit [Length C] [Length.Complete C] in
private lemma inf_model_eq (le : D ≤ E) (A : Subobject (W.obj E)) :
    A ⊓ W.model E D = (A.pull (W.incl le)).push (W.incl le) := by
  rw [Subobject.push_pull,W.model_eq_cut le,Sheet.cut_eq_image,inf_comm]

omit [Length.Complete C] in
private lemma tripleSize_push (le : D ≤ E) (A B C : Subobject (W.obj D)) :
    tripleSize (A.push (W.incl le)) (B.push (W.incl le)) (C.push (W.incl le)) =
      tripleSize A B C := by
  simp only [tripleSize,← Subobject.push_sup, size_push_of_mono]

namespace WeakTight

private theorem kernel_pull (h : W.WeakTight r)
    (hp0 : 0 ≤ P) (hpp : P.Pinned) (hp : P.seam.Smooth) (rise : AnchorRise D E) :
    (W.kernel E P).pull (W.incl rise.le) = W.kernel D P := by
  rw [W.kernel_eq,Subobject.pull_inf,h.pullback (p := P.seam) hp0.1 hp,W.kernel_eq,lower,lower,W.model_pull]
  rw [← rise.sub_pin_inf (A := P.pins) hp0.2 hpp.x hpp.y,← W.model_meet,W.model_self, inf_top_eq]


private theorem passes (h : W.WeakTight r) (rise : AnchorRise D E)
    (hp0 : 0 ≤ P) (hpp : P.Pinned) (hp : P.seam.Smooth) (F) (hd : D ≤ F) (he : F ≤ E) :
    W.kernel E P ⊓ W.model E F ≤ (W.model E).kernel F P := by
  rw [inf_model_eq he,h.kernel_pull hp0 hpp hp (rise.right hd he),W.kernel_push]

private theorem loss (h : W.WeakTight r) (rise : AnchorRise D E)
    (hp0 : 0 ≤ P) (hpp : P.Pinned) (hp : P.seam.Smooth)
    (hq0 : 0 ≤ Q) (hqp : Q.Pinned) (hq : Q.seam.Smooth)
    (hw : (P ⊔ Q).Wide D) (A : Subobject (W.obj E)) :
    tripleSize A (W.kernel E P) (W.kernel E Q) - size A - r * (P ⊔ Q).B E ≤
    tripleSize (A.pull (W.incl rise.le)) (W.kernel D P) (W.kernel D Q) -
      size (A.pull (W.incl rise.le)) - r * (P ⊔ Q).B D := by
  have hh := (h.lengths.law E).loss rise hp0 hpp (hp.density hp0.1)
    hq0 hqp (hq.density hq0.1) hw
    (A := A) (by simp) (by simp) (by simp)
    (h.passes rise hp0 hpp hp) (h.passes rise hq0 hqp hq)
  simpa only [inf_model_eq rise.le,h.kernel_pull hp0 hpp hp rise,
    h.kernel_pull hq0 hqp hq rise,tripleSize_push,size_push_of_mono] using hh

private theorem excess_le (h : W.WeakTight r)
    (hp0 : 0 ≤ P) (hpp : P.Pinned) (hp : P.seam.Smooth)
    (rise : AnchorRise D E) (hw : P.Wide D) :
    size (W.kernel E P) - r * P.B E ≤ size (W.kernel D P) - r * P.B D := by
  have hh := h.loss rise hp0 hpp hp hp0 hpp hp (by simpa) (W.kernel E P)
  rw [h.kernel_pull hp0 hpp hp rise,sup_idem,tripleSize_of_le le_rfl le_rfl,
    tripleSize_of_le le_rfl le_rfl] at hh
  simpa using hh

private theorem null_kernel (h : W.WeakTight r)
    (hp0 : 0 ≤ P) (hpp : P.Pinned) (hp : P.seam.Smooth) (hn : P.seam.IsNull)
    (hw : P.Wide D) :
    size (W.kernel D P) = r * P.B D := by
  rw [Rx.wide_absorb,Rx.Wide,Rx.mu_ofSeam,Rx.nu_ofSeam] at hw
  rw [h.lengths.size_kernel_absorb D (P := P) hp0.2 hpp,
    h.nullLength (p := P.seam) hp0.1 hp hn,
    posPart_eq_self.mpr (sub_pos.mpr hw.1).le,
    posPart_eq_self.mpr (sub_pos.mpr hw.2).le,
    Rx.B_absorb,Rx.B_ofSeam]

  rw [hn.energy_eq_zero,sub_zero]

private theorem constant (h : W.WeakTight r)
    (hp0 : 0 ≤ P) (hpp : P.Pinned) (hp : P.seam.Smooth)
    (rise : AnchorRise D E) (hc : P.Clear D) :
    size (W.kernel E P) - r * P.B E = size (W.kernel D P) - r * P.B D := by
  refine le_antisymm (h.excess_le hp0 hpp hp rise hc.wide) ?_
  obtain ⟨q,s,hq0,hq,hs0,hs,hd,hqn,hsn,hw⟩ := hc
  let R := P + Rx.ofSeam q
  let S := P + Rx.ofSeam s
  have hlr : P ≤ R := le_add_of_nonneg_right (by simpa)
  have hls : P ≤ S := le_add_of_nonneg_right (by simpa)
  have hr0 := hp0.trans hlr
  have ht0 := hp0.trans hls
  have hrp : R.Pinned := hpp.add (by simp)
  have htp : S.Pinned := hpp.add (by simp)
  have hr : R.seam.Smooth := hp.add hq
  have ht : S.seam.Smooth := hp.add hs
  have e : R ⊔ S = R + Rx.ofSeam s := by
    unfold R S
    rw [← add_sup,← Rx.ofSeam_sup,add_assoc,← Rx.ofSeam_add,← inf_add_sup q s,hd,zero_add]
  have hwd : (R ⊔ S).Wide D := e.symm ▸ hw
  let c := (P.contact (Rx.ofSeam s) - R.contact (Rx.ofSeam s))

  have key {G} (hwg : (R ⊔ S).Wide G) :
      tripleSize (W.kernel G P) (W.kernel G R) (W.kernel G S) -
        size (W.kernel G P) - r * (R ⊔ S).B G =
      r*c - (size (W.kernel G P) - r * P.B G) := by
    rw [tripleSize_of_le (W.kernel_antitone G hlr) (W.kernel_antitone G hls),
      h.null_kernel hr0 hrp hr hqn (hwg.of_le le_sup_left),
      h.null_kernel ht0 htp ht hsn (hwg.of_le le_sup_right),
      e,Rx.B_add R]
    unfold S c
    rw [Rx.B_add P (Rx.ofSeam s)]
    ring
  have hh := h.loss rise hr0 hrp hr ht0 htp ht hwd (W.kernel E P)
  rwa [h.kernel_pull hp0 hpp hp rise,key (hwd.mono rise.le),key hwd,sub_le_sub_iff_left] at hh


variable {p : Profile}

private theorem vanish_constant (h : W.WeakTight r) (hp0 : 0 ≤ p) (hp : p.Smooth)
    (rise : AnchorRise D E) (hw : (Rx.ofSeam p).Clear D) :
    size (W.vanish E p) - r * (Rx.ofSeam p).B E =
      size (W.vanish D p) - r * (Rx.ofSeam p).B D := by
  rw [← kernel_ofSeam,← kernel_ofSeam]
  exact h.constant (by simpa) (by simp) hp rise hw

private theorem length_compact (h : W.WeakTight r)
    (hp0 : 0 ≤ p) (hp : p.Smooth) (hc : p.Compact)
    (hw : (Rx.ofSeam p).Clear D) :
    size (W.vanish D p) = r * (Rx.ofSeam p).B D := by
  refine sub_eq_zero.mp (tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds
    (h.tendsto hp0 hp hc) ?_)
  intro hne
  obtain ⟨E,rise,hE⟩ := exists_anchorRise D hne
  exact hE (h.vanish_constant hp0 hp rise hw).symm

private theorem tight (h : W.WeakTight r) : W.IsTight r where
  lengths := h.lengths
  nullLength := h.nullLength
  pullback hp hs _ _ := h.pullback hp hs
  eventualLength {p} hp hs hc := ((Rx.ofSeam p).eventually_clear_proof hs).mono
    fun _ hw => h.length_compact hp hs hc hw


private theorem length_vanish (h : W.WeakTight r)
    (hp0 : 0 ≤ p) (hp : p.Smooth)
    (hw : (Rx.ofSeam p).Clear D) :
    size (W.vanish D p) = r * (Rx.ofSeam p).B D := by
  obtain ⟨q,hq⟩ := exists_cut hp0 hp
  obtain ⟨E,rise,hE⟩ := exists_anchorRise D hq.clear
  rw [← sub_eq_zero,← h.vanish_constant hp0 hp rise hw, sub_eq_zero]
  exact tendsto_nhds_unique_of_eventuallyEq (hq.tendsto W E)
    (tendsto_const_nhds.mul (hq.poly E))
    (.of_forall (fun t => h.length_compact (hq.nonneg t) (hq.smooth t) (hq.compact t) (hE t)))

end WeakTight

namespace IsTight

public theorem kernel_pull_proof (h : W.IsTight r)
    (hp0 : 0 ≤ P) (hpp : P.Pinned) (hp : P.seam.Smooth) (rise : AnchorRise D E) :
    (W.kernel E P).pull (W.incl rise.le) = W.kernel D P := by
  exact h.weak.kernel_pull hp0 hpp hp rise

public theorem kernel_length_proof (h : W.IsTight r)
    (hp0 : 0 ≤ P) (hpp : P.Pinned) (hp : P.seam.Smooth) (hw : P.Clear D) :
    size (W.kernel D P) = r * P.B D := by
  rw [h.lengths.size_kernel_absorb D (P := P) hp0.2 hpp,Rx.B_absorb]
  exact h.weak.length_vanish hp0.1 hp ((Rx.clear_absorb P D).mp hw)

public theorem kernel_lower_proof (h : W.IsTight r)
    (hp0 : 0 ≤ P) (hpp : P.Pinned) (hp : P.seam.Smooth) (hw : P.Wide D) :
    r * P.B D ≤ size (W.kernel D P) := by
  obtain ⟨E,rise,hE⟩ := exists_anchorRise D (P.eventually_clear_proof hp)
  have he := h.weak.excess_le hp0 hpp hp rise hw
  rwa [h.kernel_length_proof hp0 hpp hp hE,sub_self,sub_nonneg] at he


public theorem pull_kernel_sup_proof (h : W.IsTight r)
    (hp : P.Good) (hq : Q.Good) (hd : P ⊓ Q = 0)
    (hw : (P+Q).Wide D) (he : size (W.kernel D (P+Q)) = r * (P+Q).B D)
    (rise : AnchorRise D E) :
    (W.kernel E P ⊔ W.kernel E Q).pull (W.incl rise.le) =
    W.kernel D P ⊔ W.kernel D Q := by
  apply le_antisymm
  · have es : P ⊔ Q = P + Q := by simpa [hd] using inf_add_sup P Q
    have hh := h.weak.loss rise hp.nonneg hp.pinned hp.smooth
      hq.nonneg hq.pinned hq.smooth (by rwa [es]) (W.kernel E P ⊔ W.kernel E Q)
    have hs := hp.add hq
    have hE := h.kernel_lower_proof hs.nonneg hs.pinned hs.smooth (hw.mono rise.le)
    have e G := h.lengths.kernel_add G hp.smooth.continuous hq.smooth.continuous hd
    rw [e] at he hE
    rw [es,tripleSize_eq,inf_idem] at hh
    apply (le_tripleSize_iff ..).mp
    linarith only [hh,hE,he]
  · rw [← Subobject.push_le_iff_le_pull,Subobject.push_sup]
    exact sup_le_sup (W.kernel_push_le ..) (W.kernel_push_le ..)

end IsTight

public theorem IsSharp.guard_of_length_proof (h : W.IsSharp r) {V} (hs : P.Split Q V)
    (hw : (P+Q).Wide D) (he : size (W.kernel D (P+Q)) = r * (P+Q).B D) :
    W.lower D (0,V) ≤ W.kernel D P ⊔ W.kernel D Q := by
  obtain ⟨E,rise,hE⟩ := exists_anchorRise D (h.guardRule hs)
  rw [← h.toIsTight.pull_kernel_sup_proof hs.left hs.right hs.disj hw he rise,
    ← Subobject.push_le_iff_le_pull]
  exact (W.lower_push_le ..).trans hE


public theorem IsTight.pocket_proof (h : W.IsTight r) {p : Profile}
    (hp0 : 0 ≤ p) (hp : p.Smooth) :
    W.Pocket r p (fun D => W.vanish D p) where
  le _ := le_rfl
  pull := h.pullback hp0 hp
  size hw := by
    rw [← kernel_ofSeam]
    exact h.kernel_lower_proof (by simpa) (by simp) hp hw


private lemma HasLengths.size_guard (h : W.HasLengths r)
    {V : Pole} (hv : 0 ≤ V) (hw : (Rx.ofY V).Wide D) :
    size (W.lower D (0,V)) = r * (Rx.ofY V).B D :=
  (h.law D).size_guard hv hw

private lemma IsTight.full_triple (h : W.IsTight r) {V : Pole} (hs : P.Split Q V)
    (hc : (P+Q).Clear D) (hw : (Rx.ofY V).Wide D) :
    r * (Rx.ofY V).B D + r * (P+Q).B D ≤
      tripleSize (W.lower D (0,V)) (W.kernel D P) (W.kernel D Q) ↔
      W.lower D (0,V) ≤ W.kernel D P ⊔ W.kernel D Q := by
  rw [← h.lengths.size_guard hs.guards.nonneg hw,
    ← h.kernel_length_proof hs.sum.nonneg hs.sum.pinned hs.sum.smooth hc,
    h.lengths.kernel_add D hs.left.smooth.continuous hs.right.smooth.continuous hs.disj,
    le_tripleSize_iff]

namespace IsSharp

private lemma large_triple (h : W.IsSharp r) {V : Pole} {R : Rx}
    (hs : P.Split Q V) (hr : R.Good) :
    ∀ᶠ D in wideRects, r * P.tripleB Q V R D ≤
      tripleSize (W.lower D (0,V)) (W.kernel D (P+R)) (W.kernel D Q) := by
  have hp := hs.left
  have hpr := hp.add hr
  filter_upwards [h.guardRule hs,(Rx.ofY V).eventually_wide,
    (P+Q).eventually_clear_proof hs.sum.smooth,P.eventually_clear_proof hp.smooth,
    (P+R).eventually_clear_proof hpr.smooth] with D hg hw hc hcp hcpr

  have hh := (h.toIsTight.full_triple hs hc hw).mpr hg
  rw [tripleSize_cycle] at hh ⊢
  have he := tripleSize_loss_le (W.kernel D Q) (W.lower D (0,V))
    (W.kernel_antitone D (le_add_of_nonneg_right (a := P) hr.nonneg))
  rw [h.toIsTight.kernel_length_proof hp.nonneg hp.pinned hp.smooth hcp,
    h.toIsTight.kernel_length_proof hpr.nonneg hpr.pinned hpr.smooth hcpr] at he
  rw [Rx.tripleB]
  linarith only [he,hh]


private lemma lower_triple (h : W.IsSharp r) (D) : W.LowerTriple r D := by
  intro P Q V l hs hl0 hl hcl _ hql hw
  have hr := Rx.good_ofSeam hl0 hl hcl
  obtain ⟨E,rise,hE⟩ := exists_anchorRise D (h.large_triple hs hr)
  have hpr := hs.left.add hr
  have hq := hs.right
  have hp := hs.left
  have hh := (h.lengths.law E).triple_gain rise
    hp.nonneg hp.pinned (hp.smooth.density hp.nonneg.1)
    hq.nonneg hq.pinned (hq.smooth.density hq.nonneg.1)
    hs.guards.nonneg hs.guards.pin hs.disj
    hl0 (hl.density hl0) hql hw (by simp) (by simp)
    (h.toIsTight.weak.passes rise hpr.nonneg hpr.pinned hpr.smooth)
    (h.toIsTight.weak.passes rise hq.nonneg hq.pinned hq.smooth)
  have e : (W.model D (D-(0,V))).push (W.incl rise.le) = W.model E (D-(0,V)) :=
    W.model_push (E := D - (0,V)) (sub_le_self _ ⟨le_rfl,hs.guards.nonneg⟩) rise.le
  rw [← e,inf_model_eq rise.le,inf_model_eq rise.le,
    h.toIsTight.kernel_pull_proof hpr.nonneg hpr.pinned hpr.smooth rise,
    h.toIsTight.kernel_pull_proof hq.nonneg hq.pinned hq.smooth rise,tripleSize_push] at hh
  exact sub_nonneg.mp ((sub_nonneg.mpr hE).trans hh)

private theorem necessary (h : W.IsSharp r) : W.PCrit r :=
  ⟨h.lengths, fun hp0 hp _ => ⟨_,h.toIsTight.pocket_proof hp0 hp⟩,
    h.lower_triple, h.swap.lower_triple⟩

end IsSharp
end BSD.P2.PairSheet
end



noncomputable section

namespace BSD.P2.PairSheet
open _root_.CategoryTheory CategoryTheory SharedCat Topology Filter Rx

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
attribute [local instance 2000] Preorder.smallCategory
variable {W : PairSheet C} {r : ℝ} {D E : Pole × Pole} {P Q : Rx} {p q : Profile}

namespace PCrit

private lemma vanish_lower_compact (h : W.PCrit r)
    (hp0 : 0 ≤ p) (hp : p.Smooth) (hc : p.Compact)
    (hw : (ofSeam p).Wide D) :
    r * (ofSeam p).B D ≤ size (W.vanish D p) := by
  obtain ⟨J,hj⟩ := h.lower hp0 hp hc
  exact (hj.size hw).trans (size_mono (hj.le D))

private lemma vanish_lower (h : W.PCrit r)
    (hp0 : 0 ≤ p) (hp : p.Smooth) (hw : (ofSeam p).Wide D) :
    r * (ofSeam p).B D ≤ size (W.vanish D p) := by
  obtain ⟨q,hq⟩ := exists_cut hp0 hp
  exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul (hq.poly D)) (hq.tendsto W D)
    (fun t => h.vanish_lower_compact (hq.nonneg t) (hq.smooth t) (hq.compact t) (hq.wide hw t))

private lemma null_length (h : W.PCrit r)
    (hp0 : 0 ≤ p) (hp : p.Smooth) (hn : p.IsNull) (D) :
    size (W.vanish D p) = r * ((D.1.width - p.mu)⁺ * (D.2.width - p.nu)⁺) := by
  refine le_antisymm (h.lengths.vanish_upper D hp0 hp) ?_
  rcases le_or_gt (D.1.width - p.mu) 0 with hx|hx
  · rw [posPart_eq_zero.mpr hx,zero_mul,mul_zero]; exact size_nonneg _
  rcases le_or_gt (D.2.width - p.nu) 0 with hy|hy
  · rw [posPart_eq_zero.mpr hy,mul_zero,mul_zero]; exact size_nonneg _
  have hw : (ofSeam p).Wide D := by
    rw [Wide,mu_ofSeam,nu_ofSeam]
    exact ⟨sub_pos.mp hx,sub_pos.mp hy⟩
  simpa [B_ofSeam,hn.energy_eq_zero,posPart_eq_self.mpr hx.le,posPart_eq_self.mpr hy.le]
    using h.vanish_lower hp0 hp hw


private lemma pin_size (h : W.PCrit r) (E) (p : Profile)
    {V : Pole} (hv : 0 ≤ V) (hvp : V.IsPin) :
    size (W.lower E (0,V) ⊓ W.kernel E (ofSeam p)) =
      size (W.vanish (E - (0,V)) p) := by
  let P := ofSeam p + ofY V
  have hs : P.seam = p := by simp [P]
  have he : P.pins = (0,V) := by simp [P]
  have hp : P.Pinned := (pinned_ofSeam p).add ((pinned_ofY V).mpr hvp)
  have hn : 0 ≤ P.pins := he.symm ▸ (show 0 ≤ ((0 : Pole),V) from ⟨le_rfl,hv⟩)
  have hh := h.lengths.size_kernel_absorb E hn hp
  rw [W.kernel_eq,hs,he] at hh
  rwa [kernel_ofSeam,inf_comm]

private lemma small_bound (h : W.PCrit r)
    (hp0 : 0 ≤ p) (hp : p.Smooth) (hw : (ofSeam p).Wide D) :
    size (W.vanish D p) ≤ r * (ofSeam p).B D + r * p.energy := by
  refine (h.lengths.vanish_upper D hp0 hp).trans_eq ?_
  rw [Wide,mu_ofSeam,nu_ofSeam] at hw
  rw [posPart_eq_self.mpr (sub_nonneg.mpr hw.1.le),posPart_eq_self.mpr (sub_nonneg.mpr hw.2.le),
    B_ofSeam,← mul_add, sub_add_cancel]


private lemma comparison (h : W.PCrit r) {l : Profile} {V : Pole}
    (hs : (ofSeam p).Split (ofSeam q) V)
    (hl0 : 0 ≤ l) (hl : l.Smooth) (hc : l.Compact)
    (hpl : p ⊓ l = 0) (hql : q ⊓ l = 0)
    (hw : (ofSeam p + ofSeam q + ofY V + ofSeam l).Wide E) :
    size (W.vanish (E - (0,V)) p) - size (W.vanish (E - (0,V)) (p+l)) ≤
      r * ((ofSeam p).B E - (ofSeam (p+l)).B E + (p+q).energy) := by
  have hv := hs.guards.nonneg
  have hn : 0 ≤ ofSeam l := by simpa
  have hwv : (ofY V).Wide E := hw.of_le
    ((le_add_of_nonneg_left hs.sum.nonneg).trans (le_add_of_nonneg_right hn))
  have hwq : (ofSeam (p+q)).Wide E := by
    rw [ofSeam_add]
    exact hw.of_le ((le_add_of_nonneg_right (show 0 ≤ ofY V by simpa)).trans
      (le_add_of_nonneg_right hn))
  have he : r * (ofSeam p).tripleB (ofSeam q) V (ofSeam l) E ≤
      tripleSize (W.lower E (0,V)) (W.kernel E (ofSeam p + ofSeam l))
        (W.kernel E (ofSeam q)) :=
    h.lowerTriple E hs hl0 hl hc hpl hql hw

  have hu := tripleSize_le (W.lower E (0,V)) (W.kernel E (ofSeam p)) (W.kernel E (ofSeam q))
  rw [← h.lengths.kernel_add E hs.left.smooth.continuous hs.right.smooth.continuous hs.disj,
    ← ofSeam_add,W.kernel_ofSeam E (p+q),h.lengths.size_guard hv hwv] at hu
  have hh : size (W.vanish E (p+q)) ≤ _ :=
    h.small_bound hs.sum.nonneg.1 hs.sum.smooth hwq
  rw [tripleB,← ofSeam_add,← ofSeam_add] at he
  have hle : ofSeam p ≤ ofSeam (p+l) := by rw [ofSeam_add]; exact le_add_of_nonneg_right hn
  rw [← h.pin_size E p hv hs.guards.pin,← h.pin_size E (p+l) hv hs.guards.pin]
  refine (le_tripleSize_loss _ (W.kernel E (ofSeam q)) (W.kernel_antitone E hle)).trans ?_
  linarith only [he,hu,hh]

private lemma comparison_eventually (h : W.PCrit r) {l : Profile} {V : Pole}
    (hs : (ofSeam p).Split (ofSeam q) V)
    (hl0 : 0 ≤ l) (hl : l.Smooth) (hc : l.Compact)
    (hpl : p ⊓ l = 0) (hql : q ⊓ l = 0) :
    ∀ᶠ D in wideRects, size (W.vanish D p) - r * (ofSeam p).B D ≤
      r * ((p+q).energy + (p+l).energy + l.mu * V.width) := by
  filter_upwards [(tendsto_add_wideRects (0,V)).eventually
    (ofSeam p + ofSeam q + ofY V + ofSeam l).eventually_wide,
    (ofSeam (p+l)).eventually_wide] with D hw hw'
  have hh := h.comparison hs hl0 hl hc hpl hql hw
  rw [add_sub_cancel_right,B_add_y,B_add_y,mu_ofSeam,mu_ofSeam, Profile.mu_add] at hh
  have hp0 : 0 ≤ p := hs.left.nonneg.1
  have hu := h.small_bound (add_nonneg hp0 hl0) (hs.left.smooth.add hl) hw'
  linarith only [hh,hu]


private lemma eventual_upper (h : W.PCrit r)
    (hp0 : 0 ≤ p) (hp : p.Smooth) (hc : p.Compact)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ D in wideRects, size (W.vanish D p) - r * (ofSeam p).B D ≤ r * (3*ε) := by
  obtain ⟨q,hq0,hq,hcq,hpq,_,_,heq⟩ := exists_correction hp0 hp hc hp0 hc he he
  have hgp := good_ofSeam hp0 hp hc
  have hgq := good_ofSeam hq0 hq hcq
  have hd : ofSeam p ⊓ ofSeam q = 0 := by rw [← ofSeam_inf,hpq]; simp
  obtain ⟨V,hV⟩ := exists_guards hd hp hq hc hcq
  have hs : (ofSeam p).Split (ofSeam q) V := ⟨hgp,hgq,rfl,rfl,hd,hV⟩
  have hv : 0 < V.width + 1 := add_pos_of_nonneg_of_pos (Pole.width_nonneg hV.nonneg) one_pos
  obtain ⟨l,hl0,hl,hcl,hpl,hql,hm,hel⟩ :=
    exists_correction hp0 hp hc hq0 hcq he (div_pos he hv)
  have hm' : l.mu * V.width ≤ ε := le_trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (Profile.mu_nonneg hl0)) ((le_div_iff₀ hv).mp hm)
  filter_upwards [h.comparison_eventually hs hl0 hl hcl hpl hql] with D hD
  exact hD.trans (mul_le_mul_of_nonneg_left (by linarith only [heq,hel,hm']) h.lengths.nonneg)


private lemma excess_zero (h : W.PCrit r)
    (hp0 : 0 ≤ p) (hp : p.Smooth) (hc : p.Compact) :
    Tendsto (fun D => size (W.vanish D p) - r * (ofSeam p).B D) wideRects (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [(ofSeam p).eventually_wide] with D hw
    exact ha.trans_le (sub_nonneg.mpr (h.vanish_lower hp0 hp hw))
  intro a ha
  have hd : 0 < 3*r+1 := by have := h.lengths.nonneg; positivity
  have he := div_pos ha hd
  have he' : r * (3 * (a / (3*r+1))) < a := by
    linarith only [div_mul_cancel₀ a hd.ne',he]
  exact (h.eventual_upper hp0 hp hc he).mono fun _ hi => hi.trans_lt he'

public theorem pocket_eq_proof (h : W.PCrit r) {p : Profile}
    (hp0 : 0 ≤ p) (hp : p.Smooth) (hc : p.Compact)
    {J} (hj : W.Pocket r p J) (D) :
    J D = W.vanish D p := by
  refine le_antisymm (hj.le D) (dirDist_eq_zero.mp (le_antisymm ?_ (dirDist_nonneg ..)))
  apply ge_of_tendsto ((h.excess_zero hp0 hp hc).mono_left atTop_le_wideRects)
  filter_upwards [eventually_ge_atTop D,atTop_le_wideRects (ofSeam p).eventually_wide]
    with E le hw
  rw [← hj.pull le,← dirDist_push]
  refine (dirDist_mono (W.vanish_push_le le p) le_rfl).trans ?_
  rw [dirDist,inf_eq_right.mpr (hj.le E)]
  exact sub_le_sub_left (hj.size hw) _

private lemma pullback_compact (h : W.PCrit r)
    (hp0 : 0 ≤ p) (hp : p.Smooth) (hc : p.Compact) (le : D ≤ E) :
    (W.vanish E p).pull (W.incl le) = W.vanish D p := by
  obtain ⟨J,hj⟩ := h.lower hp0 hp hc
  rw [← h.pocket_eq_proof hp0 hp hc hj D,← h.pocket_eq_proof hp0 hp hc hj E,hj.pull]


private lemma tight (h : W.PCrit r) : W.IsTight r := by
  apply WeakTight.tight
  refine ⟨h.lengths,h.null_length,?_,h.excess_zero⟩
  intro p hp0 hp D E le
  obtain ⟨q,hq⟩ := exists_cut hp0 hp
  rw [hq.vanish W D,hq.vanish W E,Subobject.pull_iInf]
  exact iInf_congr fun t => h.pullback_compact (hq.nonneg t) (hq.smooth t) (hq.compact t) le

private lemma guard (h : W.PCrit r) : W.HasGuard := by
  intro P Q V hs
  filter_upwards [(P+Q).eventually_clear_proof hs.sum.smooth,
    (P+Q+ofY V+ofSeam 0).eventually_wide,(ofY V).eventually_wide] with D hc hw hv
  apply (h.tight.full_triple hs hc hv).mp
  have hh := h.lowerTriple D hs (le_refl (0 : Profile)) .zero .zero
    (inf_eq_right.mpr hs.left.nonneg.1) (inf_eq_right.mpr hs.right.nonneg.1) hw
  rw [tripleB,ofSeam_zero,add_zero,sub_add_cancel,mul_add] at hh
  exact hh

end PCrit

public theorem pCrit_iff_isSharp_proof (W : PairSheet C) (r : ℝ) :
    W.PCrit r ↔ W.IsSharp r := by
  exact ⟨fun h => ⟨h.tight,h.guard,h.swap.guard⟩,IsSharp.necessary⟩

end BSD.P2.PairSheet
end

end OAI.NumberTheory.BirchSwinnertonDyer
