module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Ward
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Lower.Room
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Layout.Tools
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.StackBasic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Straight


open OAI.Analysis.AsymptoticField Hyperfinite
open PlanarIsometry
open SmoothRepresentative
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace VorticityPreparation.Asymptotic.Wind

open Set Filter
open scoped Real Topology FastVector FastCol

namespace Lower

variable [Scale]

/-! ## Slots -/

section

variable {p : AsymptoticVector3} {y : RepresentativeSequence R3}

theorem location (b : Bool) : VRep (fun _ => VortexWinding.Twin.location b) (desk b) := by
  cases b
  · exact VRep.zero
  · exact cases_fin_three (Represents.natCast 4) Represents.zero Represents.zero

theorem period {k : RepresentativeSequence ℤ} {n : 𝓡}
    (hn : Represents (fun i => (k i : ℝ)) n) (hy : VRep y p) :
    VRep (fun i => y i + VortexWinding.period (k i)) (shift n p) :=
  hy.add (axis hn)

variable {c : Cast} {j : Fin c.k} {Z : RepresentativeSequence ℝ} {z : 𝓡}

/-- Slot membership lifts if we allow a bit of slack. -/
theorem ofSlot {A B : ℝ} {a b a' b' : 𝓡} (hz : Represents Z z) (hs : c.atSlot j a' b' z)
    (ha : Represents (fun _ => A) a) (hb : Represents (fun _ => B) b) (ha' : a < a') (hb' : b' < b) :
    Ev i, VortexWinding.Split.atSlot c j A B (Z i) := by
  obtain ⟨n, ⟨N, hn⟩, hl, hr⟩ := hs
  have ht :=
    ((Represents.natCast c.degree).mul (hz.sub hn)).sub
      ((Represents.natCast c.d).mul (Represents.natCast j.val))
  exact ((ha.lt ht (ha'.trans_le hl)).and (ht.lt hb (hr.trans_lt hb'))).mono
    fun i h => ⟨N i, h.1.le, h.2.le⟩

/-- Non-membership also lifts (closed intervals; no slack required). -/
theorem negSlot (hz : Represents Z z) (hs : ¬ c.atSlot j (-0.1) 1.1 z) :
    Ev i, ¬ VortexWinding.Split.atSlot c j (-0.1) 1.1 (Z i) := by
  apply holds_not.mpr
  intro h
  obtain ⟨N, hN⟩ := holds_exists.mp h
  let F i := c.degree * (Z i - N i) - c.d * (j.val : ℝ)
  obtain ⟨f, hf', hf⟩ := (Represents.ofScientific ..).neg.capture_Icc (Represents.ofScientific ..)
    (x := F) hN
  have hd : 0 < c.degree := Nat.mul_pos c.k_odd.pos c.d_odd.pos
  have hd' : (c.degree : 𝓡) ≠ 0 := by positivity
  apply hs
  refine ⟨z - (f + c.d * (j.val : 𝓡)) / c.degree, ⟨N, ?_⟩, ?_⟩
  · apply (hz.sub ((hf.add ((Represents.natCast _).mul (Represents.natCast _))).div
      (Represents.natCast _) hd')).congr
    exact holds_of_all fun i => by unfold F; field_simp; ring
  · rw [sub_sub_cancel, mul_div_cancel₀ _ hd', add_sub_cancel_right]
    exact hf'

end

/-! ## Descending the ward -/

namespace Port
variable (b : Port)

/-- Ward with correct smooth representatives (on all eligible depths). -/
structure Frame (w : Ward) : Prop where
  warm : SMRep (fun i => (b.W i).warm) (fun p : CEu 3 => w.warm p.toVc)
  warm_jet (p) : JetBound {v | ‖v‖ ≤ 1} w.warm p 1
  spine {n} : b.t.s.fits n →
    SMRep (fun i => (b.W i).spine (n.seq i)) (fun p : CEu 3 => CEu.ofVc (w.spine n p.toVc))
  spine_jet {n} : b.t.s.fits n → ∀ p, JetBound {v | ‖v‖ ≤ ‖b.t.s.len n‖⁻¹} (hor ∘ w.spine n) p 1

/-- Only descending horizontal coordinates. The estimates use slow fees
and width cost proportional (up to slow factors) to longitudinal growth. -/
theorem spineCoord {n} (hn : b.t.s.fits n) (j : Fin 3) (hj : j ≠ 2) :
    ∃ f : AsymptoticVector3 → 𝓡,
      SMRep (fun i y => (b.W i).spine (n.seq i) y j) (fun p : CEu 3 => f p.toVc) ∧
      ∀ p, JetBound {v | ‖v‖ ≤ ‖b.t.s.len n‖⁻¹} f p 1 := by
  let a := Real.log ‖b.t.s.len n‖
  have ha : Real.exp a = ‖b.t.s.len n‖ := Real.exp_log (norm_pos_iff.mpr (b.t.s.len_pos hn).ne')
  let D i := b.P i * (b.T i).K ^ n.seq i * ((b.T i).m : ℝ) ^ n.seq i
  have hd (i) : 0 < D i := by
    have := (b.ward i).P_pos
    have := (b.load i).twin.K_ge
    have := (b.load i).twin.one_le_m
    unfold D; positivity
  have hD : D ≼ scalePower a := by
    have := (b.slow.mul (b.fee b.seed hn n.mk_seq)).mul
      ((b.seed.len hn n.mk_seq).norm_le_exp_iff.mp ha.ge)
    rwa [one_mul, one_mul] at this
  have env z : Envelope (fun i y => (b.W i).spine (n.seq i) y j) z D b.P :=
    holds_of_all fun i => ⟨hd i, fun k => by
      rw [← one_div]
      exact ((b.ward i).spine _).jet k _ _ hj⟩
  obtain ⟨f, hf, hfj⟩ := FundedJet.descend (CEu 3) 𝓡
    (fun z => (env z).funded hD (show _ ≼ scalePower 0 from scalePower_zero.symm ▸ b.slow))
  rw [Real.exp_neg, ha, Real.exp_zero] at hfj
  exact ⟨fun p => f (CEu.ofVc p), hf, fun p =>
    ⟨(hf.comp_univ CEu.ofVc_smooth).regOn.regAt univ_mem, (hfj (CEu.ofVc p)).bound⟩⟩

theorem frame : ∃ w, b.Frame w := by
  obtain ⟨f, hf, jf⟩ := descend (X := CEu 3) (Y := 𝓡) b.slow b.pos
    (fun i => (b.ward i).warm_jet)
  choose! x hx jx using fun n hn => b.spineCoord (n := n) hn 0 (by decide)
  choose! y hy jy using fun n hn => b.spineCoord (n := n) hn 1 (by decide)
  refine ⟨⟨fun p => f (CEu.ofVc p), fun n p => ![x n p, y n p, b.t.s.len n * p 2]⟩, hf,
    fun p => ⟨(hf.comp_univ CEu.ofVc_smooth).regOn.regAt univ_mem, (jf (CEu.ofVc p)).bound⟩,
    ?_, ?_⟩
  · intro n hn
    have hz := (SMRepOn.const (b.seed.len hn n.mk_seq)).mul
      (CEu.toVc_smooth.proj (2 : Fin 3))
    apply ((hx n hn).triple (hy n hn) hz).congr_represents
    exact fun _ _ _ _ => holds_of_all fun i => Eventually.of_forall fun p =>
      VortexWinding.Clasp.vec_ext rfl rfl (((b.ward i).spine _).longitude p)
  · intro n hn p
    apply JetBound.pi zero_le_one
    exact cases_fin_two (jx n hn p) (jy n hn p)

namespace Frame

variable {b} {w : Ward} (h : b.Frame w)
include h

variable {p : AsymptoticVector3} {y : RepresentativeSequence R3}

theorem warm_represents (hy : VRep y p) : Represents (fun i => (b.W i).warm (y i)) (w.warm p) :=
  h.warm.repOn (z := CEu.ofVc p) trivial hy

theorem heart (hy : VRep y p) (h' : Ev i, y i ∈ (b.W i).heart) : p ∈ w.heart := by
  refine ⟨(h.warm_represents hy).eq_of_eq Represents.one (h'.mono fun _ hi => hi.1), ⟨?_, ?_⟩, ?_⟩
  · exact (Represents.ofScientific ..).neg.le (hy 0)
      (h'.mono fun _ hi => le_trans (by norm_num) hi.2.1.1)
  · exact (hy 0).le (Represents.ofScientific ..) (h'.mono fun _ hi => hi.2.1.2.trans (by norm_num))
  · exact (hy 1).abs.le (Represents.ofScientific ..) (h'.mono fun _ hi => hi.2.2.trans (by norm_num))

/-- Being in the zone *implies* the condition on representatives,
since the test on the marker is strict. -/
theorem zone (hy : VRep y p) (hp : p ∈ w.zone) : Ev i, y i ∈ (b.W i).zone :=
  Represents.zero.lt (h.warm_represents hy) hp

theorem rim : w.zone ⊆ rim := by
  intro p hp
  obtain ⟨y, hy⟩ := VRep.exists_rep p
  have d := (h.zone hy hp).mono fun i hi => (b.ward i).box _ hi
  refine ⟨(hy 0).abs.le (Represents.natCast 9) (d.mono fun _ k => abs_le.mpr ?_),
    (hy 1).abs.le (Represents.ofScientific ..) (d.mono fun _ k => k.2.trans (by norm_num))⟩
  exact ⟨le_trans (by norm_num) k.1.1, k.1.2.trans (by norm_num)⟩

variable {n : Hyper ℕ} (hn : b.t.s.fits n)
include hn

theorem spine_rep {n'} (hm : Hyper.mk n' = n) (hy : VRep y p) :
    VRep (fun i => (b.W i).spine (n' i) (y i)) (w.spine n p) := by
  have he : Ev i, n.seq i = n' i := Hyper.mk_eq.mp (n.mk_seq.trans hm.symm)
  exact ((h.spine hn).repOn (z := CEu.ofVc p) trivial hy).congr (he.mono fun _ h => by rw [h])

theorem returns : Returns w.zone w.heart n (w.spine n) where
  self := by
    rintro rfl p hp
    obtain ⟨y, hy⟩ := VRep.exists_rep p
    exact (h.spine_rep hn (n' := fun _ => 0) rfl hy).eq_of_eq hy
      ((h.zone hy hp).mono fun i hi => ((b.ward i).spine 0).base _ hi rfl)
  core := by
    intro hn' p hp
    obtain ⟨y, hy⟩ := VRep.exists_rep p
    have he : Ev i, 0 < n.seq i := by transfer i [hn']; exact hn'
    exact h.heart (h.spine_rep hn n.mk_seq hy)
      (((h.zone hy hp).and he).mono fun i hi => ((b.ward i).spine _).heart hi.2 hi.1)

theorem placed (p) (hp : p ∈ w.zone) :
    b.t.ambient (zeros n) (ring p) = b.t.s.size n • ring (w.spine n p) := by
  obtain ⟨y, hy⟩ := VRep.exists_rep p
  have zon := (h.returns hn).mapsTo Subset.rfl w.heart_subset hp
  exact ((b.stack hn n.mk_seq).endpoint (circum hy (h.rim hp))).eq_of_eq
    ((circum (h.spine_rep hn n.mk_seq hy) (h.rim zon)).smul
      (b.seed.size hn n.mk_seq))
    ((h.zone hy hp).mono fun i hi => ((b.ward i).spine _).stack_placed hi _)

theorem spineLaw : w.Spine b.t n where
  reg := (CEu.toVc_smooth.comp_univ ((h.spine hn).comp_univ CEu.ofVc_smooth)).regOn
  jet := h.spine_jet hn
  repeats := by
    intro d hd p
    obtain ⟨k, hk⟩ := hd
    obtain ⟨y, hy⟩ := VRep.exists_rep p
    have hs := h.spine_rep hn n.mk_seq (period hk hy)
    have ht := h.spine_rep hn n.mk_seq hy
    apply funext
    refine cases_fin_two ((hs 0).eq_of_eq (ht 0) (holds_of_all fun i => ?_))
      ((hs 1).eq_of_eq (ht 1) (holds_of_all fun i => ?_))
    all_goals
      dsimp
      rw [((b.ward i).spine _).shift]
      simp [VortexWinding.period]
  longitude p := by
    obtain ⟨y, hy⟩ := VRep.exists_rep p
    exact (h.spine_rep hn n.mk_seq hy 2).eq_of_eq ((b.seed.len hn n.mk_seq).mul (hy 2))
      (holds_of_all fun i => ((b.ward i).spine _).longitude _)
  placed := h.placed hn
  returns := h.returns hn
  horizontal p hp v hv := by
    obtain ⟨y, hy⟩ := VRep.exists_rep p
    obtain ⟨dy, hdy⟩ := VRep.exists_rep v
    let u i : R3 := !₂[dy i 0, dy i 1, 0]
    have hu : VRep u v := cases_fin_three (hdy 0) (hdy 1) (hv.symm ▸ Represents.zero)
    have hd : VRep (fun i => (fderiv ℝ ((b.W i).spine (n.seq i)) (y i)) (u i))
        (dirDerivWithin univ v (w.spine n) p) :=
      ((h.spine hn).cd uniqueDiffOn_univ (show Represents _ (CEu.ofVc v) from hu)).repOn
        trivial (show Represents _ (CEu.ofVc p) from hy)
    exact hd.eq_of_eq (hu.smul (b.seed.wid n.mk_seq))
      ((h.zone hy hp).mono fun i hi => ((b.ward i).spine _).horizontal _ hi _ rfl)

omit hn

theorem base : w.Base b.t where
  warm_regular := (h.warm.comp_univ CEu.ofVc_smooth).regOn
  warm_jet := h.warm_jet
  warm_repeats d hd p := by
    obtain ⟨k, hk⟩ := hd
    obtain ⟨y, hy⟩ := VRep.exists_rep p
    exact (h.warm_represents (period hk hy)).eq_of_eq (h.warm_represents hy)
      (holds_of_all fun i => (b.ward i).warm_shift _ _)
  warm_range p := by
    obtain ⟨y, hy⟩ := VRep.exists_rep p
    exact ⟨Represents.zero.le (h.warm_represents hy)
      (holds_of_all fun i => ((b.ward i).warm_range _).1),
      (h.warm_represents hy).le Represents.one (holds_of_all fun i => ((b.ward i).warm_range _).2)⟩
  warm_room d p hp := by
    obtain ⟨y, hy, ht⟩ := occupant hp
    exact (h.warm_represents ((location d).add hy)).eq_of_eq Represents.one
      (holds_of_all fun i => (b.ward i).warm_room _ _ (ht i))
  rim := h.rim
  spine := h.spineLaw
  ni := by
    refine ⟨fun i p => ((b.W i).spine p.1 (WithLp.toLp 2 p.2)).ofLp, ?_⟩
    intro y p hp hy
    exact h.spine_rep hp hy.1 (show VRep (fun i => WithLp.toLp 2 (y i).2) p.2 from hy.2)

end Frame

/-! ## Descending the split -/

private theorem domain {p} (hp : p ∈ strip 1.2) :
    ∃ y, VRep y p ∧ ∀ i, y i ∈ VortexWinding.ctube 1.3 1.3 :=
  visit (by norm_num) (Represents.ofScientific ..) ⟨hp.1.trans (by norm_num), hp.2.trans (by norm_num)⟩

theorem makeSplit {w} (hw : b.Frame w) : ∃ s : Split, s.Base w b.c := by
  obtain ⟨m, r, hm⟩ := board b.slow (holds_of_all fun i => input_cycle (b.load i).move)
  obtain ⟨a, ha, -, han⟩ := afford b.slow (fun i => (b.load i).scale)
  obtain ⟨d, hd, hd0, hdn⟩ := afford b.slow (fun i => (b.load i).shrink)
  obtain ⟨f, hf, jf⟩ := descend (X := 𝓡) (Y := 𝓡) b.slow b.pos
    (fun i => (b.load i).angle)
  obtain ⟨g, hg, jg⟩ := descend (X := 𝓡) (Y := CEu 3) b.slow b.pos
    (fun i => (b.load i).offset)
  have rg : Regular (fun x => (g x).toVc) := (CEu.toVc_smooth.comp_univ hg).regOn
  let s : Split := ⟨a, d, f, fun x => hor (g x).toVc, m, r⟩
  have hrep {y p} (hy : VRep y p) :
      VRep (fun i => (b.S i).place b.c (y i)) (s.place b.c p) := by
    have hrot := spin (hf.repOn trivial (hy 2)) hy
    have hoff : VRep _ (g (p 2)).toVc := hg.repOn trivial (hy 2)
    have hxy := (hrot.smul hd).add hoff
    exact cases_fin_three (hxy 0) (hxy 1) ((Represents.natCast _).mul (hy 2))
  have heart : MapsTo (s.place b.c) (strip 1.2) w.heart := by
    intro p hp
    obtain ⟨y, hy, hy'⟩ := domain hp
    exact hw.heart (hrep hy) (holds_of_all fun i => (b.split i).heart (hy' i))
  refine ⟨s, {
    scale_ge := Represents.one.le ha (holds_of_all fun i => (b.split i).scale_ge)
    scale_norm := han
    shrink_pos := hd0
    shrink_norm := hdn
    det := (((ha.pow 3).mul (hd.pow 2)).mul (Represents.natCast _)).eq_of_eq Represents.one
      (holds_of_all fun i => (b.split i).det)
    request := hm.request
    rad_ge := hm.ge
    rad_norm := hm.unit
    angle_regular := hf.regOn
    angle_jet := jf
    angle_periodic := periodic hf.repOn (fun i => (b.split i).angle_periodic)
    offset_regular := RegularOn.pi (cases_fin_two (rg.apply 0) (rg.apply 1))
    offset_periodic := fun hn z => congrArg (hor ∘ CEu.toVc)
      (periodic hg.repOn (fun i => (b.split i).offset_periodic) hn z)
    heart := heart
    offset_jet := ?_
    placed := ?_
    left := ?_
    right := ?_
    angle_eq := ?_
  }⟩
  · intro z
    have j : JetBound {v | ‖v‖ ≤ 1} (fun x => (g x).toVc) z 1 :=
      ⟨rg.regAt univ_mem, (jg z).bound⟩
    exact JetBound.pi zero_le_one (cases_fin_two (j.apply 0) (j.apply 1))
  · intro p hp
    obtain ⟨y, hy, hy'⟩ := domain hp
    have rim' : p ∈ rim := ⟨hp.1.trans (by norm_num), hp.2.trans (by norm_num)⟩
    have hz : s.place b.c p ∈ w.zone := zero_lt_one.trans_eq (heart hp).1.symm
    refine (hm.f Represents.one (circum hy rim')).eq_of_eq
      ((circum (hrep hy) (hw.rim hz)).smul ha) (holds_of_all fun i => ?_)
    rw [VortexWinding.circZ, VortexWinding.circZ, Motion.conjOrtho_apply, cyc3.symm_apply_apply,
      (b.split i).placed _ (hy' i), map_smul]
  · intro p hp j hj
    obtain ⟨y, hy, hy'⟩ := domain hp
    have ht := ofSlot (A := 0.2) (B := 0.8) (hy 2) hj
      (Represents.ofScientific ..) (Represents.ofScientific ..) (by norm_num) (by norm_num)
    exact strip_of (Represents.ofScientific ..) (hrep hy)
      (ht.mono fun i hi => (b.split i).left _ (hy' i) j hi)
  · intro p hp hj
    obtain ⟨y, hy, hy'⟩ := domain hp
    have ht := holds_all_fin.mpr fun j => negSlot (hy 2) (hj j)
    exact strip_of (Represents.ofScientific ..) ((hrep hy).sub (location true))
      (ht.mono fun i hi => (b.split i).right _ (hy' i) hi)
  · intro z j hj
    obtain ⟨Z, hz⟩ := exists_represents z
    have ht := ofSlot (A := -1.1) (B := 2.1) hz hj
      (Represents.ofScientific ..).neg (Represents.ofScientific ..) (by norm_num) (by norm_num)
    exact (hf.repOn trivial hz).eq_of_eq (represents_fixed _)
      (ht.mono fun i hi => (b.split i).angle_eq _ _ hi)

end Port

end Lower

/-! ## Building a kit -/

open Lower

/-- Main existence theorem: sharp-scale winding kit. -/
public theorem buildKit [Scale] (c : Cast) : ∃ b : Kit, b.Valid c := by
  obtain ⟨b, rfl⟩ := port c
  obtain ⟨w, hw⟩ := b.frame
  obtain ⟨s, hs⟩ := b.makeSplit hw
  refine ⟨⟨b.T, b.W, b.k, b.P, b.t, b.r, w, s⟩, {
    big := b.big
    slow := b.slow
    law := b.twin
    real := b.ward
    twin := b.taken
    warm_represents := fun _ _ hy => hw.warm_represents hy
    ward := Taper.upgrade hw.base b.taken.toLaw
    split := Taper.split hs hw.base
    degree := ?_
  }⟩
  intro i
  apply le_trans _ (b.load i).degree
  exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) _

/-- Version without replay or ward/split (Paper II). -/
public theorem buildTwin [Scale] :
    ∃ t : Twin, ∃ r : 𝓡, 1 ≤ r ∧ ‖r‖ = 1 ∧ t.Law r := by
  obtain ⟨_, hb⟩ := buildKit ⟨1, 7, fun _ => 0, ⟨0, rfl⟩, ⟨3, rfl⟩, le_rfl⟩
  exact ⟨_, _, hb.twin.r_ge, hb.twin.r_norm, hb.twin.toLaw⟩

/-! ## Companion slide -/

variable [Scale]

/-- Translate the right room, fixing the left. The sharp distance
is unit; on representatives it need not stay bounded. -/
public theorem slide_room (d : 𝓡) (hd : 100 ≤ d) (hn : ‖d‖ = 1) :
    ∃ (m : AsymptoticSynthesis.Travel) (r : 𝓡), AsymptoticSynthesis.Request 0 r m ∧ 1 ≤ r ∧ ‖r‖ = 1 ∧
      (∀ p ∈ strip 1, m.f 1 (ring p) = ring p) ∧
      (∀ p ∈ strip 1, m.f 1 (room true p) = shift d (room true p)) := by
  obtain ⟨D, hD, hD'⟩ : ∃ D, Represents D d ∧ ∀ i, 100 ≤ D i := by
    refine ⟨fun i => max 100 (reprSeq d i), ?_, fun _ => le_max_left ..⟩
    have h100 : Represents (fun _ => (100 : ℝ)) (100 : 𝓡) := Represents.natCast 100
    simpa only [max_eq_right hd] using h100.max (represents_reprSeq d)
  obtain ⟨C, hC⟩ := LayerGeneration.Layout.slide
  choose G req left right using fun i => hC _ (hD' i)
  have hp : (fun i => (C * D i) ^ 10) ≼ 1 := by
    have hs : D ≼ 1 := by rw [← scalePower_zero, ← hD.norm_le_exp_iff, hn, Real.exp_zero]
    simpa only [one_mul, one_pow] using! ((Growth.const C).mul hs).pow 10
  obtain ⟨m, r, hm⟩ := board hp (holds_of_all req)
  refine ⟨m, r, hm.request, hm.ge, hm.unit, ?_, ?_⟩ <;> intro p hp
  · obtain ⟨y, hy, h⟩ := occupant hp
    have hc := circum hy (strip_subset_rim hp)
    exact (hm.f Represents.one hc).eq_of_eq hc (holds_of_all fun i => left i _ (h i))
  · obtain ⟨y, hy, h⟩ := occupant hp
    have hc : VRep (fun i => VortexWinding.circZ (y i) + !₂[0, 0, 4]) (room true p) :=
      (circum hy (strip_subset_rim hp)).add (axis (Represents.natCast 4))
    exact (hm.f Represents.one hc).eq_of_eq (hc.add (axis hD)) (holds_of_all fun i => right i _ (h i))

end VorticityPreparation.Asymptotic.Wind

end

end OAI.MathematicalPhysics.NavierStokes
