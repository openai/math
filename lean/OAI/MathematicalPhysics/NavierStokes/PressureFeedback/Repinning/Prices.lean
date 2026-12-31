module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.IncidentEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Accounting
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Basic
public import OAI.Analysis.AsymptoticField.MovingDomain.ClocksAsEstimateSheets
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sales

/-! # Station prices

* Price calculus: clips, bills, packs. In particular clip
  prices improve to sup prices.
* Calculations with plots.
* Diagnostic price for request.
-/

open OAI.Analysis.AsymptoticField.AnalyticBall OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Repinning

open Analysis.AsymptoticField HarmonicTransfer Ports Set
open scoped FastCol Fast

variable [Scale] [p : Params]

open TwoRegionControl Return MovingDomain Metric

/-! ## Clip prices -/

section

section
omit [Params]
variable {A B : ℝ} {f : Wind} {I : Set 𝓡} {D : 𝓡 → Set AsymptoticVector3} {r : ℝ}

theorem sound_mono (h : Sound I D r A f) (hle : A ≤ B) : Sound I D r B f :=
  h.mono subset_rfl (fun _ _ => subset_rfl) le_rfl hle

theorem sound_smul (h : Sound I D r A f) (a : 𝓡) : Sound I D r (‖a‖ * A) (a • f) where
  ni := NearlyInternalOn.smul (.const a) h.ni
  reg t ht := RegularOn.smul (.const a) (h.reg t ht)
  jet t ht x hx := JetBound.smul (.const a) (h.jet t ht x hx)
  div t ht x hx :=
    (cdiv_smul_post (f t) a x).trans (smul_eq_zero_of_right _ (h.div t ht x hx))

theorem sound_trim (h : Sound I D r A f) (ho : ∀ t ∈ I, IsOpen (D t)) :
    Sound I D r A (trimWind I D f) :=
  h.congr (fun _ ht _ hx => trimWind_eq ht hx) ho

theorem sound_reprice (h : Sound I D r A f)
    (ho : ∀ t ∈ I, IsOpen (D t))
    (step : ∀ t ∈ I, JetStep (D t) (closedBall 0 r))
    (hb : ∀ t ∈ I, ∀ y ∈ D t, ‖f t y‖ ≤ B) :
    Sound I D r B f :=
  { h with jet := fun t ht =>
      (h.reg t ht).interp (ho _ ht) subset_rfl (step _ ht) (h.jet t ht) (hb _ ht) }

theorem tube_step {L : Set AsymptoticVector3} {v : AsymptoticVector3 → AsymptoticVector3} :
    JetStep (tube L r v) (closedBall 0 r) := by
  apply JetThick.step
  rintro x ⟨y, hy, hxy⟩ z hz s hs
  exact ⟨y, hy, JetThick.closedBall _ _ _ hxy z (mem_closedBall_zero_iff.mp hz) s hs⟩

theorem sw_step : JetStep swBall (closedBall 0 1) := by
  simpa only [closedBall, dist_zero_right] using (JetThick.ball (0 : AsymptoticVector3) 1).step

end

omit [Scale] in
theorem pad_pos : 0 < pad := inv_pos.mpr (Real.exp_pos _)

variable [Baseline]

theorem parentPad_open {t} : IsOpen (parentPad t) := tube_open pad_pos
theorem childPad_open {t} : IsOpen (childPad t) := tube_open pad_pos

namespace Small
variable {c c' : Clip} {A B : ℝ}

theorem nonneg (h : Small c A) : 0 ≤ A :=
  (h.side.jet _ ⟨le_rfl, turn_lt_back.le⟩ _ (mem_ball_self one_pos)).nonneg

theorem mono (h : Small c A) (hle : A ≤ B) : Small c B :=
  ⟨sound_mono h.side hle, sound_mono h.parent hle, sound_mono h.child hle⟩

theorem zero (h : 0 ≤ A) : Small 0 A := ⟨.zero h, .zero h, .zero h⟩

theorem add (h : Small c A) (k : Small c' B) : Small (c + c') (max A B) where
  side := h.side.add k.side
  parent := h.parent.add k.parent
  child := h.child.add k.child

theorem smul (h : Small c A) (a : 𝓡) : Small (a • c) (‖a‖ * A) where
  side := sound_smul h.side a
  parent := sound_smul h.parent a
  child := sound_smul h.child a

theorem neg (h : Small c A) : Small (-c) A := by
  simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using h.smul (-1)

theorem sub (h : Small c A) (k : Small c' B) : Small (c - c') (max A B) :=
  sub_eq_add_neg c c' ▸ h.add k.neg

theorem trim (h : Small c A) : Small c.trim A where
  side := sound_trim h.side fun _ _ => isOpen_ball
  parent := sound_trim h.parent fun _ _ => parentPad_open
  child := sound_trim h.child fun _ _ => childPad_open

theorem close (h : Small (c - c') A) : CloseClip c c' A where
  side t ht y hy := (h.side.jet t ht y hy).norm
  parent t ht y hy := (h.parent.jet t ht y hy).norm
  child t ht y hy := (h.child.jet t ht y hy).norm

/-- Any sup price suffices. No loss of radius. -/
theorem reprice (h : Small c A)
    (s : ∀ t ∈ swTime, ∀ y ∈ swBall, ‖c.1 t y‖ ≤ B)
    (u : ∀ t ∈ parentTimes, ∀ y ∈ parentPad t, ‖c.2.1 t y‖ ≤ B)
    (v : ∀ t ∈ childTimes, ∀ y ∈ childPad t, ‖c.2.2 t y‖ ≤ B) : Small c B where
  side := sound_reprice h.side (fun _ _ => isOpen_ball) (fun _ _ => sw_step) s
  parent := sound_reprice h.parent (fun _ _ => parentPad_open) (fun _ _ => tube_step) u
  child := sound_reprice h.child (fun _ _ => childPad_open) (fun _ _ => tube_step) v

theorem sub_close (h : Small c A) (k : Small c' B) {δ} (e : CloseClip c c' δ) :
    Small (c - c') δ :=
  (h.sub k).reprice e.side e.parent e.child

end Small

end

/-! ## Bill and pack prices -/

section

variable {d d' : Dial}

namespace PinFee
variable {r s : Line} {A B : ℝ}

theorem nonneg (h : PinFee d r A) : 0 ≤ A := h.hist.nonneg

theorem mono (h : PinFee d r A) (hle : A ≤ B) : PinFee d r B :=
  ⟨h.repin, h.hist.mono hle⟩

theorem zero (h : 0 ≤ A) : PinFee d 0 A :=
  ⟨.zero, (Hist2.zero _).mono h⟩

theorem smul (h : PinFee d r A) (a : 𝓡) : PinFee d (a • r) (‖a‖ * A) :=
  ⟨h.repin.smul a, h.hist.const_smul a⟩

theorem neg (h : PinFee d r A) : PinFee d (-r) A :=
  ⟨h.repin.neg, h.hist.neg⟩

theorem restrict [FarApart] (h : PinFee d r A) (hd : d.OK) (sub : d'.Sub d) : PinFee d' r A :=
  ⟨h.repin, h.hist.restrict (sub.clock hd)⟩

variable [FarApart]

theorem add (h : PinFee d r A) (k : PinFee d s B) (hd : d.OK) :
    PinFee d (r + s) (max A B) :=
  ⟨h.repin.add k.repin, h.hist.add k.hist hd.clock⟩

theorem sub (h : PinFee d r A) (k : PinFee d s B) (hd : d.OK) :
    PinFee d (r - s) (max A B) :=
  sub_eq_add_neg r s ▸ h.add k.neg hd

end PinFee

variable [Baseline]

variable {P P' D D' : ℝ} {b b' : Bill}

namespace Charge

theorem mono (h : Charge d b P D) (hp : P ≤ P') (hc : D ≤ D') : Charge d b P' D' :=
  ⟨h.trim, h.h.mono hp, h.j.mono hp, h.mute, h.small.mono hc⟩

theorem zero (hp : 0 ≤ P) (hc : 0 ≤ D) : Charge d 0 P D :=
  ⟨Bill.trim_zero, (PathExtensionBound.zero _).mono hp, (PathExtensionBound.zero _).mono hp,
    fun _ _ _ => rfl, .zero hc⟩

theorem smul (h : Charge d b P D) (a : 𝓡) : Charge d (a • b) (‖a‖ * P) (‖a‖ * D) where
  trim := by rw [Bill.trim_smul, h.trim]
  h := h.h.const_smul a
  j := h.j.const_smul a
  mute t ht ht' := by change a • b.2.1 t = 0; rw [h.mute t ht ht', smul_zero]
  small := h.small.smul a

theorem neg (h : Charge d b P D) : Charge d (-b) P D := by
  simpa only [norm_neg, norm_one, one_mul, neg_one_smul] using h.smul (-1)

theorem restrict [FarApart] (h : Charge d b P D) (hd : d.OK) (sub : d'.Sub d) :
    Charge d' b P D :=
  ⟨h.trim, h.h.restrict (sub.clock hd), h.j.restrict (sub.clock hd), h.mute, h.small⟩

variable [FarApart]

theorem add (h : Charge d b P D) (k : Charge d b' P' D') (hd : d.OK) :
    Charge d (b + b') (max P P') (max D D') where
  trim := by rw [Bill.trim_add, h.trim, k.trim]
  h := h.h.add k.h hd.clock
  j := h.j.add k.j hd.clock
  mute t ht ht' := by
    change b.2.1 t + b'.2.1 t = 0
    rw [h.mute t ht ht', k.mute t ht ht', add_zero]
  small := h.small.add k.small

theorem sub (h : Charge d b P D) (k : Charge d b' P' D') (hd : d.OK) :
    Charge d (b - b') (max P P') (max D D') :=
  sub_eq_add_neg b b' ▸ h.add k.neg hd

end Charge

namespace Cash

theorem nonneg (h : Cash d b P) : 0 ≤ P := h.h.nonneg

theorem mono (h : Cash d b P) (hle : P ≤ P') : Cash d b P' :=
  Charge.mono h hle hle

theorem zero (hp : 0 ≤ P) : Cash d 0 P := Charge.zero hp hp

theorem neg (h : Cash d b P) : Cash d (-b) P := Charge.neg h

theorem smul (h : Cash d b P) (a : 𝓡) : Cash d (a • b) (‖a‖ * P) :=
  Charge.smul h a

variable [FarApart]

theorem add (h : Cash d b P) (k : Cash d b' P') (hd : d.OK) :
    Cash d (b + b') (max P P') :=
  Charge.add h k hd

theorem sub (h : Cash d b P) (k : Cash d b' P') (hd : d.OK) :
    Cash d (b - b') (max P P') :=
  Charge.sub h k hd

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Bill} (hd : d.OK)
    (hp : 0 ≤ P) (h : ∀ i ∈ s, Cash d (f i) P) : Cash d (∑ i ∈ s, f i) P := by
  exact Finset.sum_induction f (fun b => Cash d b P)
    (fun _ _ h₁ h₂ => (h₁.add h₂ hd).mono (max_le le_rfl le_rfl))
    (zero hp) h

end Cash

variable {S S' : ℝ} {x y : Pack}

namespace Fee

theorem mono (h : Fee d x S P D) (hs : S ≤ S') (hp : P ≤ P') (hc : D ≤ D') :
    Fee d x S' P' D' :=
  ⟨h.r.mono hs, h.bill.mono hp hc⟩

theorem zero (hs : 0 ≤ S) (hp : 0 ≤ P) (hc : 0 ≤ D) : Fee d 0 S P D :=
  ⟨.zero hs, .zero hp hc⟩

theorem neg (h : Fee d x S P D) : Fee d (-x) S P D :=
  ⟨h.r.neg, h.bill.neg⟩

theorem smul (h : Fee d x S P D) (a : 𝓡) :
    Fee d (a • x) (‖a‖ * S) (‖a‖ * P) (‖a‖ * D) :=
  ⟨h.r.smul a, h.bill.smul a⟩

variable [FarApart]

theorem restrict (h : Fee d x S P D) (hd : d.OK) (sub : d'.Sub d) :
    Fee d' x S P D :=
  ⟨h.r.restrict hd sub, h.bill.restrict hd sub⟩

theorem add (h : Fee d x S P D) (k : Fee d y S' P' D') (hd : d.OK) :
    Fee d (x + y) (max S S') (max P P') (max D D') :=
  ⟨h.r.add k.r hd, h.bill.add k.bill hd⟩

theorem sub (h : Fee d x S P D) (k : Fee d y S' P' D') (hd : d.OK) :
    Fee d (x - y) (max S S') (max P P') (max D D') :=
  ⟨h.r.sub k.r hd, h.bill.sub k.bill hd⟩

theorem effective (h : Fee d x S P D) (hd : d.OK) :
    PathExtensionBound d.clock x.effective (max P S) :=
  h.bill.h.sub h.r.hist.toPathExtensionBound hd.clock

end Fee

namespace Cheap

theorem zero : Cheap d 0 :=
  have g : 0 ≤ (fee 302)⁻¹ := inv_nonneg.mpr (Real.exp_pos _).le
  Fee.zero g g g

variable [FarApart]

theorem add (h : Cheap d x) (k : Cheap d y) (hd : d.OK) : Cheap d (x + y) := by
  simpa only [max_self] using Fee.add h k hd

theorem sub (h : Cheap d x) (k : Cheap d y) (hd : d.OK) : Cheap d (x - y) := by
  simpa only [max_self] using Fee.sub h k hd

theorem effective (h : Cheap d x) (hd : d.OK) :
    PathExtensionBound d.clock x.effective (fee 302)⁻¹ := by
  simpa only [max_self] using Fee.effective h hd

end Cheap

end

variable [Baseline]

theorem Bill.continuous_trim : Continuous Bill.trim :=
  trimmer.continuous

/-! ## Plots -/

namespace Peered
variable {u v : 𝓡 → Wind}

theorem add (hu : Peered u) (hv : Peered v) : Peered (fun z => u z + v z) where
  visible z hz := (hu.visible z hz).add (hv.visible z hz)
  disc t ht x hx := (hu.disc t ht x hx).add (hv.disc t ht x hx)

theorem congr (hu : Peered u) (e : ∀ z, ‖z‖ < 1 → Same (u z) (v z)) : Peered v where
  visible z hz := (e z hz).symm.visible (hu.visible z hz)
  disc t ht x hx := (hu.disc t ht x hx).congr fun z hz => e z hz t ht hx

end Peered

/-- Take a tangent under a given pack fee. -/
theorem Purses.derive [Purses] {d : Dial} (hd : d.OK) {x : 𝓡 → Pack} (plot : Pack.Plot x)
    {S P D} (h : ∀ z, ‖z‖ < 1 → Fee d (x z - x 0) S P D) :
    ∃ v, HasSlope x v ∧ Fee d v S P D := by
  have h0 := h 0 (by rw [norm_zero]; exact one_pos)
  have hw := totalPack hd h0.r.nonneg h0.bill.h.nonneg h0.bill.small.nonneg
  have e (y) : (packPurse d S P D).B y 1 ↔ Fee d y S P D := by
    change Fee d y (S * 1) (P * 1) (D * 1) ↔ _
    simp only [mul_one]
  obtain ⟨v, s, hv, _⟩ := hw.linear zero_le_one plot (fun z hz => (e _).mpr (h z hz))
  exact ⟨v, s, (e _).mp hv⟩

/-! ## Clip billing -/

theorem small_request [Base] [Profile] {d : Dial} {x : Pack} {P D}
    (h : Charge d x.bill P D) : Small (request x).2.2 (max D P) :=
  h.small.sub (Profile.small_reg h.h.val).trim

end PressureFeedback.Repinning

end

end OAI.MathematicalPhysics.NavierStokes
