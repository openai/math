module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Dock
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Bourse
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RunOps
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.SmoothBiases
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Sales
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Glue
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Paint
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Timing
import OAI.Analysis.AsymptoticField.DifferentiatedBounds
import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
import OAI.Analysis.AsymptoticField.MovingDomain.ChebyshevExchange
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Carrier
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Turn
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Enter


open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.ApertureScript.Bias

open Analysis.AsymptoticField MovingDomain Set NonlinearStack Orr LeadingFrame
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

section
variable {H : ℝ} (hH : 0 < H)
include hH

lemma paid_cup (v : Vintage) {c r : 𝓡 → 𝓡}
    (h : Thirst c r H) :
    Fare (fun z => |r z| • v.cup (c z) (r z)) H := by
  obtain ⟨δ, hδ, hr, hc⟩ := h.fee
  have p : 0 < ‖r 0‖ := (inv_pos.mpr hH).trans_le h.gap
  have ne := norm_pos_iff.mp p
  have cup := Vintage.fee v hδ ne hr hc _ p (.inl le_rfl)
  have low : δ * ‖r 0‖ < ‖r 0‖ := mul_lt_of_lt_one_left p hδ
  have f : Fare r ‖r 0‖ :=
    (Veer.full (f := r) hr).mono (max_le low.le le_rfl)
  have a : Fare (fun z => |r z|) ‖r 0‖ := by
    have near z (hz : z ∈ MovingDomain.slit) : ‖r z - r 0‖ < ‖r 0‖ := (hr.bound hz).trans_lt low
    rcases le_total 0 (r 0) with h0 | h0
    · exact f.congr fun z hz => abs_of_pos (col_pos h0 (near z hz))
    · refine f.neg.congr fun z hz => abs_of_neg (neg_pos.mp (col_pos (neg_nonneg.mpr h0) ?_))
      rw [← neg_sub', norm_neg, norm_neg]
      exact near z hz
  exact (a.smul cup).mono (by trop [h.gap, hH, p])

end

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {X₀ : ℕ → Type} [Model X X₀]

/-- Cider parameters on a run. The beat (rate selector) will be part
of the second variable. -/
structure Cooler (k : Run X) (a : 𝓡) (s : X → Seat)
    (L c w : X → 𝓡) (H : ℝ) : Prop where
  one : 1 < H
  start : a ∈ k.time.dom
  launch : ∀ x, (s x).launch = a
  scene : ∀ x ∈ k.land.dom, (s x).Good k.time.dom
  rate : NearlyInternalOn L k.land.dom
  center : NearlyInternalOn c k.land.dom
  width : NearlyInternalOn w k.land.dom
  glass : MovingDomain.LineExtensionBound k.sheet (fun p => glass (s p.2) p.1) H
  thirst (p v) : MovingDomain.Ray k.sheet p v →
    let f z := p + z • v
    through (Prod.fst ∘ f) (s ∘ Prod.snd ∘ f)
      (L ∘ Prod.snd ∘ f) (c ∘ Prod.snd ∘ f) (w ∘ Prod.snd ∘ f) H

lemma light {k : Run X} {s : X → Seat} {a H} (hH : 1 < H)
    (ha : a ∈ k.time.dom)
      (h : MovingDomain.LineExtensionBound k.sheet (fun p => glass (s p.2) p.1) H) :
    Light k a s H :=
  have x_more := h.snd
  have n_more := x_more.snd
  have rest := n_more.snd.snd
  have inv := rest.snd
  have shape := rest.fst
  have q_eta := shape.fst
  have eta := q_eta.snd
  ⟨hH, shape.snd, inv.snd, q_eta.fst, inv.fst,
    eta.sub_same ((eta.comp (k.atTime ha)).comp k.place),
    h.fst, x_more.fst, n_more.fst⟩

namespace Cooler
variable {k : Run X} {a : 𝓡} {s : X → Seat} {L c w : X → 𝓡}
variable {H : ℝ} (h : Cooler k a s L c w H)
include h

lemma light : Light k a s H :=
  Bias.light h.one h.start h.glass

variable (v : Vintage)

lemma cider :
    MovingDomain.LineExtensionBound k.sheet
      (fun p => v.cider (s p.2) (L p.2) (c p.2) (w p.2) p.1) (H^2) := by
  let r (p : 𝓡 × X) := ((s p.2).shape p.1).r / w p.2
  let e (p : 𝓡 × X) := ((s p.2).peak (L p.2) p.1 - c p.2) / w p.2
  have hp := zero_lt_one.trans h.one
  have rne p (hmem : p ∈ k.sheet.dom) : r p ≠ 0 := by
    have gap : H⁻¹ ≤ ‖r (p + (0 : 𝓡) • 0)‖ := (h.thirst _ _ (.zero hmem)).gap
    rw [smul_zero, add_zero] at gap
    exact norm_pos_iff.mp ((inv_pos.mpr hp).trans_le gap)
  have wne (p : 𝓡 × X) hmem : w p.2 ≠ 0 := (div_ne_zero_iff.mp (rne p hmem)).2
  have hcup : MovingDomain.LineExtensionBound k.sheet (fun p => |r p| • v.cup (e p) (r p)) H := by
    refine LineExtensionBound.mk' hp.le ?_ fun p d hr =>
      paid_cup hp v (c := fun z => e (p + z • d)) (r := fun z => r (p + z • d)) (h.thirst _ _ hr)
    have tail := h.glass.ni.snd.snd.snd
    have shape := tail.snd.fst
    have width := h.width.comp k.place.ni k.place.maps
    have nr : NearlyInternalOn r k.sheet.dom :=
      (shape.fst.fst.div shape.snd
        (fun _ hm => ((h.scene _ hm.2).D_pos hm.1).ne')).div width wne
    have ne : NearlyInternalOn e k.sheet.dom :=
      ((shape.fst.snd.add ((h.rate.comp k.place.ni k.place.maps).mul
        tail.fst)).sub (h.center.comp k.place.ni k.place.maps)).div width wne
    exact nr.abs.smul (Vintage.families v ne nr rne)
  rw [sq]
  refine (h.light.D.smul hcup).congr ?_
  intro p hm
  dsimp only
  rw [smul_smul, Vintage.cider]
  have hs := h.scene _ hm.2
  congr 1
  rw [show |r p| = ((s p.2).shape p.1).r / |w p.2| from
    (abs_div _ _).trans (by rw [abs_of_pos (hs.r_pos hm.1)]),
    ← mul_div_assoc, PlaneKinematics.Shape.r, mul_div_cancel₀ _ (hs.D_pos hm.1).ne']

lemma press [ModelVectorSpace X X₀] (hk : k.Short) :
    MovingDomain.LineExtensionBound k.sheet
      (fun p => v.press (s p.2) (L p.2) (c p.2) (w p.2) p.1) (H^9) := by
  simp only [Vintage.press, h.launch]
  rw [show (9 : ℕ) = 7 + 2 from rfl, pow_add]
  have charge := h.light.fill_from hk h.start (h.cider v).fst
    ((h.cider v).snd.comp (k.atTime h.start))
  exact charge

end Cooler

/-- Treat a passive beat parameter as part of the second variable in
the run. -/
def carousel (k : Run X) (B : Set 𝓡) : Run (X × 𝓡) :=
  ⟨k.time, ⟨k.land.dom ×ˢ B, fun x => k.land.dir x.1 ×ˢ {0}⟩⟩

def drop (p : 𝓡 × X × 𝓡) := (p.1, p.2.1)

variable {k : Run X}

omit [Model X X₀] in
lemma lower {B : Set 𝓡} {p v}
    (h : MovingDomain.Ray (carousel k B).sheet p v) :
    MovingDomain.Ray k.sheet (drop p) (drop v) ∧ v.2.2 = 0 := by
  have stay z hz : drop p + z • drop v ∈ k.sheet.dom :=
    ⟨(h.stays z hz).1, (h.stays z hz).2.1⟩
  rcases h.dir with (⟨e, d⟩ | ⟨e, d⟩) | rfl
  · exact ⟨⟨.inl (.inl ⟨congrArg Prod.fst e, d⟩), stay⟩, congrArg Prod.snd e⟩
  · exact ⟨⟨.inl (.inr ⟨e, d.1⟩), stay⟩, d.2⟩
  · exact ⟨⟨.inr rfl, stay⟩, rfl⟩

lemma drop_map (k : Run X) (B) :
    (carousel k B).sheet.Maps k.sheet drop :=
  ⟨NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.fst, fun _ h => ⟨h.1, h.2.1⟩,
    fun _ _ hr => ⟨_, (lower hr).1.dir, fun _ _ => rfl⟩⟩

lemma pick_map (k : Run X) {B : Set 𝓡} {b} (hb : b ∈ B) :
    k.sheet.Maps (carousel k B).sheet (fun p => (p.1, p.2, b)) := by
  refine ⟨NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.prod (.const _)),
    fun _ h => ⟨h.1, h.2, hb⟩, fun _ v hr => ⟨(v.1, v.2, 0), ?_, by simp⟩⟩
  rcases hr.dir with (⟨e, d⟩ | ⟨e, d⟩) | rfl
  · exact .inl (.inl ⟨Prod.ext e rfl, d⟩)
  · exact .inl (.inr ⟨e, d, rfl⟩)
  · exact .inr rfl

section
variable [ModelVectorSpace X X₀]

lemma gathered {f : 𝓡 × X × 𝓡 → AsymptoticMatrix3} {A : ℝ} {n : 𝓡}
    (hf : MovingDomain.LineExtensionBound (carousel k (irange 0 n)).sheet f A) :
    MovingDomain.LineExtensionBound k.sheet
      (fun p => isum 0 n (fun b => f (p.1, p.2, b))) (‖isize 0 n‖ * A) :=
  LineExtensionBound.isum (S := k.sheet) (f := fun p b => f (p.1, p.2, b))
    (hf.ni.comp (NearlyInternalOn.id.fst.fst.prod
      (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd))
      (fun _ h => ⟨h.1.1, h.1.2, h.2⟩)) hf.nonneg (fun _ hb => hf.comp (pick_map k hb))

/-- Bias stress return for one lane (sum of energy-completed
`press` across beat keys; squared taper × probe weight in `weight`). -/
def vat (v : Vintage) (n : 𝓡) (s : Seat)
    (L c w : 𝓡 → 𝓡) (weight t : 𝓡) :=
  isum 0 n fun b => weight • v.press s (L b) (c b) (w b) t

/-- The charge for all beats of a lane. -/
lemma vat_bill (v : Vintage)
    {s : X → Seat} {L c w : X → 𝓡 → 𝓡} {f : X → 𝓡} {a n} {A H : ℝ}
    (hH : 1 < H) (hk : k.Short) (ha : a ∈ k.time.dom)
    (hlaunch : ∀ x, (s x).launch = a)
    (hscene : ∀ x ∈ k.land.dom, (s x).Good k.time.dom)
    (hL : NearlyInternalOn (Function.uncurry L) (k.land.dom ×ˢ irange 0 n))
    (hc : NearlyInternalOn (Function.uncurry c) (k.land.dom ×ˢ irange 0 n))
    (hw : NearlyInternalOn (Function.uncurry w) (k.land.dom ×ˢ irange 0 n))
    (hg : MovingDomain.LineExtensionBound k.sheet (fun p => glass (s p.2) p.1) H)
    (ht : ∀ b ∈ irange 0 n, ∀ p d, MovingDomain.Ray k.sheet p d →
      let u z := p + z • d
      through (Prod.fst ∘ u) (s ∘ Prod.snd ∘ u)
        (fun z => L (u z).2 b) (fun z => c (u z).2 b) (fun z => w (u z).2 b) H)
    (hf : MovingDomain.LineExtensionBound k.sheet (fun p => f p.2) A) :
    MovingDomain.LineExtensionBound k.sheet
      (fun p => vat v n (s p.2) (L p.2) (c p.2) (w p.2) (f p.2) p.1)
      (‖isize 0 n‖ * (A * H^9)) := by
  let B := irange 0 n
  have h : Cooler (carousel k B) a (fun x => s x.1)
      (Function.uncurry L) (Function.uncurry c) (Function.uncurry w) H := by
    have glass' := hg.comp (drop_map k B)
    refine ⟨hH, ha, fun _ => hlaunch _, fun x hx => hscene _ hx.1, hL, hc, hw, glass', ?_⟩
    intro p d hr
    have fix (z : 𝓡) : (p + z • d).2.2 = p.2.2 := by
      change p.2.2 + z • d.2.2 = _
      rw [(lower hr).2, smul_zero, add_zero]
    simp only [Function.comp_def, Function.uncurry, fix]
    have through' := ht _ hr.mem.2.2 _ _ (lower hr).1
    exact through'
  have st : (carousel k B).Short := ⟨hk.op, hk.ord, hk.diameter, hk.widths⟩
  have price := gathered ((hf.comp (drop_map k B)).smul (h.press v st))
  exact price

end

/-! ## Identification with the actual offer -/

/-- Slope profile for the zero-dial return. -/
def lees : Vintage where
  density x := bell 0 x ^ 2
  compact x hx := by rw [bell_zero (by decide : 0 ≤ 64) hx.le]; simp
  reg := (regular_bell 0).pow 2
  smooth x := by simpa using (jet_bell 0 x).pow 2

@[simp]
lemma vat_zero (v : Vintage) (n : 𝓡) (s : Seat) (L c w : 𝓡 → 𝓡) (t) :
    vat v n s L c w 0 t = 0 := by simp [vat]

/-- For the zero dial, the slope sum is exactly the
energy-completed column integral (`press`). -/
lemma grid
    {s : Seat} {D : Set 𝓡} {m : Mesh} {L c width t : 𝓡}
    (hs : s.Good D) (hv : Vintage.Stamp s L c width m D)
    (ht : t ∈ D) (a : 𝓡) :
    a • lees.press s L c width t =
      isum (-m.J) m.J (fun j =>
        (a * (m.width j * lees.serve c width (m.slope j))) • s.probe L (m.slope j) t) := by
  have slash : NearlyInternalOn (fun j => (m.slope j - c) / width) m.keys := by
    simp only [div_eq_mul_inv]
    exact (m.ni_slope.sub (.const _)).mul (.const _)
  have ni' :=
    (m.ni_width.mul (lees.reg.ni.comp slash (mapsTo_univ ..))).smul
      (hs.probe.ni.comp ((NearlyInternalOn.const t).prod ((NearlyInternalOn.const L).prod m.ni_slope))
        fun _ _ => ⟨ht, trivial⟩)
  have ni : NearlyInternalOn (fun j => (m.width j * lees.serve c width (m.slope j)) •
      s.probe L (m.slope j) t) (irange (-m.J) m.J) := ni'
  rw [Vintage.exact _ hs hv _ ht, ← isum_smul ni]
  exact isum_congr fun _ _ => smul_smul ..

section
variable {I : Type} [Fintype I] [DecidableEq I] {n J : ℕ}
  {w : World I} {p : Press w J n}

/-- Probe offer, in terms of the wide formula. -/
lemma offer (h : p.Good) (e : p.send = fun _ => id)
    (hl : ∀ i, Confined (p.land i) (p.lane i).room)
    {x} (hx : x ∈ w.W) {t} (ht : t ∈ w.U)
    (hs : ∀ i, x ∈ p.land i → (p.seat i x).Good w.U)
    (hv : ∀ i, x ∈ p.land i → ∀ b ∈ (p.lane i).keys, Vintage.Stamp (p.seat i x)
      ((p.lane i).rate b x) ((p.lane i).peak b x) ((p.lane i).width b x) p.c.mesh w.U) :
    w.draw (p.isle.offer p.slot 0) (t, x) =
      ∑ i, vat lees (p.lane i).top (p.seat i x) ((p.lane i).rate · x)
        ((p.lane i).peak · x) ((p.lane i).width · x)
        (p.c.ε * (p.lane i).room 0 x ^ 2) t := by
  rw [h.bias hl hx ht]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases z : (p.lane i).room 0 x = 0
  · simp [Script.fog, z]
  have land := hl i x (by
    rw [(h.plays.legal.lane i x).higher (by decide : 0 < 64) le_rfl z]
    exact one_ne_zero)
  rw [Press.trail, e]
  refine isum_congr fun b hb => ?_
  rw [grid (hs i land) (hv i land _ hb) ht]
  refine isum_congr fun j _ => ?_
  congr 1
  simp only [Script.fog, Lane.window, Vintage.serve, lees]
  ring

end

lemma ni_glass {s : Seat} {D : Set 𝓡} (h : s.Good D) : NearlyInternalOn (glass s) D :=
  h.reg_grad.ni.prod (h.X.ni.prod (h.N.ni.prod (h.time.ni.prod (h.shape.ni.prod
    ((h.shape.ni.fst.fst.inv fun _ ht => (h.Q_pos ht).ne').prod
     (h.shape.ni.snd.inv fun _ ht => (h.D_pos ht).ne'))))))

lemma peak_eq {s s' : Seat} {t} (h : glass s t = glass s' t) (L) :
    s.peak L t = s'.peak L t := by
  simp only [glass, Prod.mk.injEq] at h
  rw [Seat.peak, Seat.peak, h.2.2.2.1, h.2.2.2.2.1]

/-- Convey the yaw tag through the bias: the energy completion
includes a history term, so agree on the whole interval. -/
lemma vat_eq {s s' : Seat} {t} (hl : s.launch = s'.launch)
    (h : EqOn (glass s) (glass s') (uIcc s'.launch t))
    (v : Vintage) (n L c w weight) :
    vat v n s L c w weight t = vat v n s' L c w weight t := by
  refine isum_congr fun b _ => ?_
  congr 1
  have he := fun u hu => h (x := u) hu
  simp only [glass, Prod.mk.injEq] at he
  have tensor u (hu : u ∈ uIcc s'.launch t) : s.tensor u = s'.tensor u := by
    funext col tr
    rw [Seat.tensor, Seat.tensor, (he u hu).2.1, (he u hu).2.2.1]
  have cider u (hu : u ∈ uIcc s'.launch t) :
      v.cider s (L b) (c b) (w b) u = v.cider s' (L b) (c b) (w b) u := by
    rw [Vintage.cider, Vintage.cider, peak_eq (h hu), (he u hu).2.2.2.2.1]
  simp only [Vintage.press, Seat.fill]
  rw [hl, tensor _ right_mem_uIcc, cider _ right_mem_uIcc, cider _ left_mem_uIcc,
    (he _ right_mem_uIcc).2.2.2.2.1, (he _ left_mem_uIcc).2.2.2.2.1]
  apply congrArg
  apply congrArg
  apply congrArg
  refine intervalIntegral_congr fun u hu => ?_
  rw [Seat.duct, Seat.duct, tensor _ hu, cider _ hu, (he _ hu).1,
    (he _ hu).2.2.2.2.1]

end PressureFeedback.ApertureScript.Bias

/-! ## Early P bias through the Proto clock -/

namespace PressureFeedback.ApertureScript

open Analysis.AsymptoticField MovingDomain Set NonlinearStack Orr LeadingFrame Bias
open scoped FastCol Matrix Matrix.Norms.Elementwise

lemma Bias.clock_short [Scale] {X : Type} {land : MovingDomain.Sheet X}
    {c : MovingDomain.Clock} (hc : c.OK) (hh : ∀ t ∈ c.dom, ‖t‖ ≤ 1) (ho : c.dom.OrdConnected) :
    (Run.mk c.sheet land).Short :=
  ⟨hc.sheet.open_dom, ho,
    fun _ ht _ hu => by trop [hh _ ht, hh _ hu],
    fun _ ht _ hv => (hc.norm_le ht hv).trans (hc.span_le ht hh)⟩

section
variable [Scale] [Params]

wvariable HarmonicTransfer.FarApart Lamp RoomsP
  CoupledStages.Hosted CoupledStages.Anchored StampsP WideP BourseP

abbrev proto := CoupledStages.desk .proto

wvariable CoupledStages.Datebook

theorem present : GiftEP := by
  constructor
  intro _ x hx
  have h := BourseP.early.toGood
  have hxw : x ∈ CoupledStages.world.W := h.W ▸ hx
  have hxy : x ∈ yard 8 := CoupledStages.Datebook.W ▸ hxw
  have hw := CoupledStages.Hosted.desk_world .proto
  have ok := hw.layout.ok.clock
  have eq := CoupledStages.Anchored.U .proto
  have eq' := CoupledStages.Anchored.U .duo
  suffices loan : MovingDomain.LineExtensionBound proto.clock
      (fun t => CoupledStages.world.draw (CoupledStages.focus.isle.offer 12 0) (t, x))
        (PolarPhase.pr 424) from
    fun _ ht _ hv => loan.fare (ok.sheet.ray ht hv)

  let s := seatI EPdesk x
  let top := (scoreI.lane 0).top
  let L b := (scoreI.lane 0).rate b x
  let weight := εP * roomI 0 x ^ 2
  let sum := vat lees top s L 0 (fun _ => widthP) weight
  have scene (hx' : x ∈ landI) : s.Good CoupledStages.world.U :=
    eq'.symm ▸ StampsP.ep.stamp.scene x hx'
  suffices paid : MovingDomain.LineExtensionBound proto.clock sum (PolarPhase.pr 424) by
    refine paid.congr fun t ht => (offer h rfl (fun _ => RoomsP.coversI)
      hxw (eq.symm ▸ ht) (fun _ => scene) (fun _ hl b hb => ?_)).trans ?_
    · exact eq'.symm ▸ WideP.stamp x hl b hb
    · rw [Fin.sum_univ_one]; rfl

  rcases RoomsP.coversI.cover x with hx' | shade
  case inr =>
    have z : weight = 0 := by simp [weight, RoomsP.portI.shade_zero (by decide : 0 < 64) shade]
    have zero : sum = fun _ => 0 := funext fun _ => by simp [sum, z]
    rw [zero]
    exact (LineExtensionBound.zero _).mono
      (show 0 ≤ PolarPhase.pr 424 by positivity)
  -- The WideP hypothesis: reading the duo seat at the
  -- broader Proto clock apertures.
  have hs : s.Good (CoupledStages.desk .proto).U := eq ▸ scene hx'
  have glass' := LineExtensionBound.of_clock ok (by positivity : 0 ≤ price 423)
    (ni_glass hs) (WideP.glass x hx')
  -- A dummy second variable (unused; for `vat_bill`).
  let k : Run 𝓡 := ⟨proto.clock, proto.clock⟩
  have hk : k.Short := Bias.clock_short ok
    (fun _ ht => Ports.norm_hours (hw.timing.hours ht)) hs.ord
  have hL : NearlyInternalOn (fun z => L z.2) (k.land.dom ×ˢ irange 0 top) :=
    (Lamp.menuI 0).ni.comp (NearlyInternalOn.id.snd.prod (.const x)) fun _ hz => ⟨hz.2, hxy⟩
  have hcharge : MovingDomain.LineExtensionBound k.sheet (fun p => sum p.1) _ :=
    vat_bill lees (s := fun _ => s) (L := fun _ => L) (c := fun _ _ => 0)
      (w := fun _ _ => widthP) (f := fun _ => weight) (n := top)
      (by trop) hk hs.launch (fun _ => rfl) (fun _ _ => hs)
      hL (.const _) (.const _) (glass'.comp k.clock)
      (fun b hb p d hr => WideP.thirst x hx' b hb p.1 hr.mem.1 d.1 (by
        exact (Run.rows hr).1.mem_dir ok.sheet))
      (.const _ _)
  have size : ‖isize 0 top‖ ≤ 1 := h.plays.legal.short 0
  refine (hcharge.comp (k.row hs.launch)).mono ?_
  dsimp only [weight]
  rw [norm_mul, norm_pow, Lamp.epsP.2]
  trop [size, ((RoomsP.portI.modest 0).jet x).norm]

end

public theorem biasP :
    WStep (HarmonicTransfer.FarApart Lamp RoomsP CoupledStages.Hosted
      CoupledStages.Anchored CoupledStages.Datebook
      StampsP WideP BourseP) (: GiftEP) := by
  filter_upwards with p
  intros
  exact present

end PressureFeedback.ApertureScript
end

/-!
## The bias gift in Q (Paper III §RQ.p)

The clock offer is read directly, including the square mean.
The probe offer is priced on the balcony through the compact algebra
of Cider. Both lifts vary through P angles only by reading the
geometry of the upper seat.
-/

noncomputable section

namespace PressureFeedback.ApertureScript.Bias

open Analysis.AsymptoticField MovingDomain Set NonlinearStack Orr LeadingFrame
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

open FinalInsertion FinalInsertion.InsertionBounds StressInverse Cadence

variable [p : Params]

-- Stage at which each claim is available; some standing resources
-- in each block can be surplus for individual lemmas.
wvariable RoomsQ VorticityClearance.Cleared RP.BannerID Cadence.Act
  Cadence.Encore InsertionBounds HarmonicTransfer.BufferedCylinder.Hall

variable {i : Fin 6}

/-! ## The formulas

Amounts in the unit convention for an island's offer (before
multiplying by squared wavelength):

* `col`: the clock-backing column tensor `firsts`, weighted by
  the room squared and the mean-square of the waveform for the lane;
* `pot`: the primitive column return from all beats, weighted by
  the small bias and the squared taper.

In both, use the upper seat, computed on P's stage at free angles.
`pair` weights by squared wavelengths: our task is to price this
widened formula, and identify its working section.
-/

/-- Clock weight in a Q lane. -/
def beat (i : Fin 6) (x : AsymptoticVector3) :=
  roomQ i 16 x ^ 2 * intervalIntegral 0 1 (fun t => tuneQ.teeth i x t ^ 2)

def col (i : Fin 6) (x : AsymptoticVector3) (s : Orr.Seat) : 𝓡 → AsymptoticMatrix3 :=
  fun t => beat i x • firsts s ShearAmplifier.α t

def pot (i : Fin 6) (x : AsymptoticVector3) (s : Orr.Seat) : 𝓡 → AsymptoticMatrix3 :=
  vat lees (topQ i) s (fun b => rateQ i b x)
    (fun b => s.peak (rateQ i b x) (anchorQ base.act i))
    (fun b => widthQ (rateQ i b x)) (εQ * roomQ i 0 x ^ 2)

/-- Total lane payment, including wavelength factors. -/
def pair (i : Fin 6) (q : 𝓡 × Venue PolarPhase.KP) :=
  let x := q.2.1
  let s := upper i q.2
  Master.ell 0 ^ 2 • col i x s q.1 + Master.ell 1 ^ 2 • pot i x s q.1

lemma pair_zero {q} (hx : q.2.1 ∈ shade (roomQ i)) : pair i q = 0 := by
  have h (n : ℕ) (hn : n < 64) := (RoomsQ.port i).shade_zero hn hx
  simp [pair, col, beat, pot, h 16 (by decide), h 0 (by decide)]

wvariable HarmonicTransfer.FarApart StationLaw Lamp

omit [Collars] [RoomsQ] [VorticityClearance.Cleared] [RP.BannerID] [Encore] [InsertionBounds]
  [HarmonicTransfer.BufferedCylinder.Hall] [HarmonicTransfer.FarApart] [Lamp] in
lemma small : landQ i ⊆ yard 8 :=
  fun _ hx => (Station.red hx.1).1

omit [VorticityClearance.Cleared] [RP.BannerID] [Encore]
  [HarmonicTransfer.BufferedCylinder.Hall] [HarmonicTransfer.FarApart] in
lemma legal : tuneQ.Legal := (sceneryQ _).legal

/-! ## The clock square mean -/

def tooth (i : Fin 6) (x : AsymptoticVector3) (t b) :=
  rateQ i b x * swell (tuneQ.beatRad i) (t - tuneQ.beatCtr i b)

section

omit [VorticityClearance.Cleared] [RP.BannerID] [Encore] [HarmonicTransfer.BufferedCylinder.Hall] [HarmonicTransfer.FarApart]

lemma tooth_ni (i) :
    NearlyInternalOn (fun z => tooth i z.1.1 z.1.2 z.2)
      ((yard 8 ×ˢ univ) ×ˢ irange 0 (topQ i)) :=
  ((Lamp.menuQ i).ni.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst.fst)
    (fun _ h => ⟨h.2, h.1.1⟩)).mul
    ((swell_pattern (legal.beat_mem i)).reg.ni.after
      (NearlyInternalOn.id.fst.snd.sub (Script.beatCtr_ni.after NearlyInternalOn.id.snd)))

lemma teeth_ni (i) :
    NearlyInternalOn (Function.uncurry (tuneQ.teeth i)) (yard 8 ×ˢ univ) :=
  (tooth_ni i).isum

lemma periodic (i x) : Function.Periodic (tuneQ.teeth i x) 1 := by
  intro t
  refine isum_congr fun b _ => ?_
  rw [add_sub_right_comm, (swell_pattern (legal.beat_mem i)).period]

end

wvariable Location

section

wvariable ReturnsQ PlaybackQ Receives Heard

open Radio

omit [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day] [Act] [RoomsQ]
  [VorticityClearance.Cleared] [RP.BannerID] [Encore] [HarmonicTransfer.BufferedCylinder.Hall]
  [HarmonicTransfer.FarApart] [StationLaw] [Lamp] [Location] [ReturnsQ] [Receives] in
lemma amp (x : AsymptoticVector3) (θ) :
    isle.amp 0 (x, θ) =
      - ∑ i, roomQ i 16 x * tuneQ.teeth i x (angQ.clock i ⬝ᵥ θ) := by
  rw [Heard.isle, (PlaybackQ.plays true).strong]
  simp [Script.train, tuneQ, scoreQ, Script.clock, Script.base, Script.latch, Script.bin]

omit [VorticityClearance.Cleared] [RP.BannerID] [Encore] [HarmonicTransfer.BufferedCylinder.Hall]
  [HarmonicTransfer.FarApart] [StationLaw] [Lamp] [Location] [Stage] [Gates] [PlaybackQ] [Receives] in
lemma clock_paid {x} (nz : roomQ i 16 x ≠ 0) (θ) (play : isle.amp 0 (x, θ) ≠ 0) :
    isle.Pays 0 (x, θ) isle.start (firsts (seatQ i x) ShearAmplifier.α) := by
  have bump {n} (l : 16 < n) (h : n ≤ 64) : roomQ i n x ≠ 0 :=
    ((RoomsQ.port i).fold x |>.higher l h nz).trans_ne one_ne_zero
  rw [Heard.isle] at play ⊢
  refine ReturnsQ.clock i x (RoomsQ.land i x (bump (by decide) le_rfl)) θ ?_ play
  refine ⟨trivial, ?_⟩
  simp [Script.atom, Script.clock, Script.base, Script.latch, Script.bin, scoreQ]
  exact bump (by decide) (by decide)

omit [Room] [Location] [Harp] [ReturnsQ] [Stage] [Gates] [PlaybackQ] [Radio]
  [Receives] [Heard] [VorticityClearance.Cleared] [RP.BannerID] [Encore]
  [HarmonicTransfer.BufferedCylinder.Hall] [HarmonicTransfer.FarApart] in
lemma pick (x) : ∃ i, ∀ j, j ≠ i → roomQ j 16 x = 0 := by
  rcases em (∃ i, roomQ i 64 x ≠ 0) with ⟨i, hi⟩ | n
  · refine ⟨i, fun j hj => (RoomsQ.port j).shade_zero (by decide) fun e =>
      hj (legal.uniqueRoom rfl x j i (e.trans_ne one_ne_zero) hi)⟩
  · exact ⟨0, fun j _ => (RoomsQ.port j).shade_zero (by decide) fun e =>
      n ⟨j, e.trans_ne one_ne_zero⟩⟩

variable [Isle.Theory]

-- There is only one lane at a label (possibly none; choose any
-- candidate if all zero). Bill the whole clock in one atom.
omit [VorticityClearance.Cleared] [RP.BannerID] [HarmonicTransfer.FarApart] in
lemma draw_clock {x} (hx : x ∈ Room.world.W) {t} (ht : t ∈ Room.world.U) :
    Room.world.draw (isle.offer 0 0) (t, x) = ∑ i, col i x (seatQ i x) t := by
  obtain ⟨i, hz⟩ := pick x
  have formula θ : isle.amp 0 (x, θ) =
      -(roomQ i 16 x * tuneQ.teeth i x (angQ.clock i ⬝ᵥ θ)) := by
    rw [amp, Fintype.sum_eq_single i]
    exact fun j h => by rw [hz j h, zero_mul]
  rw [Fintype.sum_eq_single i]
  swap
  · exact fun j h => by simp [col, beat, hz j h]

  have low : isle.start ≤ Fin.castSucc 0 := by rw [Receives.start]; exact le_rfl
  have book := (Receives.ready true).book low (by decide) hx
  rw [((Receives.ready true).slot low (by decide)).offer_zero, Room.world.draw_apply _ hx]
  refine book.collect (Banner.Ratchet.one (i := 0)).toNice
    (book.atom (S := firsts (seatQ i x) ShearAmplifier.α) (c := beat i x) (.const _) ?_ ?_) 0 ht
  · have hy := (Location.W.subset hx).1
    have ni := ((teeth_ni i).comp ((NearlyInternalOn.const x).prod (NearlyInternalOn.id (S := univ)))
      (fun _ _ => ⟨hy, trivial⟩)).pow 2
    simp only [Pi.one_apply, one_mul, formula, even_two.neg_pow, mul_pow]
    exact (Isle.Weight.const _).mode 0 (fun _ _ => rfl)
      (by simp [angQ]) ni (fun z => congrArg (· ^ 2) (periodic i x z))
  · intro θ _ h
    refine clock_paid (fun e => h ?_) θ h
    simp [formula, e]

/-! ## Actual offer equals the working-section sum -/

wvariable BourseQ WideQ

omit [HarmonicTransfer.FarApart] [StationLaw] [Lamp] [Location]
  [Harp] [ReturnsQ] [PlaybackQ] [Receives] [Heard] [Isle.Theory] in
lemma draw_pot {x} (hx : x ∈ Room.world.W) {t} (ht : t ∈ Room.world.U) :
    Room.world.draw (isle.offer 1 0) (t, x) = ∑ i, pot i x (seatQ i x) t := by
  have h := BourseQ.active true
  have e : Room.world.U = base.U := h.time
  have hs i (hl : x ∈ landQ i) : (seatQ i x).Good Room.world.U := by
    rw [← WideQ.seat, e]
    exact WideQ.scene i _ hl
  refine offer h.toGood rfl RoomsQ.land hx ht hs (fun i hl b hb => ?_)
  have v := WideQ.stamp i b hb (x, RP.banner.theta x) hl
  simp only [centerQ, WideQ.seat] at v
  rw [e]
  exact v

omit [HarmonicTransfer.FarApart] in
lemma draw {t} (ht : t ∈ base.U) (x) :
    payout 0 (t, x) = ∑ i, pair i (t, x, RP.banner.theta x) := by
  have h := BourseQ.active true
  have ht' : t ∈ Room.world.U := h.time.symm ▸ ht
  rw [payout, FinalInsertion.pay]
  by_cases hx : x ∈ Room.world.W
  · rw [map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      draw_clock hx ht', draw_pot hx ht', Finset.smul_sum, Finset.smul_sum]
    simp only [pair, WideQ.seat, Finset.sum_add_distrib]
  · rw [Room.world.draw_of_notMem _ hx]
    symm
    refine Finset.sum_eq_zero fun i _ => pair_zero ?_
    exact ((RoomsQ.land i).cover x).resolve_left fun hx' => hx (h.subset i hx')

end

/-! ## The balcony -/

wvariable Opened VorticityClearance.Display GridOK BourseQ

omit [RoomsQ] [VorticityClearance.Cleared] [RP.BannerID] [HarmonicTransfer.FarApart]
  [StationLaw] [Lamp] [Opened] [VorticityClearance.Display] [GridOK] in
lemma time : base.U = (LaunchDepth.Track.screen t2) nodeV :=
  (BourseQ.active true).time.symm.trans Location.U

omit [HarmonicTransfer.Material.Farm] [Badge] [LaunchLabels.Address]
  [HarmonicTransfer.BufferedCylinder.Day] [Act] [Collars] [RoomsQ]
  [VorticityClearance.Cleared] [RP.BannerID] [Encore] [HarmonicTransfer.BufferedCylinder.Hall]
  [HarmonicTransfer.FarApart] [StationLaw] [Lamp] [Location]
  [VorticityClearance.Display] [GridOK] [Radio] [Stage] [Gates] [BourseQ] in
lemma start : base.launch ∈ base.U := (Opened.climate true).timing.start

/-- The balcony as product run. -/
def run (i : Fin 6) : Run (Venue PolarPhase.KP) where
  time := ⟨base.U, VorticityClearance.stage.clock.width⟩
  land := ⟨{z | z.1 ∈ landQ i}, fun _ => {v | ‖VorticityClearance.theater.cap 0 v‖ < 1}⟩

omit [RoomsQ] [StationLaw] [Lamp] [GridOK] in
lemma short : (run i).Short := by
  unfold run
  rw [time]
  exact clock_short VorticityClearance.Display.ok.clock (fun _ ht => Ports.norm_hours ht.1)
    (show (LaunchDepth.Track.screen t2 nodeV).OrdConnected from
      (show Room.world.U = (LaunchDepth.Track.screen t2) nodeV from Location.U) ▸ Opened.ok.ord)

omit [HarmonicTransfer.Material.Farm] [Badge] [LaunchLabels.Address] [Collars]
  [RoomsQ] [VorticityClearance.Cleared] [RP.BannerID] [InsertionBounds] [StationLaw] [Lamp] [Room]
  [Location] [Opened] [VorticityClearance.Display] [Radio] [Stage] [Gates] [BourseQ] in
lemma thin {v} (h : ‖cap VorticityClearance.H VorticityClearance.ceiling v‖ < 1) : v ∈ weft := by
  rw [cap_lt (by positivity) (by trop [GridOK.v.lo])] at h
  exact ⟨h.1.le.trans (by trop), h.2.le.trans (by trop [GridOK.v.lo])⟩

-- Read the broad charges on labels in any lane.
omit [VorticityClearance.Cleared] [StationLaw] [Lamp] [Room] [Location]
  [Opened] [VorticityClearance.Display] [Radio] [Stage] [Gates] [BourseQ] in
lemma label {f : AsymptoticVector3 → 𝓡} {A} (ha : 0 ≤ A) (hf : RegularOn f (landQ i))
    (hb : ∀ x ∈ landQ i, JetBound weft f x A) :
    MovingDomain.LineExtensionBound (run i).land (f ∘ Prod.fst) A := by
  refine LineExtensionBound.mk' ha
    (hf.ni.comp NearlyInternalOn.id.fst fun _ hz => hz) fun z v hr => ?_
  have hv : ‖cap VorticityClearance.H VorticityClearance.ceiling v.1‖ < 1 := by
    rcases hr.dir with hv | rfl
    · exact (norm_fst_le (VorticityClearance.theater.cap 0 v)).trans_lt hv
    · change ‖cap VorticityClearance.H VorticityClearance.ceiling 0‖ < 1
      rw [(cap_linear ..).map_zero, norm_zero]; exact zero_lt_one
  obtain ⟨c, hc, hv⟩ := MovingDomain.cap_dilates (cap_linear ..) _ hv
  exact MovingDomain.fare_of_cjet (x := z.1) hf (RoomsQ.market i).open_.isOpen
    (fun _ ht => hr.stays _ ht) (fun _ ht => hb _ (hr.stays _ ht)) hc (thin hv)

omit [VorticityClearance.Cleared] [StationLaw] [Lamp] [Room] [Location]
  [Opened] [VorticityClearance.Display] [Radio] [Stage] [Gates] [BourseQ] in
lemma room (m) : MovingDomain.LineExtensionBound (run i).sheet (fun q => roomQ i m q.2.1) 1 :=
  let h := (RoomsQ.port i).modest m
  (label zero_le_one (h.reg.mono (subset_univ _)) (fun x _ => h.jet x)).comp (run i).place

omit [Room] [Location] [Opened] [VorticityClearance.Display] [GridOK] [Radio]
  [Stage] [Gates] [BourseQ] [VorticityClearance.Cleared] [RP.BannerID] [Encore]
  [HarmonicTransfer.BufferedCylinder.Hall] [HarmonicTransfer.FarApart] in
lemma size (i) : ‖isize 0 (topQ i)‖ ≤ 1 := legal.short i

omit [VorticityClearance.Cleared] [Room] [Location] [Opened]
  [VorticityClearance.Display] [Radio] [Stage] [Gates] [BourseQ] in
lemma teeth_bill (t) :
    MovingDomain.LineExtensionBound (run i).land (fun z => tuneQ.teeth i z.1 t) (speeds 1.091) := by
  have hp : 0 ≤ speeds 1.091 := by positivity
  have ni := (tooth_ni i).comp
    ((NearlyInternalOn.id.fst.fst.prod (.const t)).prod NearlyInternalOn.id.snd)
    (fun _ (hz : _ ∈ (run i).land.dom ×ˢ irange 0 (topQ i)) =>
      ⟨⟨small hz.1, trivial⟩, hz.2⟩)
  refine (LineExtensionBound.isum (S := (run i).land) (f := fun z => tooth i z.1 t)
    ni hp ?_).mono (mul_le_of_le_one_left hp (size i))
  intro b hb
  have rate := label (i := i) hp (((Lamp.menuQ i).reg b hb).mono small)
    (fun x hx => ((Lamp.menuQ i).fees b hb _ (small hx)).2.1.mono_set
      (fun _ hv => hv.1))
  have swell' := ((swell_pattern (legal.beat_mem i)).jet (t - tuneQ.beatCtr i b)).norm
  have earn := (rate.mul (.const _ _)).mono (mul_le_of_le_one_right hp swell')
  exact earn

omit [VorticityClearance.Cleared] [Room] [Location] [Opened]
  [VorticityClearance.Display] [Radio] [Stage] [Gates] [BourseQ] in
lemma square :
    MovingDomain.LineExtensionBound (run i).land
      (fun z => intervalIntegral 0 1 (fun t => tuneQ.teeth i z.1 t ^ 2))
      (speeds 1.091 ^ 2) := by
  refine LineExtensionBound.avg (S := (run i).land)
    (f := fun z t => tuneQ.teeth i z.1 t ^ 2) ?_
    (fun t _ => LineExtensionBound.pow ?_ 2)
  · have hn := ((teeth_ni i).comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
      (fun _ (hz : _ ∈ (run i).land.dom ×ˢ uIcc (0 : 𝓡) 1) => ⟨small hz.1, trivial⟩)).pow 2
    exact hn
  exact teeth_bill _

abbrev cost := (price 812)^10

wvariable WideQ

-- The two charges in unit convention.
omit [Location] [VorticityClearance.Display] [Radio] [Stage] [Gates] [BourseQ] in
lemma col_bill :
    MovingDomain.LineExtensionBound (run i).sheet (fun q => col i q.2.1 (upper i q.2) q.1) cost := by
  have lamp := light (k := run i) (H := price 812) (s := upper i) (by trop) start (WideQ.bill i)
  have X := lamp.X_dir
  have Q := lamp.Q
  refine ((((room 16).pow 2).mul (square.comp (run i).place)).smul
    (((LineExtensionBound.const _ _).mul Q).smul (X.vecMulVec X))).mono ?_
  unfold cost ShearAmplifier.α
  trop

lemma pot_bill :
    MovingDomain.LineExtensionBound (run i).sheet (fun q => pot i q.2.1 (upper i q.2) q.1) cost := by
  let L (z : Venue PolarPhase.KP) b := rateQ i b z.1
  let c z b := centerQ i b z
  let m z b := widthQ (L z b)
  let f (z : Venue PolarPhase.KP) := εQ * roomQ i 0 z.1 ^ 2
  let D := (run i).land.dom ×ˢ irange 0 (topQ i)
  have hL : NearlyInternalOn (Function.uncurry L) D := by
    have t := (Lamp.menuQ i).ni.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst.fst)
      (fun _ (h : _ ∈ D) => ⟨h.2, small h.1⟩)
    exact t
  have hc : NearlyInternalOn (Function.uncurry c) D := by
    have g := (WideQ.bill i).ni.comp
      ((NearlyInternalOn.const (anchorQ base.act i)).prod NearlyInternalOn.id.fst)
      (fun _ (h : _ ∈ D) => ⟨WideQ.anchor i, h.1⟩)
    have hd := g.snd.snd.snd
    exact hd.snd.fst.fst.snd.add (hL.mul hd.fst)
  have hm : NearlyInternalOn (Function.uncurry m) D := hL.mul (.const _)
  refine (vat_bill lees (s := upper i) (f := f) (H := price 812)
    (by trop) (short (i := i)) start (fun _ => rfl)
    (WideQ.scene i) hL hc hm (WideQ.bill i) (WideQ.thirst i)
    ((LineExtensionBound.const _ _).mul ((room 0).pow 2))).mono ?_
  rw [Lamp.epsQ.2]
  unfold cost
  trop [size i]

/-! ## From balcony to theater -/

lemma wide_lineExtensionBound :
    MovingDomain.LineExtensionBound VorticityClearance.theater (pair i) reserve := by
  have h : MovingDomain.LineExtensionBound (balcony i) (pair i) reserve :=
    (((LineExtensionBound.const (run i).sheet (Master.ell 0 ^ 2)).smul col_bill).add
      ((LineExtensionBound.const (run i).sheet (Master.ell 1 ^ 2)).smul pot_bill)).mono
        (by
          simp only [reserve, FinalInsertion.budget, Master.ell,
            Master.toll, Fin.val_zero, Fin.val_one, cost, Master.gap]
          push_cast
          exact max_le (by trop) (by trop))
  refine Loan.relend h (WideQ.ok i) VorticityClearance.Display.turned rfl rfl ?_
    (fun q hq e => pair_zero
    (((RoomsQ.land i).cover _).resolve_left fun hx => e ⟨time.symm ▸ hq.1, hx⟩))
  refine niOn_split_mask (((RoomsQ.port i).modest 64).reg.ni.after NearlyInternalOn.id.snd.fst) ?_ ?_
  · exact h.ni.mono fun _ hq => ⟨time.symm ▸ hq.1.1, RoomsQ.land i _ hq.2⟩
  · exact (NearlyInternalOn.const 0).congr fun _ hq => pair_zero hq.2

omit [HarmonicTransfer.FarApart] [StationLaw] [Lamp] [VorticityClearance.Display] [GridOK] in
lemma same {x θ θ' t} (ht : t ∈ (LaunchDepth.Track.screen t2) nodeV)
    (h : x ∈ landQ i → EqOn (glass (upper i (x, θ))) (glass (upper i (x, θ'))) base.U) :
    pair i (t, x, θ) = pair i (t, x, θ') := by
  rcases (RoomsQ.land i).cover x with hx | hx
  swap
  · exact (pair_zero (by exact hx)).trans (pair_zero (by exact hx)).symm
  have hg := h hx
  have ht' : t ∈ base.U := time.symm ▸ ht
  have eq := hg ht'
  simp only [glass, Prod.mk.injEq] at eq
  have total := (WideQ.scene i (x, θ') hx).ord
  unfold pair col pot firsts
  simp only [eq.2.1, eq.2.2.2.2.1, peak_eq (hg (WideQ.anchor i))]
  rw [vat_eq (show (upper i (x, θ)).launch = (upper i (x, θ')).launch from rfl)
    (hg.mono (total.uIcc_subset start ht'))]

-- Outside the time range we simply arrange global agreement
-- with the payout, for convenience.
open Classical in
def news : VorticityClearance.News := fun σ q =>
  if q.1 ∈ (LaunchDepth.Track.screen t2) nodeV then
    ∑ i, pair i (q.1, q.2, σ + RP.banner.theta q.2)
  else payout 0 q

omit [LaunchLabels.Address] [RoomsQ] [HarmonicTransfer.FarApart] [StationLaw] [Lamp] [Location]
  [Opened] [VorticityClearance.Display] [GridOK] [Stage] [Gates] [BourseQ] [WideQ] in
lemma rolled {t} (ht : t ∈ (LaunchDepth.Track.screen t2) nodeV) (x θ) :
    VorticityClearance.roll RP.banner news (t, x, θ) = ∑ i, pair i (t, x, θ) := by
  simp [VorticityClearance.roll, news, ht]

omit [HarmonicTransfer.FarApart] [StationLaw] [Lamp] [VorticityClearance.Display] [GridOK] in
lemma tag : RP.banner.Tag VorticityClearance.curtain (VorticityClearance.roll RP.banner news) := by
  refine Banner.Tag.of_flick fun t x h θ a ha => ?_
  rw [rolled h.1, rolled h.1]
  exact Finset.sum_congr rfl fun i _ => same h.1 fun hx _ hu =>
    (WideQ.tag i).flick ⟨hu, hx⟩ ha

lemma loan : MovingDomain.LineExtensionBound VorticityClearance.theater
    (VorticityClearance.roll RP.banner news) reserve := by
  suffices sum : MovingDomain.LineExtensionBound VorticityClearance.theater
    (fun q => ∑ i, pair i q) reserve from
    sum.congr fun q h => rolled h.1 _ _
  exact LineExtensionBound.sum (Real.exp_pos _).le fun i _ => wide_lineExtensionBound

omit [HarmonicTransfer.FarApart] [Lamp] [Opened]
  [VorticityClearance.Display] [GridOK] [Stage] [Gates] [BourseQ] [WideQ] in
lemma inside σ t (ht : t ∈ (LaunchDepth.Track.screen t2) nodeV) x (h : news σ (t, x) ≠ 0) :
    x ∈ yard 7.2 ∩ WindingPlacement.eraCore := by
  suffices hx : x ∈ shoreQ from (Location.core.subset (shoreQ_core hx)).1
  by_contra e
  apply h
  simp only [news, ht, ite_true]
  exact Finset.sum_eq_zero fun i _ => pair_zero (((RoomsQ.shore i).cover x).resolve_left e)

/-! ## Actual ledger

The actual ledger loan and illumination for this payout are part
of the volley pricing (at zero dial and zero seed). We use rehearsal
to reuse that proof only. All wide pricing above was independent of
the later slots.
-/

wvariable Rehearsed Tuned PantryAPI

omit [Badge] [Collars] [RoomsQ] [VorticityClearance.Cleared] [RP.BannerID] [Encore]
  [HarmonicTransfer.BufferedCylinder.Hall] [HarmonicTransfer.FarApart] [StationLaw]
  [Lamp] [Location] [VorticityClearance.Display] [GridOK] [BourseQ] [WideQ] in
lemma actual :
    MovingDomain.LineExtensionBound VorticityClearance.table.L
      (payout 0) reserve ∧ VorticityClearance.table.Starry (payout 0) := by
  have q := (Token.zero true).recital
  have hm := Tuned.both true
  have paid := hm.patch.payM_on (Opened.climate true).layout.ok rfl rfl hm.inset
    (fun i j => (q.locL i j).2) (a := 2) (b := 2) q.cost
  exact ⟨Loan.mute (paid.loan (by decide) (by decide)), fun _ hs => (paid.lit _ hs).mute⟩

wvariable ReturnsQ PlaybackQ Receives Heard
variable [Isle.Theory]

theorem headlines : Headlines := by
  have eq : news 0 = payout 0 := by
    funext ⟨t, x⟩
    by_cases ht : t ∈ (LaunchDepth.Track.screen t2) nodeV
    · simp [news, ht, draw (time.symm ▸ ht)]
    · simp [news, ht]
  exact ⟨news,
    ⟨⟨tag, loan⟩, inside, eq.symm ▸ actual.1, eq.symm ▸ actual.2⟩,
    eq.symm ▸ eqOn_refl ..⟩

end PressureFeedback.ApertureScript.Bias
end

namespace PressureFeedback.ApertureScript.Steps

open NonlinearStack FinalInsertion LeadingFrame

public theorem biasQ [PantryAPI] [Isle.Theory] :
    WStep (HarmonicTransfer.FarApart Cadence.GridOK Lamp StationLaw Location RoomsQ
      Opened Tuned VorticityClearance.Display Receives Heard PlaybackQ ReturnsQ BourseQ
      WideQ Rehearsed) (: Headlines) := by
  filter_upwards with p
  intros
  exact Bias.headlines

end PressureFeedback.ApertureScript.Steps

end OAI.MathematicalPhysics.NavierStokes
