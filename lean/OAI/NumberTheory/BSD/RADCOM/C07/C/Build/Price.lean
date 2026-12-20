module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.System
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.CalLaw
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.Width
import OAI.NumberTheory.BSD.RADCOM.C07.C.Cable.Charge
import OAI.NumberTheory.BSD.RADCOM.C07.C.Cable.Hom
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Place
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Submodule
import OAI.NumberTheory.BSD.RADCOM.Pencil.Product
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Vertical
import OAI.NumberTheory.BSD.RADCOM.C07.E.Rectangle
import OAI.NumberTheory.BSD.RADCOM.C07.E.Intensity
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cap
import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Local
import OAI.NumberTheory.BSD.RADCOM.C07.A.NetBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Ports from calibration

Supply the vertical-horizontal edges. For any mask, we slice the
calibrated quotient at a single price, depending only on the box.
This gives the port, an epic map of two-variable cables. The price is
high enough to cover a depth-one pair rectangle for every dyadic label.
The small-cost condition comes from the calibration of mixed entries
for this mask, without any loss term depending on capping depths.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid
namespace PortBuild

open scoped Quaternion
open Sheet Cones MeasureTheory

def price (B : Box) := B.nuHi + 1 + B.nuHi * B.h

lemma price_nonneg (B : Box) : 0 ≤ price B :=
  add_nonneg (add_nonneg B.nuHi_pos.le zero_le_one) (mul_nonneg B.nuHi_pos.le B.h_nonneg)

lemma eventually_price (B : Box) :
    ∀ᶠ b : ℚ in Filter.atTop, (0:ℝ) < b ∧ price B < cap b b B.lo := by
  obtain ⟨u,hu⟩ := exists_rat_gt (price B / cap 1 1 B.lo)
  have hp := cap_pos zero_lt_one zero_lt_one B.lo
  filter_upwards [Filter.eventually_ge_atTop u] with b hb
  have h := hu.trans_le (Rat.cast_le.mpr hb)
  exact ⟨(div_nonneg (price_nonneg B) hp.le).trans_lt h, by
    simpa using ((div_lt_iff₀ hp).mp h).trans_eq (cap_mul b 1 1 B.lo).symm⟩

abbrev U (m : Mask) : Set (Z ⊤) := Z.s ⁻¹' m

variable [EvalTheory] {T : Tower} [T.Bridge] {W : Coh} [W.Coords]
  {P : GoodSet} [W.RRegular P]
  {Γ : Setup T W P} {s : Γ.Pin} {B : Box} {z : ℕ} {b : ℚ}

structure Good (s : Γ.Pin) (B : Box) (z : ℕ) (b : ℚ) : Prop extends valid : s.Valid where
  mod : z % 8 = 0
  wide : (0:ℝ) < b
  paid : price B < cap b b B.lo

namespace Good
local notation "Duo" => (insert s.y (singleton z) : Finset ℕ)

variable (h : Good s B z b) {c : Widths}

include h

lemma fresh : z ∉ s.S := by
  intro hz
  exact (by decide : 4 ≠ 0) ((h.axes.mod z hz).symm.trans h.mod)

lemma ne : s.y ≠ z := ne_of_mem_of_not_mem h.memY h.fresh

lemma wide' : 0 ≤ b := (Rat.cast_pos.mp h.wide).le

lemma subs : Duo ⊆ s.S ∪ {z} := by simp [Finset.insert_subset_iff, h.memY]

lemma split (c) : diag Duo c + s.D = s.width c + diag {z} c := by
  have eq := diag_union (S := {s.y}) (U := {z}) (by simpa using h.ne) c
  rw [Finset.singleton_union] at eq
  rw [eq, Setup.Pin.width, add_right_comm]

lemma dpY (hc : Above b c) : (s.width c).DP s.S :=
  h.dp (hc.mono h.wide')

lemma dpZ (hc : Above b c) : (diag {z} c).DP {z} :=
  HMat.DP.diagOn_rat fun i _ => (hc.mono h.wide') i

lemma pair (hc : Above b c) :
    PhaseV.CalPair s.S B s.y z (price B) B.nuHi (diag Duo c + s.D) := by
  rw [h.split]
  refine ⟨h.memY, h.fresh, h.mod, price_nonneg B, le_rfl,
    (h.dpY hc).add_union (h.dpZ hc), fun t ht => ?_⟩
  simp only [HMat.diagonal_add, diagonal_diag, h.diagonal,
    (h.dpY hc).on.diagonal_eq_zero h.fresh, Finset.mem_singleton, ite_eq_right h.ne,
    ite_true, add_zero, zero_add]
  exact h.paid.trans_le (cap_mono h.wide h.wide (Rat.cast_le.mpr (hc _).le)
    (Rat.cast_le.mpr (hc _).le) ht.1)

lemma primes_E : ∀ p ∈ P, T.E.Good p := h.primes .E

/-- Bundle pen on the calibration tail, and its reduction. -/
abbrev bundlePen (_ : Good s B z b) := s.v.calSlot B s.w s.y z (price B) B.nuHi
abbrev amb (h : Good s B z b) := h.bundlePen.red Γ.place Γ.d
abbrev cut (_ : Good s B z b) (m : Mask) :=
  s.v.calKer B s.w s.y z (price B) B.nuHi (U m)
abbrev spec (h : Good s B z b) (m : Mask) := h.bundlePen.spec Γ.place Γ.d (h.cut m)
abbrev quot (h : Good s B z b) (m : Mask) := h.amb.quot (h.spec m)
abbrev thin (h : Good s B z b) (m : Mask) := (h.quot m).slice Duo s.D

def port (h : Good s B z b) (m : Mask) : Port T W.C where
  tgt := Cable.fromPen Duo (h.thin m)
  q c := h.amb.proj (h.spec m) (diag Duo c + s.D)

lemma thick (hc : Above b c) : diag Duo c + s.D ∈ h.amb.dom :=
  (h.pair hc).mem_slot h.prep.toValid s.w

lemma slice_mem (hc : Above b c) : diag Duo c ∈ (h.amb.slice Duo s.D).dom :=
  ⟨width_diag .., h.thick hc⟩

lemma nonempty : (h.amb.slice Duo s.D).dom.Nonempty := by
  obtain ⟨_, c, hc, _⟩ := grid_nonempty Duo b
  exact ⟨_, h.slice_mem hc⟩

variable [T.Laws] [T.Levels] {m : Mask}

section
variable [VMark.JointTheory]

lemma joint : s.v.JointLaw s.S {z} :=
  h.prep.jointLaw (by simpa using h.fresh)

lemma supp : h.amb.supp = s.S ∪ {z} := (h.joint.slot_pd B s.w).supp

variable [Coh.MarkerAPI]

lemma rep (hf : h.amb.Fine) :
    (s.cable B * Γ.horiz z).Rep Duo b (h.amb.slice Duo s.D) := by
  have vy := h.prep.vertical_pd B s.w
  have hz := W.marker_pd T {z}
  have my {c} (hc : Above b c) : s.width c ∈ ((s.v.vertical B s.w).red Γ.place Γ.d).dom :=
    vy.mem (h.dpY hc).toPD
  have mz {c} (hc : Above b c) : diag {z} c ∈ ((W.marker T {z}).red Γ.place Γ.d).dom :=
    hz.mem (h.dpZ hc).toPD
  have j := (h.joint.slot_product B s.w).toJoint.red Γ.place Γ.d
  refine {
    toFine := hf.slice (by rw [h.supp]; exact h.subs) h.nonempty
    supp := rfl
    mem := h.slice_mem
    obj := fun hc => by
      rw [Pen.slice_obj, h.split]
      exact j.obj (my hc) (mz hc)
    map := ?_
    off := ?_
  }
  · intro c i q t hc hq ht hi
    rw [Cable.map_mul, Pen.slice_map, add_right_comm _ (q • _), h.split]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with hi | hi
    · subst i
      have off : (Γ.horiz z).map c s.y q t = ((Γ.horiz z).obj c).id :=
        ite_eq_right (by simpa using h.ne)
      rw [add_right_comm _ (diag {z} c), s.cable_map, off]
      exact j.map_left (hz.act.red ..) (my hc)
        (s.width_step c q ▸ my (hc.step s.y hq.le)) (mz hc) (by simpa using ht)
    · subst i
      have on : (Γ.horiz z).map c z q t =
          ((W.marker T {z}).red Γ.place Γ.d).map (diag {z} c) (diag {z} c + q • HMat.diagId {z}) t :=
        ite_eq_left (Finset.mem_singleton_self _)
      rw [add_assoc, s.cable_map_off h.ne.symm, on]
      exact j.map_right (vy.act.red ..) (my hc) (mz hc)
        (diag_step (Finset.mem_singleton_self z) c q ▸ mz (hc.step z hq.le)) (by simpa using ht)
  · intro c i q t hc hq ht hi
    simp only [Finset.mem_insert, not_or] at hi
    have off : (Γ.horiz z).map c i q t = ((Γ.horiz z).obj c).id := ite_eq_right hi.2
    rw [Cable.map_mul, Cable.obj_mul, s.cable_map_off hi.1, off, Ob.id_mul]

end

variable [W.TorComplete]

section
variable [PhaseV.MaskTheory]

lemma masked (hm : MeasurableSet m) :
    s.v.MaskedCuts s.S {z} 1 (.one s.y z) B (.coneConst {s.y} (price B) B.nuHi) (U m) := by
  obtain ⟨_, c, hc, _⟩ := grid_nonempty Duo b
  exact (h.pair hc).masked h.prep.toValid h.prep.toMasks h.primes_E
    (hm.preimage Z.continuous_s.measurable)

lemma flat [EvalFlatTheory] (hm : MeasurableSet m) :
    (h.quot m).All (Γ.place.Flat Γ.d) := by
  have pec := (h.masked hm).pec s.w
  intro A ha
  have host : W.Host (h.bundlePen.obj A) (h.cut m A) :=
    ⟨pec.sound.all ha, pec.flat.le ha⟩
  exact Γ.place.flat_spec_quot h.pos.le ((W.extended _).dom host)

end

section
variable [PhaseV.CalibrationTheory]

lemma calibration (hm : MeasurableSet m) (hc : Above b c) :
    s.v.LocalCalibration Γ.Y s.S 1 B s.w s.y z (price B) B.nuHi (U m)
      (diag Duo c + s.D) Γ.p Γ.d :=
  PhaseV.CalibrationTheory.loc h.prep.toLocal h.prep.toMasks h.primes_E h.good
    h.prep.toCalibration h.mem h.pos.le (h.pair hc) (hm.preimage Z.continuous_s.measurable) s.w

structure Usable (h : Good s B z b) (m : Mask) : Prop where
  amb : h.amb.Fine
  stable : h.amb.Stable (h.spec m)
  quot : (h.quot m).Fine

lemma usable (hm : MeasurableSet m) : h.Usable m := by
  obtain ⟨_, c, hc, _⟩ := grid_nonempty Duo b
  have pe := (h.calibration hm hc).pec
  exact ⟨pe.fine, pe.flat.toStable, pe.quotient⟩

lemma thin_rep [VMark.JointTheory] (hm : MeasurableSet m) :
    (h.port m).tgt.Rep Duo b (h.thin m) :=
  Cable.rep_fromPen ((h.usable hm).quot.slice
    (show Duo ⊆ h.amb.supp from h.supp.symm ▸ h.subs) h.nonempty) rfl h.slice_mem

variable [PhaseV.MaskTheory] [VMark.JointTheory] [EvalFlatTheory]

lemma sound (hm : MeasurableSet m) : (h.port m).tgt.Sound (Γ.place.Flat Γ.d) Duo b :=
  ⟨⟨_, h.thin_rep hm⟩, fun hc => h.flat hm (h.thick hc)⟩

lemma port_valid [Coh.MarkerAPI] (hm : MeasurableSet m) :
    (h.port m).Valid Γ.place Γ.d b Duo (s.cable B * Γ.horiz z) := by
  have u := h.usable hm
  refine ⟨h.sound hm, ?_, fun _ => h.amb.epi_proj ..⟩
  refine Cable.Hom.of_rep (h.rep u.amb) (h.thin_rep hm) (u.stable.proj.slice _ _ ?_) (fun _ => rfl)
  rintro _ ⟨_, hc, rfl⟩
  exact h.thick hc

lemma small [Pen.Laws] : SmallCost h.port Γ.ω Γ.Y.c b Duo s.y z := by
  constructor
  intro c hc
  let C := Γ.d * (1 * ∏ i ∈ s.S.erase s.y, (diag Duo c + s.D).diagonal i) * (price B / B.nuLo)
  let v := s.v.intensity.μ.restrict B.profile.hypo
  have : IsFiniteMeasure v := ⟨by
    unfold v
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (s.v.intensity.finite B.profile)⟩
  refine ⟨v.map (Z.s ∘ Prod.fst), inferInstance, max C 0, le_max_right .., ?_⟩
  intro m hm t _ ε _ ht
  have eq : s.v.intensity.m (B.profile.piece (U m)) = (v.map (Z.s ∘ Prod.fst)).real m := by
    unfold v
    have hU := hm.preimage (Z.continuous_s (G := ⊤)).measurable
    rw [Measure.real, Measure.map_apply (Z.continuous_s.measurable.comp measurable_fst) hm,
      Set.preimage_comp, Measure.restrict_apply (measurable_fst hU), Set.inter_comm,
      ← B.profile.hypo_piece hU]
    rfl
  have soundQ : (h.quot m).Sound (Γ.place.Killed Γ.d) :=
    ⟨(h.usable hm).quot, fun _ ha => (h.flat hm ha).killed⟩
  have suppQ : (h.quot m).supp = s.S ∪ {z} := h.supp
  have hs : Duo ⊆ (h.quot m).supp := suppQ.symm ▸ h.subs
  have hd : s.D.Width (h.quot m).supp :=
    suppQ.symm ▸ h.fixed.width.mono ((Finset.erase_subset ..).trans Finset.subset_union_left)
  have r : (pairRow s.y z t).Cols Duo :=
    (QMat.cols_unitRow (by simp)).sub ((QMat.cols_unitRow (by simp)).mul _)
  rw [h.motor.charge_eq (h.sound hm) (h.thin_rep hm) hc]
  refine (h.motor.slice soundQ hs hd (h.slice_mem hc) r).ge.trans ?_
  refine ((h.calibration hm hc).charge Γ.ω t ε
    (fun x _ hx => (dist_comm ..).trans_le (ht x.s hx))).trans ?_
  rw [eq, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..)
    measureReal_nonneg) (sq_nonneg _)

end

/-! ### Kernel test -/

abbrev loom (_ : Good s B z b) (c : Widths) : Loom W T.E.dyadic :=
  s.v.loom (s.width c) (diag {z} c)

abbrev net (h : Good s B z b) (c : Widths) :=
  (h.loom c).locNet B s.w Γ.p Γ.d

abbrev event (h : Good s B z b) (c : Widths) :=
  (h.net c).event B (.one s.y z) (.coneConst {s.y} (price B) B.nuHi)

/-- Take the whole-box depth-one paired grant. -/
lemma rectangle [VMark.PECTheory] (hc : Above b c) (g : T.E.dyadic) :
    h.event c ≤ (h.net c).y s.y g 1 ⊔ (h.net c).z z g 1 := by
  have p := h.pair hc
  have l := ((h.prep.pec h.primes_E p.room).loom (h.dpY hc) (h.dpZ hc)
    p.pairing p.signed).loc B s.w h.mem h.pos.le
  let r : Grant T.E.dyadic := ⟨B, fun _ => g, fun _ => 1, fun _ => 1⟩
  let t := Test.const {s.y} (price B) B.nuHi
  have hr : r.Valid B t.s :=
    ⟨le_rfl, fun _ _ => zero_le_one, fun _ _ => zero_le_one⟩
  have ht : t.Allows r := by
    intro x hx
    rw [show t.s = {s.y} from rfl, Grant.cost_singleton]
    change Real.exp x.1 * 1 + 1 ≤ price B - B.nuHi * x.2
    rw [mul_one, le_sub_iff_add_le, price]
    exact add_le_add (add_le_add_left (Real.exp_le_exp.mpr hx.1.2) _)
      (mul_le_mul_of_nonneg_left hx.2.2 B.nuHi_pos.le)
  have small : h.event c ≤ (h.net c).rect (.one s.y z) {s.y} r :=
    l.cone_le_rect le_rfl (Finset.Subset.refl _) hr ht
  have root : (h.net c).box r.b = ⊥ := l.grid.root
  rw [Net.rect_singleton, root, bot_sup_eq] at small
  exact small

variable [Coh.HorizontalAPI] [Coh.HJetAPI]

lemma pair_packet [VMark.PECTheory] (hc : Above b c) (g : T.E.dyadic) :
    h.event c ≤ (s.proj B g c * Γ.hproj z g c).ker := by
  have vy : W.Host ((h.loom c).R.S B s.w) ((h.loom c).packY s.y B s.w g 1) :=
    h.prep.full.host ⟨(h.dpY hc).on, (h.dpY hc).wallPD.rat⟩ (.axis h.memY) B s.w g 1
  have hz : W.Host (h.loom c).Z ((h.loom c).packZ z g 1) :=
    ⟨(W.neutral_horiz _ (h.dpZ hc).toPD).bundle,
      W.hjet_le _ (h.dpZ hc) (Finset.mem_singleton_self z) (h.pair hc).color g.val 1⟩
  have ky : (s.proj B g c).ker = s.pkt B g c :=
    Ob.ker_proj (((W.extended Γ.p).dom vy).spec_le h.pos.le)
  have kz : (Γ.hproj z g c).ker = hPkt T W Γ.p Γ.d z g c :=
    Ob.ker_proj (((W.extended Γ.p).dom hz).spec_le h.pos.le)
  refine (h.rectangle hc g).trans (sup_le ?_ ?_)
  · refine le_trans (le_of_eq ?_) (Arr.ker_mul_le ..)
    rw [ky, Setup.hproj, Ob.src_proj]
    exact Loom.locNet_y _ h.pos.le vy hz.bundle
  · refine le_trans (le_of_eq ?_) (Arr.mul_ker_le ..)
    rw [kz, Setup.Pin.proj, Ob.src_proj]
    exact Loom.locNet_z _ h.pos.le vy.bundle hz

variable [VMark.PECTheory] [PhaseV.MaskTheory] [PhaseV.CalibrationTheory]

lemma kernel (hc : Above b c) (hm : MeasurableSet m) (g : T.E.dyadic) :
    ((h.port m).q c).ker ≤ ((s.proj B g c ⊚ s.loc B m c) * Γ.hproj z g c).ker := by
  have ker : ((h.port m).q c).ker = h.spec m (diag Duo c + s.D) :=
    (h.usable hm).stable.ker_proj (h.thick hc)
  let X := (Γ.horiz z).obj c
  have spec : h.spec m (s.width c + diag {z} c) =
      (s.loc B m c * X.id).comap (h.event c) :=
    (h.masked hm).spec_dp (h.dpY hc) (h.dpZ hc) h.mem h.pos.le s.w
  have ey : (s.loc B m c).tgt = (s.proj B g c).src :=
    (PhaseRF.tgt_loc ..).trans (Ob.src_proj ..).symm
  have ez : (Γ.hproj z g c).src = X := Ob.src_proj ..
  rw [ker, h.split, spec, ← Arr.comp_id ez,
    Arr.comp_mul_comp ey (by rw [Ob.tgt_id, ez]),
    Arr.ker_comp (by rw [Arr.tgt_mul, Arr.src_mul, Ob.tgt_id, ey, ez])]
  exact Arr.comap_mono _ (h.pair_packet hc g)

end Good
end PortBuild

public theorem priceTheory
    [EvalTheory] [Pen.Laws] [Coh.MarkerAPI] [Coh.HJetAPI]
    [VMark.JointTheory] [VMark.PECTheory] [PhaseV.MaskTheory]
    [PhaseV.CalibrationTheory] [EvalFlatTheory] : PriceTheory where
  setup Γ := by
    constructor
    intro s hs B z hz
    filter_upwards [PortBuild.eventually_price B] with b hb
    have h : PortBuild.Good s B z b := ⟨hs,hz,hb.1,hb.2⟩
    exact ⟨h.port, fun _ => h.port_valid, h.small, fun hc _ => h.kernel hc⟩

end OAI.NumberTheory.BSD.RADCOM.Braid
