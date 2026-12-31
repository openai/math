module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendOrder
-- begin internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendOrder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendPrinters
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Factory
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Adm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySize
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarCharges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

-- end internal

/-!
# Choosing printing momenta

At each sender, vary unit directions by small increments within the
cluster cone. The required angular margin already holds quantitatively
by Hamiltonian convexity. Finally adjust the frequencies to pass the
null-test criterion, using `Far.printGap_tweak`.

The number of requests per sender is subpower even relative to the
auxiliary scale for angular margins (`tiltScale`). Indeed, that number
is bounded by the number of fibres, independent of the epoch parameters.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic

-- begin internal

open Fifth Ray
open scoped Accelerate

namespace Palette

lemma chord {u : X 3} (hu : len u = 1) {t : ℝ} (ht : 0 ≤ t) (he : t ≤ 1) :
    ∃ v : X 3, len v = 1 ∧ dist v u = t := by
  have h := (isPathConnected_shell (d := 3) (by decide)).isConnected.isPreconnected
  apply h.intermediate_value
    (b := -u) (f := fun v => dist v u) hu
    (by change len (-u) = 1; rw [len_neg, hu])
    ((continuous_id.dist continuous_const).continuousOn)
  refine ⟨by simpa only [dist_self] using ht, he.trans ?_⟩
  rw [dist_comm, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_ofNat, ← hu]
  exact len_le_double u

section
open scoped VDom
variable [Epoch]

-- Enumerate the slots; pick shade directions at stepped distances from inkDir.

def count : ℋ ℝ := (fibres.card : ℝ) + 1
def step : ℋ ℝ := cluster^3 / count

section
variable [Cur]

abbrev slots (i : Bool) := board.slots (.print i)
abbrev met (i : Bool) := stationI (printAxis i)

def num (i : Bool) (a : Addr) : ℕ :=
  if h : a ∈ slots i then ((slots i).equivFin ⟨a, h⟩).val else 0

def shade (i : Bool) (a : Addr) : X 3 :=
  Classical.epsilon fun x => len x = 1 ∧ dist x inkDir = num i a * step

def wave (i : Bool) (a : Addr) : X 4 :=
  inkMin • cov (met i) 0 (shade i a)

def tweak (i : Bool) (a : Addr) : ℝ :=
  Far.tweak (slots i) (met i).inv (wave i) 1 a

def emit (i : Bool) (a : Addr) : X 3 :=
  tweak i a • (inkMin • shade i a)

def ask (p : Port) : X 3 :=
  emit (Classical.epsilon (board.Prints p)) p.gate

lemma ask_eq {i : Bool} {p : Port} (h : board.Prints p i) : ask p = emit i p.gate := by
  have e := Classical.epsilon_spec (p := board.Prints p) ⟨i, h⟩
  rw [ask, show Classical.epsilon (board.Prints p) = i from
    PortDest.print.inj (e.2.symm.trans h.2)]

lemma tweak_range (i : Bool) (a : Addr) : tweak i a ∈ Set.Icc 1 2 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num]
  exact Far.tweak_range _ _ _ zero_le_one _

lemma cov_emit (i : Bool) (a : Addr) :
    cov (met i) 0 (emit i a) = tweak i a • wave i a := by
  rw [emit, wave, smul_smul, smul_smul]
  have h := mul_nonneg (zero_le_one.trans (tweak_range i a).1) inkMin_pos.le
  simpa only [mul_zero] using! cov_dil (met i) 0 h (shade i a)

structure Good : Prop where
  unit : len inkDir = 1
  tiny : cluster ^ 3 ≤ 1
  size (i) : (slots i).card ≤ fibres.card
  unique (p q : Port) : board.Printing p → board.Printing q → p.gate = q.gate → p = q

omit [Epoch] in
lemma count_pos : 0 < count := by unfold count; positivity

lemma step_pos : 0 < step := div_pos (pow_pos cluster_pos _) count_pos

namespace Good
variable (g : Good) {i : Bool} {a b : Addr}
include g

lemma budget (ha : a ∈ slots i) : num i a * step ≤ cluster ^ 3 := by
  have n : num i a ≤ fibres.card := by
    rw [num, dite_eq_left ha]
    exact (Fin.is_lt _).le.trans (g.size i)
  calc
    _ ≤ count * step := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr n).trans (le_add_of_nonneg_right zero_le_one)) step_pos.le
    _ = _ := by rw [step, mul_div_cancel₀ _ count_pos.ne']

lemma shade_eq (ha : a ∈ slots i) :
    len (shade i a) = 1 ∧ dist (shade i a) inkDir = num i a * step :=
  Classical.epsilon_spec (p := fun x => len x = 1 ∧ dist x inkDir = num i a * step)
    (chord g.unit (mul_nonneg (Nat.cast_nonneg _) step_pos.le)
      ((g.budget ha).trans g.tiny))

lemma shade_gap_lt (ha : a ∈ slots i) (hb : b ∈ slots i) (hlt : num i a < num i b) :
    step ≤ dist (shade i a) (shade i b) := by
  have h := dist_triangle_left (shade i b) inkDir (shade i a)
  have n := mul_le_mul_of_nonneg_right
    (show (num i a : ℝ)+1 ≤ num i b by exact_mod_cast hlt) step_pos.le
  rw [(g.shade_eq hb).2, (g.shade_eq ha).2] at h
  linarith only [h, n]

lemma shade_gap (ha : a ∈ slots i) (hb : b ∈ slots i) (hne : a ≠ b) :
    step ≤ dist (shade i a) (shade i b) := by
  rcases lt_trichotomy (num i a) (num i b) with h | h | h
  · exact g.shade_gap_lt ha hb h
  · rw [num, dite_eq_left ha, num, dite_eq_left hb] at h
    exact (hne (congrArg Subtype.val ((slots i).equivFin.injective (Fin.ext h)))).elim
  · rw [dist_comm]
    exact g.shade_gap_lt hb ha h

lemma range (ha : a ∈ slots i) :
    InkOK (emit i a) ∧ len (emit i a) ∈ Set.Icc inkMin (2*inkMin) ∧
    (len (emit i a))⁻¹ • emit i a = shade i a := by
  obtain ⟨u, w⟩ := g.shade_eq ha
  obtain ⟨lo, hi⟩ := tweak_range i a
  have hp := mul_pos (zero_lt_one.trans_le lo) inkMin_pos
  have hl : len (emit i a) = tweak i a * inkMin := by
    rw [emit, smul_smul, len_smul, u, mul_one, abs_of_pos hp]
  have e : (len (emit i a))⁻¹ • emit i a = shade i a := by
    rw [hl, emit, smul_smul (tweak i a), inv_smul_smul₀ hp.ne']
  refine ⟨⟨?_, ?_⟩, ?_, e⟩
  · exact len_ne_zero.mp (by rw [hl]; exact hp.ne')
  · rw [e, w]; exact g.budget ha
  · rw [hl]
    exact ⟨le_mul_of_one_le_left inkMin_pos.le lo, mul_le_mul_of_nonneg_right hi inkMin_pos.le⟩

end Good

end

/-! ## Angular gap -/

lemma adm [StationBounds] (L : Scale) (i : ℋ Bool) : L.g.Adm (met i) := by
  obtain ⟨h, s⟩ := dom_of_regular (P := L.g) (StationBounds.wide_regular .inner) (printAxis i)
  exact (dom_of_size h s).1

variable (good : Ev Good)
include good
variable {i : ℋ Bool} {a b : ℋ Addr}

lemma gap_shade {L : Scale} (hs : L.Lo 0 step)
    (hab : Ev (a ∈ slots i ∧ b ∈ slots i ∧ a ≠ b)) :
    L.Lo 0 (dist (shade i a) (shade i b)) := by
  have h : Ev (step ≤ dist (shade i a) (shade i b)) := by
    evt [good, hab] with g h
    exact g.shade_gap h.1 h.2.1 h.2.2
  vdom [hs, h, Ev.all step_pos]

lemma gap_wave [StationBounds] {L : Scale} (hs : L.Lo 0 step)
    (hab : Ev (a ∈ slots i ∧ b ∈ slots i ∧ a ≠ b)) :
    L.Lo 0 ((met i).inv.bil (wave i a) (wave i b)) := by
  have unit : Ev (len (shade i a) = 1 ∧ len (shade i b) = 1) := by
    evt [good, hab] with g h
    exact ⟨(g.shade_eq h.1).1, (g.shade_eq h.2.1).1⟩
  have d := (gap_shade good hs hab).pow 2
  have pair := (adm L i).bil_gap unit
  have ha := Scale.Lo.of_dom (d.dom.trans (pair.norm.trans .self_norm))
  have t := (L.const_mag inkMin_pos.ne').lo
  refine ((t.mul (t.mul ha)).mono (by norm_num)).congr (.all ?_)
  intro
  rw [wave, wave, Mat.bil_smul_left, Mat.bil_smul_right]
  rfl

/-! ## Joining the requests -/

lemma paint_gap [StationBounds] (hs : K.Lo 0 step) (i : ℋ Bool) :
    Far.PrintGap K (slots i) (met i).inv
      (fun a => cov (met i) 0 (ask (board.ofSlot (.print i) a))) := by
  have gap : Far.PrintGap K (slots i) (met i).inv (fun a => tweak i a • wave i a) := by
    apply Far.printGap_tweak (tol := 1) (.all zero_lt_one)
      (K.const_mag (one_ne_zero (α := ℝ))).lo _ _
      (fun _ _ h => gap_wave good hs h)
    · have h : Ev (0 ≤ ((slots i).card : ℝ) ∧ ((slots i).card : ℝ) ≤ (fibres.card : ℝ)) :=
        good.mono fun g => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (g.size i)⟩
      vdom [h, fibres_bd]
    · exact (adm K i).temporal.mono fun t => t.lorentz.symm.inv
  intro n w hw
  refine (gap n w hw).congr ?_
  evt [hw] with hw
  have h (a : Addr) (ha : a ∈ w.support) :
      tweak i a • wave i a = cov (met i) 0 (ask (board.ofSlot (.print i) a)) := by
    obtain ⟨_, hp⟩ := Board.mem_slots_print.mp (hw.1 ha)
    have hp' := Classical.epsilon_spec
      (p := fun p => board.AtVertex (.print i) p ∧ board.slot (.print i) p = a)
      ⟨_, Board.at_print.mpr hp, rfl⟩
    let p := board.ofSlot (.print i) a
    rw [ask_eq (p := p) (Board.at_print.mp hp'.1), show p.gate = a from hp'.2, cov_emit]
  rw [Far.eval_congr _ h]

omit good in
lemma slot [Cur] {j : Bool} {p : Port} (hp : board.Prints p j) :
    p.gate ∈ slots j := Board.mem_slots_print.mpr ⟨_, hp⟩

lemma slots_pair {p q : ℋ Port} (hp : Ev (board.Prints p i ∧ board.Prints q i ∧ p ≠ q)) :
    Ev (p.gate ∈ slots i ∧ q.gate ∈ slots i ∧ p.gate ≠ q.gate) := by
  evt [good, hp] with g h
  exact ⟨slot h.1, slot h.2.1, mt (g.unique _ _ h.1.printing h.2.1.printing) h.2.2⟩

lemma specs [StationBounds] (hs : K.Lo 0 step) (ht : tiltScale.Lo 0 step) : InkSpecs ask where
  range := by
    evt [good] with g
    rintro p ⟨i, h⟩
    rw [ask_eq h]
    have r := g.range (slot h)
    exact ⟨r.1, r.2.1⟩
  sep i p q hp := by
    have h := gap_shade good hs (slots_pair good hp)
    simp only [dist_eq_norm] at h
    have v : K.Lo 0 (shade i p.gate - shade i q.gate) := by vdom [h]
    refine v.congr ?_
    evt [good, hp] with g h
    rw [ask_eq h.1, ask_eq h.2.1, (g.range (slot h.1)).2.2, (g.range (slot h.2.1)).2.2]
  angle i p q hp := by
    have h := gap_wave good ht (slots_pair good hp)
    have t (a : ℋ Addr) : tiltScale.Lo 0 (tweak i a) := by
      vdom [Ev.all (tweak_range i a).1]
    refine (((t p.gate).mul ((t q.gate).mul h)).mono (by norm_num)).congr ?_
    evt [hp] with hp
    change _ = (met i).inv.bil (cov (met i) 0 (ask p)) (cov (met i) 0 (ask q))
    rw [ask_eq hp.1, ask_eq hp.2.1, cov_emit, cov_emit, Mat.bil_smul_left, Mat.bil_smul_right]
    rfl
  gap := paint_gap good hs

omit good

lemma good_of_ink [Printers] {C : ℝ} (h : Ev (InkGood C)) : Ev Good := by
  have tiny : Ev (cluster ≤ 1) := cluster_cv.eventually (ge_mem_nhds zero_lt_one)
  evt [h, tiny, prints_iff] with h tiny prints
  refine ⟨h.unit, pow_le_one₀ cluster_pos.le tiny, ?_, ?_⟩
  · intro i
    have sub : slots i ⊆ fibres.image (fun j => j.port.gate) := by
      intro a ha
      obtain ⟨_, hp⟩ := Board.mem_slots_print.mp ha
      obtain ⟨j, hj, e, _⟩ := (prints _ _).mp hp
      exact Finset.mem_image.mpr ⟨_, hj, congrArg Port.gate e.symm⟩
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  · rintro p q ⟨_, hp⟩ ⟨_, hq⟩
    obtain ⟨_, _, rfl, _⟩ := (prints _ _).mp hp
    obtain ⟨_, _, rfl, _⟩ := (prints _ _).mp hq
    exact fun e => Port.ext e rfl

lemma k_step : K.Lo 0 step := by
  have a : K.Bd 0 count := fibres_bd.add (K.const_bd _)
  have b : K.Lo 0 (cluster ^ 3) := by
    simpa only [zero_mul] using cluster_mag.lo.pow 3
  unfold step
  simpa only [div_eq_mul_inv, neg_zero, zero_add] using!
    b.mul (a.inv (.all count_pos.ne'))

end

lemma tilt_step : Usually (tiltScale.Lo 0 step) := by
  have he : Early 1000000000 (fun [Epoch] => show ℋ ℝ from step⁻¹) :=
    (early_cluster.mono (by decide : 40000001 ≤ 1000000000)).map
      (fun x => show ℋ ℝ from (x^3 / count)⁻¹)
  generic e =>
    have hi : K.Bd 0 (step⁻¹) := by simpa only [neg_zero] using k_step.inv
    have hb : tiltScale.Bd 0 (step⁻¹) := (demand% fast_dominates he) hi
    simpa only [neg_zero, inv_inv] using hb.inv (.all (inv_ne_zero step_pos.ne'))

end Palette

-- end internal

/-- Printing momenta can be chosen as requested. -/
public theorem inkOrders : Usually InkOrders := /-impl-/ by
  generic e =>
    have : Printers := demand% printers
    have : StationBounds := demand% station_bounds
    obtain ⟨_, _, h⟩ := demand% ink_good
    have g := Palette.good_of_ink h
    exact ⟨Classical.epsilon_spec (p := InkSpecs)
      ⟨_, Palette.specs g Palette.k_step (demand% Palette.tilt_step)⟩⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
