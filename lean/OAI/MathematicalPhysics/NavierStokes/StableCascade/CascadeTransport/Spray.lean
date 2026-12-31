module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Project
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Season
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CascadeTransport.Raw.Water
open Set Filter Metric Analysis.AsymptoticField RegularStages CapsuleExposure PacketTravel
open MemoryGeometry
open scoped FastVector FastCol Matrix Matrix.Norms.Elementwise Topology

variable {l : Leg} {k : Crew}

/-! ## Chart and gap conventions -/

abbrev wing (k : Crew) : House := some k.side

lemma wing_eq (hl : l ≠ .toMain) (k) : house (route l) k = wing k := by
  cases l <;> first | rfl | contradiction

lemma sending (hl : l ≠ .toMain) : rides l .sign := by
  cases l <;> first | contradiction | simp [rides]

lemma wings (hk : k ≠ .sign) : k.side ≠ Crew.sign.side := by
  cases k <;> first | contradiction | simp [Crew.side]

variable {t : Hyper ℝ} {T : RepresentativeSequence ℝ} {e : ℝ}

lemma active_iff (hT : Represents T t) : t ∈ l.active ↔ (Ev i, T i ∈ l.spin) := by
  have he : Hyper.mk T = t := hT
  rw [← he, l.mk_active]

variable [Scale] [p : Params]

abbrev smallest : ℝ := -(p.B 1000 * p.S 981)
abbrev GapExps := Icc smallest 0

omit [Scale] in
lemma smallest_in : smallest ∈ GapExps :=
  ⟨le_rfl, neg_nonpos.mpr (mul_nonneg (p.B_pos _).le (p.S_pos _).le)⟩

abbrev costRadius (e : ℝ) := e + -p.B 410

section
variable [Reservation]

abbrev book (l) (k : Crew) := Reservation.tickets.side l k.side

abbrev arm (l k) := (book l k).arm (wing k)

def here (l k) (t) (z : Pane) :=
  (book l k).pos t z.1 + arm l k t z.1 *ᵥ z.2

/-- Region for reading; parameter is exponent of guaranteed separation
before allowing the booking toll. -/
def region (l : Leg) (t : Hyper ℝ) (e : ℝ) :=
  {x : AsymptoticVector3 | ‖x‖ ≤ Real.exp (p.S 218.6) ∧
    ∀ r ∈ abroad (wing .sign),
      Real.exp (e - p.B 390) ≤ ‖x - (book l .sign).pos t r‖}

lemma region_open [Separated p] (he : e ∈ GapExps) : IsOpen (region l t e) := by
  apply Metric.isOpen_iff.mpr
  intro x hx
  refine ⟨_, Real.exp_pos (e - p.B 390), ?_⟩
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  constructor
  · trop [hy, hx.1, lin% he.2]
  · intro r hr
    rw [← sub_add_sub_cancel y x]
    trop [hy, hx.2 r hr]

def Space (l : Leg) (k : Crew) (t : Hyper ℝ) (e : ℝ) : Prop :=
  ∀ s ∈ abroad (wing k), ∀ r ∈ abroad (wing .sign),
    Real.exp e ≤ toll * ‖(book l k).pos t s - (book l .sign).pos t r‖

variable [PacketTravel.Direct] [Secure]

lemma book_ok (hl : l ≠ .toMain) (k) : (book l k).Ok l (wing k) :=
  Secure.ok.ok _ _ hl

lemma minimum_space (hl : l ≠ .toMain) (hk : k ≠ .sign) (ht : t ∈ l.full) :
    Space l k t smallest := by
  obtain ⟨_, hg⟩ := Secure.ok.gauge l hl t ht
  intro s hs r hr
  simpa [smallest, Real.exp_neg, ratio, norm_cpowN] using hg.gap (wings hk) hs hr

variable [Separated p]

lemma here_region (hl : l ≠ .toMain) (ht : t ∈ l.full) (he : e ∈ GapExps)
    (hg : Space l k t e) {z : Pane} (hz : z.1 ∈ abroad (wing k))
    (hu : ‖z.2‖ ≤ Real.exp (p.S 146)) :
    here l k t z ∈ region l t e := by
  have ha : ‖arm l k t z.1 *ᵥ z.2‖ < Real.exp (-0.4 * Expo.visc) := by
    trop [norm_mulVec_le (arm l k t z.1) z.2, hu, ((book_ok hl k).jet_arm ht hz).norm]
  unfold here
  constructor
  · trop [ha, (book_ok hl k).extent t ht _ hz]
  · intro r hr
    rw [add_sub_right_comm]
    trop [ha, lin% he.1, hg _ hz _ hr]

end

/-! ## Raw representatives -/

section
variable [Width] [Roster] [PacketTravel.Direct] [Reservation]

abbrev cabinPod (l i) (j) := (Atlas.late l).pod i j

abbrev cabinPoint (q : Pod) (t) (x) := q.center t + q.arm t x

abbrev cut (e) (i : ℕ) := scalePower e i * scalePower (-p.B 395) i

def Clear (l : Leg) (r : rides l .sign) (i : ℕ) (u : ℝ) (e) (x : R3) :=
  ‖x‖ < (Root.system i).e 218.5 ∧
  ∀ j, cut e i < ‖x - ((Atlas.late l).pod i (port r j)).center u‖

lemma clear_open (l : Leg) (r : rides l .sign) (i : ℕ) (u : ℝ) (e) :
    IsOpen {x | Clear l r i u e x} := by
  rw [show {x | Clear l r i u e x} =
    {x : R3 | ‖x‖ < (Root.system i).e 218.5} ∩
    ⋂ j, {x | cut e i < ‖x - ((Atlas.late l).pod i (port r j)).center u‖}
    from ext (fun _ => and_congr Iff.rfl (by simp))]
  exact (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const
      (continuous_id.sub continuous_const).norm)

section
variable [Census] [Roster.Sound]

omit [Reservation] [PacketTravel.Direct] in
lemma abode (hl : l ≠ .toMain) (r : rides l k) (j) :
    CascadeTransport.site r j ∈ abroad (wing k) := by
  rw [← wing_eq hl]
  exact site_abroad ..

variable [Secure] [DirectOk]

lemma rider_represents (hl : l ≠ .toMain) (ht : t ∈ l.active) (hT : Represents T t)
    (r : rides l k) {J j} (hJ : Represents J j) :
    let s := CascadeTransport.site r j
    let q i := (Atlas.late l).pod i (port r (J i))
    VRep (fun i => (q i).center (T i)) ((book l k).pos t s) ∧
    MRep (fun i => (q i).arm (T i)) (arm l k t s) ∧
    MRep (fun i => ((q i).arm (T i)).inverse) (arm l k t s)⁻¹ := by
  have h := PodCad.rider (Atlas.late_ok l) r hJ ht hT
  dsimp only at h
  rw [Atlas.late_eq (opens ..), wing_eq hl] at h
  exact ⟨h.pos, h.arm, h.inv⟩

variable [Separated p]

lemma clear (hl : l ≠ .toMain) (ht : t ∈ l.active) (hT : Represents T t)
    {X x} (hx : x ∈ region l t e) (hX : VRep X x) :
    Ev i, Clear l (sending hl) i (T i) e (X i) := by
  unfold Clear
  refine holds_and.mpr ⟨hX.eventually_lt (r := p.S 218.5) (hx.1.trans_lt (by trop)),
    holds_all_dep.mpr ?_⟩
  intro J
  let j := Ultra.mk J
  have hr := hX.sub (rider_represents hl ht hT (sending hl) (show Represents J j from rfl)).1
  by_contra! h
  have hmin := hx.2 _ (abode hl (sending hl) j)
  unfold cut at h
  simp only [← scalePower_add_apply] at h
  exact (show Real.exp (e + -p.B 395) < _ by trop []).not_ge
    (hmin.trans (hr.norm_le_exp_iff.mpr (Growth.of_le_scalePower h)))

lemma pour_clear (hl : l ≠ .toMain) (hk : k ≠ .sign)
    (r : rides l k) (J : ∀ i, Idx k i) :
    Ev i, ∀ t ∈ l.spin, ∀ x, ‖x‖ ≤ tripWidth i →
      Clear l (sending hl) i t smallest (cabinPoint (cabinPod l i (port r (J i))) t x) := by
  simp only [holds_all, holds_imp]
  intro T hT X hX
  let j := Ultra.mk J
  have ht := (active_iff (t := Hyper.mk T) rfl).mpr hT
  have h := Growth.of_le_scalePower hX
  obtain ⟨x, hx⟩ := VRep.of_poly h.polyGrowth
  obtain ⟨ha, hb, -⟩ := rider_represents hl ht rfl r (show Represents J j from rfl)
  have ht' := Ico_subset_Icc_self ht
  apply clear hl ht rfl
    (here_region hl ht' smallest_in (minimum_space hl hk ht') (z := (CascadeTransport.site r j, x))
      (abode hl r j) (hx.norm_le_exp_iff.mpr h))
  exact ha.add (hb.apply hx)

end

/-! ## Velocity jet near the receiving crew -/

variable [Separated p]

section
variable {i : ℕ} [Funded i] [Fuel i]
variable (he : e ∈ GapExps)
include he

lemma clear_gap {r : rides l .sign} {t : Clock l} {x} (hx : Clear l r i t e x) :
    Gap r (unposed l i t) (cut e i / 10) x := by
  refine ⟨hx.1.le, ?_⟩
  intro j u hu
  rw [unposed, (Fuel.pod l _).place t.property, add_comm, ← sub_sub]
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [le_sub_iff_add_le]
  refine le_trans ?_ (hx.2 j).le
  bank [scalePower_mono he.1 i, pod_radius (Fuel.pod l (port r j)) t.property (hu.trans radius_width)]

variable [KernelTheory]

/-- Jet away from sources, by comparison with a proxy at this radius. -/
lemma velocity_jet {r : rides l .sign} {u : ℝ} (hu : u ∈ l.spin)
    {x} (hx : Clear l r i u e x) (w : Trail l .sign i) (n) :
    JetBoundAt n 2 (scalePower (costRadius e) i) (current w grade u) x (budget i 860 * ‖w‖) := by
  obtain ⟨P⟩ : Nonempty (Post i (cut e i) (scalePower (costRadius e) i)) :=
    post_exists (by bank [scalePower_mono he.1 i]) (by bank [scalePower_mono he.2 i])
      (scalePower_pos ..) (by rw [costRadius, scalePower_add_apply]; bank [scalePower_mono he.1 i])
  let t := tick hu
  let v := feed t (tracksAt grade w u)
  have hv : ‖v.atOrder 0‖ ≤ budget i 840 * ‖w‖ :=
    (v.norm_atOrder_le (Nat.zero_le _)).trans
      ((feed_fee (by decide) t _).trans
        (mul_le_mul_of_nonneg_left (tracks_fee w u) (by bank)))
  have fee : ‖P.map (v.atOrder 0)‖ ≤ budget i 860 * ‖w‖ :=
    (P.map.le_of_opNorm_le P.fee _).trans (by bank [hv])
  refine (((P.map (v.atOrder 0)).gevAt n x).weaken fee).congr ?_
  filter_upwards [(clear_open ..).mem_nhds hx] with y hy
  have g := clear_gap he (t := t) hy
  have ef : ⇑(v.atOrder 0) = emit r (unposed l i t) w t := feed_exact grade r w t
  rw [current, dite_eq_left hu, wake_exact _ r w t g.1, P.eval]
  · rw [ef]
  · exact g.1.trans (by bank)
  · rw [ef]
    intro z hz
    refine ⟨(unposed_support hz).trans (by bank), ?_⟩
    obtain ⟨j, a, ha, rfl⟩ := emit_support hz
    exact g.2 j a ha

end

/-! ## Cabin reading in representatives

For clarity the next lemmas spell out the affine frame of a rider
by center and arm.
-/

variable [KernelTheory] [Wet]

abbrev poured (l i) (w : Trail l .sign i) := Wet.rawLab l .sign i w

abbrev valid (l : Leg) (i) :=
  Snapshot l .sign i (Wet.rawLab _ _ _) (Wet.rawCast _ _ _)

section
variable {i : ℕ} [Funded i] [Fuel i]
variable (hl : l ≠ .toMain) (hv : valid l i) (w : Trail l .sign i)
include hl hv

lemma pour (j) {u} (hu : u ∈ l.spin) (x) :
    poured l i w j u x =
      (hatch i).value x • ((cabinPod l i j).arm u).inverse
        (current w grade u (cabinPoint (cabinPod l i j) u x)) := by
  refine ((hv.lab_formula (sending hl) w hu j x).trans
    (flow_exact grade (sending hl) w (tick hu) j x).symm).trans ?_
  have hq := Fuel.pod l j
  have ht := Ico_subset_Icc_self hu
  rw [localFlow_apply, see_hear, Ribbon.Seat.turn, current, dite_eq_left hu,
    unposed, hq.place ht, Ribbon.Seat.inv_eq, hq.seat_lin ht,
    add_comm _ (((Atlas.late l).pod i j).center _)]

lemma pour_fee (j)
    (hc : ∀ t ∈ l.spin, ∀ x, ‖x‖ ≤ tripWidth i →
      Clear l (sending hl) i t smallest (cabinPoint (cabinPod l i j) t x))
    {n : ℕ} (hn : (n : ℝ) + 1 ≤ crumb i) (hf : Screen.fee n ≤ crumb i) :
    ‖(poured l i w j).atOrder n‖ ≤ budget i 880 * ‖w‖ := by
  apply (Breeze.norm_le_iff _).mpr
  intro t
  apply (Sm.norm_le_iff _).mpr
  intro x _
  change JetBoundAt _ _ _ (poured l i w j t) x _
  by_cases ht : t ∈ l.spin
  swap
  · rw [poured, hv.lab_off w ht]
    exact JetBoundAt.zero.weaken (by bank)
  rw [show ⇑(poured l i w j t) = _ from funext (pour hl hv w j ht)]
  by_cases hx : ‖x‖ ≤ tripWidth i
  swap
  · refine (JetBoundAt.zero.weaken (by bank)).congr ?_
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (not_le.mp hx))]
      with y hy
    rw [(hatch i).off (le_trans ?_ hy.le), zero_smul]
    change tripWidth i ^ (0.45 : ℝ) ≤ _
    bank
  have ht' := Ico_subset_Icc_self ht
  have hq := Fuel.pod l j
  have hr : ‖(cabinPod l i j).arm t‖ * 1 ≤ scalePower (costRadius smallest) i / (n + 1 : ℝ) := by
    bank [hn, hq.arm_bound _ ht']
  have ha := ((velocity_jet smallest_in ht (hc t ht x hx) w n).lower 1).pull _ hr
  refine (((hatch i).jet n x).smul (ha.map _)).weaken ?_
  bank [Screen.fee_pos n, hf, hq.inv_bound _ ht']

end

end

/-! ## The two readings of a wet emission

* `print_fine`: `Fine` cabin breeze.
* `plume`: for weaving. Single slot-coordinate field in Col, with cadence, by
  descending the plume (in `current`); we're not descending the proxies
  (though they were useful in the estimates).
-/

abbrev WindPath := MCad (Col ParabolicEvolution.Sheet)

section
variable [Width]

abbrev Bundle (l : Leg) := (Track l .sign).X
abbrev Tape (l : Leg) := (i : ℕ) → Trail l .sign i

lemma fee_ex {W} {w : Bundle l} (hW : Represents W w) :
    ∃ a, Ev i, budget i 880 * ‖W i‖ ≤ scalePower a i := by
  have g : PolyGrowth (fun i => budget i 880 * ‖W i‖) :=
    (polyGrowth_scalePower (Expo.visc * p.B 880)).mul hW.poly.mag
  obtain ⟨a, ha⟩ := polyGrowth_iff_le_scalePower.mp g
  exact ⟨a, ha.mono fun _ h => le_trans (le_abs_self _) h⟩

lemma print_represents [Wet] [Wet.Price] {W} {w : Bundle l} (hW : Represents W w) (r : rides l k)
    {J j} (hJ : Represents J j) :
    Represents (fun i => poured l i (W i) (port r (J i)))
      (cget (Wet.lab l .sign w) (uport r j)) :=
  ((Wet.Price.desc _ _).rep hW).cget (Ultra.represents_map _ hJ)

variable [Roster] [PacketTravel.Direct] [Reservation] [KernelTheory] [Separated p]

/-- Read a plume in a cabin. -/
def read (l k) (b : WindPath) (t : Hyper ℝ) (z : Pane) :=
  (arm l k t z.1)⁻¹ *ᵥ peek (b t) (here l k t z)

abbrev Samples := RepresentativeSequence (Cad ParabolicEvolution.Sheet)

open Classical in
def samples (W : Tape l) : Samples := fun i =>
  if _ : Funded i then
    if _ : Fuel i then ⟨_, current_cad (m := grade) (by decide) (W i)⟩
    else 0
  else 0

lemma samples_eval (W : Tape l) (i) [hf : Funded i] [hb : Fuel i] (u) :
    samples W i u = current (W i) grade u := by
  erw [samples, dite_eq_left hf, dite_eq_left hb]; rfl

variable [Secure] [DirectOk] [Roster.Sound] [PodLaw] [MemoryGeometry.Count]

lemma plume_represents (W : Tape l) {a} (h : Ev i, budget i 880 * ‖W i‖ ≤ scalePower a i) :
    ∃ b : WindPath, Represents (samples W) b := by
  refine poly_iff_represents.mp ⟨a, Growth.of_le_scalePower ?_⟩
  filter_upwards [h, eventually_funded, fueled] with i hi hf hb
  rw [Cad.norm_le_iff]
  intro u
  rw [samples_eval, current]
  split
  · exact (wake_fee (by decide) _ _).trans (le_trans (by bank [tracks_fee (W i) u]) hi)
  · simp [(scalePower_pos a i).le]

variable [Census] [Wet] [Wet.Price] [Wet.SnapLaw]

lemma print_fine (hl : l ≠ .toMain) (hk : k ≠ .sign) (r : rides l k) (w : Bundle l) (j) :
    Fine (cget (Wet.lab l .sign w) (uport r j)) := by
  obtain ⟨W, hW⟩ := exists_represents w
  obtain ⟨J, hJ⟩ := exists_represents j
  obtain ⟨a, h⟩ := fee_ex hW
  refine ⟨_, print_represents hW r hJ, a, fun n => Growth.of_le_scalePower ?_⟩
  filter_upwards [h, eventually_funded, fueled, Wet.SnapLaw.good, pour_clear hl hk r J,
    holds_le_scalePower (p.S_pos 9999)
      ((n : ℝ) + 1), holds_le_scalePower (p.S_pos 9999) (Screen.fee n)]
    with i hi hf hb hv hc hn hn'
  exact (pour_fee hl (hv l _) (W i) _ hc hn hn').trans hi

/-- A plume cut out from the sign tracks. -/
structure Plume (l : Leg) (w : Bundle l) (b : WindPath) (M : ℝ) : Prop where
  fee {t : Hyper ℝ} (ht : t ∈ l.active) {e : ℝ} (he : e ∈ GapExps) :
    RegularOn (peek (b t)) (region l t e) ∧
    ∀ x ∈ region l t e, JetBound (closedBall 0 (Real.exp (costRadius e))) (peek (b t)) x M
  cabin {k : Crew} (r : rides l k) (j) (t : Hyper ℝ) {u} (hu : u ∈ deck) :
    gust (cget (Wet.lab l .sign w) (uport r j)) u t =
      if t ∈ l.active then read l k b t (CascadeTransport.site r j, u) else 0

lemma plume (hl : l ≠ .toMain) (w : Bundle l) : ∃ b M, Plume l w b M := by
  obtain ⟨W, hW⟩ := exists_represents w
  obtain ⟨a, h⟩ := fee_ex hW
  obtain ⟨b, hb⟩ := plume_represents W h
  refine ⟨b, Real.exp a, ?_, ?_⟩
  · intro t ht e he
    obtain ⟨T, hT⟩ := exists_represents t
    refine lift_vjet_on (region_open he)
      (fun _ _ => peek_represents (Rep.atCad hb hT)) fun x X hx hX =>
      .of_budget (by rw [scalePower_neg]; exact .refl _) (.refl (scalePower a)) (σ := 2) fun _ => ?_
    filter_upwards [h, eventually_funded, fueled, (active_iff hT).mp ht, clear hl ht hT hx hX]
      with i hi hf hb ht hx
    rw [samples_eval]
    exact ⟨scalePower_pos .., (velocity_jet he ht hx _ _).weaken (le_trans (by bank) hi)⟩
  · intro k r j t u hu
    obtain ⟨T, hT⟩ := exists_represents t
    obtain ⟨U, hU⟩ := VRep.exists_rep u
    obtain ⟨J, hJ⟩ := exists_represents j
    refine (gust_represents (print_represents hW r hJ) hU hT).eq ?_
    split
    · rename_i ht
      obtain ⟨ha, hm, hi⟩ := rider_represents hl ht hT r hJ
      refine (hi.apply (peek_represents (Rep.atCad hb hT) (ha.add (hm.apply hU)))).congr ?_
      have hx : ‖u‖ < Real.exp (0.37 * p.S 146) := by
        rw [mem_closedBall, dist_zero_right] at hu
        trop [hu]
      filter_upwards [eventually_funded, fueled, Wet.SnapLaw.good,
        (active_iff hT).mp ht, hU.eventually_lt hx] with i hf hb hv ht hu
      have hc : ‖U i‖ ≤ core i := by bank [hu]
      rw [samples_eval, pour hl (hv l _) _ _ ht, (hatch i).one hc, one_smul]
    · rename_i ht
      refine VRep.zero.congr ?_
      filter_upwards [holds_not.mpr ((active_iff hT).not.mp ht), Wet.SnapLaw.good] with i ht hv
      rw [poured, (hv l _).lab_off _ ht]; rfl

end

/-! ## Weaving over a house

The gap argument gives a common formula for reception by non-sign crews,
except for mic through the aperture.
-/

open TwoRegionControl in
lemma safe (hk : k ≠ .sign) (ht : t ∈ l.full) (hs : Listening l k t) :
    t.col ∈ Ioo tApproach tPack → k.side = 2 ∨ Crew.sign.side = 2 := by
  by_cases hm : k = .mic
  swap
  · exact fun _ => Or.inl (by cases k <;> first | contradiction | rfl)
  have ht' := l.full_unit ht
  have hr := ((Hyper.projectsTo_std _).moderate.of_le ht'.1 ht.2).represents
  intro ha
  by_cases hl : l = .arrive
  · subst l
    have h : t.col ≤ 0.020 := hr.le (by
      rw [Leg.stop, Hyper.std_ofScientific]
      exact Hyper.projectsTo_ofScientific ..) ht.2
    exact False.elim ((load_lt_approach.trans ha.1).not_ge (h.trans (by norm_num [tLoad])))
  · exact (hs hm hl ⟨(openAt_rep.lt hr ha.1).le, hr.lt shutAt_rep ha.2⟩).elim

abbrev turf (k) := abroad (wing k) ×ˢ deck

lemma turf_open (k) : IsOpen (turf k) :=
  (isOpen_abroad _).prod
    (IsUltrametricDist.isOpen_closedBall _ (Real.exp_pos _).ne')

lemma fst_step (z : Pane) {r : ℝ} (hr : Real.exp (-p.B 998) ≤ r) :
    PositiveOrderJetBound paneStep Prod.fst z (closedBall 0 r) := by
  have h := (CJetOffset.id_closedBall z (Real.exp_pos (-p.B 998)).le).fst.mono hr
  simpa [um_box_eq] using h.toMap

section
variable [Separated p]

lemma snd_step {z : Pane} (hz : z.2 ∈ deck) :
    JetBound paneStep Prod.snd z (Real.exp (0.35 * p.S 146)) := by
  have h := (CJetOffset.id_closedBall z (Real.exp_pos (-p.B 998)).le).snd
  exact (h.mono (by trop)).toMap.cjet (mem_closedBall_zero_iff.mp hz)

variable [PacketTravel.Direct] [Reservation] [Secure]

/-- Send increments through the booking jointly in cabin address and local point. -/
lemma target_step (hl : l ≠ .toMain) (ht : t ∈ l.full)
    {e} (he : e ∈ GapExps)
    (hg : Reservation.tickets.Gauge l t (Real.exp e)) {z} (hz : z ∈ turf k) :
    PositiveOrderJetBound paneStep (here l k t) z (closedBall 0 (Real.exp (costRadius e))) := by
  have a := hg.positive k.side _ hz.1
  have h := (a.toOffset.add_const ((book l k).pos t z.1)).narrow_ball
    (Real.exp_pos (-p.B 998)) (by trop) le_rfl
  simp only [book, sub_add_cancel] at h
  have g := ((book_ok hl k).jet_arm ht hz.1).comp (fst_step z (by trop))
  have m := (h.comp (fst_step z le_rfl)).add (g.mulVec (snd_step hz.2)).toOffset
  have hp : CJetOffset paneStep (here l k t) z (Real.exp (costRadius e)) :=
    m.mono (by trop [lin% he.1])
  simpa [closedBall] using hp.toMap

lemma gauge (hl : l ≠ .toMain) (hk : k ≠ .sign) (ht : t ∈ l.full) (hs : Listening l k t) :
    ∃ e ∈ GapExps, Reservation.tickets.Gauge l t (Real.exp e) ∧ Space l k t e := by
  obtain ⟨d, hg⟩ := Secure.ok.gauge l hl t ht
  have h1 : Real.exp smallest ≤ d := by trop [hg.scale.1]
  have e := Real.exp_log ((Real.exp_pos _).trans_le h1)
  refine ⟨Real.log d, ?_, ?_, ?_⟩
  · exact ⟨Real.exp_le_exp.mp (h1.trans e.ge),
      Real.exp_le_one_iff.mp (e.trans_le hg.scale.2)⟩
  · rwa [e]
  · intro _ ha _ hb
    rw [e]
    exact hg.span (wings hk) ha hb (safe hk ht hs)

abbrev charge (M : ℝ) := ‖ratio‖ ^ 3 / ‖pitch‖ * M

variable [Width] [Roster] [Wet]

/-- This is where using the variable gauge rather than the worst gap pays. -/
lemma reading (hl : l ≠ .toMain) (hk : k ≠ .sign) (ht : t ∈ l.active) (hs : Listening l k t)
    {w b M} (hp : Plume l w b M) :
    RegularOn (read l k b t) (turf k) ∧
    ∀ z ∈ turf k, JetBound paneStep (read l k b t) z (charge M) := by
  have ha := Ico_subset_Icc_self ht
  obtain ⟨e, he, hg, h⟩ := gauge hl hk ha hs
  obtain ⟨hr, hj⟩ := hp.fee ht he
  have hm : MapsTo (here l k t) (turf k) (region l t e) := by
    intro z hz
    apply here_region hl ha he h hz.1
    exact le_trans (by simpa using hz.2 : ‖z.2‖ ≤ Real.exp (0.35 * p.S 146)) (by trop)
  have R := book_ok hl k
  constructor
  · have hf : RegularOn Prod.fst (turf k) := by fun_prop
    have mf : MapsTo Prod.fst (turf k) (abroad (wing k)) := fun _ hz => hz.1
    exact ((R.reg_inv ha).comp hf mf).mulVec (hr.comp
      (((R.reg_pos ha).comp hf mf).add
        (((R.reg_arm ha).comp hf mf).mulVec (by fun_prop))) hm)
  · intro z hz
    exact ((R.jet_inv ha hz.1).comp (fst_step z (by trop))).mulVec
      ((hj _ (hm hz)).comp (target_step hl ha he hg hz))

end

/-! ## History of readings -/

def onAir (l : Leg) (k : Crew) (t : Hyper ℝ) : Prop := t ∈ Leg.active l ∧ Listening l k t

open Classical in
lemma muting (l k) : ∃ M : MCad AsymptoticVector3 → MCad AsymptoticVector3, NearlyInternal M ∧
    ∀ x t, M x t = if onAir l k t then x t else 0 := by
  have h : NearlyInternal (fun x : MCad AsymptoticVector3 => MCad.segment
    (Hyper.std l.start) (Hyper.std l.stop) x) :=
    NearlyInternalOn.segment NearlyInternalOn.id (.const _) (.const _)
  by_cases e : k = .mic ∧ l ≠ .arrive
  · refine ⟨_, h.sub (NearlyInternalOn.segment h (.const openAt) (.const shutAt)), fun x t => ?_⟩
    by_cases ht : t ∈ Ico openAt shutAt <;>
      simp [onAir, Leg.active, Listening, e.1, e.2, ht, -mem_Ico]
  · refine ⟨_, h, fun x t => ?_⟩
    have : Listening l k t := fun a b => (e ⟨a, b⟩).elim
    simp [onAir, Leg.active, this]

abbrev Data := PodCad.Kit × AsymptoticVector3 × Col ParabolicEvolution.Sheet

def play (d : Data) :=
  d.1.1.2.2 *ᵥ peek d.2.2 (d.1.1.1 + d.1.1.2.1 *ᵥ d.2.1)

omit p in
lemma play_ni : NearlyInternal play := by
  have h : NearlyInternal (fun d : Data => (d.2.2, d.1.1.1 + d.1.1.2.1 *ᵥ d.2.1)) := by fun_prop
  exact NearlyInternalOn.mulVec (by fun_prop) (peek_ni.after h)

variable [PacketTravel.Direct] [Reservation] [Secure]

open Classical in
lemma replay (hl : l ≠ .toMain) (k) (b : WindPath) :
    ∃ F : Pane → MCad AsymptoticVector3, NearlyInternalOn F (turf k) ∧
      ∀ z ∈ turf k, ∀ t, F z t = if onAir l k t then read l k b t z else 0 := by
  obtain ⟨q, hq, e⟩ := PodCad.history (book_ok hl k)
  let f (z : Pane) : MCad Data := (q z.1).prod ((MCad.const z.2).prod b)
  have hf : NearlyInternalOn f (turf k) := by
    unfold f
    fun_prop (disch := first | exact mapsTo_univ .. | exact fun _ hz => hz.1)
  obtain ⟨M, hM, m⟩ := muting l k
  refine ⟨_, hM.after ((MCad.ni_post play_ni).after hf), ?_⟩
  intro z hz t
  rw [m]
  split
  · rename_i ht
    rw [MCad.post_apply play_ni]
    simp [f, e _ hz.1, ht.1]
    rfl
  · rfl

/-! ## Weaving the wet contribution -/

variable [Width] [Roster] [Wet] [Separated p]
variable [Census] [Roster.Sound] [DirectOk] [KernelTheory]
variable [PodLaw] [MemoryGeometry.Count] [Wet.Price] [Wet.SnapLaw]

theorem spray : Wet.Spray where
  rain := by
    classical
    intro l k hl hk r w T hT
    refine ⟨print_fine hl hk r w, ?_⟩
    rw [domain, wing_eq hl]
    obtain ⟨b, M, hp⟩ := plume hl w
    obtain ⟨F, hF, e⟩ := replay hl k b
    have file (t) :
        RegularOn (fun z => F z t) (turf k) ∧
        ∀ z ∈ turf k, JetBound paneStep (fun z => F z t) z (max (charge M) 0) := by
      let g z := if onAir l k t then read l k b t z else 0
      have eg : EqOn (fun z => F z t) g (turf k) := fun z hz => e z hz t
      obtain ⟨hr, hj⟩ : RegularOn g (turf k) ∧
          ∀ z ∈ turf k, JetBound paneStep g z (max (charge M) 0) := by
        by_cases ha : onAir l k t
        · simp only [g, ite_eq_left ha]
          obtain ⟨hr, hj⟩ := reading hl hk ha.1 ha.2 hp
          exact ⟨hr, fun z hz => (hj z hz).mono (le_max_left ..)⟩
        · simp only [g, ite_eq_right ha]
          exact ⟨by fun_prop, fun _ _ => JetBound.zero (le_max_right ..)⟩
      exact ⟨hr.congr eg, fun z hz => (hj z hz).congr (eg.eventuallyEq_of_mem
        ((turf_open k).mem_nhds hz))⟩
    refine ⟨F, ⟨hF, fun t => (file t).1, _, fun t => (file t).2⟩, ?_⟩
    intro j t hs u hu
    rw [e (CascadeTransport.site r j, u) ⟨abode hl r j, hu⟩, hp.cabin r j t hu]
    simp [onAir, hT t hs]

end StableCascade.CascadeTransport.Raw.Water

namespace StableCascade.CascadeTransport
open Analysis.AsymptoticField PacketTravel MemoryGeometry

theorem makeSpray [KernelTheory] :
    WStep (DirectOk Secure PodLaw Census Roster.Sound MemoryGeometry.Count Wet.Price Wet.SnapLaw)
      (: Wet.Spray) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  exact Raw.Water.spray

end StableCascade.CascadeTransport

end

end OAI.MathematicalPhysics.NavierStokes
