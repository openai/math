module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Bill
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Score.Lapse
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Offers
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Assay
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Score.Seams

/-!
# Pricing the bids

Vorticity renewal (Papers IV GV, V §14). First pay for year-internal bids,
including the special send prices:

* Ordinary price: quiet trip on given arc unless hot.
* Ink hot: signed test through region.
* Finishing hot: direct at deep price.
* Sends (across arcs): quiet trip; repeat inside free *along trips*.
* Special price arrivals also need sharp gains or tests.
* Late ages: one finishing arc, with larger unit fees.

Finally deploy, including seams: transfer into the next year's first stage;
issue a *new slot* using the send prices.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.PhysicalCascade.Score

open Analysis.AsymptoticField Set Calendar
open scoped FastVector

section Bids

variable {i a b c j s : ℕ} {x : R3} {v : ℝ} {k : Ink}

variable [Scale] [P : Params] {d : Plan}

/-! ### Accounting -/

abbrev fare (d : Plan) (i : ℕ) :=
  Real.exp (d.price (-4 * yFund i) (-0.03 * xFund i))

abbrev deepFare (d : Plan) (i : ℕ) :=
  Real.exp (d.price (-vpow 0.0042 i) (-vpow 0.00285 i))

section
variable [Separated P] [Funded i]

lemma deep_pay :
    toll i * deepPrice d i s + (4 * deepFare d i + stampFee i) ≤
      deepPrice d i (s + 1) := by
  have growth : 1 ≤ Real.exp (vpow 0.002 i) ^ s := one_le_pow₀ (Real.one_le_exp (scalePower_pos ..).le)
  unfold deepPrice
  rw [pow_succ]
  cases d <;> bank [growth]

lemma late_pay : latePrice i s + (high 962 i)⁻¹ ≤ latePrice i (s + 1) := by
  have growth : 1 ≤ cash 1150 i ^ s := one_le_pow₀ (by bank [])
  unfold latePrice
  rw [pow_succ]
  bank [growth]

lemma deep_cheaper (hs : s ≤ finalStage) : deepPrice d i s ≤ basePrice d i s :=
  ((deep_hi d i hs).trans (by cases d <;> bank [])).trans (base_lo d i s)

end

/-! ### Arc endpoints -/

variable [Calendar]

lemma at_restart : Stage i a (restart i a) (a + 8) := by
  unfold restart
  split
  · rename_i ha
    subst a
    exact .mark
  · exact .sequel (by assumption)

lemma restart_mature : Mature i a (restart i a) := by
  unfold Mature restart; split <;> omega

lemma finish_part : Chamber.main.Part i a (restart i a) c := by
  intro ha
  rw [restart, ite_eq_left ha]
  exact ((leave_lt i).trans (land_lt i)).le.trans (Nat.le_succ _)

lemma ink_part (last : c ≤ k.act.last i) : k.chamber.Part i 0 (k.act.first i) c := by
  rcases k with (_ | _) | _
  · exact ⟨rfl, last.trans (lt_trans (Nat.lt_succ_self _) (dona_lt i)).le⟩
  · exact ⟨rfl, last⟩
  · exact fun _ => (leave_lt i).le

lemma ink_on : k.chamber.Awake i 0 (k.act.first i) := by
  right
  rcases k with (_ | _) | _
  · exact le_rfl
  · exact Nat.le_succ_of_le (arr_lt i).le
  · exact le_rfl

lemma ink_end : k.act.last i ≤ assign i := by
  have := marker_order i
  rcases k with (_ | _) | _ <;> simp only [Ink.act, Act.last] <;> omega

lemma beam_part (last : c ≤ arr i) : Chamber.minus.Part i 0 0 c := by
  have := marker_order i
  exact ⟨rfl, by omega⟩

lemma FromEntry.finish (lt : restart i a < c) (hc : c ≤ K i) : FromEntry i a (restart i a) c := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨.duet .post, rfl, rfl, lt, hc⟩
  · exact ⟨.stay, Nat.pos_of_ne_zero ha, ite_eq_right ha, lt, hc⟩

lemma FromEntry.ink (lt : k.act.first i < c) (last : c ≤ k.act.last i) :
    FromEntry i 0 (k.act.first i) c :=
  ⟨k.act, k.year, rfl, lt, last⟩

/-! ### Arrival conditions -/

variable [Almanac]

lemma cool (r : Chamber) (last : c ≤ r.start i) : r.Cool i 0 c x := by
  intro hon
  omega

variable [sep : Separated P]
variable [Stamped i]

omit sep in
lemma send_d (hx : x ∈ send i) :
    D i (time i 0 (K i)) x < 0.001 := by
  have pocket : time i 0 (K i) ∈ pockets i :=
    ⟨(time_issue i).ge, (time_season ..).2⟩
  by_contra! hd
  have low := Stamped.separate pocket hd
  rw [time_issue] at low
  exact low.not_ge (le_trans (by norm_num : (0.001 : ℝ) ≤ 0.03) hx)

lemma send_quiet (hx : x ∈ send i) :
    Quiet i 0 (leave i + 1) (K i) .main x :=
  ⟨fun _ => le_rfl,
    bay_mono (by norm_num) (send_bay hx), fun _ => (send_d hx).le.trans (by norm_num)⟩

omit [Stamped i] in
lemma width_secant (hx : x ∈ bay i a c (width d s)) :
    d = .secant → x ∈ bay i a c 0.14 := by
  rintro rfl
  exact bay_mono erode_lo hx

namespace Play

variable [Propellant] {r : Chamber}

omit sep [Stamped i] in
lemma single (arc : FromEntry i a b c) : Free i a b c x := by
  rintro rfl j hj np
  obtain ⟨r, year, rfl, _, last⟩ := arc
  exact (np (Act.wet year ⟨hj.1, hj.2.trans_le last⟩)).elim

variable [Funded i] [Markers] [Cinema] [Snapshots i]
variable [Sound i] [Weather i]
variable {p : GeoBudget} {f : Film} {u y : ℕ → Flow}

/-! ### Quiet -/

section
variable (h : Play d i p a f c u y)
include h

/-- Direct propagation. In the secant test keep a wider margin
(for persistent sources); charge these by quiet gains on all
suffixes. -/
lemma quiet (ha : a ≤ active) (le : b ≤ c) (q : Quiet i a b c r x)
    (wide : d = .secant → x ∈ bay i a c 0.14)
    (free : Free i a b c x) (hv : 0 ≤ v)
    (price : ∀ ⦃g : Route⦄, g.Trip i a b c x → ‖g.m b‖ * ‖y b (g.y b)‖ ≤ v) :
    ‖y c x‖ ≤ v + buffer d i := by
  refine (charge (h.redeem ha (B := fare d i) le q.watch free (Real.exp_pos _).le ?_)).trans
    (add_le_add (h.local_price ha le hv price) (by cases d <;> bank []))
  rintro rfl j hj w source
  refine h.local_price ha hj.2 (Real.exp_pos _).le (fun g t => ?_)
  have q' := q.tail (Nat.le_succ_of_le hj.1)
  have bay : g.y (j + 1) ∈ bay i a (j + 1) 0.12 :=
    (q'.report t).bay.pull (by separate) (t.target.symm ▸ wide rfl)
  have fee := source.base ha _ ((bay_near time_step_near self_near).pull (by separate) bay)
  exact (mul_le_mul (q'.gain t) fee (norm_nonneg _) (Real.exp_pos _).le).trans (by bank [])

lemma quiet_base (arc : FromEntry i a b c) (st : Stage i a b s)
    (ha : a ≤ active) (hx : x ∈ bay i a c (width d (s + 1)))
    (r : Chamber) (part : r.Part i a b c) (cool : r.Cool i a c x) :
    ‖y c x‖ ≤ basePrice d i (s + 1) := by
  have q : Quiet i a b c r x := ⟨part, width_bay hx, cool⟩
  refine (h.quiet ha (Requests.act arc).lt.le q (width_secant hx) (single arc)
    (mul_nonneg (Real.exp_pos _).le base_nonneg) ?_).trans base_pay
  intro g t
  have old := (q.report t).bay.pull erode_step (t.target.symm ▸ hx)
  exact mul_le_mul (q.gain t) (h.prior (.act arc) _ (.usual st (.base ha old)))
    (norm_nonneg _) (Real.exp_pos _).le

/-! ### Finishing arc -/

/-- Hot trips through the finishing arc start deep. -/
lemma finish_hot (lt : restart i a < c) (ha : a ≤ active)
    (deep : depth d (a + 9) ≤ D i (time i a c) x) :
    ‖y c x‖ ≤ deepPrice d i (a + 9) := by
  have hot : Hot i a (restart i a) c .main x (depth d (a + 9)) :=
    ⟨finish_part, restart_mature.after_land, depth_lo d,
      depth_hi d ((Stage.finish lt).bound h.roll.age), deep⟩
  have arc := FromEntry.finish lt h.knot
  refine (charge (h.redeem ha (B := deepFare d i) lt.le hot.watch (single arc)
    (Real.exp_pos _).le ?_)).trans ((add_le_add ?_ le_rfl).trans deep_pay)
  · rintro rfl j hj w source
    refine (h.rough ha hot.watch ⟨Nat.le_succ_of_le hj.1, hj.2⟩
      (B := chilly 0.0029 i) (Real.exp_pos _).le ?_).trans (by bank [])
    intro g t
    have mature : Mature i a j :=
      restart_mature.imp_right (fun h => h.trans_le hj.1)
    exact source.deep ha mature _ (le_trans
      (le_sub_iff_add_le.mpr (le_trans (by norm_num) erode_lo)) (hot.before hj.1 t))
  · refine h.rough ha hot.watch ⟨le_rfl, lt.le⟩
      ((Real.exp_pos _).le.trans (deep_lo _ _ _)) (fun g t => ?_)
    have hit := (le_sub_iff_add_le.mpr erode_step).trans (hot.level t)
    exact h.prior (.act arc) _ (.usual at_restart (.deep ha restart_mature hit))

lemma finish_base (lt : restart i a < c) (ha : a ≤ active)
    (hx : x ∈ bay i a c (width d (a + 9))) :
    ‖y c x‖ ≤ basePrice d i (a + 9) := by
  have hs := (Stage.finish lt).bound h.roll.age
  rcases le_total (D i (time i a c) x) (depth d (a + 9)) with low | high
  · exact h.quiet_base (.finish lt h.knot) at_restart ha hx .main finish_part
      (fun _ => (low.trans (depth_hi d hs)).trans (by norm_num))
  · exact (h.finish_hot lt ha high).trans (deep_cheaper hs)

omit [Sound i] [Weather i] [Propellant] in
lemma finish_late (lt : restart i a < c) (ha : active < a)
    (hx : x ∈ bay i a c (width d (a + 9))) :
    ‖y c x‖ ≤ latePrice i (a + 9) := by
  have arc := FromEntry.finish lt h.knot
  have pad := bay_near (i := i) (time_near lt.le (span_late ha)) (self_near (x := x))
  have before := h.prior (.act arc) x (.usual at_restart (.late ha (pad.pull erode_step hx)))
  exact (charge (h.late lt.le ha (width_bay hx))).trans
    ((add_le_add before le_rfl).trans late_pay)

end

/-! ### Ink -/

section
variable (h : Play d i p 0 f c u y)
include h

/-- Hot ink: charge a ticket to output of the passive test.
It agrees on entry footprints and has step accuracy at all
the read locations. -/
lemma signed (le : b ≤ c) (last : c ≤ k.act.last i)
    (hot : Hot i 0 b c k.chamber x 0.65)
    {T w B} (test : k.Test i p f b w B T) :
    ‖h.ticket x b w - T c x‖ ≤ stampFee i / 2 := by
  have eq : h.ticket x b w = h.ticket x b (T b) := by
    rw [← sub_eq_zero, ← map_sub, ← norm_le_zero_iff]
    refine h.local_price (Nat.zero_le _) le le_rfl (fun _ t => ?_)
    rw [Pi.sub_apply, test.contact (le_trans (by norm_num) (hot.lower t)),
      sub_self, norm_zero, mul_zero]
  rw [eq]
  rw [norm_sub_rev]
  refine (h.carry (Nat.zero_le _) le hot.watch le_rfl ?_ ?_).trans (by rw [mul_zero, zero_add])
  · exact fun _ hj => test.stock ⟨hj.1, hj.2.le.trans last⟩
  · intro j hj
    refine ⟨0, by simp, fun _ t hx => ?_⟩
    rw [Pi.zero_apply, smul_zero, sub_zero]
    exact (test.step ⟨hj.1, hj.2.trans_le last⟩ (h.observe hj.2) hx
      (le_trans (by norm_num) (hot.before hj.1 t))).trans (mul_le_mul_of_nonneg_left
        (by rw [dustFee, ite_eq_left (Nat.zero_le _)]; bank []) (h.dt hj.2).1)

variable [Profile i] [PaidUp i]

/-- A source injected during hot ink. With some run time
remaining we can still use a passive test to charge its ticket.
Otherwise even the crude gain on the short suffix suffices. -/
lemma ink_source (sec : d = .secant)
    (hot : Hot i 0 (k.act.first i) c k.chamber x 0.65)
    (last : c ≤ k.act.last i)
    (hj : j ∈ Ico (k.act.first i) c) {w} (source : Source d i 0 j w) :
    ‖h.ticket x (j + 1) w‖ ≤ fare d i := by
  subst d
  have hs := Nat.le_succ_of_le hj.1
  rcases le_total (vpow 1 i)⁻¹ (span i 0 (j + 1) (k.act.last i)) with long | short
  · have cap : inkGain i * Real.exp (-0.1 * xFund i) ≤ 1 := by bank []
    obtain ⟨T, test⟩ := Ink.fill (c := k) h.cost h.roll source.ready (Real.exp_pos _).le cap
      (fun _ hv => source.base (Nat.zero_le _) _ (bay_mono (by norm_num) hv))
      ⟨hs, Nat.le_trans hj.2 last⟩ (.inr long)
    exact (charge (h.signed hj.2 last (hot.tail hs) test)).trans
      ((add_le_add (test.sup ⟨hj.2, last⟩ x) le_rfl).trans (by bank []))
  · refine h.local_price (Nat.zero_le _) hj.2 (Real.exp_pos _).le (fun g t => ?_)
    have gain := hot.watch.short hs t
      (le_trans (sub_le_sub (time_mono _ _ last) le_rfl) short)
    have bay := hot.part.level_bay (hot.on.later hj.1)
      (le_trans (by norm_num) (hot.before hj.1 t))
    exact (mul_le_mul gain (source.base (Nat.zero_le _) _ (bay_mono (by norm_num) bay))
      (norm_nonneg _) (Real.exp_pos _).le).trans (by bank [])

abbrev Full (_ : Play d i p 0 f c u y) (k : Ink) :=
  k.Test i p f (k.act.first i) (y (k.act.first i)) (basePrice d i k.stage)

/-- Split through hot ink. Incoming-data term uses the signed passive
test. Small error, including all costs of changing parameters in secant play. -/
lemma split (lt : k.act.first i < c) (last : c ≤ k.act.last i) :
    ∃ T, h.Full k T ∧ ∀ x, 0.65 ≤ k.chamber.level i 0 c x →
      ‖y c x - T c x‖ ≤ buffer d i := by
  have st := ink_stage k i
  have cap : inkGain i * basePrice d i k.stage ≤ 1 :=
    (mul_le_mul_of_nonneg_left (base_hi d i (st.bound h.roll.age)) (Real.exp_pos _).le).trans
      (by cases d <;> bank [])
  have arc := FromEntry.ink lt last
  obtain ⟨T, test⟩ := Ink.fill (c := k) h.cost h.roll (h.ready lt) base_nonneg cap
    (fun _ => (h.prior (.act arc) _).base h.roll.age (Nat.zero_le _) st)
    ⟨le_rfl, lt.le.trans last⟩ (.inl rfl)
  refine ⟨T, test, fun x hit => ?_⟩
  have hot : Hot i 0 (k.act.first i) c k.chamber x 0.65 :=
    ⟨ink_part last, ink_on, le_rfl, by norm_num, hit⟩
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans
    ((add_le_add (h.redeem (Nat.zero_le _) lt.le hot.watch (single arc) (Real.exp_pos _).le
      (fun sec _ hj _ => h.ink_source sec hot last hj))
      (h.signed lt.le last hot test)).trans (by cases d <;> bank []))

/-- At high seal in an ink arc, any price we can pay from
passive output at this point. -/
lemma ink_hot (lt : k.act.first i < c) (last : c ≤ k.act.last i)
    (hit : 0.65 ≤ k.chamber.level i 0 c x)
    (output : ∀ T, h.Full k T → ‖T c x‖ + buffer d i ≤ v) :
    ‖y c x‖ ≤ v := by
  obtain ⟨T, test, error⟩ := h.split lt last
  exact (charge (error _ hit)).trans (output T test)

lemma ink_base (lt : k.act.first i < c) (last : c ≤ k.act.last i)
    (hx : x ∈ bay i 0 c (width d (k.stage + 1))) :
    ‖y c x‖ ≤ basePrice d i (k.stage + 1) := by
  rcases le_total (k.chamber.level i 0 c x) 0.65 with low | high
  · exact h.quiet_base (.ink lt last) (ink_stage k i) (Nat.zero_le _) hx
      k.chamber (ink_part last) (fun _ => low.trans (by norm_num))
  · exact h.ink_hot lt last high fun _ test =>
      (add_le_add (test.sup ⟨lt.le, last⟩ x) le_rfl).trans base_pay

end

/-! ### Earlier arcs -/

lemma beam (h : Play d i p 0 f c u y) (lt : 0 < c) (last : c ≤ arr i)
    (hx : x ∈ bay i 0 c (width d 1)) : ‖y c x‖ ≤ basePrice d i 1 :=
  h.quiet_base ⟨.dock, rfl, rfl, lt, last⟩ .birth (Nat.zero_le _) hx
    .minus (beam_part last) (cool _ last)

lemma sail (h : Play d i p 0 f c u y) (lt : leave i + 1 < c) (last : c ≤ land i)
    (hx : x ∈ bay i 0 c (width d 6)) : ‖y c x‖ ≤ basePrice d i 6 :=
  h.quiet_base ⟨.sail, rfl, rfl, lt, last⟩ .cut (Nat.zero_le _) hx
    .main (fun _ => le_rfl) (cool _ last)

/-! ### Send bids -/

omit [Markers] [Cinema] [Snapshots i] [Weather i] in
/-- Sending at year end, over multiple arcs. The sole repeat
(main assignment) can charge low along these trips, thanks to the
quiet-arrival estimate from assignment to the end. -/
lemma send_free (hx : x ∈ send i) : Free i 0 (leave i + 1) (K i) x := by
  intro _ j hj np g t
  have : j = assign i := by
    have := marker_order i
    rw [positive_iff] at np
    rw [mem_Ico] at hj
    omega
  subst j
  obtain rfl := t.target
  have q := (send_quiet hx).tail (Nat.le_succ_of_le hj.1)
  have level := (abs_le.mp ((q.report t).level q.part restart_mature.after_land)).2
  rw [Chamber.level, Chamber.level, Chamber.stamp, time_assign_succ] at level
  have low : D i 0.18 (g.y (assign i + 1)) < 0.5 := by
    linarith only [send_d hx, level, Eyelet.pad_le]
  exact ⟨rfl, low⟩

section
variable (h : Play d i p 0 f (K i) u y)
include h

lemma send_base (hx : x ∈ send i) : ‖y (K i) x‖ ≤ sendPrice d i := by
  have q := send_quiet hx
  refine (h.quiet (Nat.zero_le _) (v := inkGain i * cleanPrice d i 5)
    Requests.send.lt.le q (fun _ => bay_mono (by norm_num) (send_bay hx))
    (send_free hx) (by bank []) ?_).trans (by cases d <;> bank [])
  intro g t
  obtain rfl := t.target
  have start := (q.report t).send rfl rfl rfl hx
  exact mul_le_mul (q.gain t) (h.prior .send _ (.special (.cutC start)))
    (norm_nonneg _) (Real.exp_pos _).le

/-- The special send bid needed for protection. Here the trip gain
has a strong saving to prepare for the new slot. -/
lemma send_packet (hx : x ∈ packet i) : ‖y (K i) x‖ ≤ packetPrice d i := by
  have q := send_quiet hx.1
  refine (h.quiet (Nat.zero_le _) (v := ratio i ^ 2 / rc i * protectedPrice d i 5)
    Requests.send.lt.le q (fun _ => bay_mono (by norm_num) (send_bay hx.1))
    (send_free hx.1) (by bank []) ?_).trans (by cases d <;> bank [])
  intro g t
  obtain rfl := t.target
  obtain ⟨start, gain⟩ := (q.report t).packet rfl rfl rfl hx
  exact mul_le_mul (gain t.one) (h.prior .send _ (.special (.cutP start)))
    (norm_nonneg _) (by bank [])

end

/-! ### Special prices -/

variable [Reserves i]

/-- Protected bid at arrival. Ending with the knot that opens the
minus chamber, the trip is quiet even at high seal points. -/
lemma arrival (h : Play d i p 0 f (arr i) u y)
    (hx : x ∈ clean i 0.48) : ‖y (arr i) x‖ ≤ protectedPrice d i 1 := by
  have bay := bay_of_s (j := arr i) (le_trans (by norm_num) (clean_high le_rfl hx))
  have q : Quiet i 0 0 (arr i) .minus x :=
    ⟨beam_part le_rfl, bay_mono (by norm_num) bay, cool _ le_rfl⟩
  have arc : FromEntry i 0 0 (arr i) := ⟨.dock, rfl, rfl, arr_pos i, le_rfl⟩
  refine (h.quiet (Nat.zero_le _) (v := rcpow 0.01 i * reserveFund d i)
    (arr_pos i).le q (fun _ => bay_mono (by norm_num) bay)
    (single arc) (by bank []) ?_).trans (by cases d <;> bank [])
  intro g t
  obtain rfl := t.target
  obtain ⟨start, gain⟩ := (q.report t).arr rfl rfl rfl hx
  exact mul_le_mul (gain t.one) (h.prior (.act arc) _ (.launch start)) (norm_nonneg _) (by bank [])

section
omit [Propellant] [Stamped i] [Snapshots i] [Sound i] [Weather i]
variable {T : ℕ → Flow}

omit sep [Funded i] [Reserves i] in
/-- Feed special bids at ink entry directly into the reserves guards. -/
lemma entry {k : Take} (h : Play d i p 0 f ((Ink.minus k).act.last i) u y)
    (test : h.Full (.minus k) T) (high : 0.65 ≤ S i 0 x)
    (spec : Special d i x ((Ink.minus k).act.first i) v) :
    ‖T ((Ink.minus k).act.first i) x‖ ≤ v := by
  rw [test.contact (le_trans (by norm_num) high)]
  exact h.prior (.act (.ink ((Ink.minus k).act.order i) le_rfl)) _ (.special spec)

lemma pre (h : Play d i p 0 f (dona i) u y) (test : h.Full (.minus .pre) T) :
    (∀ x ∈ clean i 0.19 \ eclipse i, ‖T (dona i) x‖ + buffer d i ≤ cleanPrice d i 2) ∧
    (∀ x ∈ protectedBall i 0.010, ‖T (dona i) x‖ + buffer d i ≤ protectedPrice d i 2) := by
  have g := test.guards rfl (protectedPrice d i 1) (by cases d <;> constructor <;> bank [])
    fun _ hx => h.entry test (clean_high le_rfl hx) (.arr hx)
  constructor
  · intro x hx
    exact (add_le_add (g.1 x hx) le_rfl).trans (by rw [Well.gain, xpow_eq]; cases d <;> bank [])
  · intro x hx
    exact (add_le_add (g.2 x hx) le_rfl).trans (by cases d <;> bank [])

lemma post (h : Play d i p 0 f (leave i) u y) (test : h.Full (.minus .post) T) :
    (∀ x ∈ clean i 0.141, ‖T (leave i) x‖ + buffer d i ≤ cleanPrice d i 4) ∧
    (∀ x ∈ protectedBall i 0.004, ‖T (leave i) x‖ + buffer d i ≤ protectedPrice d i 4) := by
  constructor
  · intro x hx
    have g := (test.guards rfl (cleanPrice d i 3) (by cases d <;> constructor <;> bank [])).1
      (fun _ hy => h.entry test (clean_high (by norm_num) hy) (.markC hy)) x hx
    exact (add_le_add g le_rfl).trans (by rw [Well.gain, xpow_eq]; cases d <;> bank [])
  · intro x hx
    have g := (test.guards rfl (protectedPrice d i 3) (by cases d <;> constructor <;> bank [])).2
      (fun _ hy => h.entry test (protected_high (by norm_num) hy) (.markP hy)) x hx
    exact (add_le_add g le_rfl).trans (by cases d <;> bank [])

end

/-! ### All bids -/

variable [Laid i] [Profile i] [PaidUp i]

lemma special (h : Play d i p 0 f c u y) (spec : Special d i x c v) :
    ‖y c x‖ ≤ v := by
  cases spec with
  | arr hx => exact h.arrival hx
  | donaP hx =>
      exact h.ink_hot ((Ink.minus .pre).act.order i) le_rfl (protected_high le_rfl hx)
        fun _ test => (h.pre test).2 x hx
  | donaC hx =>
      exact h.ink_hot ((Ink.minus .pre).act.order i) le_rfl (clean_high (by norm_num) hx.1)
        fun _ test => (h.pre test).1 x hx
  | leaveP hx =>
      exact h.ink_hot ((Ink.minus .post).act.order i) le_rfl (protected_high (by norm_num) hx)
        fun _ test => (h.post test).2 x hx
  | leaveC hx =>
      exact h.ink_hot ((Ink.minus .post).act.order i) le_rfl (clean_high (by norm_num) hx)
        fun _ test => (h.post test).1 x hx
  | markP hx => exact h.markP hx
  | markC hx => exact h.markC hx
  | cutP hx => exact h.cutP hx
  | cutC hx => exact h.cutC hx
  | send hx => exact h.send_base hx
  | packet hx => exact h.send_packet hx

lemma usual (h : Play d i p a f c u y) (start : 0 < c)
    (st : Stage i a c s) (tariff : Tariff d i a c s x v) : ‖y c x‖ ≤ v := by
  cases tariff with
  | base ha hx =>
      cases st with
      | birth | sequel => omega
      | beam lt last => exact h.beam lt last hx
      | ink k lt last => exact h.ink_base lt last hx
      | donate => exact h.punch (not_positive_dona i) (at_stop (.minus .pre) i) hx
      | cut => exact h.punch (not_positive_leave i) (at_stop (.minus .post) i) hx
      | sail lt last => exact h.sail lt last hx
      | mark => exact h.punch (not_positive_assign i) (at_stop .main i) hx
      | finish lt => exact h.finish_base lt ha hx
  | deep ha mature hx =>
      have := marker_order i
      unfold Mature at mature
      cases st with
      | ink k => have := ink_end (k := k) (i := i); omega
      | mark => exact h.deep_mark hx
      | finish lt => exact h.finish_hot lt ha hx
      | _ => omega
  | late ha hx =>
      cases st with
      | finish lt => exact h.finish_late lt ha hx
      | _ => omega

lemma pays (h : Play d i p a f c u y) (hc : 0 < c) :
    hits d i a c x (y c x) := by
  intro v bid
  cases bid with
  | usual st tar => exact h.usual hc st tar
  | launch => omega
  | special spec => exact h.special spec

end Play
end Bids

public theorem patrolStep : WStep
    (HarmonicTransfer.FarApart Classic Moored Outfitted Recorded Profiled Invoiced Forecast WindSound)
    (Redemption : Patrolled) := by
  filter_upwards
  intros
  suffices h : Ev i, Redeemable i ∧ Guarded i from
    ⟨⟨h.mono fun _ hi => hi.1⟩, ⟨h.mono fun _ hi => hi.2⟩⟩
  filter_upwards [eventually_funded, Classic.good, Moored.good, Outfitted.good,
    Recorded.good, Profiled.good, Invoiced.good, Forecast.good, WindSound.good] with i
  intros
  refine ⟨⟨fun h hc _ => h.pays hc⟩, survives, issues, ?_⟩
  intro p cost a f roll j hj u obs vort x
  exact (Prober.Reading.play cost roll hj.2 u obs vort).pays hj.1

end StableCascade.PhysicalCascade.Score

end

end OAI.MathematicalPhysics.NavierStokes
