module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderFan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Mix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Payday
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Decoder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Now
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Tray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Next

/-!
# Warden calculations within a step

We arrange to use one decoder (with calendar parameters) for the two
ends of the step. A step has enough room, compared with the annular
quiet width and also at the large-radius end; and there is strict
room to test through drift egress. Here we supply this budget and
combine with the decoder and the checkpoint techniques. We keep these
calculations separate from assembly providers which will plug in e.g.
the particular far mask data.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open ZoomCalc

open scoped Matrix.Norms.Elementwise
open Ultra Stage Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

/-! ## Preparation for both ends of a step -/

def decoder (p : Input) : Decoder := ⟨p.almanac, p.hall, p.venue⟩

structure Basis [Zoom] [Desk] [Desk.Compact] [Scenario] : Prop extends
    Foundation y hall venue (repair point.hall.ann point.venue) where
  layers : Layers (stipend y) hall (y).time (fun _ => Scenario.venue)
  models_venue : Models Scenario.venue point.venue
  tame : TameZ point.venue (Set.univ : Set K4)
  level : Models hall.level point.hall.level
  mz : Reads hall.mz point.hall.mz
  mz_pos : 0 < hall.mz

class Booking : Prop where
  basis [Zoom] [Desk] [Desk.Compact] [Scenario] : Basis

export Booking (basis)

variable [Zoom] [Desk] [Desk.Compact] [Scenario]
local notation "Q" => repairK hall.ann venue
local notation "r" => (5 - (Almanac.X (Slip.toAlmanac y))⁻¹)

open Calendar (normal timing today)

section

omit [Aperture] [Vista]

theorem y_price : ExactPrice (-(y).x) (y).X :=
  ExactPrice.mon _

theorem y_large : 10 ≤ (y).X := by
  rw [(normal 0).X]
  zprice +sign [(y).pos]

theorem y_pos : 0 < (y).X := mon_pos _

theorem z_pos : 0 < (z).X := mon_pos _

theorem y_inv_pos : 0 < (y).X⁻¹ := inv_pos.mpr y_pos

theorem radius_four : 4 ≤ r := by
  have : (y).X⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ((by norm_num : (1 : K) ≤ 10).trans y_large)
  linarith

theorem radius_six : r ≤ 6 := by linarith only [y_inv_pos]

theorem next_small : (z).X⁻¹ < (y).X⁻¹ / 2 := by
  rw [(normal 0).X, (normal 1).X]
  ezprice +sign []

theorem radius_next : r ≤ 5 - 2 * (z).X⁻¹ := by linarith only [next_small]

theorem old_large : 10 ≤ (y).oldX := by
  rw [(normal 0).oldX]
  ezprice +sign []

theorem old_le : (y).oldX ≤ (y).X := by
  rw [(normal 0).oldX, (normal 0).X]
  ezprice +sign []

theorem next_le : (y).X ≤ (z).X := by
  rw [(normal 0).X, (normal 1).X]
  ezprice +sign []

theorem next_age : (z).age ≠ 0 := by
  have a : (z).age.val = min ((y).age.val + 1) 31 := today.age_next
  intro e
  rw [e] at a
  change 0 = _ at a
  omega

variable [Forecast.Ready]

theorem y_slow (hy : (y).age ≠ 0) : (y).time.slow = 0 :=
  (timing today).slow_zero (fun h => hy h.2)

theorem z_slow : (z).time.slow = 0 :=
  (timing (i := 1) today.next).slow_zero (fun h => next_age h.2)

private theorem trial {i Y} (hi : Calendar.Run i)
    (h : (Calendar.slip i).toAlmanac.Link Y) : Trial (Calendar.slip i) Y where
  pos := (timing hi).inherited_pos
  freq := h.time.inherited
  scale := h.X
  page := h.page
  Xpos := mon_pos _
  price := ExactPrice.mon _

theorem ingress : Trial y point.almanac := trial today link_here

theorem egress : Trial z point.next.almanac := trial today.next (link 1)

end

omit [Bell] [AlmanacTables] in
theorem mz_one (hl : hall.lane = .main) : hall.mz = 1 := ite_eq_left hl

omit [Bell] [AlmanacTables] in
theorem read_err : Reads hall.err (allowance point.hall) :=
  Calendar.scale_read.pow _

omit [Bell] [AlmanacTables] in
theorem err_pos : 0 < hall.err := BaseYear.err_pos rfl

theorem margin [Forecast.Ready] : 100 * (y).X⁻¹ < hall.err := BaseYear.margin rfl rfl

variable [Booking]

theorem quiet {w} (l : (y).x ≤ w) :
    Gross w hall (y).time venue r (fun _ => Q) :=
  basis.paid.weaken (basis.stipend_le.trans l) radius_four

theorem venue_layers {w} (l : (y).x ≤ w) :
    Layers w hall (y).time (fun _ => venue) :=
  basis.layers.weaken (basis.stipend_le.trans l)

private theorem annual_eye {d X} (hd : 0 < d) (hX : Price (-d) X) (le : (y).oldX ≤ X) :
    Eye hall (stipend y) d X where
  regular := basis.regular
  large := old_large.trans le
  nonneg := hd.le
  cost := hX
  gap :=
    have p : 0 < (y).oldX := mon_pos _
    (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos p _) (pow_le_pow_left₀ p.le le _)) (by norm_num)).trans
      basis.gap

theorem old_eye : Eye hall (stipend y) (y).x (y).oldX :=
  annual_eye (y).pos ((show Price (-(y).old) (y).oldX from Price.mon _).mono (by eprice [])) le_rfl

theorem y_eye : Eye hall (stipend y) (y).x (y).X :=
  annual_eye (y).pos y_price.price old_le

theorem z_eye : Eye hall (stipend y) (z).x (z).X :=
  annual_eye (z).pos (Price.mon _) (old_le.trans next_le)

theorem pay [DriftTheory] [LowTheory] {w b g}
    (hg : Gross w hall b venue r g)
    (d : Drift venue g hall.err) : Paid w hall b venue r g :=
  hg.achieves radius_six d basis.err_tiny basis.wholesome

private theorem decoder_link {a : Slip} {Y : Hy (Almanac ℝ)}
    (t : Trial a Y) (s : a.time.slow = 0) (o : Reads a.oldX Y.oldX) (p : 0 < a.oldX) :
    Decoder.Link a hall venue ⟨Y, point.hall, point.venue⟩ where
  inner :=
    { scale := t.scale
      freq := t.freq
      order := basis.mz
      Xpos := t.Xpos
      fpos := t.pos
      mpos := basis.mz_pos
      xpos := a.pos
      price := t.price
      natural := .of_forall (by
        intro u
        change ∃ n : ℕ, point.hall.mz = n
        unfold Site.hall Silo.arena
        dsimp only
        split
        · exact ⟨1, Nat.cast_one.symm⟩
        · exact ⟨_, rfl⟩) }
  old := o
  old_pos := p
  slow := s
  main := mz_one
  lane := .of_forall rfl
  level := basis.level
  venue := basis.models_venue
  quiet := basis.models

theorem decode_in [Forecast.Ready] (hy : (y).age ≠ 0) :
    Decoder.Link y hall venue (decoder point) :=
  decoder_link ingress (y_slow hy) link_here.oldX (mon_pos _)

theorem decode_out [Forecast.Ready] :
    Decoder.Link z hall venue (decoder point.next) :=
  decoder_link egress z_slow (link 1).oldX (mon_pos _)

/-! ## Buying the yearly increment

All the drift advances within a step can use a single estimate,
working from either the quiet repair or the tray, to leave a
strict margin for the outgoing checkpoint.
-/

local notation "priceStep" => ((Slip.x z) * ((Menu.v (Almanac.page (Slip.toAlmanac z)) 225 : ℕ) : ℝ))
local notation "wide" => ((Slip.x z) * c 75)

abbrev slack := hall.err / 4 - (y).X⁻¹

abbrev saved := hall.err / 4 - (y).X⁻¹ / 2

omit [Booking] in
theorem slack_le : slack ≤ hall.err := by
  unfold slack
  linarith only [err_pos, y_inv_pos]

omit [Booking] in
theorem saved_le : saved ≤ hall.err := by
  unfold saved
  linarith only [err_pos, y_inv_pos]

theorem advance [ArcTheory] {w w' ε} {g f : K → Cloth K}
    (d : Drift venue g ε)
    (hg : UniformZ w (Function.uncurry g))
    (hf : UniformZ w' (Function.uncurry f))
    (l : w ≤ wide) (l' : w' ≤ wide)
    (p : ∀ v x, Price priceStep (f v x - g v x)) :
    Drift venue f (ε + (y).X⁻¹ / 2) :=
  increment d (hg.mono' l) (hf.mono' l') basis.venue (by eprice []) p
    (div_nonneg y_inv_pos.le (by norm_num)) (q := (y).x) (by zprice [y_price]) (by eprice [])

theorem advance_save [ArcTheory] {w w'} {g f : K → Cloth K}
    (d : Drift venue g slack)
    (hg : UniformZ w (Function.uncurry g))
    (hf : UniformZ w' (Function.uncurry f))
    (l : w ≤ wide) (l' : w' ≤ wide)
    (p : ∀ v x, Price priceStep (f v x - g v x)) :
    Drift venue f saved :=
  drift_mono (advance d hg hf l l' p) (by unfold saved slack; linarith)

theorem advance_initial [ArcTheory] [Forecast.Ready] {w} {f : K → Cloth K}
    (hf : UniformZ w (Function.uncurry f)) (l : w ≤ wide)
    (p : ∀ v x, Price priceStep (f v x - Q x)) :
    Drift venue f slack :=
  drift_mono (advance basis.drift basis.paid.width hf
    (basis.stipend_le.trans (by eprice [])) l p)
    (by unfold slack; linarith only [margin, err_pos])

/-! ## The checkpoint tests -/

abbrev Passed (N B : Hy (Cloth ℝ)) :=
  Ev (Stencil point.almanac point.hall point.venue N B)

omit [Booking] in
theorem passed [Cast] [Hand] [Archive] [Home] [test.Read] (hy : (y).age ≠ 0) :
    Passed (Archive.nominal point Hand.old) (Home.bed point Hand.old) :=
  (today.first.and Hand.checkpoint).mono (by
    rintro _ ⟨e, h⟩
    rw [Mark.shift_zero] at e
    exact test.Read.get _ _ _ (h (mt e.mp hy)))

section
variable [Forecast.Ready] (hy : (y).age ≠ 0)

include hy

omit [Booking] in
lemma repeats {w g} (h : Layers w hall (y).time g) (v) :
    Orbit.RepeatsK (y).time.inherited (g v) :=
  (layers_thread (y_slow hy) h v).time

variable [AxK.Theory]

lemma certified [TransferTheory] {w g ε} {G : Hy (Cloth ℝ)} {a : Hy ℝ}
    (hg : Gross w hall (y).time venue r (fun _ => g))
    (m : Mounted g G point.almanac.time.inherited)
    (e : Reads ε a) (p : 0 ≤ ε)
    (t : Ev (TinyDrift point.almanac point.venue G a)) :
    Drift venue (fun _ => g) ε :=
  ingress.toPane.drift basis.models_venue basis.tame m e t p
    (repeats hy hg.layers 0) (repeats hy basis.layers 0)
    (fun x le => hg.fake 0 x (radius_six.trans le))

variable {N B : Hy (Cloth ℝ)} (t : Passed N B)

include t

lemma Passed.nom [TransferTheory] {w g}
    (hg : Gross w hall (y).time venue r (fun _ => g))
    (m : Mounted g N point.almanac.time.inherited) :
    Drift venue (fun _ => g) hall.err :=
  drift_mono
    (certified hy hg m (read_err.div (Reads.ofNat 2) (by norm_num))
      (by linarith only [err_pos]) (t.mono (fun s => s.driftNom)))
    (by linarith only [err_pos])

variable {w g} (hg : Gross w hall (y).time venue r (fun _ => g))
  (m : Mounted g B point.almanac.time.inherited)

include hg m

lemma Passed.slack_drift [TransferTheory] : Drift venue (fun _ => g) slack :=
  certified hy hg m
    ((read_err.div (Reads.ofNat 4) (by norm_num)).sub (ingress.scale.inv y_pos.ne'))
    (by unfold slack; linarith only [margin, err_pos])
    (t.mono (fun s => s.drift))

omit [Booking] in
lemma Passed.pair {w' f}
    (hf : Gross w' hall (y).time venue r f)
    (n : Mounted (f 0) N point.almanac.time.inherited) (x) :
    Price ((y).x * (y).page.v 221) (g x - f 0 x) :=
  (ingress.compare m.models n.models (l := fun _ => 0) (fun _ _ _ _ => .zero)
    (repeats hy hg.layers 0) (repeats hy hf.layers 0) (fun _ _ => rfl)
    (fun x le =>
      have b := radius_six.trans le
      (hg.fake 0 x b).trans (hf.fake 0 x b).symm)
    (t.mono fun s => s.pair) x (by have := y_pos; positivity)).mono
      (by eprice [])

lemma Passed.warm (x) (hx : hall.level x ≤ 100000 * ((y).X ^ 10)⁻¹) :
    Price ((z).x * (z).page.v 227) (g x - Q x) :=
  (ingress.compare m.models basis.models basis.level
    (repeats hy hg.layers 0) (repeats hy basis.paid.layers 0)
    (by intros; simp only [Hall.level, T.Glide.Ann.level, T.Glide.Ann.x, basis.regular.pitch_time])
    (fun x le =>
      (hg.fake 0 x (radius_six.trans le)).trans
        (basis.paid.fake 0 x (radius_four.trans (radius_six.trans le))).symm)
    (t.mono fun s => s.warm) x
    (hx.trans_lt (mul_lt_mul_of_pos_right (by norm_num) (by have := y_pos; positivity)))).mono
      (by push_cast; eprice [])

end

theorem passes [Forecast.Ready] [TransferTheory]
    {N B : Hy (Cloth ℝ)} {f g : Cloth K}
    (n : Mounted f N point.next.almanac.time.inherited)
    (m : Mounted g B point.next.almanac.time.inherited)
    (e : Leaf venue f saved)
    (d : Leaf venue g saved)
    (pair : ∀ x, Price priceStep (g x - f x))
    (warm : ∀ x, hall.level x ≤ 1000000 * ((z).X ^ 10)⁻¹ →
      Price ((z).f * (z).page.v 228) (g x - Q x)) :
    Ev (Stencil point.next.almanac point.hall point.venue N B) := by
  have tiny := egress.toPane.tinyDrift basis.models_venue basis.tame n
    (read_err.div (Reads.ofNat 2) (by norm_num))
    (by unfold saved; linarith only [err_pos, y_inv_pos]) e
  have save := egress.toPane.tinyDrift basis.models_venue basis.tame m
    ((read_err.div (Reads.ofNat 4) (by norm_num)).sub (egress.scale.inv z_pos.ne'))
    (by unfold saved; linarith only [next_small]) d
  have cheap := egress.testGap m.models n.models (l := fun _ => 0) (L := fun _ => 0)
    (fun _ _ _ _ => .zero) (n := fun p => p.v 223)
    (by eprice []) (fun x _ => pair x)
  have dear := egress.testGap m.models basis.models basis.level
    (n := fun p => p.ratio * p.v 227.5) (p := (z).f * (z).page.v 228)
    (by push_cast; eprice []) (fun x hx => warm x (hx.trans (by
      have := z_pos
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity))))
  filter_upwards [tiny, save, cheap, dear] with _ a b c v
  exact ⟨a, b, c, v⟩

/-! ## Decoding on ingress -/

abbrev clothShadow (g : Hy (Cloth ℝ)) : Cloth K :=
  shadowZ K4 (KMat 4 4) g

abbrev maskShadow (m : Hy (V 4 → ℝ)) : K4 → K :=
  shadowZ K4 K m

local notation "D" => decoder point
local notation "E" => decoder (Input.next point)
local notation "wNom" => (Slip.x y * c 92)
local notation "wTray" => (Slip.x y * c 93)
local notation "wNext" => (Slip.x y * c 98)

section
open Stitch

/-- The part of the nomination reconstruction independent of checkpoint tests. -/
structure NomReport (s m : Cloth K)
    (N : Hy (Cloth ℝ)) (U L : Hy (V 4 → ℝ)) : Prop where
  gross : Gross wNom hall (y).time venue r (fun _ => clothShadow N)
  near : Near hall (y).oldX (fun _ => clothShadow N)
  mount : Mounted (clothShadow N) N point.almanac.time.inherited
  upper (hl : lane = .main) : Masked y (maskShadow U) U
  lower (hl : lane = .main) : Masked y (maskShadow L) L
  patch (hl : lane = .main) (x) (hx : 20000 * ((y).oldX ^ 10)⁻¹ ≤ hall.level x) :
    (0.8 ≤ maskShadow U x → clothShadow N x = s x) ∧
    (maskShadow U x ≤ 0.2 → 0.8 ≤ maskShadow L x → clothShadow N x = m x)

variable [Forecast.Ready] (hy : (y).age ≠ 0)
  [AxK.Theory] [TransferTheory] [FilterTheory] [ElemTheory] [ArcTheory]

include hy

private theorem read_mask (hl : lane = .main) (f : Hy (V 4 → ℝ)) :
    let g := maskShadow ((D).mask f)
    Masked y g ((D).mask f) ∧ Weight wNom hall (y).time (shade K.smoothTransition g) := by
  obtain ⟨g, t, m, p⟩ := (decode_in hy).inner.recover_veil (c 80) f
  have eq : maskShadow ((D).mask f) = g := funext (fun _ => m.shadowZ_eq (Set.mem_univ _))
  rw [eq]
  have a : Loom.Mask (y).time.inherited ((y).x * c 80) g := t
  have b : Weight _ hall (y).time g := mask_weight a (mz_one hl)
  exact ⟨⟨m, a.time, a.width.mono' (by eprice [])⟩,
    (b.shaded (y).pos.le p).weaken (by eprice [])⟩

variable [RepairTheory] (q : Hy Mail)

theorem read_nom {s m : Cloth K} {S M : Hy (Cloth ℝ)}
    (i : lane = .main →
      Gross wNom hall (y).time venue r (fun _ => s) ∧
      Gross wNom hall (y).time venue r (fun _ => m) ∧ Models s S ∧ Models m M) :
    NomReport s m ((D).restore q S M) ((D).mask q.upper) ((D).mask q.lower) := by
  have c : (y).x ≤ wNom := by eprice []
  obtain ⟨f, a, b⟩ := (decode_in hy).recover_rough y_eye (by eprice []) c (venue_layers c) q.base
  have up := fun l => read_mask hy l q.upper
  have lo := fun l => read_mask hy l q.lower
  let g := nominateK hall (y).oldX venue f s m (maskShadow ((D).mask q.upper))
    (maskShadow ((D).mask q.lower))
  have cheap : 2 * stipend y + (y).x * 10 ≤ wNom := by eprice [basis.stipend_le]
  have gr : Gross wNom hall (y).time venue r (fun _ => g) :=
    old_eye.nominate_gross cheap (quiet c) a fun l =>
      ⟨(i l).1, (i l).2.1, (up l).2, (lo l).2⟩
  have mount : Mounted g ((D).restore q S M) point.almanac.time.inherited :=
    (decode_in hy).restore_mount (by eprice []) b
      (fun l => ⟨(i l).2.2.1, (i l).2.2.2, (up l).1.models, (lo l).1.models⟩)
      rfl gr.layers
  have eq : clothShadow ((D).restore q S M) = g :=
    funext (fun _ => mount.models.shadowZ_eq (Set.mem_univ _))
  refine
    { gross := by rw [eq]; exact gr
      near := by rw [eq]; exact fun _ _ hx => old_eye.nominate_near hx
      mount := by rw [eq]; exact mount
      upper := fun l => (up l).1
      lower := fun l => (lo l).1
      patch := ?_ }
  intro l x hx
  rw [eq]
  exact ⟨old_eye.upper l hx, old_eye.lower l hx⟩

omit [ArcTheory] in
theorem read_cot {s : Cloth K} {S : Hy (Cloth ℝ)}
    (i : Layers wTray hall (y).time (fun _ => s)) (m : Models s S) :
    let g := clothShadow ((D).unfoldCot q S)
    Gross wTray hall (y).time venue r (fun _ => g) ∧
    Mounted g ((D).unfoldCot q S) point.almanac.time.inherited ∧
    ∀ x, 1e-7 * Hall.collar (y).X ≤ hall.level x →
      hall.level x ≤ 500 * ((y).X ^ 10)⁻¹ → g x = s x := by
  have c : (y).x ≤ wTray := by eprice []
  obtain ⟨f, a, b⟩ := (decode_in hy).recover_rough y_eye (by eprice []) c (venue_layers c) q.cot
  have gr := y_eye.hem_gross (by eprice []) (by eprice [basis.stipend_le]) radius_four a i
  let g := inset (hem K.smoothTransition hall.level (y).X) f s
  have mount : Mounted g ((D).unfoldCot q S) point.almanac.time.inherited :=
    (decode_in hy).cot_mount (by eprice []) b m rfl gr.layers
  have eq : clothShadow ((D).unfoldCot q S) = g :=
    funext (fun _ => mount.models.shadowZ_eq (Set.mem_univ _))
  rw [eq]
  exact ⟨gr, mount, fun x l u => inset_one (y_eye.hem_on l u)⟩

end

/-! ## Preparing the next nomination -/

open Stitch

/-- Far mask at this step, to be sent along. -/
structure Signal (u : K4 → K) : Prop extends Loom.Mask (y).time.inherited wNom u where
  price (x) : Price 0 (u x)

omit [Booking] [Vista] [Aperture] in
theorem Signal.send [Forecast.Ready] {u} (a : Signal u) :
    Loom.Mask (z).time.inherited wNom u where
  width := a.width
  time ht := a.time (Calendar.next_round today ht).fast

omit [Booking] in
theorem Signal.weight [AxK.Theory] [ElemTheory] [ArcTheory]
    {u} (a : Signal u) (l : lane = .main) :
    Weight wNext hall (y).time (shade K.smoothTransition u) :=
  ((mask_weight a.toMask (mz_one l)).shaded (d := 0) le_rfl
    (fun x => by simpa using a.price x)).weaken (by eprice [])

/-- K nomination recipe, inputs ordered as in `nominateK`. -/
def ahead (f s m : K → Cloth K) (u d : K4 → K) (v : K) : Cloth K :=
  nominateK hall (y).X venue (f v) (s v) (m v) u d

section
variable {f s m : K → Cloth K} {u d : K4 → K}

omit [Booking] in
theorem ahead_const (v)
    (hf : f v = f 0) (hm : lane = .main → s v = s 0 ∧ m v = m 0) :
    ahead f s m u d v = ahead f s m u d 0 := by
  rw [ahead, ahead, hf]
  by_cases l : hall.lane = .main
  · rw [(hm l).1, (hm l).2]
  · simp only [nominateK, nominate, panel, ite_eq_right l]

theorem ahead_gross [AxK.Theory] [ElemTheory] [ArcTheory] [RepairTheory]
    (hf : Gross wTray hall (y).time venue r f)
    (i : lane = .main →
      Gross wNom hall (y).time venue r s ∧ Gross wNom hall (y).time venue r m ∧
      Signal u ∧ Signal d) :
    Gross wNext hall (y).time venue r (ahead f s m u d) :=
  y_eye.nominate_gross (by eprice [basis.stipend_le]) (quiet (by eprice []))
    (hf.weaken (by eprice []) le_rfl) fun l =>
    ⟨(i l).1.weaken (by eprice []) le_rfl, (i l).2.1.weaken (by eprice []) le_rfl,
      (i l).2.2.1.weight l, (i l).2.2.2.weight l⟩

theorem ahead_price (v x)
    (warm : hall.level x ≤ 100000 * ((y).X ^ 10)⁻¹ →
      Price ((z).x * (z).page.v 227) (f v x - Q x))
    (hi : lane = .main → 0.2 < u x → Price ((z).x * (z).page.v 226) (s v x - f v x))
    (lo : lane = .main → 0.2 < d x → Price ((z).x * (z).page.v 226) (m v x - f v x)) :
    Price priceStep (ahead f s m u d v x - f v x) :=
  y_eye.nominate_price
    (fun hx => by
      rw [← neg_sub]
      exact (warm (hx.trans (by linarith only [y_eye.ap]))).neg.mono (by eprice []))
    (fun l hu => (hi l hu).mono (by eprice []))
    (fun l hd => (lo l hd).mono (by eprice []))

end

/-! ## Checkpoint mail and decoding on egress -/

section

variable {A H R S : Type} [Reps A R] [Reps H S] [Zero S]

open Classical in
def raw (f : A → H) : Hy (R → S) :=
  if h : Lifts f then h.choose else 0

omit [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [AlmanacTables]
  [Script] [Zoom] [Desk] [Desk.Compact] [Scenario] [Booking] in
theorem models_raw {f : A → H} (h : Lifts f) : Models f (raw f) := by
  unfold raw
  simp only [dite_eq_left h]
  exact h.choose_spec

end

def parcel (f g : Cloth K) (u d : K4 → K) : Hy Mail :=
  ⟨raw f, raw g, raw u, raw d⟩

section
variable [Forecast.Ready]

omit [Booking] in
theorem Gross.send {w} {g : K → Cloth K} (h : Gross w hall (y).time venue r g) :
    Gross w hall (z).time venue r (fun _ => g 0) where
  width := (h.width.fix_fst 0).pre_snd
  symm _ := h.symm 0
  fake _ := h.fake 0
  axial hz _ := h.axial hz 0
  time hs _ x := by
    simpa only [add_zero] using h.time (Calendar.next_round today hs.fast) 0 x

variable [AxK.Theory] [FilterTheory]

theorem transmit_signal {u} (a : Signal u) (l : lane = .main) :
    Models u ((E).mask (raw u)) :=
  decode_out.inner.veil_models (mz_one l) (by eprice []) a.send
    (models_raw a.width.lifts) a.price

theorem transmit {f} {w} (wf : w < (z).x * c 80)
    (hf : Gross w hall (z).time venue r (fun _ => f))
    (p : ∀ x, Price 0 (f x)) :
    Models f ((E).rough (raw f)) :=
  decode_out.rough_models z_eye wf (models_raw (hf.width.fix_fst 0).lifts) p
    (hf.weaken le_rfl radius_next)

variable {f : K → Cloth K} {u d : K4 → K} {g : Cloth K}

theorem record_nom (tf : Paid wTray hall (y).time venue r f)
    {s m : K → Cloth K} {S M : Hy (Cloth ℝ)}
    (ha : Gross wNext hall (y).time venue r (ahead f s m u d))
    (i : lane = .main →
      Models (s 0) S ∧ Models (m 0) M ∧ Signal u ∧ Signal d) :
    Mounted (ahead f s m u d 0) ((E).restore (parcel (f 0) g u d) S M)
      point.next.almanac.time.inherited :=
  decode_out.restore_mount (by eprice [])
    (transmit (by eprice []) tf.toGross.send (fun x => (tf.healthy 0 x).price))
    (fun l => ⟨(i l).1, (i l).2.1, transmit_signal (i l).2.2.1 l,
      transmit_signal (i l).2.2.2 l⟩)
    rfl ha.send.layers

theorem record_cot (tg : Paid wide hall (z).time venue r (fun _ => g))
    {a : Cloth K} {S : Hy (Cloth ℝ)}
    (s : Models a S)
    (band : ∀ x, 5e-8 * Hall.collar (z).X ≤ hall.level x →
      hall.level x ≤ 600 * ((z).X ^ 10)⁻¹ → g x = a x) :
    Mounted g ((E).unfoldCot (parcel (f 0) g u d) S) point.next.almanac.time.inherited := by
  refine decode_out.cot_mount (by eprice [])
    (transmit (by eprice []) tg.toGross (fun x => (tg.healthy 0 x).price))
    s ?_ tg.layers
  funext x
  by_cases h : hem K.smoothTransition hall.level (z).X x = 0
  · exact (inset_zero h).symm
  · obtain ⟨l, u⟩ := z_eye.hem_band h
    exact (inset_eq (band x l u)).symm

end

/-! ## Wage chaining -/

section
omit [Aperture] [Vista] [Booking]

theorem last_price_le : priceStep ≤ (y).year.cheap 0 / 2 := by
  eprice []

theorem mix_price_le : priceStep ≤ 3 * (y).year.P 31 := by
  eprice []

end

variable [Cast] [Hand] [NomNow] [TrayBed] [Home] [Tray]

theorem open_price [Archive] [Now] (hy : (y).age = 0) (v x) :
    Price priceStep (TrayBed.g v x - venue x) :=
  (Tray.pair_zero hy v x).sub_trans
    (by rw [Now.zero hy v]; exact (basis.price hy x).mono (by eprice []))

theorem charge_drift [ArcTheory] {w} {g : K → Cloth K}
    (l : w ≤ wide)
    (h : Gross w hall (y).time venue r g)
    (hp : ∀ v x, Price priceStep (g v x - TrayBed.g v x)) :
    Drift venue g saved :=
  advance_save Tray.slack Tray.paid.width h.width (by eprice []) l hp

variable [DriftTheory] [LowTheory] [ArcTheory]

theorem charge {w} {g : K → Cloth K}
    (l : w ≤ wide)
    (h : Gross w hall (y).time venue r g)
    (hp : ∀ v x, Price priceStep (g v x - TrayBed.g v x)) :
    Paid w hall (y).time venue r g :=
  pay h (drift_mono (charge_drift l h hp) saved_le)

variable [NomNext] [Next]

omit [DriftTheory] [LowTheory] in
theorem nominee_drift : Drift venue NomNext.g saved :=
  charge_drift (by eprice []) Next.paid.toGross Next.pair

structure Payment [OutBed] : Prop where
  paid : Paid wide hall (z).time venue r (fun _ => OutBed.g)
  leaf : Leaf venue OutBed.g saved
  price (x) : Price priceStep (OutBed.g x - TrayBed.g 0 x)
  warm (x) (hx : hall.level x ≤ 1000000 * ((z).X ^ 10)⁻¹) :
    Price ((z).f * (z).page.v 228) (OutBed.g x - Q x)

variable [OutBed]

omit [NomNext] [Next] in
theorem payment [MixBed] [Mix] [LastBed]
    (last : ∀ x, Price ((y).year.cheap 0 / 2) (LastBed.g 0 x - MixBed.g 0 x))
    (out : ∀ x, Price priceStep (OutBed.g x - LastBed.g 0 x))
    (fee : Gross wide hall (z).time venue r (fun _ => OutBed.g))
    (warm : ∀ x, hall.level x ≤ 1000000 * ((z).X ^ 10)⁻¹ →
      Price ((z).f * (z).page.v 228) (OutBed.g x - Q x)) :
    Payment := by
  have hp (x) := ((out x).sub_trans ((last x).mono last_price_le)).sub_trans
    ((Mix.price 0 x).mono mix_price_le)
  have hd := advance_save (leaf Tray.slack 0).drift
    ((Tray.paid.width.fix_fst 0).pre_snd) fee.width
    (by eprice []) le_rfl (fun _ => hp)
  exact ⟨pay fee (drift_mono hd saved_le), leaf hd 0, hp, warm⟩

omit [DriftTheory] [LowTheory] in
theorem Payment.passes [Forecast.Ready] [TransferTheory] (p : Payment)
    {N B : Hy (Cloth ℝ)}
    (n : Mounted (NomNext.g 0) N point.next.almanac.time.inherited)
    (m : Mounted OutBed.g B point.next.almanac.time.inherited) :
    Ev (Stencil point.next.almanac point.hall point.venue N B) :=
  Warden.passes n m (Warden.leaf nominee_drift 0) p.leaf
    (fun x => (p.price x).sub_trans (Next.pair 0 x).sub_symm) p.warm

end

/-! ## Providing the annual basis -/

section
open ZoomCalc

open Ultra Stage Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

omit [Bell] [AlmanacTables] in
private theorem mz_basis [Zoom] [Desk] [Desk.Compact] [Scenario] : Reads hall.mz point.hall.mz ∧ 0 < hall.mz := by
  by_cases h : lane = .main <;>
    simp only [hall, Site.hall, arenaK, arena, point, h, ite_true, ite_false]
  · exact ⟨.one, zero_lt_one⟩
  · exact ⟨Calendar.mz.1, Calendar.mz.2.pos⟩

theorem booking [T.Glide.Safe] [T.Fill.Entry] [Forecast.Ready] [Entry] : Booking where
  basis := by
    intros
    have u := T.Fill.Entry.holds
    have l : hall.ann.Link point.hall.ann := T.Glide.Safe.holds.link
    exact
      { toFoundation := Entry.budget
        layers :=
          { width := Entry.budget.venue.pre_snd
            symm := fun _ => u.symm
            axial := fun hz _ => u.axial hz
            time := fun hs _ => u.time (base_int (Calendar.timing Calendar.today) hs.fast) }
        models_venue := u.models
        tame := u.tame
        level := fun _ hx _ hy => l.a.mul ((l.pitch hx hy).sub l.pdag)
        mz := mz_basis.1
        mz_pos := mz_basis.2 }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Silo.Warden.booking

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden
