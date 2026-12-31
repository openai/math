module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpeedLocalization
public import OAI.Analysis.AsymptoticField.MVT


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.SpeedLocalization

open Analysis.AsymptoticField Set ChargingGeometry Slot

inductive Box
  | dark
  | low
  | valley
  | warm
  | full
  | high
  deriving DecidableEq

inductive Pattern
  | shadow
  | deep
  | valley
  | span
  | high
  | full
  | pad
  deriving DecidableEq

def Pattern.left : Pattern → Box
  | .shadow => .dark
  | .deep => .low
  | .valley => .valley
  | .span => .warm
  | .full => .full
  | .high | .pad => .high

def Pattern.right : Pattern → Box
  | .shadow | .deep | .valley => .valley
  | .full => .full
  | .span | .high | .pad => .high

def path (b : Block) (i : Strip) : Pattern :=
  match track b i with
  | .fast => match i with
      | .fall | .rise => .span
      | .pad => .pad
      | _ => .high
  | .cap => if i = .pad then .pad else .high
  | .compact => .full
  | .valley => .valley
  | .slow => if shore b i then .shadow else if b = .reserve then .deep else .valley

theorem shore_path {b i} : (path b i).left = .dark ↔ shore b i := by
  cases b <;> cases i <;> decide

variable [Scale]

/-- Required domain for ribbon bounds. In particular, we'll have
bounds everywhere for the reserve sweep and shore strips. -/
def Pattern.domain : Pattern → Set 𝓡
  | .full | .pad => qBand.dom
  | _ => univ

theorem Pattern.mem (p : Pattern) : qBand.dom ⊆ p.domain := by
  cases p <;> first | exact subset_univ _ | exact subset_rfl

theorem u0 : 0 < U := cpowN_pos _
theorem p0 : 0 < P := cpowN_pos _
theorem small_u : U ≤ 1 / 1000 := by tfast
theorem large_p : 100 ≤ P := by tfast

variable [Params]

variable [ChargingGeometry.Selected]

def lowScale : 𝓡 := align (cpowN 0.05) / vStar

theorem low_pos : 0 < lowScale := div_pos (align_spec (cpowN_pos _)).1 vStar_pos

theorem low_center : grid.Center (clog (lowScale * vStar)) := by
  rw [lowScale, div_mul_cancel₀ _ vStar_pos.ne']
  exact (align_spec (cpowN_pos _)).2.1

theorem low_norm : ‖lowScale * vStar‖ = Real.exp 0.05 := by
  rw [lowScale, div_mul_cancel₀ _ vStar_pos.ne', (align_spec (cpowN_pos _)).2.2, norm_cpowN]

theorem low_small [FarApart] : lowScale ≤ 1 / 100 := by
  apply (div_le_iff₀ vStar_pos).mpr
  apply le_of_lt
  apply col_lt (by tfast)
  rw [(align_spec (cpowN_pos _)).2.2]
  tfast

namespace Box

def lo : Box → 𝓡
  | .dark => 0
  | .low => lowScale
  | .valley | .full => 4 / 10
  | .warm => 399 / 100
  | .high => P / 4

def hi : Box → 𝓡
  | .dark => 0
  | .low => 2 * lowScale
  | .valley => 509 / 1000
  | .full | .warm => 9 / 2
  | .high => 9 / 2 * P

/-- After scaling, the grid speed placed at this scale. -/
def seat : Box → 𝓡
  | .dark => 0
  | .low => lowScale
  | .valley | .full | .warm => 1
  | .high => P

theorem width (b) : FitsBox (lo b) (hi b) := by
  cases b <;> simp only [lo, hi] <;> constructor <;>
    tiny_linarith only [low_pos, p0]

theorem seat_fits (b) : seat b ≤ 16 * lo b ∧ hi b ≤ 16 * seat b := by
  cases b <;> simp only [seat, lo, hi] <;> constructor <;>
    tiny_linarith only [low_pos, p0]

abbrev region (b) := Icc (lo b) (hi b)

theorem seat_nonneg (b) : 0 ≤ seat b := by
  tiny_linarith only [(width b).nonneg, (width b).le, (seat_fits b).2]

theorem lower {b : Box} {x} (hl : lo b ≤ x) : ‖seat b‖ ≤ ‖x‖ := by
  have h : seat b ≤ 16 * x := by tiny_linarith only [(seat_fits b).1, hl]
  have k := norm_mono (seat_nonneg b) h
  rwa [norm_mul, norm_ofNat_col, one_mul] at k

theorem norm_seat {b : Box} {x} (hx : x ∈ region b) : ‖x‖ = ‖seat b‖ := by
  have k := norm_mono ((width b).nonneg.trans hx.1) (hx.2.trans (seat_fits b).2)
  rw [norm_mul, norm_ofNat_col, one_mul] at k
  exact le_antisymm k (lower hx.1)

theorem norm_lab {b : Box} {x} (hx : x ∈ region b) :
    ‖x * vStar‖ = ‖seat b * vStar‖ := by rw [norm_mul, norm_seat hx, norm_mul]

variable [FarApart]

theorem centered [ChargingGeometry.ReadySlot] {b} (h : b ≠ dark) :
    grid.Center (clog (seat b * vStar)) ∧ Real.exp 0.04 ≤ ‖seat b * vStar‖ := by
  have k : grid.Center (clog (1 * vStar)) ∧ Real.exp 0.04 ≤ ‖1 * vStar‖ := by
    rw [one_mul]
    exact ⟨ReadySlot.center_v, by tfast⟩
  match b with
  | .dark => exact False.elim (h rfl)
  | .low => exact ⟨low_center, by rw [seat, low_norm]; tfast⟩
  | .valley | .warm | .full => exact k
  | .high => exact ⟨ReadySlot.center_Pv, by rw [seat]; tfast⟩

theorem sunny [ChargingGeometry.ReadySlot] {b : Box} {x} (hb : b ≠ dark) (hx : x ∈ region b) :
    Sunny (x * vStar) := by
  obtain ⟨hc, hl⟩ := centered hb
  refine sunny_of_near ?_ hl hc ?_ ?_
  · exact (mul_nonneg (seat_nonneg _) vStar_pos.le).lt_of_ne'
      (norm_pos_iff.mp ((Real.exp_pos _).trans_le hl))
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ vStar_pos.le
    tiny_linarith only [hx.1, (seat_fits b).1]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hx.2.trans (seat_fits b).2) vStar_pos.le

theorem top (b) : U + hi b ≤ 5 * P := by
  cases b <;> simp only [hi] <;> tiny_linarith only [low_small, large_p, small_u]

end Box

structure Run (p : Pattern) (f : 𝓡 → 𝓡) extends
    Ribbon p.left.lo p.left.hi p.right.lo p.right.hi p.domain f where
  full : p = .full → f = fun q => q - U
  pad : p = .pad → f = fun q => P * q - U

def Piece (p : Pattern) (i : Strip) (l r : 𝓡 → 𝓡) : Prop :=
  ∃ f, Run p f ∧ ∀ x : 𝓡, ‖x‖ < 1 →
    f (i.start + i.sgn * x) = l x ∧ f (i.stop + i.sgn * x) = r x

theorem Pattern.ordered [FarApart] (p : Pattern) :
    p.left.lo ≤ p.right.lo ∧ p.left.hi ≤ p.right.hi := by
  cases p <;> first | exact ⟨le_rfl, le_rfl⟩ | skip
  all_goals
    simp only [Pattern.left, Pattern.right, Box.lo, Box.hi]
    constructor <;> tiny_linarith only [low_small, large_p]

namespace Piece
variable {l r : 𝓡 → 𝓡}

private theorem ramp [FarApart] (p : Pattern) (hf : p ≠ .full) (hp : p ≠ .pad)
    (left : EdgeGerm p.left.lo p.left.hi l) (right : EdgeGerm p.right.lo p.right.hi r)
    {σ : 𝓡} (hs : σ = 1 ∨ σ = -1) :
    ∃ f, Run p f ∧ ∀ x : 𝓡, ‖x‖ < 1 →
      f (1 / 2 + σ * x) = l x ∧ f (4 + σ * x) = r x := by
  obtain ⟨f, h, e⟩ := ribbon p.left.width p.right.width
    p.ordered.1 p.ordered.2 left right hs
  have s : p.domain = univ := by
    cases p <;> first | rfl | exact False.elim (hf rfl) | exact False.elim (hp rfl)
  exact ⟨f, ⟨by rw [s]; exact h, fun he => (hf he).elim, fun he => (hp he).elim⟩, e⟩

end Piece

theorem full_mem {q} (hq : q ∈ qBand.dom) : q - U ∈ Box.full.region := by
  change 4 / 10 ≤ q - U ∧ q - U ≤ 9 / 2
  exact ⟨by tiny_linarith only [(qBand.bounds hq).1, small_u],
    by tiny_linarith only [(qBand.bounds hq).2, u0]⟩

private theorem pad_mem {q} (hq : q ∈ Ioo (1 / 2 - 1 / 100) (4 + 1 / 100)) :
    P * q - U ∈ Box.high.region := by
  rw [show (1 : 𝓡) / 2 - 1 / 100 = 49 / 100 by tiny_linarith only,
    show (4 : 𝓡) + 1 / 100 = 401 / 100 by tiny_linarith only] at hq
  change P / 4 ≤ P * q - U ∧ P * q - U ≤ 9 / 2 * P
  exact ⟨by tiny_linarith only [mul_le_mul_of_nonneg_left hq.1.le p0.le, large_p, small_u],
    by tiny_linarith only [mul_le_mul_of_nonneg_left hq.2.le p0.le, p0, u0]⟩

private theorem seat_ribbon (b : Box) (hu : ‖U‖ ≤ ‖b.seat‖)
    (hm : ∀ q ∈ qBand.dom, b.seat * q - U ∈ b.region) :
    Ribbon b.lo b.hi b.lo b.hi qBand.dom (fun q => b.seat * q - U) where
  reg := by fun_prop
  jet {q} hq := by
    have idj := JetBound.id (P := unitDirs) (norm_of_mem_qBand hq).le (fun _ hv => hv)
    rw [Box.norm_seat (hm q hq)]
    exact (((JetBound.const b.seat).mul idj).sub (JetBound.const U)).mono
      (by rw [mul_one]; exact max_le le_rfl hu)
  range := hm _
  left hq _ := hm _ hq
  right hq _ := hm _ hq
  rise {q} hq := by
    rw [RisingHere, (((hasDerivAt_id' q).const_mul b.seat).sub_const U).deriv, mul_one]
    exact ⟨b.seat_nonneg, (Box.norm_seat (hm _ (aisle_dom hq))).symm⟩

theorem Piece.full (i : Strip) :
    Piece .full i (fun x => i.start + i.sgn * x - U) (fun x => i.stop + i.sgn * x - U) := by
  have h := seat_ribbon .full (by rw [Box.seat]; tfast)
    (fun q hq => by rw [Box.seat, one_mul]; exact full_mem hq)
  simp only [Box.seat, one_mul] at h
  exact ⟨_, ⟨h, fun _ => rfl, nofun⟩, fun _ _ => ⟨rfl, rfl⟩⟩

theorem Piece.pad (i : Strip) :
    Piece .pad i (fun x => P * (i.start + i.sgn * x) - U)
      (fun x => P * (i.stop + i.sgn * x) - U) :=
  ⟨_, ⟨seat_ribbon .high (by rw [Box.seat]; tfast)
      (fun _ hq => pad_mem (qBand.bounds hq)), nofun, fun _ => rfl⟩,
    fun _ _ => ⟨rfl, rfl⟩⟩

/-!
Table of seam values. `Joint.box` is for interpolating pieces; exact affine
pieces use only the indicated formula.
-/

inductive Joint
  | dark
  | low
  | valley
  | high
  | lcIn
  | lcOut
  | rcIn
  | rcOut
  | padIn
  | padOut
  deriving DecidableEq

namespace Joint

def value (x : Joint) (q : 𝓡) : 𝓡 :=
  match x with
  | .dark => 0
  | .low => lowScale
  | .valley => 4 / 10
  | .high => P / 3 - U
  | .lcIn => 4 + -1 * q - U
  | .lcOut => 1 / 2 + -1 * q - U
  | .rcIn => 1 / 2 + 1 * q - U
  | .rcOut => 4 + 1 * q - U
  | .padIn => P * (1 / 2 + 1 * q) - U
  | .padOut => P * (4 + 1 * q) - U

def box : Joint → Box
  | .dark => .dark
  | .low => .low
  | .valley | .lcOut | .rcIn => .valley
  | .lcIn | .rcOut => .warm
  | .high | .padIn | .padOut => .high

def schedule : Block → List Joint
-- loc:         0     1       2       3       4       5       6       7       8       9
  | .inner =>  [dark, valley, valley, valley, valley, rcIn,   rcOut,  padIn,  padOut, high]
  | .core
  | .spin =>   [high, high,   lcIn,   lcOut,  valley, rcIn,   rcOut,  padIn,  padOut, high]
  | .cap =>    [high, high,   high,   high,   high,   high,   high,   padIn,  padOut, high]
  | .reserve =>
               [high, high,   lcIn,   lcOut,  low,    rcIn,   rcOut,  padIn,  padOut, high]
  | .outer =>  [high, high,   lcIn,   lcOut,  valley, valley, valley, valley, valley, dark]

def seam (b : Block) (n : ℕ) : Joint := ((schedule b)[n]?).getD high

private theorem pad_germ (q : 𝓡) (hl : 1 / 2 ≤ q) (hr : q ≤ 4) :
    EdgeGerm Box.high.lo Box.high.hi (fun x => P * (q + 1 * x) - U) := by
  apply EdgeGerm.slant Box.high.width.nonneg (P * q - U) P
  · intro x
    rw [one_mul, mul_add, add_sub_right_comm]
  all_goals apply pad_mem; constructor <;> tiny_linarith only [hl, hr]

private theorem germ (x : Joint) : EdgeGerm x.box.lo x.box.hi x.value := by
  have edge (q σ : 𝓡) (b : Box) (hs : σ ∈ Icc (-1) 1)
      (lo : b.lo ≤ q - 2 / 1000) (hi : q + 2 / 1000 ≤ b.hi) :
      EdgeGerm b.lo b.hi (fun e => q + σ * e - U) := by
    apply EdgeGerm.slant b.width.nonneg (q - U) σ
    · exact fun _ => add_sub_right_comm _ _ _
    all_goals
      constructor <;> tiny_linarith only [hs.1, hs.2, lo, hi, small_u, u0]
  have warm (σ : 𝓡) (hs : σ ∈ Icc (-1) 1) :=
    edge 4 σ .warm hs (by rw [Box.lo]; tiny_linarith only)
      (by rw [Box.hi]; tiny_linarith only)
  have half (σ : 𝓡) (hs : σ ∈ Icc (-1) 1) :=
    edge (1 / 2) σ .valley hs (by rw [Box.lo]; tiny_linarith only)
      (by rw [Box.hi]; tiny_linarith only)
  have sign : (-1 : 𝓡) ≤ 1 := by tiny_linarith only
  have flat (b : Box) : EdgeGerm b.lo b.hi (fun _ => b.lo) :=
    .const b.width.nonneg ⟨le_rfl, b.width.le⟩
  cases x
  · exact flat .dark
  · exact flat .low
  · exact flat .valley
  · have h : P / 3 - U ∈ Box.high.region := by
      simp only [Box.region, Box.lo, Box.hi]
      constructor <;> tiny_linarith only [large_p, small_u, u0]
    exact EdgeGerm.const Box.high.width.nonneg h
  · exact warm _ ⟨le_rfl, sign⟩
  · exact half _ ⟨le_rfl, sign⟩
  · exact half _ ⟨sign, le_rfl⟩
  · exact warm _ ⟨sign, le_rfl⟩
  · exact pad_germ _ le_rfl (by tiny_linarith only)
  · exact pad_germ _ (by tiny_linarith only) le_rfl

private abbrev Fits (p : Pattern) (i : Strip) (l r : Joint) :=
  if p = .full then
    (i = .lc ∧ l = lcIn ∧ r = lcOut) ∨ (i = .rc ∧ l = rcIn ∧ r = rcOut)
  else if p = .pad then
    i = .pad ∧ l = padIn ∧ r = padOut
  else if i.down then
    l.box = p.right ∧ r.box = p.left
  else
    l.box = p.left ∧ r.box = p.right

omit [Scale] [Params] [ChargingGeometry.Selected] in
private theorem table (b i) :
    Fits (path b i) i (seam b i.rank) (seam b (i.rank + 1)) := by
  -- discrete verification
  cases b <;> cases i <;> decide

private theorem build [FarApart] {p i l r} (h : Fits p i l r) :
    Piece p i l.value r.value := by
  unfold Fits at h
  have L := germ l
  have R := germ r
  split at h
  · subst p
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact Piece.full _
  split at h
  · subst p
    rcases h with ⟨rfl, rfl, rfl⟩
    exact Piece.pad _
  rename_i hf hp
  split at h <;> rename_i hi <;> rw [h.1] at L <;> rw [h.2] at R
  · obtain ⟨f, hr, he⟩ := Piece.ramp p hf hp R L (.inr rfl)
    refine ⟨f, hr, fun x hx => ?_⟩
    simp only [Strip.start, Strip.stop, Strip.sgn, ite_eq_left hi]
    exact (he x hx).symm
  · obtain ⟨f, hr, he⟩ := Piece.ramp p hf hp L R (.inl rfl)
    refine ⟨f, hr, fun x hx => ?_⟩
    simp only [Strip.start, Strip.stop, Strip.sgn, ite_eq_right hi]
    exact he x hx

theorem piece [FarApart] (b i) :
    Piece (path b i) i (seam b i.rank).value (seam b (i.rank + 1)).value :=
  build (table b i)

end Joint

/-! ## Joining the pieces -/

variable [FarApart] {b : Block} {i : Strip} {q : 𝓡}

/-- Ramp for each strip. -/
def ramp (b : Block) (i : Strip) : 𝓡 → 𝓡 := (Joint.piece b i).choose

theorem run (b : Block) (i : Strip) : Run (path b i) (ramp b i) :=
  (Joint.piece b i).choose_spec.1

theorem ramp_nonneg (hq : q ∈ (path b i).domain) : 0 ≤ ramp b i q :=
  (path b i).left.width.nonneg.trans ((run b i).range hq).1

/-- The layout used to construct the skyline. -/
@[implicit_reducible] public def layout : Layout where
  design b i q := U + ramp b i q

attribute [local instance] layout

theorem protocol (b : Block) (i : Strip) (q : 𝓡) : design b i q = U + ramp b i q := rfl

theorem edge (b : Block) (i : Strip) (hq : ‖q‖ < 1) :
    design b i (i.start + i.sgn * q) = U + (Joint.seam b i.rank).value q ∧
    design b i (i.stop + i.sgn * q) = U + (Joint.seam b (i.rank + 1)).value q :=
  let h := (Joint.piece b i).choose_spec.2 q hq
  ⟨congrArg (U + ·) h.1, congrArg (U + ·) h.2⟩

theorem upper (hq : q ∈ qBand.dom) : design b i q ≤ U + (path b i).right.hi :=
  add_le_add_right ((run b i).range ((path b i).mem hq)).2 _

theorem lower (hq : q ∈ qBand.dom) : (path b i).left.lo ≤ design b i q :=
  ((run b i).range ((path b i).mem hq)).1.trans (le_add_of_nonneg_left u0.le)

private theorem slow_hi (h : track b i = .slow ∨ track b i = .valley)
    (hq : q ∈ qBand.dom) : design b i q ≤ 0.51 := by
  have e : (path b i).right = .valley := by
    unfold path
    rcases h with h | h <;> simp only [h]
    · split
      · rfl
      · split <;> rfl
    · rfl
  refine (upper hq).trans ?_
  rw [e, Box.hi, show (0.51 : 𝓡) = 51 / 100 by norm_num]
  tiny_linarith only [small_u]

public theorem drawBounds : LayoutBounds where
  reg b i := (RegularOn.const U).add (run b i).reg
  cjet b i _ hq :=
    let hm := (path b i).mem hq
    (JetBound.const U).rel_add ((run b i).jet hm) u0.le (ramp_nonneg hm)
  low b i _ hq := le_add_of_nonneg_right (ramp_nonneg ((path b i).mem hq))
  high _ _ _ hq := (upper hq).trans (Box.top _)
  fast {b i} h _ hq := by
    refine le_trans ?_ (lower hq)
    have e : (path b i).left = .warm ∨ (path b i).left = .high := by
      simp only [path, h]
      split <;> decide
    rw [show (3.99 : 𝓡) = 399 / 100 by norm_num]
    rcases e with e | e <;> rw [e, Box.lo]
    tiny_linarith only [large_p]
  valley {b i} h _ hq := by
    have e : path b i = .valley := by unfold path; rw [h]
    refine ⟨le_trans ?_ (lower hq), slow_hi (.inr h) hq⟩
    rw [e, Pattern.left, Box.lo]
    norm_num
  compact {b i} h q := by
    have e : path b i = .full := by unfold path; rw [h]
    rw [protocol, (run b i).full e,
      add_sub_cancel]
  slow h _ hq := slow_hi (.inl h) hq
  cap i _ hq := by
    have e : (path .cap i).left = .high := by cases i <;> rfl
    rw [show P / 4 = (path .cap i).left.lo by rw [e]; rfl]
    exact lower hq
  pad {b} h q := by
    have e : path b .pad = .pad := by cases b <;> first | rfl | exact False.elim (h rfl)
    rw [protocol, (run b _).pad e, add_sub_cancel]
  seam b i j h _ hq := by rw [(edge b i hq).2, (edge b j hq).1, h]
  start b _ he := (edge b .lf he).1.trans (by
    cases b <;> first | exact add_zero _ | exact add_sub_cancel ..)
  stop b _ he := (edge b .rf he).2.trans (by
    cases b <;> first | exact add_zero _ | exact add_sub_cancel ..)

/-! ## Estimates in slot units -/

theorem lab_eq (b i) : lab b i = fun q => ramp b i q * vStar :=
  funext fun q => by rw [lab, protocol, add_sub_cancel_left]

public theorem lab_regular (b i) : Regular (lab b i) := by
  rw [lab_eq]
  exact (run b i).reg.mul (RegularOn.const vStar)

theorem lab_nn (hq : q ∈ (path b i).domain) : 0 ≤ lab b i q := by
  rw [lab_eq]
  exact mul_nonneg (ramp_nonneg hq) vStar_pos.le

public theorem lab_nonneg (b i) {q} (hq : q ∈ qBand.dom) : 0 ≤ lab b i q :=
  lab_nn ((path b i).mem hq)

public theorem lab_norm_le (b i) {q} (hq : q ∈ qBand.dom) :
    ‖lab b i q‖ ≤ ‖P * vStar‖ := by
  have m := (path b i).mem hq
  have h : ramp b i q ≤ 5 * P :=
    ((run b i).range m).2.trans ((le_add_of_nonneg_left u0.le).trans (Box.top _))
  rw [lab_eq, norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_mono (ramp_nonneg m) h).trans ?_) (norm_nonneg _)
  rw [norm_mul, norm_ofNat_col, one_mul]

theorem lab_jet (hq : q ∈ (path b i).domain) :
    JetBound unitDirs (lab b i) q ‖lab b i q‖ := by
  rw [lab_eq]
  exact ((run b i).jet hq).rel_mul (JetBound.const vStar)

public theorem lab_cjet (b i) {q} (hq : q ∈ qBand.dom) : JetBound unitDirs (lab b i) q ‖lab b i q‖ :=
  lab_jet ((path b i).mem hq)

public theorem lab_norm_eq (b i) {q q'} (hq : q ∈ qBand.dom) (hq' : q' ∈ qBand.dom)
    (h : ‖q - q'‖ < 1) : ‖lab b i q‖ = ‖lab b i q'‖ :=
  ((lab_regular b i).ni.mono (subset_univ _)).norm_eq_of_cjet
    (fun _ hx => lab_cjet b i (qBand.ordConnected.uIcc_subset hq hq' hx)) h

public theorem climb (b i) (hq : q ∈ aisle) : RisingHere (lab b i) q := by
  rw [lab_eq]
  have h := (path b i).mem (aisle_dom hq)
  exact rising_mul ((run b i).jet h) (JetBound.const vStar) (ramp_nonneg h) vStar_pos.le
    ((run b i).rise hq) monotone_const

omit [Params] [Selected] [FarApart] in
theorem shore_all (hs : shore b i) (q) : q ∈ (path b i).domain := by
  have e : path b i = .shadow := by cases b <;> cases i <;> cases hs <;> rfl
  rw [e]
  trivial

public theorem shore_lab (hs : shore b i) : Good (lab b i) :=
  ⟨lab_regular b i, fun _ => lab_nn (shore_all hs _), fun _ => lab_jet (shore_all hs _)⟩

public theorem shore_zero (hs : shore b i) (h : q ≤ 12 / 10) : lab b i q = 0 := by
  have m := (run b i).left (shore_all hs _) h
  rw [shore_path.mpr hs] at m
  rw [lab_eq]
  exact mul_eq_zero_of_left (le_antisymm m.2 m.1) _

section
variable [ChargingGeometry.ReadySlot]

/-- Both ends of the strip are in good sunlight, except at shores,
where one end points out of the layer. -/
public theorem sun (hq : q ∈ qBand.dom)
    (h : (¬ shore b i) ∧ q ≤ 12 / 10 ∨ 13 / 10 ≤ q) : Sunny (lab b i q) := by
  have m := (path b i).mem hq
  rw [lab_eq]
  rcases h with ⟨hs, hl⟩ | hr
  · exact Box.sunny (fun he => hs (shore_path.mp he)) ((run b i).left m hl)
  · have bright (p : Pattern) : p.right ≠ .dark := by cases p <;> decide
    exact Box.sunny (bright _) ((run b i).right m hr)

/-- The issue of a speed smaller than 1 (in norm) arises only at shores,
before reaching the bright box. -/
public theorem slow_only (hq : q ∈ qBand.dom) (h : ‖lab b i q‖ < 1) :
    shore b i ∧ q < 13 / 10 := by
  have m := (path b i).mem hq
  have gap := h.trans_le (by tfast : 1 ≤ Real.exp 0.04)
  refine ⟨shore_path.mp ?_, lt_of_not_ge fun hr => gap.not_ge (sun hq (.inr hr)).big⟩
  by_contra hd
  refine gap.not_ge ((Box.centered hd).2.trans ?_)
  rw [lab_eq, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (Box.lower ((run b i).range m).1) (norm_nonneg _)

theorem full_day (x : Box) (hl : (path b i).left = x) (hr : (path b i).right = x)
    (hx : x ≠ .dark) (hq : q ∈ qBand.dom) :
    ‖lab b i q‖ = ‖x.seat * vStar‖ ∧ Sunny (lab b i q) := by
  have hrange := (run b i).range ((path b i).mem hq)
  rw [hl, hr] at hrange
  rw [lab_eq]
  exact ⟨Box.norm_lab hrange, Box.sunny hx hrange⟩

public theorem main_day (h : AxisymmetricTransport.banked b i) (hq : q ∈ qBand.dom) :
    ‖lab b i q‖ = ‖vStar‖ ∧ Sunny (lab b i q) := by
  rcases AxisymmetricTransport.banked_iff.mp h with ⟨rfl | rfl, rfl⟩ <;>
    rw [← one_mul vStar] <;>
    exact full_day .full rfl rfl (by decide) hq

public theorem fast_day (h : AxisymmetricTransport.padded b i) (hq : q ∈ qBand.dom) :
    ‖lab b i q‖ = ‖P * vStar‖ ∧ Sunny (lab b i q) := by
  rcases AxisymmetricTransport.padded_iff.mp h with ⟨rfl | rfl, rfl⟩ <;>
    exact full_day .high rfl rfl (by decide) hq

end

/-! ### The reserve strip -/

public abbrev sweep : 𝓡 → 𝓡 := lab .reserve .ld

public theorem sweep_pos (q) : 0 < sweep q := by
  rw [sweep, lab_eq]
  exact mul_pos (low_pos.trans_le ((run .reserve .ld).range (mem_univ q)).1) vStar_pos

public theorem sweep_jet (q : 𝓡) : JetBound unitDirs sweep q ‖sweep q‖ :=
  lab_jet (mem_univ _)

public theorem sweep_low (q : 𝓡) : Real.exp 0.05 ≤ ‖sweep q‖ := by
  have h : lowScale ≤ ramp .reserve .ld q :=
    ((run .reserve .ld).range (mem_univ _)).1
  rw [sweep, lab_eq, ← low_norm]
  exact norm_mono (mul_nonneg low_pos.le vStar_pos.le)
    (mul_le_mul_of_nonneg_right h vStar_pos.le)

public theorem sweep_left (h : q ≤ 12 / 10) : ‖sweep q‖ = Real.exp 0.05 := by
  have hr : ramp .reserve .ld q ∈ Box.low.region :=
    (run .reserve .ld).left (mem_univ _) h
  rw [sweep, lab_eq, Box.norm_lab hr, Box.seat, low_norm]

public theorem sweep_right (h : 13 / 10 ≤ q) : ‖sweep q‖ = ‖vStar‖ := by
  have hr : ramp .reserve .ld q ∈ Box.valley.region :=
    (run .reserve .ld).right (mem_univ _) h
  rw [sweep, lab_eq, Box.norm_lab hr, Box.seat, one_mul]

public theorem sweep_mono : StrictMonoOn sweep aisle :=
  fun _ hx _ hy h => ((lab_regular _ _).ni.mono (subset_univ _)).lt_of_deriv_pos h
    (fun z hz =>
      let hm : z ∈ aisle := ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
      ⟨_, (sweep_jet z).reg.diff.hasDerivAt, (climb _ _ hm).pos (sweep_pos _)⟩)

end HarmonicTransfer.SpeedLocalization

end

end OAI.MathematicalPhysics.NavierStokes
