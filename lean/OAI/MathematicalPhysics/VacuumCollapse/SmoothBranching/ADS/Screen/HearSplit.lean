module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearWork.Mix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Extracting the profiles

Finishes the implementation of `HearMatchTheory` for ADS qscreen.

As for joining, we use days (lab time + parameter setting) and
station coordinates as an intermediary. The two extraction directions
are almost symmetric there. In particular, when splitting expansion
tails, all tests along radial curves (`Both`-type results) need
only points in the wide part of the station window, except for the
very point we are evaluating at.

* `Face`, `arg`, `len`: station parametrization of rays in either
  variable X or Y.
* `FullSeat`: the full profile on the window.
* `piece`: muted nonnegative tail, in station presentation. We prove
  bounds, lift and arc regularity of this operation (`split`).
* `in_face`, `out_face`: extraction in lab presentation.
* `coordinates`: extracting in station presentation gives *exact*
  compatibility.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

open Hear

/- Implementation lemmas use uniform sections with the full parameter set as needed
for the theory contracts. -/

set_option linter.unusedSectionVars false

namespace HearWork

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
variable {R : Range} {X RX : Type} [Reps X RX] {S : Scope X}
variable {m : K} {j v : ℝ} {u : TField A} {f : X → TField A}

namespace Mix
open AxK

variable [Kin.BridgeTheory] [ArcTheory] [ElemTheory] [KmanTheory] [AFTheory]

variable {x y : KV 4} {r : ℝ} {t ξ : K} {a : X}

variable [Neck.ExpansionTheory] [Neck.NeckTheory] [Neck.TateTheory] [Neck.FamilyTheory]
  [Tip.EarTheory]

variable {d d' : Day X} {i : K → Day X} {n : KS2} {z : K}
    {g g' : X → K → KV 4 → A}

variable [PaletteTheory] [PhasePaletteTheory] [Box.StepTheory]

inductive Face
  | large
  | small

/-- Scale in X or Y variable at radius r. -/
def dial (b T : K) (F : Face) (r : K) : K :=
  match F with
  | .large => r/b
  | .small => T/r

/-- Radius at scale ξ. -/
def ruler (b T : K) (F : Face) (ξ : K) : K :=
  match F with
  | .large => b*ξ
  | .small => T/ξ

def arg (S : Scope X) (j : ℝ) (F : Face) (d : Day X) (y : KV 4) :=
  dial (spans S j d) S.T F (srad y)

def len (S : Scope X) (j : ℝ) (F : Face) (d : Day X) (ξ : K) :=
  ruler (spans S j d) S.T F ξ

def field (S : Scope X) (j : ℝ) : Face → Day X → KV 4 → Prop
  | .large => window S 0 j
  | .small => fun _ y => y ∈ extAF S.w

def clear (S : Scope X) : Face → KV 4 → Prop
  | .large => Wide S 0
  | .small => Wide S ftn

/-- Towards this face (only the opposite variable assumed high). -/
def forward (S : Scope X) (j : ℝ) (F : Face) (d : Day X) (y : KV 4) :=
  High 0 (gapD S ftn j d / arg S j F d y)

variable {F : Face}

section
open scoped ZoomCalc.KGrow
variable (hs : S.Valid j)
include hs

theorem arg_pos (F) (hd : d ∈ days S) (hy : 0 < srad y) : 0 < arg S j F d y := by
  cases F
  · exact div_pos hy (spans_pos hs hd)
  · exact div_pos (buff_pos hs) hy

theorem len_pos (F) (hd : d ∈ days S) (hξ : 0 < ξ) : 0 < len S j F d ξ := by
  cases F
  · exact mul_pos (spans_pos hs hd) hξ
  · exact div_pos (buff_pos hs) hξ

theorem len_arg (F) (hd : d ∈ days S) (y) : len S j F d (arg S j F d y) = srad y := by
  cases F
  · exact mul_div_cancel₀ _ (spans_pos hs hd).ne'
  · exact div_div_cancel₀ (buff_pos hs).ne'

theorem arg_len (F) (hd : d ∈ days S) (n) (hξ : 0 < ξ) :
    arg S j F d (pt n (len S j F d ξ)) = ξ := by
  rw [arg, pt_r n (len_pos hs F hd hξ)]
  cases F
  · exact mul_div_cancel_left₀ _ (spans_pos hs hd).ne'
  · exact div_div_cancel₀ (buff_pos hs).ne'

theorem opposite_large (hd : d ∈ days S) (y) :
    gapD S ftn j d / arg S j .large d y = over S ftn y := by
  rw [gap_ftn, over_ftn, arg, dial, div_div_div_cancel_right₀ (spans_pos hs hd).ne']

omit hs in
theorem arg_large (S : Scope X) (j d y) : arg S j .large d y = ratio S j d y :=
  (express_ratio ..).symm

theorem opposite_small (hd : d ∈ days S) (y) :
    gapD S ftn j d / arg S j .small d y = ratio S j d y := by
  have he : arg S j .small d y = over S ftn y := (over_ftn ..).symm
  rw [he, ← opposite_large hs hd, div_div_cancel₀ (gap_pos hs hd).ne', arg_large]

theorem field_of (F) (hy : window S ftn j d y) : field S j F d y := by
  cases F
  · exact window_zero.mpr ⟨hy.pos, hy.2⟩
  · exact ((window_ftn hs).mp hy).1

theorem safe (F) (hd : d ∈ days S) (n) (hξ : ξ ∈ Neck.belt (gapD S ftn j d)) :
    window S ftn j d (pt n (len S j F d ξ)) ∧ Wide S ftn (pt n (len S j F d ξ)) := by
  cases F
  · exact ray_window hs hd n hξ
  · exact ray_inner hs hd n hξ

theorem field.pos (hy : field S j F d y) : 0 < srad y := by
  cases F
  · exact window.pos hy
  · exact srad_pos (wgood hs) hy

theorem forward.full (hd : d ∈ days S) (hy : field S j F d y) (h : forward S j F d y) :
    window S ftn j d y := by
  rw [window_ftn hs]
  cases F
  · rw [forward, opposite_large hs hd, over_ftn] at h
    refine ⟨.inl ?_, hy.2⟩
    kgrow [hs.buffer, h, hy.pos hs]
  · rw [forward, opposite_small hs hd] at h
    exact ⟨hy, h.price⟩

theorem forward.width (hd : d ∈ days S) (h : forward S j F d y)
    (hr : Resolution S (clear S F) d y r) :
    Resolution S (Wide S ftn) d y r := by
  cases F
  · rw [forward, opposite_large hs hd] at h
    exact .inr ⟨resolve hs hd hr, h⟩
  · exact hr

/-! ## Varying the dials -/

variable {Z RZ : Type} [Reps Z RZ] {U : Set Z}

theorem lifts_spans {d : Z → Day X} (hd : LiftsOn d U) (hm : Set.MapsTo d U (days S)) :
    LiftsOn (fun z => spans S j (d z)) U :=
  ((base_chime hs).joint.comp hd hm).div (.const _) (fun _ _ => tiny.ne')

theorem lifts_gap {d : Z → Day X} (hd : LiftsOn d U) (hm : Set.MapsTo d U (days S)) :
    LiftsOn (fun z => gapD S ftn j (d z)) U := by
  simp_rw [gap_ftn]
  exact (LiftsOn.const _).div (lifts_spans hs hd hm) (fun _ hu => (spans_pos hs (hm hu)).ne')

theorem lifts_arg (F) {d : Z → Day X} {y : Z → KV 4}
    (hd : LiftsOn d U) (hm : Set.MapsTo d U (days S))
    (hy : LiftsOn y U) (hp : ∀ z ∈ U, 0 < srad (y z)) :
    LiftsOn (fun z => arg S j F (d z) (y z)) U := by
  cases F
  · exact (lifts_sr hy).div (lifts_spans hs hd hm) (fun _ hu => (spans_pos hs (hm hu)).ne')
  · exact (LiftsOn.const _).div (lifts_sr hy) (fun _ hu => (hp _ hu).ne')

theorem lifts_len (F) {d : Z → Day X} {ξ : Z → K}
    (hd : LiftsOn d U) (hm : Set.MapsTo d U (days S))
    (hξ : LiftsOn ξ U) (hp : ∀ z ∈ U, 0 < ξ z) :
    LiftsOn (fun z => len S j F (d z) (ξ z)) U := by
  cases F
  · exact (lifts_spans hs hd hm).mul hξ
  · exact (LiftsOn.const _).div hξ (fun _ hu => (hp _ hu).ne')

theorem Link.spans (h : Link S d d') : spans S j d = spans S j d' := by
  unfold Mix.spans
  rw [h.base hs]

theorem Leg.spans_scale (l : Leg S d i) : Scale (fun z => spans S j (i z)) :=
  (l.scale hs).div (.const tiny)

theorem Leg.spans_val (l : Leg S d i) (hz : z ∈ delta) :
    valZ (spans S j (i z)) = valZ (spans S j d) := by
  unfold spans
  zprice [l.same hs hz]

omit hs in
theorem gap_val (he : valZ (spans S j d) = valZ (spans S j d')) :
    valZ (gapD S ftn j d) = valZ (gapD S ftn j d') := by
  rw [gap_ftn, gap_ftn]
  zprice [he]

omit hs in
theorem forward.change (he : valZ (spans S j d) = valZ (spans S j d'))
    (hy : valZ (srad x) = valZ (srad y))
    (h : forward S j F d x) : forward S j F d' y := by
  cases F <;> simp only [forward, arg, dial] at * <;> zprice [h, he, hy, gap_val he]

theorem arg_scale (F) {y : K → KV 4} (hi : Scale (fun z => spans S j (i z)))
    (hy : Scale (fun z => srad (y z))) :
    Scale (fun z => arg S j F (i z) (y z)) := by
  cases F
  · exact hy.div hi
  · exact (Scale.const (buff_pos hs)).div hy

theorem len_arc (F) (l : Leg S d i) (ξ) : Arc (fun z => len S j F (i z) ξ) := by
  cases F
  · exact (l.spans_scale hs).arc.mul (.const _)
  · exact .const _

theorem len_near (F) (hd : d ∈ days S) (h : High r (base S j d' / base S j d - 1))
    (n) (hξ : 0 < ξ) :
    pt n (len S j F d' ξ) ∈ discAF r (pt n (len S j F d ξ)) := by
  apply radial_near _ (len_pos hs F hd hξ)
  cases F
  · rw [len, len, ruler, ruler, mul_div_mul_right _ _ hξ.ne', spans, spans, div_div_div_cancel_right₀ tiny.ne']
    exact h
  · rw [len, len, ruler, ruler, div_self (div_pos (buff_pos hs) hξ).ne', sub_self]
    exact .zero

end

/-! ## Full seat -/

/-- Full profile in station presentation. -/
structure FullSeat (S : Scope X) (j v : ℝ) (p : Day X → KV 4 → A) : Prop where
  valid : S.Valid j
  seat : OnWindow S ftn j v p
  neck {d : Day X} : d ∈ days S → ∀ n,
    Neck.Both (gapD S ftn j d) (shoot (spans S j d) (p d) n)

theorem full_seat (hf : S.Mantle ftn j v f) (hs : S.Valid j) :
    FullSeat S j v (shown S f) :=
  ⟨hs, show_window hf hs, shown_both hs hf⟩

def sample (S : Scope X) (j : ℝ) (p : Day X → KV 4 → A)
    (F : Face) (d : Day X) (n : KS2) (ξ : K) :=
  p d (pt n (len S j F d ξ))

/-- Part towards one face, in the station coordinates. -/
def piece (S : Scope X) (j : ℝ) (p : Day X → KV 4 → A)
    (F : Face) (d : Day X) (y : KV 4) :=
  Neck.mute (gapD S ftn j d) (sample S j p F d (dir y)) (arg S j F d y)

variable {p : Day X → KV 4 → A}
namespace FullSeat

variable (hp : FullSeat S j v p)
include hp

theorem both (F) (hd : d ∈ days S) (n) :
    Neck.Both (gapD S ftn j d) (sample S j p F d n) := by
  cases F
  · exact hp.neck hd n
  · change Neck.Both _ (look S.T (p d) n)
    rw [look_eq hp.valid hd]
    exact (hp.neck hd n).reflect (gap_pos hp.valid hd)

theorem eval (F) (hd : d ∈ days S) (hy : window S ftn j d y) :
    p d y = sample S j p F d (dir y) (arg S j F d y) := by
  rw [sample, len_arg hp.valid F hd]
  exact hp.seat.sta hd hy (pt_dir y).symm

theorem cost (F) (hd : d ∈ days S) (n) :
    ∀ ξ ∈ Neck.belt (gapD S ftn j d), Price v (sample S j p F d n ξ) :=
  fun _ hξ => hp.seat.price hd (safe hp.valid F hd n hξ).1

theorem price (hd : d ∈ days S) (hy : field S j F d y) :
    Price v (piece S j p F d y) := by
  apply (hp.both F hd (dir y)).price_mute (hp.cost F hd _) (arg_pos hp.valid F hd (hy.pos hp.valid))
  intro h
  have hw := forward.full hp.valid hd hy h
  exact hp.eval F hd hw ▸ hp.seat.price hd hw

theorem gain (F) (hd : d ∈ days S) (hy : window S ftn j d y)
    (hr : Price r (gapD S ftn j d / arg S j F d y)) :
    Price (v+r) (p d y - piece S j p F d y) := by
  rcases le_or_gt r 0 with h|h
  · exact ((hp.seat.price hd hy).sub (hp.price hd (field_of hp.valid F hy))).mono (by linarith only [h])
  rw [hp.eval F hd hy]
  exact ((hp.both F hd (dir y)).price_mute_sub (hp.cost F hd _) (arg_pos hp.valid F hd hy.pos)
    (hr.high h) hr).sub_symm

theorem agree (l : Link S d d') (hy : field S j F d y) :
    piece S j p F d y = piece S j p F d' y := by
  have hd := l.left hp.valid
  have he := l.spans hp.valid
  have ha : arg S j F d y = arg S j F d' y := by rw [arg, arg, he]
  have hg : gapD S ftn j d = gapD S ftn j d' := by rw [gap_ftn, gap_ftn, he]
  rw [piece, piece, ←ha, ←hg]
  apply (hp.both F hd (dir y)).mute_congr _ (gap_pos hp.valid hd)
    (arg_pos hp.valid F hd (hy.pos hp.valid))
  · intro h
    have hw := forward.full hp.valid hd hy h
    rw [← hp.eval F hd hw, hp.seat.agree l hw, ha]
    exact hp.eval F (l.right hp.valid) (l.window hp.valid hw)
  · intro ξ hξ
    rw [sample, sample, hp.seat.agree l (safe hp.valid F hd _ hξ).1, len, len, he]

theorem joint (F) :
    LiftsOn (Function.uncurry (piece S j p F)) (area S (field S j F)) := by
  have hm : Set.MapsTo Prod.fst (area S (field S j F)) (days S) := fun _ h => h.1
  refine Neck.lifts_mute (lifts_gap hp.valid LiftsOn.id.fst hm)
    (fun _ h => hp.both F h.1 _) ?_ (fun _ h => gap_pos hp.valid h.1)
    ⟨v, fun _ h => hp.cost F h.1 _⟩
    (lifts_arg hp.valid F LiftsOn.id.fst hm LiftsOn.id.snd (fun _ h => h.2.pos hp.valid))
    (fun _ h => arg_pos hp.valid F h.1 (h.2.pos hp.valid)) ?_
  · exact hp.seat.joint.comp
      (.pair LiftsOn.id.fst.fst (lifts_pt
        (lifts_dir LiftsOn.id.fst.snd (fun _ h => h.1.2.pos hp.valid))
        (lifts_len hp.valid F LiftsOn.id.fst.fst (fun _ h => h.1.1)
          LiftsOn.id.snd (fun _ h => h.2.1))))
      (fun _ h => ⟨h.1.1, (safe hp.valid F h.1.1 _ h.2).1⟩)
  · exact (hp.seat.joint.mono (fun _ h => ⟨h.1.1, forward.full hp.valid h.1.1 h.1.2 h.2⟩)).congr
      fun _ h => hp.eval F h.1.1 (forward.full hp.valid h.1.1 h.1.2 h.2)

/-! ## Arcs of the two parts -/

/-- Common arc test. One may test on a fixed belt; away from
the forward side the raw input is not needed at all. -/
theorem criterion (F) {x : K → KV 4}
    (hi : ∀ z ∈ delta, i z ∈ days S)
    (hs : Scale (fun z => spans S j (i z)))
    (he : valZ (spans S j (i 0)) = valZ (spans S j d))
    (hx : Scale (fun z => srad (x z))) (hy : valZ (srad (x 0)) = valZ (srad y))
    (hb : ∀ ξ ∈ Neck.belt (gapD S ftn j d),
      Arc (fun z => sample S j p F (i z) (dir (x z)) ξ))
    (hv : forward S j F d y →
      Arc (fun z => p (i z) (x z)) ∧ ∀ z ∈ delta, window S ftn j (i z) (x z)) :
    Arc (fun z => piece S j p F (i z) (x z)) := by
  have ha := arg_scale hp.valid F hs hx
  obtain ⟨_, hr⟩ := ha.exact_all
  have hp' := gap_pos hp.valid (hi _ zero_mem_delta)
  refine Neck.arc_mute (fun _ hz => hp.both F (hi _ hz) _) hp' ?_ ?_ ha.arc ha.pos hr ?_
  · intro z hz
    zprice [gap_val (hs.same hz), hp']
  · intro ξ hξ
    exact hb ξ ⟨hξ.1, hξ.2.1, by zprice [hξ.2.2, gap_val he]⟩
  · intro h
    have g := hv (forward.change he hy h)
    exact g.1.congr fun _ hz => hp.eval F (hi _ hz) (g.2 _ hz)

theorem hol (hd : d ∈ days S) (hy : field S j F d y)
    (hr : Resolution S (clear S F) d y r) :
    Hol (piece S j p F d) (discAF r y) := by
  have hs := hy.pos hp.valid
  have he := resolve hp.valid hd hr
  have ho := (wp hp.valid hd).trans he
  intro x ha hm
  obtain ⟨hx, hdir⟩ := arc_near ho hs ha hm
  refine hp.criterion (d := d) F (fun _ _ => hd) (.const (spans_pos hp.valid hd)) rfl hx
    (near_val ho hs (hm zero_mem_delta)) ?_ ?_
  · intro ξ hξ
    obtain ⟨hw, hg⟩ := safe hp.valid F hd (dir y) hξ
    exact hp.seat.hol hd hw (.inr ⟨he, hg⟩)
      (arc_pt hdir (.const _)) (fun _ hz => pt_near (near_dir hs (hm hz)) (len_pos hp.valid F hd hξ.1))
  · intro h
    have hw := h.full hp.valid hd hy
    have hw' := h.width hp.valid hd hr
    exact ⟨hp.seat.hol hd hw hw' ha hm, fun _ hz => near hp.valid hd hw hw' (hm hz)⟩

theorem yaw (hd : d ∈ days S) (hy : field S j F d y) :
    Hol (fun φ => piece S j p F d (rot φ y)) (disc (width S d) 0) := by
  intro φ ha hm
  refine hp.criterion (d := d) (y := y) F (fun _ _ => hd) (.const (spans_pos hp.valid hd)) rfl
    (by simp_rw [turn_r]; exact .const (hy.pos hp.valid)) (by rw [turn_r]) ?_ ?_
  · intro ξ hξ
    simp_rw [sample, pt_turn (hy.pos hp.valid)]
    exact hp.seat.yaw hd (safe hp.valid F hd _ hξ).1 ha hm
  · intro h
    have hw := h.full hp.valid hd hy
    exact ⟨hp.seat.yaw hd hw ha hm, fun _ _ => hw.rad (turn_r ..)⟩

/-- On a fixed sample of the belt: the relative change of
radius fits in the wide patch, so we get an arc despite
the motion in both day and radius. -/
theorem leg_sample (F) (l : Leg S d i) (n) (hξ : ξ ∈ Neck.belt (gapD S ftn j d)) :
    Arc (fun z => sample S j p F (i z) n ξ) := by
  have hs := hp.valid
  have hd := l.base hs
  obtain ⟨_, he, h⟩ := l.small hs
  obtain ⟨hw, hg⟩ := safe hs F hd n hξ
  apply arc_diag (fun z w => p (i z) (pt n (len S j F (i w) ξ)))
  · intro z hz
    exact hp.seat.hol (l.mem hs hz) (l.window hs hw hz) (.inr ⟨(h _ hz).1, hg⟩)
      (arc_pt (.const _) (len_arc hs F l ξ)) (fun _ hi => len_near hs F hd (h _ hi).2 n hξ.1)
  · intro z hz
    exact hp.seat.arc l (near hs hd hw (.inr ⟨he, hg⟩) (len_near hs F hd (h _ hz).2 n hξ.1))

theorem arc (l : Leg S d i) (hy : field S j F d y) :
    Arc (fun z => piece S j p F (i z) y) := by
  have hs := hp.valid
  refine hp.criterion F (fun _ => l.mem hs) (l.spans_scale hs) (l.spans_val hs zero_mem_delta)
    (.const (hy.pos hs)) rfl (fun _ => hp.leg_sample F l (dir y)) ?_
  intro h
  have hw := h.full hs (l.base hs) hy
  exact ⟨hp.seat.arc l hw, fun _ => l.window hs hw⟩

theorem split (F) : Seat S (field S j F) (clear S F) v (piece S j p F) where
  joint := hp.joint F
  price := hp.price
  sta _ _ e := by simp only [piece, dir, arg, srad_def, e]
  hol := hp.hol
  yaw := hp.yaw
  agree := hp.agree
  arc := hp.arc

/-! ## End behaviors -/

theorem on_ray (F) (hd : d ∈ days S) (n) (hξ : 0 < ξ) :
    Neck.mute (gapD S ftn j d) (sample S j p F d n) ξ =
      sample S j (piece S j p F) F d n ξ := by
  rw [sample, piece, arg_len hp.valid F hd n hξ,
    dir_pt n (len_pos hp.valid F hd hξ)]

theorem ending (F) (hd : d ∈ days S) (n) :
    Neck.End (sample S j (piece S j p F) F d n) :=
  (hp.both F hd n).end_mute.congr fun _ hx => hp.on_ray F hd n hx.1

theorem large : FrontSeat S j v (piece S j p .large) :=
  ⟨hp.valid, hp.split .large, hp.ending .large⟩

theorem coeff (F) (hd : d ∈ days S) (n) :
    Neck.coeff 0 (Neck.mute (gapD S ftn j d) (sample S j p F d n)) =
      Neck.coeff 0 (sample S j (piece S j p F) F d n) :=
  (hp.both F hd n).end_mute.coeff_congr fun _ hx => hp.on_ray F hd n hx.1

/-- Exact matching at leading order. -/
theorem coordinates (hd : d ∈ days S) (hy : 0 < srad y) :
    leading (piece S j p .large d) y = Ear.top S.T 0 (piece S j p .small d) y := by
  have he : sample S j p .small d (dir y) = fun ξ => sample S j p .large d (dir y) (gapD S ftn j d / ξ) :=
    look_eq hp.valid hd _ _
  rw [hp.large.coeff_eq hd hy, top_look (buff_pos hp.valid) _ hy, ← arg_large, ← over_ftn,
    ← opposite_large hp.valid hd]
  erw [← hp.coeff .large hd (dir y), ← hp.coeff .small hd (dir y), he]
  exact (hp.both .large hd _).coeff_mute_reflect (gap_pos hp.valid hd) (arg_pos hp.valid _ hd hy)

end FullSeat

theorem root_of
    (h : Seat S (fun _ y => y ∈ extAF S.w) (Wide S ftn) v p)
    (hn : ∀ d ∈ days S, ∀ n, Neck.End (look S.T (p d) n)) :
    S.Root v (fun a t => p (a, t)) where
  joint := regroup h.joint
  bell y hy := Chime.bell (k := fun d => p d y)
    ⟨h.joint.comp (.pair .id (.const _)) (fun _ hd => ⟨hd, hy⟩), fun hd => h.price hd hy,
      fun l => h.agree l hy, fun l => h.arc l hy⟩
  yaw a ha t _ hy := h.yaw ⟨ha, trivial⟩ hy
  ear a ha t :=
    have hd : (a, t) ∈ days S := ⟨ha, trivial⟩
    { reg := ⟨h.joint.comp (.pair (.const _) .id) (fun _ hy => ⟨hd, hy⟩),
        fun _ hy => h.hol hd hy (.inl le_rfl)⟩
      sta := fun _ hy => of_sta (fun _ => h.sta hd hy)
      bounded := ⟨v, bound_zero (fun _ => h.price hd)⟩
      neck := fun _ => by rw [ear_look]; exact hn _ hd _
      wide := fun _ hy hw => h.hol hd hy (.inr ⟨le_rfl, by rwa [Wide, over_ftn]⟩) }

theorem FullSeat.small (hp : FullSeat S j v p) :
    S.Root v (fun a t => piece S j p .small (a, t)) :=
  root_of (hp.split .small) (fun _ => hp.ending .small)

theorem FrontSeat.map (hp : FrontSeat S j v p)
    (he : ∀ d ∈ days S, ∀ y, window S 0 j d y → ∀ θ,
      f d.1 θ (Here S d y) = p d y) :
    S.Mantle 0 j v f ∧
      ∀ d ∈ days S, corner (S.Q d.1) (f d.1) d.2 = leading (p d) := by
  refine ⟨back' hp.valid hp.seat he (fun _ hd n => by rw [gap_zero]; exact hp.end_ray hd n), ?_⟩
  intro d hd
  rw [← leading_shown hp.valid hd f]
  funext y
  have h := (hp.loc hd (dir y)).coeff_congr (g := localRay (shown S f d) (dir y))
    (fun _ hx => (he d hd _ (front_pt hp.valid hd (dir y) hx) 0).symm)
  rw [leading, leading, h]

/-! ## Back to `fore` and `aft` -/

def outer (S : Scope X) (j : ℝ) (f : X → TField A) (a : X) :=
  Hear.fore (S.F.plan a).s j S.T (f a)

def inner (S : Scope X) (j : ℝ) (f : X → TField A) (a : X) :=
  aft (S.F.plan a).s j S.T (S.Q a) (f a)

theorem inner_eq (hs : S.Valid j) (hd : d ∈ days S) (f : X → TField A) :
    inner S j f d.1 d.2 = piece S j (shown S f) .small d := by
  funext y
  simp_rw [inner, aft, station_eq hs hd f]; rfl

theorem in_face (hf : S.Mantle ftn j v f) (hs : S.Valid j) : S.Root v (inner S j f) :=
  letI := makeRoots
  (full_seat hf hs).small.congr hs (fun a ha t _ _ =>
    congrFun (inner_eq (d := (a, t)) hs ⟨ha, trivial⟩ f).symm _)

/-- Although `fore` works phase by phase, its radial data
for constructing the face in the window are independent of phase. -/
theorem ray_fore (hr : R.Valid j) (hu : R.Mantle ftn j v u) (t n)
    (he : 0 < gapScale R.P.s ftn R.T j t) (θ) (hξ : 0 < ξ) (hp : Price 0 ξ) :
    Neck.mute (gapScale R.P.s ftn R.T j t) (ray R.P.s j u θ t n) ξ =
      Neck.mute (gapScale R.P.s ftn R.T j t) (ray R.P.s j u 0 t n) ξ :=
  ((hu.neck t n).mute_congr (fun _ hz => (hu.neutral _ (ray_mem hr n hz).1 θ).symm)
    he hξ (fun h => (hu.neutral _ (ray_far hr n hξ hp h).1 θ).symm)).symm

theorem dir_fly (hr : R.Valid j) (t) (hy : 0 < srad y) :
    dir (fly R.Q t y) = rotated R.Q (dir y) := by
  have he : srad (fly R.Q t y) = (ftn/2) * srad y := by
    rw [srad_def, fly, spatial, krad_smul, krad_rot hr.axes.1, abs_of_pos (half_pos tiny), srad_def]
  apply Subtype.ext
  apply smul_right_injective _ (he.symm ▸ (mul_pos (half_pos tiny) hy).ne' : srad (fly R.Q t y) ≠ 0)
  beta_reduce
  rw [direction, he, mul_smul, rotated_val hr.axes.1, ← Matrix.mulVec_smul, direction, fly, spatial]

theorem outer_here (hf : S.Mantle ftn j v f) (hs : S.Valid j)
    (hd : d ∈ days S) (hy : window S 0 j d y) (θ) :
    outer S j f d.1 θ (Here S d y) = piece S j (shown S f) .large d y := by
  have hr := hs.range _ hd.1
  have he : KSph.toSph (space (Here S d y)) = rotated (S.Q d.1) (dir y) :=
    dir_fly hr _ hy.pos
  have hl : sample S j (shown S f) .large d (dir y) = _ :=
    shoot_shown hs hd f (dir y)
  rw [outer, Hear.fore, piece, he, hl, here_x hs hd, arg_large]
  exact ray_fore hr (hf.mantle _ hd.1) d.2 _ (gap_pos hs hd) θ (ratio_pos hs hd hy.pos) hy.2

theorem out_pair (hf : S.Mantle ftn j v f) (hs : S.Valid j) :
    S.Mantle 0 j v (outer S j f) ∧
    ∀ d ∈ days S, ∀ y, 0 < srad y →
      corner (S.Q d.1) (outer S j f d.1) d.2 y = Ear.top S.T 0 (inner S j f d.1 d.2) y := by
  have hp := full_seat hf hs
  obtain ⟨ho, he⟩ := hp.large.map (f := outer S j f) (fun _ hd _ => outer_here hf hs hd)
  refine ⟨ho, fun _ hd _ hy => ?_⟩
  rw [he _ hd, inner_eq hs hd]
  exact hp.coordinates hd hy

theorem fore_eq (hr : R.Valid j) (u : TField A) (θ) (h : 1 ≤ xRat R.P.s j x) :
    Hear.fore R.P.s j R.T u θ x = u θ x := by
  rw [Hear.fore, Neck.mute_eq _ _ h]
  exact congrArg _ (ray_self hr x)

theorem out_face (hf : S.Full j v f) (hs : S.Valid j) : S.Front j v (outer S j f) := by
  apply paste hs (.inr rfl) (out_pair hf.mantle hs).1 hf.crop
  intro a ha θ x _ hl
  beta_reduce
  rw [crop_eq _ (beyond hl)]
  exact fore_eq (hs.range _ ha) _ θ ((by norm_num : (1 : K) ≤ 2).trans hl)

theorem gain_fore (hf : S.Full j v f) (hs : S.Valid j)
    (ha : a ∈ S.F.dom) (θ) (hx : x ∈ S.thru ftn)
    (hr : Price r (yRat ftn S.T x)) :
    Price (v+r) (f a θ x - outer S j f a θ x) := by
  have hv := hs.range _ ha
  rcases le_total 1 (xRat (S.range a).P.s j x) with h|h
  · erw [outer, fore_eq hv _ θ h, sub_self]
    exact .zero
  have hm : x ∈ (S.range a).spot ftn j := ⟨hx.1, Price.one.of_le (x_nonneg hv _) h⟩
  obtain ⟨hd, hy, he⟩ := here_exists hs ha hm
  have hg := (full_seat hf.mantle hs).gain .large hd hy (r := r)
    (by rwa [opposite_large hs hd, ← here_y hs hd, he])
  rw [← outer_here hf.mantle hs hd (field_of hs .large hy) θ, shown, he] at hg
  rw [(hf.mantle.mantle _ ha).neutral _ hm]
  exact hg

theorem gain_aft (hf : S.Full j v f) (hs : S.Valid j)
    (ha : a ∈ S.F.dom) (θ) (hx : x ∈ S.thru ftn)
    (hr : Price r (xRat (S.F.plan a).s j x)) :
    Price (v+r) (f a θ x - inlay (S.Q a) (inner S j f a) θ x) := by
  rcases le_or_gt r 0 with h|h
  · exact ((full_price hf hs ha θ hx).sub (root_price (in_face hf.mantle hs) a ha _ _
      (cabin_mem (hs.range _ ha) hx.1))).mono (by linarith only [h])
  have hm : x ∈ (S.range a).spot ftn j := ⟨hx.1, hr.mono h.le⟩
  obtain ⟨hd, hy, he⟩ := here_exists hs ha hm
  have hg := (full_seat hf.mantle hs).gain .small hd hy (r := r)
    (by rwa [opposite_small hs hd, ← here_x hs hd, he])
  rw [← inner_eq hs hd, shown, he] at hg
  rw [(hf.mantle.mantle _ ha).neutral _ hm]
  exact hg

theorem makeSplit : HearMatchAPI.Split where
  fore := out_face
  aft hf := in_face hf.mantle
  corner_fore hu hr t :=
    (out_pair (mantle_single hu.mantle 0) (valid_single hr .zero)).2 ((), t) ⟨trivial, trivial⟩
  fore_eq _ hr θ _ _ := fore_eq hr _ θ
  gain_fore hu hr θ _ hx _ :=
    gain_fore (field_single hu hr (.inl rfl) 0) (valid_single hr .zero) (a := ()) trivial θ hx
  gain_aft hu hr θ _ hx _ :=
    gain_aft (field_single hu hr (.inl rfl) 0) (valid_single hr .zero) (a := ()) trivial θ hx

end Mix
end HearWork

open HearWork.Mix in
theorem makeHearMatchTheory
    [ArcTheory] [ElemTheory] [KmanTheory] [AFTheory]
    [Neck.ExpansionTheory] [Neck.NeckTheory] [Neck.TateTheory] [Neck.FamilyTheory]
    [PaletteTheory] [PhasePaletteTheory] [Box.StepTheory]
    [Kin.BridgeTheory] [Tip.EarTheory] : HearMatchTheory :=
  ⟨makeRoots, makeNotches, makeCorner, makeSplit, makeJoin⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.makeHearMatchTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
