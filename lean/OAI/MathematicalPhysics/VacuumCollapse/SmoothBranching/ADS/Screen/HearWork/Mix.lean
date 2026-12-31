module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearWork.HearRect
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TipEar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearMatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.BridgeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorEllAFTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Station presentation for matching

Part of the implementation of `HearMatchTheory` for ADS qscreen.

On each 'day' (lab time, together with a parameter setting for the
profiles) we use stationary fields in the cabin coordinates, with
two kinds of regularity:

* arcs in the day (along temporal arcs at the strip width, or in
  comoving time along motions);
* holomorphy in the spatial variables on this day.

This common presentation will work for full profiles in the center,
the outer face near the center, the inner face and the common end.
We give the basic change of variables for profiles in the center;
in particular this keeps track of the yaw regularity in oblique axes.

Then, the matching problem at leading order:

* The inner face and corner classes (`Root` and `Notch`) can be
  inserted at the center with their full regularity.
* Their algebra, and extraction from the profiles at the faces to
  leading terms.
* Gain from leading cancellation; a test for recognizing the leading
  term, even up to a certain price.
* Joining face profiles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearWork.Mix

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

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
variable {R : Range} {X RX : Type} [Reps X RX] {S : Scope X}
variable {m : K} {j v : ℝ} {u : TField A} {f : X → TField A}

open scoped ZoomCalc.KGrow
open AxK

variable [Kin.BridgeTheory] [ArcTheory] [ElemTheory] [KmanTheory] [AFTheory]
  [Neck.ExpansionTheory] [Neck.NeckTheory]

variable {x y : KV 4} {r : ℝ} {t ξ : K} {a : X}

section

abbrev Day (X : Type) := X × K

def days (S : Scope X) : Set (Day X) := S.F.dom ×ˢ Set.univ
def width (S : Scope X) (d : Day X) := (S.F.plan d.1).p

inductive Link (S : Scope X) : Day X → Day X → Prop
| period {a t n} (ha : a ∈ S.F.dom) (hn : IntK n) : Link S (a, t) (a, t+K.pi*n)
| sync {a b t r} (h : S.sync a b r) : Link S (a, t) (b, t)

inductive Leg (S : Scope X) : Day X → (K → Day X) → Prop
| time {a : X} {t : K} {f : K → K} (ha : a ∈ S.F.dom) (hf : Arc f)
    (hp : Set.MapsTo f delta (timeDisc (S.F.plan a) t)) :
    Leg S (a, t) (fun z => (a, f z))
| move {i g t} (hp : S.F.paths i g) :
    Leg S (i 0, t) (fun z => (i z, g z t))

def Resolution (S : Scope X) (W : KV 4 → Prop) (d : Day X) (y : KV 4) (r : ℝ) :=
  S.w ≤ r ∨ (width S d ≤ r ∧ W y)

def area (S : Scope X) (D : Day X → KV 4 → Prop) : Set (Day X × KV 4) :=
  {p | p.1 ∈ days S ∧ D p.1 p.2}

structure Seat (S : Scope X) (D : Day X → KV 4 → Prop) (W : KV 4 → Prop) (v : ℝ)
    (g : Day X → KV 4 → A) : Prop where
  joint : LiftsOn (Function.uncurry g) (area S D)
  price {d y} : d ∈ days S → D d y → Price v (g d y)
  sta {d x y} : d ∈ days S → D d x → space x = space y → g d x = g d y
  hol {d y} {r : ℝ} : d ∈ days S → D d y → Resolution S W d y r → Hol (g d) (discAF r y)
  yaw {d y} : d ∈ days S → D d y → Hol (fun φ => g d (rot φ y)) (disc (width S d) 0)
  agree {d d' y} : Link S d d' → D d y → g d y = g d' y
  arc {d i y} : Leg S d i → D d y → Arc (fun z => g (i z) y)

variable {d d' : Day X} {i : K → Day X}

namespace Leg

theorem base (l : Leg S d i) (hs : S.Valid j) : d ∈ days S := by
  cases l with
  | time ha => exact ⟨ha, trivial⟩
  | move hp => exact ⟨hs.family.mapsTo hp zero_mem_delta, trivial⟩

theorem mem (l : Leg S d i) (hs : S.Valid j) {z} (hz : z ∈ delta) : i z ∈ days S := by
  cases l with
  | time ha => exact ⟨ha, trivial⟩
  | move hp => exact ⟨hs.family.mapsTo hp hz, trivial⟩

end Leg

theorem Link.left (h : Link S d d') (hs : S.Valid j) : d ∈ days S := by
  cases h with
  | period ha => exact ⟨ha, trivial⟩
  | sync h => exact ⟨(hs.sync h).left, trivial⟩

theorem Link.right (h : Link S d d') (hs : S.Valid j) : d' ∈ days S := by
  cases h with
  | period ha => exact ⟨ha, trivial⟩
  | sync h => exact ⟨(hs.sync h).right, trivial⟩

theorem Link.axes (h : Link S d d') (hs : S.Valid j) : S.Q d.1 = S.Q d'.1 := by
  cases h with
  | period => rfl
  | sync h => exact (hs.sync h).axes

theorem wgood (hs : S.Valid j) : 0 ≤ S.w := by zprice [hs.width_lo]
theorem buff_pos (hs : S.Valid j) : 0 < S.T := zero_lt_one.trans_le hs.buffer

theorem wp (hs : S.Valid j) (hd : d ∈ days S) : 0 ≤ width S d :=
  p_nonneg (hs.range _ hd.1)

theorem ww (hs : S.Valid j) (hd : d ∈ days S) : width S d ≤ S.w :=
  pw (hs.range _ hd.1)

theorem resolve {W} (hs : S.Valid j) (hd : d ∈ days S) (hr : Resolution S W d y r) : width S d ≤ r :=
  hr.elim ((ww hs hd).trans) And.left

/-! ## Coordinates -/

theorem tiny : 0 < ftn := mon_pos _

theorem transfer (hr : R.Valid j) : Kin.Transfer ftn R.Q :=
  Kin.transfer ⟨tiny, hr.axes⟩

def zoomIn (Q : KMat 3 3) (x : KV 4) : KV 4 :=
  ktx 0 ((2/ftn) • (Qᵀ *ᵥ space x))

def fly (Q : KMat 3 3) (t : K) (y : KV 4) : KV 4 :=
  ktx t ((ftn/2) • (Q *ᵥ space y))

theorem srad_def (y) : srad y = krad (space y) := by rw [krad_def]; rfl

theorem turn (φ y) : rot φ y = ktx (y 0) (turntable φ *ᵥ space y) := by
  ext i
  fin_cases i <;> simp [rot, ktx, sub_eq_add_neg, dotProduct, space, turntable, Fin.sum_univ_succ]

theorem turn_r (φ y) : srad (rot φ y) = srad y := by
  rw [turn, srad_def, srad_def, spatial, krad_rot (turn_orth φ)]

section
variable (hr : R.Valid j)
include hr

theorem lab (y) : Kin.toLab ftn R.Q y = fly R.Q (ftn*y 0) y :=
  (transfer hr).toLab_eq y

theorem cabin (x) : Kin.toCabin ftn R.Q x = ktx (x 0 / ftn) (space (zoomIn R.Q x)) := by
  rw [zoomIn, spatial]
  exact (transfer hr).toCabin_eq x

theorem fly_zoom (x) : fly R.Q (x 0) (zoomIn R.Q x) = x := by
  simpa only [lab hr, cabin hr, fly, spatial, temporal, mul_div_cancel₀ _ tiny.ne'] using (transfer hr).lab_cabin x

theorem fly_cabin (x) : fly R.Q (x 0) (Kin.toCabin ftn R.Q x) = x := by
  simpa only [cabin hr, fly, spatial] using fly_zoom hr x

theorem fly_radius (t y) : rhoDisk (fly R.Q t y) = ftn * srad y := by
  rw [rhoDisk, fly, spatial, krad_smul, krad_rot hr.axes.1, srad_def, abs_of_pos (half_pos tiny)]
  ring

theorem cabin_r (x) : srad (Kin.toCabin ftn R.Q x) = rhoDisk x / ftn := by
  rw [eq_div_iff tiny.ne', mul_comm, ← fly_radius hr (x 0), fly_cabin hr]

theorem zoom_r (x) : srad (zoomIn R.Q x) = rhoDisk x / ftn := by
  rw [eq_div_iff tiny.ne', mul_comm, ← fly_radius hr (x 0), fly_zoom hr]

theorem fly_turn (t φ y) : fly R.Q t (rot φ y) = yawPt R.Q φ (fly R.Q t y) := by
  simp only [fly, turn, spatial, yawPt, yawM, temporal,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, mul_assoc, hr.axes.1, mul_one]

theorem zoom_turn (φ x) : zoomIn R.Q (yawPt R.Q φ x) = rot φ (zoomIn R.Q x) := by
  simp only [zoomIn, turn, spatial, yawPt, yawM, temporal,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← mul_assoc, hr.axes.1, one_mul]

theorem cabin_turn (φ x) : Kin.toCabin ftn R.Q (yawPt R.Q φ x) = rot φ (Kin.toCabin ftn R.Q x) := by
  rw [cabin hr, cabin hr, zoom_turn hr]
  simp only [turn, spatial, temporal]
  rfl

theorem fly_near {y'} (hy : y' ∈ discAF r y) (t) :
    space (fly R.Q t y') ∈ earDisc r (fly R.Q t y) := by
  change High r _ at hy ⊢
  rw [fly_radius hr, fly, spatial, fly, spatial, ← smul_sub, ← Matrix.mulVec_sub]
  have h : High r ((srad y)⁻¹ • (space y' - space y)) := hy.imp fun _ ⟨hq, h⟩ => ⟨hq, fun i => h i.succ⟩
  zprice [axes_price hr, h]

end

theorem ktx_val (v w : KV 3) :
    valZ (v-w) ≤ valZ (ktx 0 v - ktx 0 w) :=
  valZ_le_valZ.mpr fun _ h => by
    intro i
    cases i using Fin.cases with
    | zero => change Price _ ((0 : K)-0); zprice []
    | succ i => exact h i

theorem zoom_near (hr : R.Valid j) {x'} (hy : space x' ∈ earDisc r x) :
    zoomIn R.Q x' ∈ discAF r (zoomIn R.Q x) := by
  change High r _ at hy ⊢
  rw [zoom_r hr]
  have h := ktx_val ((2/ftn) • (R.Qᵀ *ᵥ space x')) ((2/ftn) • (R.Qᵀ *ᵥ space x))
  rw [← smul_sub, ← Matrix.mulVec_sub] at h
  unfold zoomIn
  zprice [axes_price hr, h, hy]

/-! ## Days and scales -/

def base (S : Scope X) (j : ℝ) (d : Day X) : K :=
  b (S.F.plan d.1).s j d.2

theorem base_pos (hs : S.Valid j) (hd : d ∈ days S) : 0 < base S j d :=
  b_pos (hs.range _ hd.1) _

theorem Link.base (h : Link S d d') (hs : S.Valid j) : base S j d = base S j d' := by
  cases h with
  | period ha hn => exact (b_period (hs.range _ ha) _ hn).symm
  | sync h => simp only [Mix.base, (hs.sync h).strip]

theorem Leg.scale (l : Leg S d i) (hs : S.Valid j) : Scale (fun z => Mix.base S j (i z)) := by
  cases l with
  | time ha hf hp => exact b_time_scale (hs.range _ ha) hf hp
  | move hp => exact (Trip.mk hs hp).b_scale _

theorem Leg.same (l : Leg S d i) (hs : S.Valid j) {z} (hz : z ∈ delta) :
    valZ (Mix.base S j (i z)) = valZ (Mix.base S j d) := by
  cases l with
  | time ha hf hp => exact b_same (hs.range _ ha) (hp hz)
  | move hp => exact (Trip.mk hs hp).b_same hz _

/-- Common relative width controlling changes of the scale along this leg. -/
theorem Leg.small (l : Leg S d i) (hs : S.Valid j) :
    ∃ r, width S d ≤ r ∧ ∀ z ∈ delta, width S (i z) ≤ r ∧
      High r (Mix.base S j (i z) / Mix.base S j d - 1) := by
  cases l with
  | @time a t f ha hf hp =>
    refine ⟨_, le_rfl, fun z hz => ⟨le_rfl, ?_⟩⟩
    have h : High (S.F.plan a).p ((f z - t) / (S.F.plan a).s.L t) := hp hz
    simp only [Mix.base, b, mul_div_mul_left _ _ (mon_pos _).ne', width]
    rw [div_sub_one ((hs.family.plan _ ha).strip.pos t).ne']
    zprice [h, L_lip (hs.family.plan _ ha).strip (f z) t]
  | move hp =>
    let q := Trip.mk hs hp
    refine ⟨2, (q.good zero_mem_delta).plan.tier.2.trans (by norm_num), ?_⟩
    intro z hz
    refine ⟨(q.good hz).plan.tier.2.trans (by norm_num), ?_⟩
    simp only [Mix.base, b, mul_div_mul_left _ _ (mon_pos _).ne']
    exact (q.slide.width _ hz).high (by norm_num)

/-! ## Window on a day -/

/-- X on this day. -/
def ratio (S : Scope X) (j : ℝ) (d : Day X) (y : KV 4) : K :=
  ftn * srad y / base S j d

def over (S : Scope X) (m : K) (y : KV 4) : K :=
  m * S.T / (ftn * srad y)

def window (S : Scope X) (m : K) (j : ℝ) (d : Day X) (y : KV 4) : Prop :=
  (0 < ftn * srad y ∧
   (3*m ≤ ftn * srad y ∨ High S.w ((ftn*srad y - 3*m)/(ftn*srad y)))) ∧
  Price 0 (ratio S j d y)

def Wide (S : Scope X) (m : K) (y : KV 4) : Prop := High 0 (over S m y)

def Here (S : Scope X) (d : Day X) : KV 4 → KV 4 := fly (S.Q d.1) d.2

abbrev OnWindow (S : Scope X) (m : K) (j v : ℝ) :=
  Seat (A := A) S (window S m j) (Wide S m) v

variable {z : K}

section
variable (hs : S.Valid j)
include hs

theorem here_mem (hd : d ∈ days S) : Here S d y ∈ (S.range d.1).spot m j ↔ window S m j d y := by
  unfold Here
  change ((_ ∧ _) ∧ Price 0 (_ / _)) ↔ _
  erw [fly_radius (hs.range _ hd.1)]
  rfl

theorem here_y (hd : d ∈ days S) : yRat m S.T (Here S d y) = over S m y := by
  erw [Here, yRat, fly_radius (hs.range _ hd.1)]
  rfl

theorem here_x (hd : d ∈ days S) : xRat (S.F.plan d.1).s j (Here S d y) = ratio S j d y := by
  erw [Here, xRat, fly_radius (hs.range _ hd.1)]
  rfl

theorem focus_of (hd : d ∈ days S) (hr : Resolution S (Wide S m) d y r) :
    ∃ r' ≤ r, Focus (S.range d.1) m (Here S d y) r' := by
  rcases hr with h | ⟨h, hy⟩
  · exact ⟨_, h, .inl rfl⟩
  · exact ⟨_, h, .inr ⟨rfl, (here_y hs hd).symm ▸ hy⟩⟩

theorem near (hd : d ∈ days S) (hy : window S m j d y)
    (hr : Resolution S (Wide S m) d y r) (hx : x ∈ discAF r y) : window S m j d x := by
  have ha := hs.range _ hd.1
  obtain ⟨_, he, hf⟩ := focus_of hs hd hr
  rw [← here_mem hs hd] at hy ⊢
  exact (patch_spot (y := Here S d x) ha hy hf
    ⟨time_self _ _, High.mono (fly_near ha hx d.2) he⟩).1

theorem Link.window (h : Link S d d') (hy : window S m j d y) : window S m j d' y := by
  unfold Mix.window ratio at *
  rwa [← h.base hs]

theorem Leg.window (l : Leg S d i) (hy : window S m j d y) (hz : z ∈ delta) :
    window S m j (i z) y := by
  rcases hy with ⟨h, e⟩
  refine ⟨h, ?_⟩
  unfold ratio at *
  zprice [e, l.same hs hz]

end

theorem window.pos (hy : window S m j d y) : 0 < srad y :=
  pos_of_mul_pos_right hy.1.1 tiny.le

theorem window.rad (hy : window S m j d y) (he : srad x = srad y) : window S m j d x := by
  unfold window ratio
  rwa [he]

theorem over_ftn (S : Scope X) (y) : over S ftn y = S.T / srad y := by
  rw [over, mul_div_mul_left _ _ tiny.ne']

theorem wide_zero : Wide S 0 y := by
  rw [Wide, over, zero_mul, zero_div]
  exact .zero

theorem window_zero : window S 0 j d y ↔ y ∈ punctured ∧ Price 0 (ratio S j d y) :=
  ⟨fun h => ⟨h.pos, h.2⟩, fun h =>
    ⟨⟨mul_pos tiny h.1, .inl (by rw [mul_zero];exact (mul_pos tiny h.1).le)⟩, h.2⟩⟩

theorem threshold {w} (hw : 0 ≤ w) {y} :
    (0 < ftn * srad y ∧
      (3*ftn ≤ ftn*srad y ∨ High w ((ftn*srad y - 3*ftn)/(ftn*srad y)))) ↔ y ∈ extAF w := by
  rw [mul_comm 3, ← mul_sub, mul_div_mul_left _ _ tiny.ne', mul_le_mul_iff_right₀ tiny]
  constructor
  · rintro ⟨hp, h|h⟩
    · exact .inl h
    · right; zprice [hw, h, hp]
  · intro h
    exact ⟨mul_pos tiny (srad_pos hw h), h.imp_right fun g => by zprice [g, hw]⟩

theorem window_ftn (hs : S.Valid j) :
    window S ftn j d y ↔ y ∈ extAF S.w ∧ Price 0 (ratio S j d y) :=
  and_congr_left' (threshold (wgood hs))

theorem cabin_mem (hr : R.Valid j) (hx : x ∈ R.pastScreen ftn) :
    Kin.toCabin ftn R.Q x ∈ extAF R.w := by
  rw [← threshold (w_nonneg hr), cabin_r hr, mul_div_cancel₀ _ tiny.ne']
  exact hx

/-! ## From mantle to station -/

def shown (S : Scope X) (f : X → TField A) (d : Day X) (y : KV 4) : A :=
  f d.1 0 (Here S d y)

theorem show_window (hf : S.Mantle m j v f) (hs : S.Valid j) :
    OnWindow S m j v (shown S f) where
  price hd hy := (hf.mantle _ hd.1).price _ ((here_mem hs hd).mpr hy)
  joint := hf.joint.comp
    (.pair LiftsOn.id.fst.fst (lifts_point LiftsOn.id.fst.snd
      (.smul (.const _) (.mulVec (hs.axes.lifts.comp LiftsOn.id.fst.fst (fun _ h => h.1.1))
        (lifts_space LiftsOn.id.snd)))))
    (fun _ h => ⟨h.1.1, (here_mem hs h.1).mpr h.2⟩)
  sta _ _ e := by simp only [shown, Here, fly, e]
  hol {d y} _ hd hy hr := by
    obtain ⟨_, he, hF⟩ := focus_of hs hd hr
    intro g hg hm
    exact patch_space (hf.mantle _ hd.1) ((here_mem hs hd).mpr hy) hF
      ((Arc.const _).smul (arc_rot (.const _) (fun i => hg i.succ)))
      (fun _ hz => High.mono (fly_near (hs.range _ hd.1) (hm hz) d.2) he)
  yaw hd hy := by
    intro g hg hm
    apply ((hf.mantle _ hd.1).yaw _ ((here_mem hs hd).mpr hy) hg hm).congr
    intro z hz
    exact congrArg (f _ _) (fly_turn (hs.range _ hd.1) _ _ _).symm
  agree h hy := by
    have hx := (here_mem hs (h.left hs)).mpr hy
    cases h with
    | period ha hn => exact ((hf.mantle _ ha).period _ _ hx _ hn).symm
    | sync h =>
      unfold shown
      rw [hf.agree h hx]
      simp only [Here, (hs.sync h).axes]
  arc {d i y} l hy := by
    have hd := l.base hs
    have hx := (here_mem hs hd).mpr hy
    cases l with
    | time ha hf' hp =>
      simpa only [shown, Here, fly, spatial] using (hf.mantle _ ha).time _ hx hf' hp
    | @move i g t hp =>
      let c := (ftn/2) • space y
      have he : ktx t c ∈ (S.range (i 0)).spot m j := by
        refine spot_radius hx ?_ rfl
        simp only [rhoDisk, spatial, c, Here, fly, krad_smul]
        erw [krad_rot (hs.range _ hd.1).axes.1]
      simpa only [shown, Here, fly, c, Matrix.mulVec_smul] using hf.arc hp _ _ he

/-! ## Back to mantle -/

section
variable {g : Day X → KV 4 → A}
    (hs : S.Valid j)
    (hg : OnWindow S m j v g)
    (he : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ (S.range a).spot m j →
      f a θ x = g (a, x 0) (zoomIn (S.Q a) x))

include hs

theorem zoom_mem (ha : a ∈ S.F.dom) (hx : x ∈ (S.range a).spot m j) :
    window S m j (a, x 0) (zoomIn (S.Q a) x) := by
  rw [← here_mem hs ⟨ha, trivial⟩, Here]
  erw [fly_zoom (hs.range _ ha)]
  exact hx

include hg he

theorem back_space (ha : a ∈ S.F.dom) (hx : x ∈ (S.range a).spot m j)
    (hr : Focus (S.range a) m x r) :
    Hol (fun y => f a 0 (ktx (x 0) y)) (earDisc r x) := by
  have hv := hs.range _ ha
  have hw : Resolution S (Wide S m) (a, x 0) (zoomIn (S.Q a) x) r := by
    rcases hr with rfl | ⟨rfl, h⟩
    · exact .inl le_rfl
    · refine .inr ⟨le_rfl, ?_⟩
      erw [Wide, over, zoom_r hv, mul_div_cancel₀ _ tiny.ne']
      exact h
  intro z hz hm
  have ha' : Arc (fun w => zoomIn (S.Q a) (ktx (x 0) (z w))) := by
    simp only [zoomIn, spatial]
    exact arc_point (.const _) ((Arc.const _).smul (arc_rot (.const _) hz))
  refine (hg.hol ⟨ha, trivial⟩ (zoom_mem hs ha hx) hw ha' (fun _ hw' =>
    zoom_near hv (by rw [spatial]; exact hm hw'))).congr fun _ hw' => ?_
  exact (he a ha _ _ (patch_spot hv hx hr (patch_point (time_self _ _) (hm hw'))).1).symm

theorem back_joint : LiftsOn (fun p => f p.1 0 p.2) (cdom S m j) :=
  let hl : LiftsOn (fun a => (S.Q a)ᵀ) S.F.dom := .matrix fun i j => hs.axes.lifts.entry j i
  (hg.joint.comp
    (.pair (.pair LiftsOn.id.fst (LiftsOn.id.snd.apply 0))
      (lifts_point (.const _) (.smul (.const _) (.mulVec
        (hl.comp LiftsOn.id.fst (fun _ h => h.1))
        (lifts_space LiftsOn.id.snd)))))
    (fun _ h => ⟨⟨h.1, trivial⟩, zoom_mem hs h.1 h.2⟩)).congr
    fun _ h => (he _ h.1 _ _ h.2).symm

/-- Criterion for building a mantle, in station coordinates. -/
theorem back
    (hn : ∀ a ∈ S.F.dom, ∀ t n, Neck.Both (gapScale (S.F.plan a).s m S.T j t)
      (ray (S.F.plan a).s j (f a) 0 t n)) :
    S.Mantle m j v f where
  joint := back_joint hs hg he
  mantle a ha := {
    neutral := fun x hx θ => (he a ha _ _ hx).trans (he a ha _ _ hx).symm
    price := fun x hx => (he a ha _ _ hx).symm ▸ hg.price ⟨ha, trivial⟩ (zoom_mem hs ha hx)
    lifts := (back_joint hs hg he).comp (.pair (.const a) .id) (fun _ hx => ⟨ha, hx⟩)
    period := fun t y hx _ hn => by
      rw [he a ha _ _ hx, he a ha _ _ (spot_period (hs.range _ ha) hx hn)]
      simpa only [temporal, zoomIn, spatial] using (hg.agree (.period ha hn) (zoom_mem hs ha hx)).symm
    time := fun x hx _ hz hm =>
      (hg.arc (.time ha hz hm) (zoom_mem hs ha hx)).congr fun _ hw => by
        beta_reduce
        rw [he a ha _ _ (spot_time (hs.range _ ha) hx (hm hw))]
        simp only [zoomIn, spatial, temporal]
    annulus := fun _ hx => back_space hs hg he ha hx (.inl rfl)
    wide := fun _ hx hy => back_space hs hg he ha hx (.inr ⟨rfl, hy⟩)
    yaw := fun x hx φ hz hm =>
      (hg.yaw ⟨ha, trivial⟩ (zoom_mem hs ha hx) hz hm).congr fun z hw => by
        change g _ (rot _ _) = f a _ (yawPt (S.Q a) (φ z) x)
        refine Eq.trans ?_ (he a ha _ _ (yaw_spot (hs.range _ ha) hx (φ z))).symm
        exact congrArg (g _) (zoom_turn (hs.range _ ha) _ _).symm
    neck := hn a ha
  }
  agree h := by
    have hm := hs.sync h
    intro x hx
    rw [he _ hm.left _ _ hx, he _ hm.right _ _ ((spot_sync hm) ▸ hx), ← hm.axes]
    exact hg.agree (.sync h) (zoom_mem hs hm.left hx)
  arc {i F} hp t y hx := by
    have p := Trip.mk hs hp
    have h0 := zoom_mem hs (p.mem zero_mem_delta) (spot_rot (p.orth zero_mem_delta) hx)
    refine (hg.arc (.move hp) h0).congr fun z hz => ?_
    beta_reduce
    rw [he _ (p.mem hz) _ _ (spot_rot (p.orth hz) (p.spot hz hx))]
    simp only [temporal, zoomIn, spatial, Matrix.mulVec_mulVec, p.orth hz, p.orth zero_mem_delta]

end

/-! ## Spatial directions -/

variable {n n' : KS2}

/-- Point at cabin radius z. -/
def pt (n : KS2) (z : K) : KV 4 := ktx 0 (z • n.1)

/-- Direction. -/
def dir (y : KV 4) : KS2 := KSph.toSph (space y)

theorem direction (y) : srad y • (dir y).1 = space y := by
  rw [dir, srad_def, KSph.krad_smul_toSph]

theorem pt_dir (y) : space (pt (dir y) (srad y)) = space y := by
  rw [pt, spatial, direction]

theorem pt_r (n) (hz : 0 < z) : srad (pt n z) = z := by
  rw [srad_def, pt, spatial, krad_smul, KSph.krad_val, mul_one, abs_of_pos hz]

theorem dir_pt (n) (hz : 0 < z) : dir (pt n z) = n := by
  have h := direction (pt n z)
  rw [pt_r n hz, pt, spatial] at h
  exact Subtype.ext (smul_right_injective _ hz.ne' h)

theorem dir_turn (hy : 0 < srad y) (φ) :
    (dir (rot φ y)).1 = turntable φ *ᵥ (dir y).1 := by
  have h := direction (rot φ y)
  rw [turn_r] at h
  apply smul_right_injective _ hy.ne'
  beta_reduce
  rw [h, turn, spatial, ← Matrix.mulVec_smul, direction]

theorem pt_turn (hy : 0 < srad y) (φ z) :
    pt (dir (rot φ y)) z = rot φ (pt (dir y) z) := by
  rw [turn φ (pt _ _), pt, pt, spatial, temporal, Matrix.mulVec_smul, dir_turn hy]

theorem pt_near (hn : n' ∈ kBall r n) (hz : 0 < z) : pt n' z ∈ discAF r (pt n z) := by
  change High r (n'.1 - n.1) at hn
  change High r _
  rw [pt_r n hz]
  have h := ktx_val (z • n'.1) (z • n.1)
  rw [← smul_sub] at h
  unfold pt
  zprice [hn, h, hz]

theorem radial_near {z'} (n : KS2) (hz : 0 < z) (h : High r (z'/z-1)) :
    pt n z' ∈ discAF r (pt n z) := by
  rw [div_sub_one hz.ne'] at h
  change High r _
  rw [pt_r n hz]
  have g := ktx_val (z' • n.1) (z • n.1)
  rw [← sub_smul] at g
  unfold pt
  zprice [g, h, hz, exactPrice_ksph_val n]

theorem val_sr (y) : valZ (srad y) = valZ (space y) := by
  rw [srad_def]
  exact valZ_eq_valZ.mpr fun _ => price_krad_iff

theorem sr_pos (h : srad y ≠ 0) : 0 < srad y :=
  (show 0 ≤ srad y by rw [srad_def]; exact krad_nonneg _).lt_of_ne (Ne.symm h)

theorem near_space (hx : x ∈ discAF r y) :
    High r ((srad y)⁻¹ • (space x - space y)) := by
  change High r _ at hx
  exact hx.imp fun _ ⟨hr, h⟩ => ⟨hr, fun i => h i.succ⟩

theorem near_sr (hx : x ∈ discAF r y) :
    High r ((srad x - srad y)/srad y) := by
  have h : valZ (space x-space y) ≤ valZ (srad x - srad y) := by
    rw [srad_def, srad_def]
    exact valZ_le_valZ.mpr fun _ g => g.krad_sub
  zprice [near_space hx, h]

theorem near_val (hr : 0 ≤ r) (hy : 0 < srad y) (hx : x ∈ discAF r y) :
    valZ (srad x) = valZ (srad y) := by zprice [hr, hy, near_sr hx]

theorem near_pos (hr : 0 ≤ r) (hy : 0 < srad y) (hx : x ∈ discAF r y) :
    0 < srad x :=
  sr_pos (by zprice [hy, near_val hr hy hx])

theorem near_dir (hy : 0 < srad y) (hx : x ∈ discAF r y) :
    dir x ∈ kBall r (dir y) := by
  have e : srad y • ((dir x).1 - (dir y).1) =
      (space x - space y) - (srad x - srad y) • (dir x).1 := by
    rw [smul_sub, sub_smul, direction, direction]
    abel
  change High r ((dir x).1 - (dir y).1)
  zprice [e, near_space hx, near_sr hx, hy, exactPrice_ksph_val (dir x)]

variable {Z RZ : Type} [Reps Z RZ] {U : Set Z}

theorem lifts_pt {n : Z → KS2} {z} (hn : LiftsOn n U) (hz : LiftsOn z U) :
    LiftsOn (fun i => pt (n i) (z i)) U :=
  lifts_point (.const _) (hz.smul hn.ksph_val)

theorem lifts_sr {y : Z → KV 4} (hy : LiftsOn y U) :
    LiftsOn (fun i => srad (y i)) U := by
  simp_rw [srad_def]
  exact HearWork.lifts_krad (lifts_space hy)

theorem lifts_dir {y : Z → KV 4} (hy : LiftsOn y U) (hp : ∀ i ∈ U, 0 < srad (y i)) :
    LiftsOn (fun i => dir (y i)) U :=
  liftsOn_toSph.comp (lifts_space hy) (fun i hi => by
    change space (y i) ≠ 0
    zprice [val_sr (y i), hp i hi])

theorem arc_pt {n : K → KS2} {z} (hn : Arc n) (hz : Arc z) :
    Arc (fun i => pt (n i) (z i)) :=
  arc_point (.const _) (hz.smul hn)

theorem arc_near {x : K → KV 4} (hr : 0 ≤ r) (hy : 0 < srad y)
    (ha : Arc x) (hx : Set.MapsTo x delta (discAF r y)) :
    Scale (fun i => srad (x i)) ∧ Arc (fun i => dir (x i)) := by
  obtain ⟨p, hp⟩ := exists_exact hy.ne'
  have hw (i) (hi : i ∈ delta) : ExactPrice p (space (x i)) := by
    zprice [hp, val_sr (x i), near_val hr hy (hx hi)]
  have hs : Arc (fun i => space (x i)) := fun j => ha j.succ
  exact ⟨⟨by simp_rw [srad_def]; exact hs.krad hw, fun _ hi => near_pos hr hy (hx hi),
    fun hi => (near_val hr hy (hx hi)).trans (near_val hr hy (hx zero_mem_delta)).symm⟩, hs.toSph hw⟩

/-! ## Station rays -/

/-- Cabin radius at X = 1. -/
def spans (S : Scope X) (j : ℝ) (d : Day X) := base S j d / ftn

def gapD (S : Scope X) (m : K) (j : ℝ) (d : Day X) :=
  gapScale (S.F.plan d.1).s m S.T j d.2

def shoot (s : K) (g : KV 4 → A) (n : KS2) (ξ : K) : A := g (pt n (s*ξ))

def look (T : K) (g : KV 4 → A) (n : KS2) (η : K) : A := g (pt n (T/η))

def rotated (Q : KMat 3 3) (n : KS2) := KSph.toSph (Q *ᵥ n.1)

theorem express_ratio (S : Scope X) (j d y) : ratio S j d y = srad y / spans S j d := by
  rw [ratio, spans, div_div_eq_mul_div, mul_comm]

theorem rotated_val {Q} (hQ : Qᵀ * Q = (1 : KMat 3 3)) (n) :
    (rotated Q n).1 = Q *ᵥ n.1 := by
  have h := KSph.krad_smul_toSph (Q *ᵥ n.1)
  rwa [krad_rot hQ, KSph.krad_val, one_smul] at h

theorem rotated_onto {Q} (hQ : Qᵀ * Q = (1 : KMat 3 3)) : Function.Surjective (rotated Q) :=
  fun n => ⟨rotated Qᵀ n, Subtype.ext (by rw [rotated_val hQ, rotated_val (orth_t hQ), invAction hQ])⟩

variable (hs : S.Valid j)
include hs

theorem spans_pos (hd : d ∈ days S) : 0 < spans S j d := div_pos (base_pos hs hd) tiny

theorem gap_ok (hm : Mass m) (hd : d ∈ days S) : Neck.Gap (gapD S m j d) :=
  gap (hs.range _ hd.1) hm _

omit hs in
theorem gap_ftn (S : Scope X) (j d) : gapD S ftn j d = S.T / spans S j d := by
  rw [gapD, gapScale, spans, base, div_div_eq_mul_div, mul_comm]

omit hs in
theorem gap_zero (S : Scope X) (j d) : gapD S 0 j d = 0 := by
  rw [gapD, gapScale, zero_mul, zero_div]

theorem gap_pos (hd : d ∈ days S) : 0 < gapD S ftn j d := by
  rw [gap_ftn]; exact div_pos (buff_pos hs) (spans_pos hs hd)

/-- The two parametrizations along a ray are reflections in the gap. -/
theorem reflect_radius (hd : d ∈ days S) (η) :
    spans S j d * (gapD S ftn j d / η) = S.T / η := by
  rw [← mul_div_assoc, gap_ftn, mul_div_cancel₀ _ (spans_pos hs hd).ne']

theorem look_eq (hd : d ∈ days S) (g : KV 4 → A) (n) :
    look S.T g n = fun η => shoot (spans S j d) g n (gapD S ftn j d / η) :=
  funext fun _ => by rw [look, shoot, reflect_radius hs hd]

theorem ratio_pos (hd : d ∈ days S) (hy : 0 < srad y) : 0 < ratio S j d y := by
  rw [express_ratio]; exact div_pos hy (spans_pos hs hd)

theorem ray_coord (hd : d ∈ days S) (n ξ) :
    rayPt (S.F.plan d.1).s j d.2 (rotated (S.Q d.1) n) ξ =
      Here S d (pt n (spans S j d * ξ)) := by
  have h : (S.Q d.1)ᵀ * _ = 1 := (hs.range _ hd.1).axes.1
  rw [rayPt, Here, fly, pt, spatial, Matrix.mulVec_smul, smul_smul, rotated_val h, spans, base]
  congr 2
  field_simp [tiny.ne']

theorem ray_ratio (hd : d ∈ days S) (n) (hp : 0 < ξ) :
    ratio S j d (pt n (spans S j d * ξ)) = ξ := by
  rw [express_ratio, pt_r n (mul_pos (spans_pos hs hd) hp),
    mul_div_cancel_left₀ _ (spans_pos hs hd).ne']

theorem shoot_shown (hd : d ∈ days S) (f : X → TField A) (n) :
    shoot (spans S j d) (shown S f d) n =
      ray (S.F.plan d.1).s j (f d.1) 0 d.2 (rotated (S.Q d.1) n) :=
  funext fun _ => congrArg _ (ray_coord hs hd n _).symm

theorem shown_both (hf : S.Mantle m j v f) (hd : d ∈ days S) (n) :
    Neck.Both (gapD S m j d) (shoot (spans S j d) (shown S f d) n) := by
  rw [shoot_shown hs hd]; exact (hf.mantle _ hd.1).neck _ _

theorem ray_window (hd : d ∈ days S) (n) (hξ : ξ ∈ Neck.belt (gapD S m j d)) :
    window S m j d (pt n (spans S j d * ξ)) ∧ Wide S m (pt n (spans S j d * ξ)) := by
  rw [← here_mem hs hd, Wide, ← here_y hs hd, ← ray_coord hs hd]
  have hr := hs.range _ hd.1
  exact ⟨(ray_mem hr _ hξ).1, (ray_y hr _ _ hξ.1).symm ▸ hξ.2.2⟩

theorem ray_inner (hd : d ∈ days S) (n) (hξ : ξ ∈ Neck.belt (gapD S ftn j d)) :
    window S ftn j d (pt n (S.T/ξ)) ∧ Wide S ftn (pt n (S.T/ξ)) := by
  rw [← reflect_radius hs hd]
  exact ray_window hs hd n (Neck.belt_reflect (gap_pos hs hd) hξ)

theorem back' {g} (hg : OnWindow S m j v (A := A) g)
    (he : ∀ d ∈ days S, ∀ y, window S m j d y → ∀ θ,
      f d.1 θ (Here S d y) = g d y)
    (hn : ∀ d ∈ days S, ∀ n,
      Neck.Both (gapD S m j d) (shoot (spans S j d) (g d) n)) :
    S.Mantle m j v f := by
  refine back hs hg ?_ ?_
  · intro a ha θ x hx
    have h := he _ ⟨ha, trivial⟩ _ (zoom_mem hs ha hx) θ
    unfold Here at h
    erw [fly_zoom (hs.range _ ha)] at h
    exact h
  · intro a ha t n
    have hd : (a, t) ∈ days S := ⟨ha, trivial⟩
    obtain ⟨n', rfl⟩ := rotated_onto (hs.range _ ha).axes.1 n
    apply (hn _ hd n').congr
    intro ξ hξ
    exact ((congrArg (f a 0) (ray_coord hs hd n' ξ)).trans
      (he _ hd _ (ray_window hs hd n' hξ).1 0)).symm

omit hs in
theorem sta_of {k : KV 4 → A} (h : StationaryAt k x) (e : space x = space y) :
    k x = k y := by
  have g := h (y 0 - x 0)
  change k (ktx _ (space x)) = _ at g
  rw [add_sub_cancel, e, parts] at g
  exact g.symm

omit hs in
theorem of_sta {k : KV 4 → A} (h : ∀ y, space x = space y → k x = k y) :
    StationaryAt k x :=
  fun _ => (h _ (spatial _ _).symm).symm

theorem station_eq (hd : d ∈ days S) (f : X → TField A) (n) :
    station (S.Q d.1) (f d.1) d.2 n = fun z => shown S f d (pt n z) := by
  funext z
  unfold station
  erw [lab (hs.range _ hd.1), temporal, mul_div_cancel₀ _ tiny.ne']
  simp only [shown, Here, pt, fly, spatial, Scope.range]

omit hs in
theorem here_to (hr : R.Valid j) (t y) :
    space (Kin.toCabin ftn R.Q (fly R.Q t y)) = space y := by
  simpa only [lab hr, temporal, mul_div_cancel₀ _ tiny.ne', fly, spatial] using
    congrArg space ((transfer hr).cabin_lab (ktx (t/ftn) (space y)))

omit hs

/-! ## Day bell -/

structure Chime (S : Scope X) (v : ℝ) (k : Day X → A) : Prop where
  joint : LiftsOn k (days S)
  price {d : Day X} : d ∈ days S → Price v (k d)
  agree {d d' : Day X} : Link S d d' → k d = k d'
  arc {d : Day X} {i : K → Day X} : Leg S d i → Arc (fun z => k (i z))

theorem chime {k : X → K → A} (hk : S.Bell v k) : Chime S v (Function.uncurry k) where
  joint := hk.rings.lifts
  price hd := hk.rings.price _ hd.1 _
  agree he := by
    cases he with
    | period ha hn => exact ((hk.rings.bell _ ha).period _ _ hn).symm
    | sync h => exact congrFun (hk.agree h) _
  arc l := by
    cases l with
    | time ha hf hp => exact (hk.rings.bell _ ha).hol _ hf hp
    | move hp => exact hk.rings.arc hp _

variable {k : Day X → A}

theorem Chime.bell (hk : Chime S v k) : S.Bell v (fun a t => k (a, t)) where
  rings := {
    bell := fun _ ha => ⟨fun _ => hk.price ⟨ha, trivial⟩,
      hk.joint.comp (.pair (.const _) .id) (fun _ _ => ⟨ha, trivial⟩),
      fun _ _ hf hp => hk.arc (.time ha hf hp),
      fun _ _ hn => (hk.agree (.period ha hn)).symm⟩
    lifts := hk.joint
    arc := fun hp _ => hk.arc (.move hp)
  }
  agree h := funext fun _ => hk.agree (.sync h)

theorem Chime.add {k'} (hk : Chime S v k) (hk' : Chime S v k') :
    Chime S v (fun d => k d + k' d) :=
  ⟨hk.joint.add hk'.joint, fun h => (hk.price h).add (hk'.price h),
    fun h => congrArg₂ _ (hk.agree h) (hk'.agree h), fun l => (hk.arc l).add (hk'.arc l)⟩

theorem Chime.smul {q} {a : Day X → K} (ha : Chime S q a) (hk : Chime S v k) :
    Chime S (q+v) (fun d => a d • k d) :=
  ⟨ha.joint.smul hk.joint, fun h => (ha.price h).smul (hk.price h),
    fun h => congrArg₂ _ (ha.agree h) (hk.agree h), fun l => (ha.arc l).smul (hk.arc l)⟩

theorem Chime.linear {C D : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    [Reps C D] [AddCommGroup D] [Module ℝ D] [RepsCart C D]
    (hk : Chime S v k) (L : A →ₗ[K] C) (hL : Cheap L) :
    Chime S v (fun d => L (k d)) :=
  ⟨hk.joint.linear L, fun h => hL.applies (hk.price h), fun h => congrArg _ (hk.agree h),
    fun l => (hk.arc l).linear L⟩

include hs

theorem Chime.congr (hk : Chime S v k) {k'} (h : Set.EqOn k k' (days S)) :
    Chime S v k' :=
  ⟨hk.joint.congr h, fun hd => h hd ▸ hk.price hd,
    fun a => (h (a.left hs)).symm.trans ((hk.agree a).trans (h (a.right hs))),
    fun l => (hk.arc l).congr (fun _ hz => h (l.mem hs hz))⟩

end

variable [Neck.TateTheory] [Neck.FamilyTheory] [Tip.EarTheory]

variable {d d' : Day X} {i : K → Day X} {n : KS2} {z : K}
    {g g' : X → K → KV 4 → A}

theorem tuned (hr : R.Valid j) : Tuned R.w R.P.p R.T :=
  ⟨p_nonneg hr, pw hr, hr.buffer⟩

/-! ## Notch (common-end profile) -/

variable {C D : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    [Reps C D] [AddCommGroup D] [Module ℝ D] [RepsCart C D]

theorem notch_bell {k : X → K → A} (hk : S.Bell v k) :
    S.Notch v (fun a t _ => k a t) :=
  ⟨fun _ _ _ => .const _, fun _ _ => hk,
    hk.rings.lifts.comp (.pair LiftsOn.id.fst LiftsOn.id.snd.fst)
      (fun _ h => ⟨h.1, trivial⟩)⟩

theorem notch_zero : S.Notch v (fun _ _ _ => (0 : A)) :=
  notch_bell (k := fun _ _ => 0) ⟨.const .zero, fun _ => rfl⟩

theorem notch_add (h : S.Notch v g) (h' : S.Notch v g') :
    S.Notch v (fun a t y => g a t y + g' a t y) :=
  ⟨fun a ha t => (h.note a ha t).add (h'.note a ha t),
    fun y hy => ((chime (h.bell y hy)).add (chime (h'.bell y hy))).bell,
    h.joint.add h'.joint⟩

theorem notch_linear (h : S.Notch v g) (L : A →ₗ[K] C) (hL : Cheap L) :
    S.Notch v (fun a t y => L (g a t y)) :=
  ⟨fun a ha t => (h.note a ha t).linear L,
    fun y hy => ((chime (h.bell y hy)).linear L hL).bell, h.joint.linear L⟩

theorem notch_price (h : S.Notch v g) (a) (ha : a ∈ S.F.dom) (t y) (hy : y ∈ punctured) :
    Price v (g a t y) :=
  (h.bell y hy).rings.price a ha t

theorem reprice_bell {q} {k : X → K → A} (hk : S.Bell v k)
    (hp : ∀ a ∈ S.F.dom, ∀ t, Price q (k a t)) : S.Bell q k :=
  ⟨hk.rings.reprice hp, hk.agree⟩

variable [PaletteTheory] [PhasePaletteTheory] [Box.StepTheory]

theorem turn_near {φ} (hφ : φ ∈ disc r 0) (y) :
    rot φ y ∈ discAF r y := by
  have h := ktx_val (turntable φ *ᵥ space y) (space y)
  have e : ktx 0 (turntable φ *ᵥ space y) - ktx 0 (space y) = rot φ y - y := by
    rw [turn]
    ext i
    cases i using Fin.cases with
    | zero => simp only [Pi.sub_apply, temporal, sub_self]
    | succ i => rfl
  have hdiff : turntable φ *ᵥ space y - space y = (turntable φ - 1) *ᵥ space y := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [e, hdiff] at h
  change High _ _
  rcases hφ with ⟨q, hq, hφ⟩
  zprice [turn_price hφ, hq, val_sr y, h]

theorem yaw_auto {k : KV 4 → A} (hr : 0 ≤ r) (h : Hol k (discAF r y)) :
    Hol (fun φ => k (rot φ y)) (disc r 0) := by
  intro φ ha hm
  have he : Arc (fun z => rot (φ z) y) := by
    simp_rw [turn]
    refine arc_point (.const _) (arc_rot (arc_turn ha ?_) (.const _))
    intro z hz
    zprice [hm hz, hm zero_mem_delta, hr]
  exact h he fun _ hz => turn_near (hm hz) y

theorem notch_root (h : S.Notch v g) (hs : S.Valid j) : S.Root v g where
  ear a ha t := (h.note a ha t).ear (tuned (hs.range _ ha))
  yaw a ha t _ hy := yaw_auto (p_nonneg (hs.range _ ha))
    ((h.note a ha t).hol _ (srad_pos (wgood hs) hy))
  bell y hy := h.bell y (srad_pos (wgood hs) hy)
  joint := h.joint.mono fun _ hp => ⟨hp.1, trivial, srad_pos (wgood hs) hp.2.2⟩

/-- Build a mantle from a stationary profile good on a fixed cabin domain. -/
theorem constant_domain {U : Set (KV 4)} (hs : S.Valid j)
    (hw : ∀ {d y}, window S m j d y → y ∈ U)
    (hb : ∀ y ∈ U, S.Bell v (fun a t => g a t y))
    (hj : LiftsOn (fun p => g p.1 p.2.1 p.2.2) (S.F.dom ×ˢ (Set.univ ×ˢ U)))
    (ht : ∀ a ∈ S.F.dom, ∀ t y, y ∈ U → StationaryAt (g a t) y)
    (hh : ∀ a ∈ S.F.dom, ∀ t y, y ∈ U → ∀ r,
      Resolution S (Wide S m) (a, t) y r → Hol (g a t) (discAF r y))
    (hy : ∀ a ∈ S.F.dom, ∀ t y, y ∈ U →
      Hol (fun φ => g a t (rot φ y)) (disc (S.F.plan a).p 0))
    (hn : ∀ d ∈ days S, ∀ n, Neck.Both (gapD S m j d) (shoot (spans S j d) (g d.1 d.2) n)) :
    S.Mantle m j v (fun a => inlay (S.Q a) (g a)) := by
  have hz : OnWindow S m j v (Function.uncurry g) := {
    joint := hj.comp (.pair LiftsOn.id.fst.fst (.pair LiftsOn.id.fst.snd LiftsOn.id.snd))
      (fun _ h => ⟨h.1.1, trivial, hw h.2⟩)
    price := fun hd h => (hb _ (hw h)).rings.price _ hd.1 _
    sta := fun hd h => sta_of (ht _ hd.1 _ _ (hw h))
    hol := fun hd h => hh _ hd.1 _ _ (hw h) _
    yaw := fun hd h => hy _ hd.1 _ _ (hw h)
    agree := fun l h => (chime (hb _ (hw h))).agree l
    arc := fun l h => (chime (hb _ (hw h))).arc l
  }
  exact back' hs hz (fun d hd y h _ =>
    (hz.sta hd h (here_to (hs.range _ hd.1) d.2 y).symm).symm) hn

theorem note_ray {k : KV 4 → A} {s} (hk : Note r 0 k) (hs : 0 < s) (n) :
    Neck.End (shoot s k n) ∧
    ∀ ξ, 0 < ξ → Neck.coeff 0 (shoot s k n) 0 (K.log ξ) = shoot s k n ξ := by
  obtain ⟨c, hc, h⟩ := hk.tone n
  let u (z) := c (K.log s + z)
  have hu : Neck.Tate u := hc.comp (.add (.const _) .id) (fun _ hz => (Price.log _).add hz)
  have he (ξ) (hξ : 0 < ξ) : u (K.log ξ) = shoot s k n ξ := by
    simpa only [K.log_mul hs.ne' hξ.ne', zpow_zero, one_smul] using! (h _ (mul_pos hs hξ)).symm
  have ha := hu.both_log .zero
  have he' : Set.EqOn (fun ξ => u (K.log ξ)) (shoot s k n) (Neck.belt 0) := fun _ hx => he _ hx.1
  exact ⟨ha.congr he', fun _ hξ => by
    rw [← ha.coeff_congr he', hu.coeff_log .zero _ (.log _), ite_eq_left rfl, he _ hξ]⟩

theorem notch_introduce (h : S.Notch v g) (hs : S.Valid j) :
    S.Mantle 0 j v (fun a => inlay (S.Q a) (g a)) :=
  constant_domain hs (fun hw => hw.pos) h.bell h.joint
    (fun a ha t => (h.note a ha t).sta)
    (fun a ha t _ hy _ hr => ((h.note a ha t).hol _ hy).mono (discAF_mono (resolve hs ⟨ha, trivial⟩ hr) _))
    (fun a ha t _ hy => yaw_auto (p_nonneg (hs.range _ ha)) ((h.note a ha t).hol _ hy))
    (fun d hd n => by rw [gap_zero]; exact (note_ray (h.note _ hd.1 _) (spans_pos hs hd) n).1)

theorem makeNotches : HearMatchAPI.Notches where
  price h _ := notch_price h
  congr h hs he := ⟨fun a ha t =>
    (h.note a ha t).congr (p_nonneg (hs.range _ ha)) (fun _ hy => he a ha t _ hy),
    fun y hy => ((chime (h.bell y hy)).congr hs (fun _ hd => he _ hd.1 _ _ hy)).bell,
    h.joint.congr (fun _ hp => he _ hp.1 _ _ hp.2.2)⟩
  reprice h _ hp := {h with bell := fun y hy => reprice_bell (h.bell y hy) (fun a ha t => hp a ha t _ hy)}
  of_bell _ := notch_bell
  zero _ := notch_zero
  add h h' _ := notch_add h h'
  sub h h' _ := by
    simp only [sub_eq_add_neg]
    exact notch_add h (notch_linear h' (-LinearMap.id) (fun _ h => h.neg))
  smul h h' _ := ⟨fun a ha t => (h.note a ha t).smul (h'.note a ha t),
    fun y hy => ((chime (h.bell y hy)).smul (chime (h'.bell y hy))).bell, h.joint.smul h'.joint⟩
  linear h _ := notch_linear h
  coord h _ i := notch_linear h _ (cheap_readout i)
  of_coord _ h := put_together notch_zero notch_add fun i => notch_linear (h i)
  root := notch_root
  introduce := notch_introduce

/-! ## Root (inner face) -/

theorem root_zero (hs : S.Valid j) : S.Root v (fun _ _ _ => (0 : A)) :=
  notch_root notch_zero hs

theorem root_price (h : S.Root v g) (a) (ha : a ∈ S.F.dom) (t y) (hy : y ∈ extAF S.w) :
    Price v (g a t y) :=
  (h.bell y hy).rings.price a ha t

theorem root_add (h : S.Root v g) (h' : S.Root v g') :
    S.Root v (fun a t y => g a t y + g' a t y) :=
  ⟨fun a ha t => (h.ear a ha t).add (h'.ear a ha t),
    fun a ha t y hy => (h.yaw a ha t y hy).add (h'.yaw a ha t y hy),
    fun y hy => ((chime (h.bell y hy)).add (chime (h'.bell y hy))).bell, h.joint.add h'.joint⟩

theorem root_linear (h : S.Root v g) (L : A →ₗ[K] C) (hL : Cheap L) :
    S.Root v (fun a t y => L (g a t y)) :=
  ⟨fun a ha t => (h.ear a ha t).linear L,
    fun a ha t y hy => (h.yaw a ha t y hy).linear L,
    fun y hy => ((chime (h.bell y hy)).linear L hL).bell, h.joint.linear L⟩

theorem ear_look (T) (k : KV 4 → A) (n) : Ear.ray T 0 k n = look T k n := by
  ext
  rw [Ear.ray, neg_zero, zpow_zero, one_smul]
  rfl

theorem ear_end {w p T} {k : KV 4 → A} (h : Ear w p T 0 k) (n) :
    Neck.End (look T k n) := by
  rw [← ear_look]; exact h.neck n

theorem root_introduce (h : S.Root v g) (hs : S.Valid j) :
    S.Mantle ftn j v (fun a => inlay (S.Q a) (g a)) := by
  refine constant_domain hs (fun hw => ((window_ftn hs).mp hw).1) h.bell h.joint
    (fun a ha t => (h.ear a ha t).sta) ?_ h.yaw ?_
  · rintro a ha t y hy r (hr | ⟨hr, hg⟩)
    · exact ((h.ear a ha t).reg.hol y hy).mono (discAF_mono hr _)
    · rw [Wide, over_ftn] at hg
      exact ((h.ear a ha t).wide y hy hg).mono (discAF_mono hr _)
  · intro d hd n
    have hk := ear_end (h.ear _ hd.1 d.2) n
    have hb := hk.restrict_end (gap_ok hs (.inl rfl) hd)
    rw [look_eq hs hd] at hb
    refine (hb.reflect (gap_pos hs hd)).congr (fun ξ _ => ?_)
    beta_reduce
    rw [div_div_cancel₀ (gap_pos hs hd).ne']

include B in
theorem bound_zero {w} {k : KV 4 → A}
    (hp : ∀ y ∈ extAF w, Price v (k y)) :
    BoundAF w 0 (-((0 : ℤ) : ℝ)) v k := by
  apply BoundAF.of_val
  intro y hy s _; simpa using hp y hy

theorem regroup {D : Set (KV 4)} {g : Day X → KV 4 → A}
    (h : LiftsOn (fun p => g p.1 p.2) (days S ×ˢ D)) :
    LiftsOn (fun p => g (p.1, p.2.1) p.2.2) (S.F.dom ×ˢ (Set.univ ×ˢ D)) :=
  h.comp (.pair (.pair LiftsOn.id.fst LiftsOn.id.snd.fst) LiftsOn.id.snd.snd)
    (fun _ hp => ⟨⟨hp.1, trivial⟩, hp.2.2⟩)

theorem package_notch (g : Day X → KV 4 → A)
    (hn : ∀ d ∈ days S, Note (width S d) 0 (g d))
    (hj : LiftsOn (fun p => g p.1 p.2) (days S ×ˢ punctured))
    (hp : ∀ d ∈ days S, ∀ y ∈ punctured, Price v (g d y))
    (he : ∀ {d d'}, Link S d d' → ∀ y ∈ punctured, g d y = g d' y)
    (ha : ∀ {d i}, Leg S d i → ∀ y ∈ punctured, Arc (fun z => g (i z) y)) :
    S.Notch v (fun a t => g (a, t)) :=
  ⟨fun a h t => hn (a, t) ⟨h, trivial⟩, fun y hy => Chime.bell (k := fun d => g d y)
    ⟨hj.comp (.pair .id (.const y)) (fun _ hd => ⟨hd, hy⟩),
      fun hd => hp _ hd _ hy, fun l => he l _ hy, fun l => ha l _ hy⟩,
    regroup (g := g) hj⟩

theorem root_top (h : S.Root v g) (hs : S.Valid j) :
    S.Notch v (fun a t => Ear.top S.T 0 (g a t)) := by
  have ht : Tuned S.w S.w S.T := ⟨wgood hs, le_rfl, hs.buffer⟩
  have hh (d) (hd : d ∈ days S) : Ear S.w S.w S.T 0 (Function.uncurry g d) :=
    (h.ear _ hd.1 _).mono (tuned (hs.range _ hd.1)) ht le_rfl (ww hs hd)
      (by rw [div_self (buff_pos hs).ne']; exact .one) le_rfl
  have hj := Ear.lifts_top ht hh
    (h.joint.comp (.pair LiftsOn.id.fst.fst (.pair LiftsOn.id.fst.snd LiftsOn.id.snd))
      (fun _ hp => ⟨hp.1.1, trivial, hp.2⟩))
  exact package_notch (fun d => Ear.top S.T 0 (Function.uncurry g d))
    (fun _ hd => (h.ear _ hd.1 _).note_top (tuned (hs.range _ hd.1))) hj
    (fun _ hd _ hy => by
      simpa using! (hh _ hd).price_top ht (bound_zero (root_price h _ hd.1 _)) _ hy)
    (fun l _ hy => (hh _ (l.left hs)).top_congr ht (fun _ hx => (chime (h.bell _ hx)).agree l) hy)
    (fun l => Ear.arc_top ht (fun _ hz => hh _ (l.mem hs hz))
      (fun _ hx => (chime (h.bell _ hx)).arc l))

theorem ext_turn {w} (hy : y ∈ extAF w) (φ) : rot φ y ∈ extAF w := by
  change 3 ≤ _ ∨ High _ (_ - _)
  rwa [turn_r]

theorem makeRoots : HearMatchAPI.Roots where
  price h _ := root_price h
  congr h hs he := ⟨fun a ha t =>
      (h.ear a ha t).congr (tuned (hs.range _ ha)) (fun _ hy => he a ha t _ hy),
    fun a ha t y hy => (h.yaw a ha t y hy).congr (fun _ _ => he a ha t _ (ext_turn hy _)),
    fun y hy => ((chime (h.bell y hy)).congr hs (fun _ hd => he _ hd.1 _ _ hy)).bell,
    h.joint.congr (fun _ hp => he _ hp.1 _ _ hp.2.2)⟩
  reprice h _ hp := {h with bell := fun y hy => reprice_bell (h.bell y hy) (fun a ha t => hp a ha t _ hy)}
  of_bell hs h := notch_root (notch_bell h) hs
  zero := root_zero
  add h h' _ := root_add h h'
  sub h h' _ := by
    simp only [sub_eq_add_neg]
    exact root_add h (root_linear h' (-LinearMap.id) (fun _ h => h.neg))
  smul h h' _ := ⟨fun a ha t => (h.ear a ha t).smul (h'.ear a ha t),
    fun a ha t y hy => (h.yaw a ha t y hy).smul (h'.yaw a ha t y hy),
    fun y hy => ((chime (h.bell y hy)).smul (chime (h'.bell y hy))).bell, h.joint.smul h'.joint⟩
  linear h _ := root_linear h
  coord h _ i := root_linear h _ (cheap_readout i)
  of_coord hs h := put_together (root_zero hs) root_add fun i => root_linear (h i)
  top := root_top
  introduce := root_introduce

/-! ## Corner from a front

There are two ways to restrict to positive radial powers:
using X as variable, or using cabin radius (a very small rescaling of X).
The former gives the sharp price gain. The latter is used for the
day-regularity of the coefficient, so we test on *fixed* cabin radii.
-/

variable {p : Day X → KV 4 → A}

def localRay (k : KV 4 → A) (n : KS2) (r : K) : A :=
  k (pt n r)

def leading (k : KV 4 → A) (y : KV 4) : A :=
  Neck.coeff 0 (localRay k (dir y)) 0 (K.log (srad y))

theorem leading_shown (hs : S.Valid j) (hd : d ∈ days S) (f : X → TField A) :
    leading (shown S f d) = corner (S.Q d.1) (f d.1) d.2 := by
  funext y
  rw [corner, station_eq hs hd]; rfl

theorem spans_inv (hs : S.Valid j) (hd : d ∈ days S) : Price 0 (spans S j d)⁻¹ := by
  have h := (gap_ok hs (.inl rfl) hd).2
  rw [gap_ftn] at h
  zprice +sign [h, hs.buffer]

theorem front_pt (hs : S.Valid j) (hd : d ∈ days S) (n) (hx : ξ ∈ Neck.belt 0) :
    window S 0 j d (pt n ξ) := by
  rw [window_zero, express_ratio]
  change 0 < _ ∧ _
  rw [pt_r n hx.1]
  exact ⟨hx.1, by zprice [hx.2.1, spans_inv hs hd]⟩

theorem local_scale (k : KV 4 → A) {s : K} (hs : 0 < s) (n) :
    localRay k n = fun ξ => shoot s k n (s⁻¹ * ξ) :=
  funext fun _ => by rw [shoot, mul_inv_cancel_left₀ hs.ne'];rfl

theorem leading_scale {k : KV 4 → A} {s : K} (hs : 0 < s) (hp : Price 0 s⁻¹)
    (hk : Neck.End (shoot s k (dir y))) (hy : 0 < srad y) :
    leading k y = Neck.coeff 0 (shoot s k (dir y)) 0 (K.log (srad y / s)) := by
  rw [leading, local_scale k hs]
  have h := hk.coeff_scale_end (inv_pos.mpr hs) hp 0 (.log (srad y))
  rw [pow_zero, one_smul, ← K.log_mul (inv_pos.mpr hs).ne' hy.ne', ← div_eq_inv_mul] at h
  exact h

structure FrontSeat (S : Scope X) (j v : ℝ) (p : Day X → KV 4 → A) : Prop where
  valid : S.Valid j
  seat : OnWindow S 0 j v p
  end_ray {d : Day X} : d ∈ days S → ∀ n, Neck.End (shoot (spans S j d) (p d) n)

theorem front_seat (hf : S.Mantle 0 j v f) (hs : S.Valid j) :
    FrontSeat S j v (shown S f) :=
  ⟨hs, show_window hf hs, fun hd n => by
    simpa only [gap_zero] using shown_both hs hf hd n⟩

namespace FrontSeat

variable (hp : FrontSeat S j v p)
include hp

theorem loc (hd : d ∈ days S) (n) : Neck.End (localRay (p d) n) := by
  have hs := spans_pos hp.valid hd
  rw [local_scale _ hs]
  exact (hp.end_ray hd n).scale_end (inv_pos.mpr hs) (spans_inv hp.valid hd)

theorem coeff_eq (hd : d ∈ days S) (hy : 0 < srad y) :
    leading (p d) y =
      Neck.coeff 0 (shoot (spans S j d) (p d) (dir y)) 0 (K.log (ratio S j d y)) := by
  rw [express_ratio]
  exact leading_scale (spans_pos hp.valid hd) (spans_inv hp.valid hd) (hp.end_ray hd _) hy

theorem price (hd : d ∈ days S) (y) : Price v (leading (p d) y) :=
  (hp.loc hd (dir y)).price_coeff (fun _ hx => hp.seat.price hd (front_pt hp.valid hd _ hx)) 0 _

theorem arc (l : Leg S d i) (y) : Arc (fun z => leading (p (i z)) y) :=
  Neck.arc_coeff (fun _ hz => hp.loc (l.mem hp.valid hz) (dir y))
    (fun _ hx => hp.seat.arc l (front_pt hp.valid (l.base hp.valid) _ hx)) _ _

theorem agree (h : Link S d d') (y) : leading (p d) y = leading (p d') y := by
  have hd := h.left hp.valid
  have e := (hp.loc hd (dir y)).coeff_congr (g := localRay (p d') (dir y))
    (fun _ hx => hp.seat.agree h (front_pt hp.valid hd _ hx))
  rw [leading, leading, e]

omit hp in
theorem lifts_eval {Z Z' : Type} [Reps Z Z'] {U : Set Z} {w : Z → K} {q : Z → K → A}
    (hh : ∀ i ∈ U, Neck.End (q i))
    (hl : LiftsOn (Function.uncurry q) (U ×ˢ Neck.belt 0))
    (hw : LiftsOn w U) (hne : ∀ i ∈ U, w i ≠ 0) :
    LiftsOn (fun i => Neck.coeff 0 (q i) 0 (K.log (w i))) U :=
  (Neck.lifts_coeff (.const _) hh hl (.inr (fun _ _ => rfl)) 0).comp
    (.pair .id (hw.log hne)) (fun _ hi => ⟨hi, .log _⟩)

theorem lifts {Z Z' : Type} [Reps Z Z'] {U : Set Z} {d : Z → Day X} {y : Z → KV 4}
    (hd : LiftsOn d U) (hm : Set.MapsTo d U (days S))
    (hy : LiftsOn y U) (hc : ∀ z ∈ U, 0 < srad (y z)) :
    LiftsOn (fun z => leading (p (d z)) (y z)) U :=
  lifts_eval (fun _ hz => hp.loc (hm hz) _)
    (hp.seat.joint.comp (.pair (hd.comp LiftsOn.id.fst (fun _ h => h.1))
      (lifts_pt ((lifts_dir hy hc).comp LiftsOn.id.fst (fun _ h => h.1)) LiftsOn.id.snd))
      (fun _ h => ⟨hm h.1, front_pt hp.valid (hm h.1) _ h.2⟩))
    (lifts_sr hy) (fun _ hz => (hc _ hz).ne')

theorem hol (hd : d ∈ days S) (hy : 0 < srad y) :
    Hol (leading (p d)) (discAF (width S d) y) := by
  intro x ha hm
  obtain ⟨hs, hdir⟩ := arc_near (wp hp.valid hd) hy ha hm
  obtain ⟨_, he⟩ := hs.exact_all
  exact Neck.arc_coeff_eval (fun _ _ => hp.loc hd _) (fun _ hξ =>
    (hp.seat.hol hd (front_pt hp.valid hd (dir y) hξ)
      (.inr ⟨le_rfl, wide_zero⟩)) (arc_pt hdir (.const _))
      (fun _ hz => pt_near (near_dir hy (hm hz)) hξ.1)) hs.arc he _

theorem note (hd : d ∈ days S) : Note (width S d) 0 (leading (p d)) where
  lifts := hp.lifts (.const d) (fun _ _ => hd) .id (fun _ h => h)
  hol _ hy := hp.hol hd hy
  sta _ _ := of_sta (fun _ e => by rw [leading, leading, dir, dir, srad_def, srad_def, e])
  bounded := ⟨v, fun x _ => by simpa using hp.price hd x⟩
  tone n := ⟨_, (hp.loc hd n).tate_coeff 0, fun r hr => by
    change leading _ (pt n r) = _
    rw [leading, dir_pt n hr, pt_r n hr, zpow_zero, one_smul]⟩

theorem notch : S.Notch v (fun a t => leading (p (a, t))) :=
  package_notch _ (fun _ hd => hp.note hd)
    (hp.lifts LiftsOn.id.fst (fun _ h => h.1) LiftsOn.id.snd (fun _ h => h.2))
    (fun _ hd y _ => hp.price hd y)
    (fun l y _ => hp.agree l y)
    (fun l y _ => hp.arc l y)

theorem gain (hd : d ∈ days S) (hy : window S 0 j d y) (hr : Price r (ratio S j d y)) :
    Price (v+r) (p d y - leading (p d) y) := by
  rcases le_or_gt r 0 with h | h
  · zprice [hp.seat.price hd hy, hp.price hd y, h]
  have he : p d y = shoot (spans S j d) (p d) (dir y) (ratio S j d y) := by
    rw [shoot, express_ratio, mul_div_cancel₀ _ (spans_pos hp.valid hd).ne']
    exact hp.seat.sta hd hy (pt_dir y).symm
  rw [hp.coeff_eq hd hy.pos, he]
  apply (hp.end_ray hd (dir y)).price_sub_log_end _
    (Neck.mem_belt_zero.mpr ⟨ratio_pos hp.valid hd hy.pos, hr.high h⟩) hr
  exact fun _ hx => hp.seat.price hd (ray_window hp.valid hd _ (by rwa [gap_zero])).1

/-- Leading estimate by a single window test. -/
theorem test (hd : d ∈ days S) {q} {k : KV 4 → A} (hk : Note (width S d) 0 k)
    (hr : 0 < r)
    (ht : ∀ y, window S 0 j d y → ExactPrice r (ratio S j d y) → Price q (p d y - k y))
    (hy : 0 < srad y) :
    Price q (leading (p d) y - k y) := by
  have hs := spans_pos hp.valid hd
  have hx := ratio_pos hp.valid hd hy
  obtain ⟨he, he'⟩ := note_ray hk hs (dir y)
  have hc := he' _ hx
  have h : shoot (spans S j d) k (dir y) (ratio S j d y) = k y := by
    rw [shoot, express_ratio, mul_div_cancel₀ _ hs.ne']
    exact (sta_of (hk.sta y hy) (pt_dir y).symm).symm
  have ha := hp.end_ray hd (dir y)
  rw [hp.coeff_eq hd hy, ← (hc.trans h), ← ha.coeff_sub he]
  have hb : mon r ∈ Neck.belt 0 := Neck.mem_belt_zero.mpr ⟨mon_pos r, (Price.mon _).high hr⟩
  rw [← one_smul K (Neck.coeff _ _ _ _), ← Neck.monom_zero (0 : K) (mon r)]
  refine (ha.sub he).window hb ?_ _ _
  intro z hz
  have hg := Neck.belt_window hb hz
  refine ht _ (ray_window hp.valid hd _ (by rwa [gap_zero])).1 ?_
  rw [ray_ratio hp.valid hd _ hg.1]
  zprice [hz]

end FrontSeat

theorem corner_notch (hf : S.Mantle 0 j v f) (hs : S.Valid j) :
    S.Notch v (fun a => corner (S.Q a) (f a)) :=
  letI := makeNotches
  (front_seat hf hs).notch.congr hs (fun _ ha t _ _ =>
    congrFun (leading_shown (d := (_, t)) hs ⟨ha, trivial⟩ _) _)

theorem here_exists (hs : S.Valid j) (ha : a ∈ S.F.dom) (hx : x ∈ (S.range a).spot m j) :
    let d := (a, x 0)
    let y := Kin.toCabin ftn (S.Q a) x
    d ∈ days S ∧ window S m j d y ∧ Here S d y = x := by
  intro d y
  have hd : d ∈ days S := ⟨ha, trivial⟩
  have he : Here S d y = x := fly_cabin (hs.range _ ha) x
  rw [← here_mem hs hd, he]
  exact ⟨hd, hx, rfl⟩

theorem corner_gain_scope (hf : S.Mantle 0 j v f) (hs : S.Valid j) (ha : a ∈ S.F.dom)
    (θ) (hx : x ∈ (S.range a).spot 0 j)
    (hp : Price r (xRat (S.F.plan a).s j x)) :
    Price (v+r) (f a θ x - inlay (S.Q a) (corner (S.Q a) (f a)) θ x) := by
  obtain ⟨hd, hy, he⟩ := here_exists hs ha hx
  have h := (front_seat hf hs).gain hd hy (r := r) (by rwa [← here_x hs hd, he])
  rw [leading_shown hs hd, shown, he] at h
  rw [(hf.mantle _ ha).neutral x hx]
  exact h

theorem corner_gain (hu : R.Mantle 0 j v u) (hr : R.Valid j) (θ)
    (hx : x ∈ R.spot 0 j) (hp : Price r (xRat R.P.s j x)) :
    Price (v+r) (u θ x - inlay R.Q (corner R.Q u) θ x) :=
  corner_gain_scope (mantle_single hu 0) (valid_single hr .zero) (a := ()) trivial θ hx hp

theorem corner_test (hu : R.Mantle 0 j v u) (hr : R.Valid j)
    {q d} {k : KV 4 → A} (hk : Note R.P.p 0 k) (h : 0 < d) (t)
    (ht : ∀ x ∈ R.spot 0 j, x 0 = t → ExactPrice d (xRat R.P.s j x) →
      Price q (u 0 x - k (Kin.toCabin ftn R.Q x)))
    (y) (hy : y ∈ punctured) :
    Price q (corner R.Q u t y - k y) := by
  have hs := valid_single hr Price.zero
  have hd : ((), t) ∈ days (R.single 0) := ⟨trivial, trivial⟩
  have htest := (front_seat (mantle_single hu 0) hs).test (y := y) (q := q) hd hk h
  rw [leading_shown hs hd] at htest
  refine htest ?_ hy
  intro y hy hp
  rw [sta_of (hk.sta y hy.pos) (here_to hr t y).symm]
  rw [← here_x hs hd] at hp
  exact ht _ ((here_mem hs hd).mpr hy) rfl hp

theorem station_end (hu : R.Mantle 0 j v u) (hr : R.Valid j) (t n) :
    Neck.End (station R.Q u t n) := by
  have hs := valid_single hr Price.zero
  have hd : ((), t) ∈ days (R.single 0) := ⟨trivial, trivial⟩
  have he := station_eq hs hd (fun _ => u) n
  exact he.symm ▸ (front_seat (mantle_single hu 0) hs).loc hd n

theorem bulk_station (hu : R.Mantle 0 j v u) (hr : R.Valid j)
    (hb : (hot R.P j).Bulk R.k u) (t n z) (hz : Price 0 z) :
    Neck.coeff 0 (station R.Q u t n) 0 z = u 0 (ktx t 0) := by
  let y (r : K) := (ftn/2) • (R.Q *ᵥ (r • n.1))
  let x r := ktx t (y r)
  have e : station R.Q u t n = fun r => u 0 (x r) := by
    funext r
    rw [station, lab hr, fly, spatial, temporal, mul_div_cancel₀ _ tiny.ne']
  have e0 : x 0 = ktx t 0 := by simp [x, y]
  rw [e, ← e0]
  have he (r) : rhoDisk (x r) = ftn * |r| := by
    rw [rhoDisk]
    unfold x y
    rw [spatial, krad_smul, krad_rot hr.axes.1, krad_smul, KSph.krad_val,
      abs_of_pos (half_pos tiny)]
    ring
  refine ((Neck.Both.coeff_of_arc (f := fun r => u 0 (x r)) ?_ ?_ 0 hz).trans (coeffZ_zero _))
  · have hh := hb.regularZ.hol (0, x 0) ⟨trivial, tube_high (by rw [he]; zprice [])⟩
    have ha : Arc x := arc_point (.const _) ((Arc.const _).smul
      (arc_rot (.const _) (Arc.id.smul (.const _))))
    rw [kBall_prod] at hh
    refine hh ((Arc.const 0).pair ha) fun r hr' => ⟨?_, ?_⟩
    · change High _ ((0 : Phase)-0); zprice []
    · change High _ (x r - x 0)
      rw [e0]
      have hy : High (2*R.k) (y r) := by
        unfold y
        zprice [hr.ceiling, axes_price hr, exactPrice_ksph_val n, hr']
      rcases hy with ⟨p, hp, hy⟩
      refine ⟨p, hp, fun i => ?_⟩
      cases i using Fin.cases with
      | zero => change Price p (t-t); zprice []
      | succ i => change Price _ (y r i - 0); rw [sub_zero]; exact hy i
  · obtain ⟨p, hp⟩ := exists_price (u 0 (x 0))
    refine ⟨min v p, fun r h => ?_⟩
    by_cases h0 : r = 0
    · exact h0 ▸ hp.mono (min_le_right ..)
    have hr0 : 0 < rhoDisk (x r) := by rw [he]; exact mul_pos tiny (abs_pos.mpr h0)
    refine (hu.price (x r) ⟨⟨hr0, .inl (by rw [mul_zero]; exact hr0.le)⟩, ?_⟩).mono (min_le_left ..)
    rw [xRat, he]
    zprice [h, inv_b hr (x r 0), j_lt hr, hr.ceiling]

/-! ## Removing one order -/

def Hollow (S : Scope X) (f : X → TField A) : Prop :=
  ∀ a ∈ S.F.dom, ∀ t y, y ∈ punctured → corner (S.Q a) (f a) t y = 0

theorem hollow_price (hf : S.Mantle 0 j v f) (hs : S.Valid j) (he : Hollow S f)
    (ha : a ∈ S.F.dom) (θ) (hx : x ∈ (S.range a).spot 0 j) :
    Price v ((xRat (S.F.plan a).s j x)⁻¹ • f a θ x) ∧
    Price (v-j-S.F.k) ((rhoDisk x)⁻¹ • f a θ x) := by
  have hr := hs.range _ ha
  have hb : 0 < b (S.F.plan a).s j (x 0) := b_pos hr _
  have hp : Price (-j-S.F.k) (b (S.F.plan a).s j (x 0))⁻¹ := inv_b hr _
  have hx' : 0 < xRat (S.F.plan a).s j x := div_pos hx.1.1 hb
  obtain ⟨_, hr'⟩ := exists_exact hx'.ne'
  obtain ⟨_, hy, _⟩ := here_exists hs ha hx
  have hg := corner_gain_scope hf hs ha θ hx hr'.price
  rw [inlay, he _ ha _ _ hy.pos, sub_zero] at hg
  constructor
  · zprice [hg, hr']
  · unfold xRat at hr'
    zprice [hg, hr', hb, hp]

theorem base_chime (hs : S.Valid j) : Chime S 0 (base S j) :=
  ⟨lifts_b hs LiftsOn.id.fst (fun _ h => h.1) LiftsOn.id.snd,
    fun hd => (high_b (hs.range _ hd.1) _).price, fun l => l.base hs, fun l => (l.scale hs).arc⟩

theorem corner_remove (hf : S.Mantle 0 j v f) (hs : S.Valid j) (he : Hollow S f) :
    S.Mantle 0 j v (fun a θ x => (xRat (S.F.plan a).s j x)⁻¹ • f a θ x) := by
  have h := mantle_smul (mantle_bell hs (.inr rfl) (base_chime hs).bell)
    (mantle_div_rho hf hs (fun _ ha _ hx => (hollow_price hf hs he ha 0 hx).2)) hs
  simp only [smul_smul, base, ← div_eq_mul_inv] at h
  simp only [xRat, inv_div]
  refine { h with mantle := fun a ha => { h.mantle a ha with price := fun _ hx => ?_ } }
  simpa only [xRat, inv_div] using (hollow_price hf hs he ha 0 hx).1

theorem remove_front (hf : S.Front j v f) (hs : S.Valid j) (he : Hollow S f) :
    S.Front j (v - j - S.F.k) (fun a θ x => (rhoDisk x)⁻¹ • f a θ x) := by
  refine div_rho hf hs ?_
  intro a ha θ x hx
  by_cases h : High 0 (xRat (S.range a).P.s j x)
  · exact (hollow_price hf.mantle hs he ha θ ⟨(field_thru _ _ hx).1, h.price⟩).2
  · exact ((inv_lit (hs.range _ ha) h).smul ((eval hf hs a ha).price θ x hx)).mono
      (by simp only [Scope.range]; exact le_of_eq (by ring))

theorem makeCorner : HearMatchAPI.Corner where
  notch := corner_notch
  gain h hr θ _ hx _ hp := corner_gain h hr θ hx hp
  test_corner hu hr := corner_test hu hr
  add_corner h h' hr t y _ := (station_end h hr t (dir y)).coeff_add (station_end h' hr t _) _ _
  linear_corner h hr L t y _ := (station_end h hr t (dir y)).coeff_linear L _ _
  smul_corner h h' hr t y _ := (station_end h hr t (dir y)).coeff_zero_smul (station_end h' hr t _) _
  bulk_corner h hr hb t _ _ := bulk_station h hr hb t _ _ (.log _)
  remove := corner_remove
  remove_front := remove_front
  radial hs hm _ hl hp hh := Radial.field ⟨hl, hp, hh⟩ hs hm

/-! ## Joining -/

theorem join_full (hf : S.Front j v f) (hg : S.Root v g) (hs : S.Valid j) :
    S.Full j v (fun a => Hear.join (S.F.plan a).s j S.T (S.Q a) (f a) (g a)) :=
  letI := makeCoreAlgebra
  field_add ((refocus_mass hs).field hf) (cut hs (.inl rfl)
    ((root_introduce hg hs).sub
      (root_introduce (notch_root (root_top hg hs) hs) hs) hs (.inl rfl))) hs

theorem full_price (hf : S.Full j v f) (hs : S.Valid j) (ha : a ∈ S.F.dom) (θ) (hx : x ∈ S.thru ftn) :
    Price v (f a θ x) :=
  let hu := eval hf hs _ ha
  extrap_price (hs.range _ ha) (.inl rfl) hu θ (hu.price θ) hx

theorem y_cabin (hr : R.Valid j) (x) :
    yRat ftn R.T x = R.T / srad (Kin.toCabin ftn R.Q x) := by
  rw [cabin_r hr, yRat, div_div_eq_mul_div, mul_comm]

theorem look_mem {w} {T : K} (hT : 1 ≤ T) (n) (hx : ξ ∈ Neck.belt 0) :
    pt n (T/ξ) ∈ extAF w := by
  left
  rw [pt_r n (div_pos (zero_lt_one.trans_le hT) hx.1)]
  kgrow [hT, hx.1, hx.2.1]

theorem top_look {T : K} (hT : 0 < T) (k : KV 4 → A) (hy : 0 < srad y) :
    Ear.top T 0 k y = Neck.coeff 0 (look T k (dir y)) 0 (K.log (T/srad y)) := by
  rw [Ear.top, zpow_zero, one_smul, Ear.leading, ear_look, K.log_div hT.ne' hy.ne'];rfl

theorem root_gain (h : S.Root v g) (hs : S.Valid j)
    (ha : a ∈ S.F.dom) (t) (hy : y ∈ extAF S.w) (hp : Price r (S.T / srad y)) :
    Price (v+r) (g a t y - Ear.top S.T 0 (g a t) y) := by
  have hr := srad_pos (wgood hs) hy
  rcases le_or_gt r 0 with h'|h'
  · exact ((root_price h a ha t _ hy).sub
      (notch_price (root_top h hs) a ha t y hr)).mono (by linarith only [h'])
  have he : g a t y = look S.T (g a t) (dir y) (S.T/srad y) := by
    rw [look, div_div_cancel₀ (buff_pos hs).ne']
    exact sta_of ((h.ear a ha t).sta y hy) (pt_dir y).symm
  rw [top_look (buff_pos hs) _ hr, he]
  exact (ear_end (h.ear a ha t) (dir y)).price_sub_log_end
    (fun _ hx => root_price h a ha t _ (look_mem hs.buffer _ hx))
    (Neck.mem_belt_zero.mpr ⟨div_pos (buff_pos hs) hr, hp.high h'⟩) hp

theorem makeJoin : HearMatchAPI.Join where
  join := join_full
  join_outer _ hg hs a ha _ x hx _ hp := by
    rw [Hear.join, add_sub_cancel_left]
    have hr := hs.range _ ha
    have h := root_gain hg hs ha (x 0) (cabin_mem hr hx.1) ((y_cabin hr x) ▸ hp)
    exact ((Price.one.sub (mask_price _ _ _)).smul h).mono (le_of_eq (zero_add _).symm)
  join_inner hf hg hs a ha θ x hx q hp he := by
    have hr := hs.range _ ha
    rcases le_or_gt q _ with h|h
    · exact ((full_price (join_full hf hg hs) hs ha θ hx).sub
        (root_price hg a ha _ _ (cabin_mem hr hx.1))).mono h
    · rw [Hear.join, mask_zero (hp.high (sub_pos.mpr h)), sub_zero, one_smul, add_sub_assoc,
        sub_right_comm, sub_self, zero_sub, ← sub_eq_add_neg]
      exact ((corner_gain_scope hf.mantle hs ha θ
        ⟨⟨hx.1.1, .inl (by rw [mul_zero]; exact hx.1.1.le)⟩, (hp.high (sub_pos.mpr h)).price⟩ hp).mono
        (le_of_eq (add_sub_cancel _ _).symm)).sub_trans he

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearWork.Mix
