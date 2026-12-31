module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.BoothBooster
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stitch.Stitch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Reading the axial tape

We pass from fields in the axial sector to amplitudes and
check the properties of this encoding, including detection on
the Cartesian side using prices of amplitudes. We do the lifting
check using wider reading masks that will also be available on synthesis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

open scoped XPay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide E.Place Pict
open scoped Matrix Classical ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

namespace SetUp

variable {p : SetUp}

variable {f g : Braid} {n : Spot} {c : p.S.Clause} {w : Air}

theorem OK.label_roi (h : p.OK) (s : p.Sitting c n) :
    (p.stagePlate c).chart (stub (p.label c n)) ∈ p.b.roi ↔
    p.t.b.pocketChart n.q ∈ p.b.roi := by
  let z := stub (p.label c n)
  have e := congrFun ((h.geometry c).slice_eq (h.chair_site s).1) 2
  rw [h.chair_port s, starPt_x] at e
  have l : p.t.b.level ((p.stagePlate c).chart z) =
      p.t.b.level (p.t.b.pocketChart n.q) :=
    (Door.level_chart h.regular (h.shelf_pocket (h.site_core (h.label_on s)).shelf)).trans
      (e.trans (Door.level_chart h.regular (h.shelf_pocket s.1.shelf)).symm)
  exact iff_of_eq (congrArg (fun x => Fuzzy p.b.goal x ∧ Fuzzy x (2*p.b.z.dial.Ldiam)) l)

/-! ### Algebra -/

variable (p) in
theorem code_zero (i) : p.code i 0 = 0 := by
  funext c w; rw [code]; split
  · rw [read, orbit_zero, boost_eq, Pi.zero_apply, dress, wrap_zero, smul_zero]; rfl
  rfl

variable (p) in
theorem code_add (i f g) :
    p.code i (f+g) = p.code i f + p.code i g := by
  funext c w; simp only [Pi.add_apply, code]
  split
  · simp only [read, orbit_add, boost_eq, Pi.add_apply, dress, wrap_add, smul_add]
  rw [add_zero]

variable (p) in
theorem code_sub (i f g) :
    p.code i (f-g) = p.code i f - p.code i g := by
  funext c w; simp only [Pi.sub_apply, code]
  split
  · simp only [read, orbit_sub, boost_eq, Pi.sub_apply, dress, wrap_sub, smul_sub]
  rw [sub_zero]

theorem code_support (i) (z : p.code i f c w ≠ 0) : p.OnAir c w :=
  by_contra fun b => z (ite_eq_right b)

omit [Request] [Design] [Forecast] in
theorem orbit_symm (s : Symm f) (τ v r j X) : (orbit f τ v r j X).IsSymm :=
  Matrix.ext fun i j => congrArg (fun g => fourierCoeffZ g _)
    (funext fun _ => (s _ X).apply i j)

theorem code_symm (s : Symm f) (i c w) : (p.code i f c w).IsSymm := by
  rw [code]; split
  · rw [read, boost_eq]
    exact (wrap_symm _ _ (orbit_symm s ..)).smul _
  exact Matrix.isSymm_zero

/-! ### Occupancy -/

theorem AxHard.core_note (t : p.AxHard f) (h : p.OK)
    (s : p.Shelf n.q) {j} (z : p.noteAt f j n ≠ 0) : p.Core n.q := by
  by_contra b; apply z
  rw [noteAt, orbit_mat,
    show (fun u => f (strand n.τ n.v (p.shift n) u) (p.t.b.pocketChart n.q)) =
        (fun _ => 0) from funext fun _ => t.outside h s b _,
    fourierCoeffZ_zero]

theorem AxHard.note_slot (t : p.AxHard f)
    (s : p.Core n.q) (v : p.View n) {A} (u : p.Uses A f)
    {j} (i : IntK j) (z : p.noteAt f j n ≠ 0) :
    ∃ c, Stage.Letter.ink c ∈ A ∧ p.S.ax c = j ∧ p.Sitting c n := by
  have w : p.Allowed A n j := by
    by_contra b; apply z; exact Matrix.ext fun i₁ i₂ =>
      by_contra fun k => b ((u i₁ i₂).allowed s.shelf i k)
  obtain ⟨a, x, e, l⟩ := v.allowed w
  cases a with
  | ink c => exact ⟨_, x, e, s, l⟩
  | _ =>
    change 0 = j at e
    exact (z (by rw [← e, noteAt, t.mean]; rfl)).elim

theorem AxHard.slot (t : p.AxHard f) (s : p.Core n.q) (v : p.View n)
    {j} (i : IntK j) (z : p.noteAt f j n ≠ 0) :
    ∃ c, p.S.ax c = j ∧ p.Sitting c n :=
  let ⟨_, _, a⟩ := t.note_slot s v t.uses i z
  ⟨_, a⟩

theorem OK.every (h : p.OK) (k) {X} (b : X ∈ p.field) :
    ∃ n ζ, p.Core n.q ∧ p.View n ∧ p.t.b.pocketChart n.q = X ∧
      ∀ {f}, p.Tone f → p.song f n ζ = f k X := by
  obtain ⟨q, (s : p.Core _), rfl⟩ := b
  let n := p.pose (pass k) ![sky k 0, sky k 2] q
  obtain ⟨m, e, v⟩ := h.view (n := n) s.shelf
  have c := h.chart_also (n := n) s.shelf e
  refine ⟨_, sky k 1, h.core_also (n := n) s e, v, c, fun t => ?_⟩
  rw [song, c]
  obtain ⟨j, r, i, l, rfl⟩ := e
  rw [show ![(p.deck n j r).τ, sky k 1, (p.deck n j r).v] = sky k from
    funext fun a => by fin_cases a <;> rfl]
  have a := t.period (sky k) (p.shift n) (h.shift_deck n i l)
  rw [add_sub_cancel, show p.shift n = pass k from pose_shift .., key_eta] at a
  rw [a]; rfl

/-! ### Prices -/

omit [Request] [Design] [Forecast] in
theorem Tune.price [FourierTheory] {g} (t : Tune g) {r q : ℝ}
    (s : ∀ j, IntK j → lineCoeff g j ≠ 0 → Price r j)
    (w : ∀ j, IntK j → Price q (lineCoeff g j)) (ζ) :
    Price (q + min r 0) (g ζ) := by
  intro i l
  let f := fun u => g u i l
  have a : Card.Regular f := t i l
  have c j (e : CartInt j) (z : Card.coeff f j ≠ 0) : Price r j :=
    s j (cartInt_k.mp e) (fun b => z (by dsimp [f]; rw [← lineCoeff_entry, b]; rfl))
  have k j (e : CartInt j) : Price q (Card.coeff f j) := by
    dsimp only [f]
    rw [← lineCoeff_entry]
    exact w j (cartInt_k.mp e) i l
  change Price _ (f ζ)
  rw [← a.synth_coeff (by exact ⟨_, c⟩), Card.synth]
  have one : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = 1; simp
  simpa [one] using price_synthZ (a.lifts_coeff.mono (Set.subset_univ _)) c k (ζ/(2*K.pi))

variable [Pane.Factory]

namespace OK

variable (h : p.OK)
include h

theorem price_send (s : p.Sitting c n) (i) {q x} (w : Price q x) :
    Price (q - 600*p.t.db) (p.send i c n x) := by
  rw [send, note, ← KC.wave_neg]
  have d : 0 ≤ (p.stagePlate c).d := show 0 ≤ p.t.db by xpay p.t.y.pos []
  exact ((Price.wave _).smul (price_dress (h.stage_law c) d
    (h.chair_site s).1 w i true)).mono (zero_add _).symm.le

theorem price_take (s : p.Sitting c n) (i) {q x} (w : Price q x) :
    Price (q - 600*p.t.db) (p.take i c n x) :=
  ((Price.wave _).smul (price_dress (h.stage_law c)
    (show 0 ≤ p.t.db by xpay p.t.y.pos [])
    (h.chair_site s).1 w i false)).mono (zero_add _).symm.le

end OK

variable [FourierTheory]

namespace AxHard

variable (t : p.AxHard f) (h : p.OK)
include t h

theorem price_to {r} (l : p.OnAir c w)
    (g : ∀ k, Price r (f k (p.t.b.pocketChart (p.visit c w).q))) (i) :
    Price (r-p.freight) (p.code i f c w) := by
  rw [code_visit h l]
  exact (h.price_send (h.sit_visit l) i (orbit_price_at t.lifts g _ _ _ _)).mono
    (sub_le_sub_left (by xpay p.t.y.pos []) _)

theorem priced (i) {r} (g : Price r f) : Price (r-p.freight) (p.code i f) := by
  intro c w
  by_cases l : p.OnAir c w
  · exact t.price_to h l (fun _ => g _ _) i
  rw [code, ite_eq_right l]; exact .zero

theorem priced_roi (i) {r} (g : p.ROI r f) : p.AirROI (r-p.freight) (p.code i f) := by
  intro c w e
  by_cases l : p.OnAir c w
  · have d := h.label_roi (h.sit_visit l)
    rw [h.visit_label l] at d
    exact t.price_to h l (fun _ => g _ _ (d.mp e)) i
  rw [code, ite_eq_right l]; exact .zero

theorem price_from {r} {i} (s : p.Core n.q) (v : p.View n)
    (g : ∀ c, p.Sitting c n → Price r (p.code i f c (p.label c n))) (ζ) :
    Price (r-p.freight) (p.song f n ζ) := by
  refine ((t.tune h s.shelf).price
    (r := -1.03 * fast p.t.y) (q := r - 600*p.t.db) ?_ ?_ ζ).mono ?_
  · intro j a
    rw [← noteAt_eq]
    intro z
    obtain ⟨c, rfl, _⟩ := t.slot s v a z
    exact h.ax_price (.ink c)
  · intro j a
    rw [← noteAt_eq]
    by_cases z : p.noteAt f j n = 0
    · rw [z]; exact Price.zero
    obtain ⟨c, rfl, b⟩ := t.slot s v a z
    have w := h.price_take b i (g c b)
    rwa [t.code_at h i b, h.take_send b] at w
  · rw [min_eq_left (by xpay p.t.y.pos [])]
    have e : 600*p.t.db + 1.03 * fast p.t.y ≤ p.freight := by xpay p.t.y.pos []
    linarith only [e]

theorem cost {i r} (g : Price r (p.code i f)) : Price (r-p.freight) f := by
  intro k X
  by_cases b : X ∈ p.field
  · obtain ⟨n, ζ, s, v, _, e⟩ := h.every k b
    rw [← e t.toTone]
    exact t.price_from h s v (fun _ _ => g _ _) _
  rw [t.off b]; exact Price.zero

theorem cost_roi {i r} (g : p.AirROI r (p.code i f)) : p.ROI (r-p.freight) f := by
  intro k X x
  by_cases b : X ∈ p.field
  · obtain ⟨n, ζ, s, v, rfl, e⟩ := h.every k b
    rw [← e t.toTone]
    exact t.price_from h s v (fun _ a => g _ _ ((h.label_roi a).mpr x)) _
  rw [t.off b]; exact Price.zero

end AxHard

/-! ### Badges -/

namespace OK

variable (h : p.OK)
include h

theorem targets (t : p.AxHard f) (i A) :
    p.Targets A (p.code i f) ↔ p.Uses A f := by
  constructor
  · intro b a l
    refine { t.uses a l with allowed := ?_ }
    intro n j s k nz
    have z : p.noteAt f j n ≠ 0 := fun e => nz (congrArg (· a l) e)
    obtain ⟨m, e, v⟩ := h.view s
    have c := h.core_also (t.core_note h s z) e
    rw [← t.note_also h s e] at z
    obtain ⟨d, rfl, s⟩ := t.slot c v k z
    refine allowed_iff.mpr ⟨.ink d, b d (fun y => z ?_), rfl, m, e, s.2⟩
    apply h.send_injective s i
    rw [← t.code_at h i s, y, send, dress, wrap_zero, smul_zero, Pi.zero_apply]
  intro u c z
  obtain ⟨w, b⟩ := Function.ne_iff.mp z
  have a := code_support i b
  rw [code_visit h a] at b
  have nz : p.noteAt f (p.S.ax c) (p.visit c w) ≠ 0 := by
    intro x
    apply b; rw [x, send, dress, wrap_zero, smul_zero, Pi.zero_apply]
  by_contra k
  have s := h.sit_visit a
  exact nz (Matrix.ext fun i j => by_contra fun n =>
    k ((u i j).member h s.1.shelf (On.here s.2) n))

end OK

/-! ### Conjugate pairs -/

namespace OK

variable (h : p.OK)
include h

section
omit [FourierTheory] [Pane.Factory]

theorem sit_flip (s : p.Sitting c n) : p.Sitting (p.S.flip c) n :=
  ⟨s.1, here_ink.mpr (h.book.at_flip s.atSite)⟩

theorem chair_flip (c n) : p.chair (p.S.flip c) n = p.chair c n := by
  unfold chair; rw [h.pane_flip]

theorem label_flip (c n) : p.label (p.S.flip c) n = p.label c n := by
  unfold label; rw [h.chair_flip]

theorem note_flip (c n) : p.note (p.S.flip c) n = conj (p.note c n) := by
  simp [note_eq, h.pane_flip, h.book.roster.flip_phase]

theorem send_bar (i c n x) :
    p.send i (p.S.flip c) n (bar x) = bar (p.send i c n x) := by
  rw [send, send, h.note_flip, h.chair_flip, bar_smul, map_inv₀, dress, dress, bar_wrap]
  unfold stagePlate; rw [h.book.roster.flip_ray]

end

/-- Reading the pair condition at a sitting. -/
theorem pair_sit (t : p.AxHard f) (u : p.AxHard g) (s : p.Sitting c n) (i) :
    bar (p.code i f c (p.label c n)) = p.code i g (p.S.flip c) (p.label c n) ↔
    bar (p.noteAt f (p.S.ax c) n) = p.noteAt g (-p.S.ax c) n := by
  rw [t.code_at h i s, ← h.send_bar, ← h.label_flip c n, u.code_at h i (h.sit_flip s),
    (h.send_injective (h.sit_flip s) i).eq_iff, h.book.roster.flip_ax]

theorem pair (t : p.AxHard f) (u : p.AxHard g) (i) :
    p.Pair (p.code i f) (p.code i g) ↔ Pict.Pair f g := by
  constructor
  · intro r k X a b
    by_cases x : X ∈ p.field
    · obtain ⟨n, ζ, s, v, _, e⟩ := h.every k x
      rw [← e t.toTone, ← e u.toTone]
      refine congrFun (((t.tune h s.shelf a b).conj).unique (u.tune h s.shelf a b) ?_) ζ
      have slot c (d : p.Sitting c n) := (h.pair_sit t u d i).mp (Matrix.ext fun _ _ => r ..)
      intro j z
      rw [Card.coeff_conj, ← lineCoeff_entry, ← lineCoeff_entry, ← noteAt_eq, ← noteAt_eq]
      suffices bar (p.noteAt f (-j) n) = p.noteAt g j n from congrArg (· a b) this
      by_cases y : p.noteAt g j n ≠ 0
      · obtain ⟨c, rfl, d⟩ := u.slot s v z y
        simpa [h.book.roster.flip_ax] using slot _ (h.sit_flip d)
      by_cases w : p.noteAt f (-j) n ≠ 0
      · obtain ⟨c, l, d⟩ := t.slot s v z.neg w
        simpa [l] using slot _ d
      rw [not_ne_iff.mp w, not_ne_iff.mp y]
      exact Matrix.ext fun _ _ => map_zero (starRingEnd KC)
    rw [t.off x, u.off x]; exact map_zero _

  intro r c w
  by_cases x : p.OnAir c w
  · rw [← h.visit_label x]
    have b j n : bar (p.noteAt f j n) = p.noteAt g (-j) n := by
      apply Matrix.ext; intro a b
      change conj (p.color (entry f a b) j n) = p.color (entry g a b) (-j) n
      rw [show entry g a b = fun z => conj (entry f a b z) from funext fun _ => (r ..).symm,
        color_conj, neg_neg]
    have a := (h.pair_sit t u (h.sit_visit x) i).mpr (b _ _)
    exact fun i j => congrArg (· i j) a
  rw [code, code, ite_eq_right x, ite_eq_right (mt h.onAir_flip.mp x)]
  exact fun _ _ => map_zero _

end OK

theorem OK.code_law [ElemTheory] (h : p.OK) (i)
    (l : ∀ {f}, p.AxHard f → Lifts (Function.uncurry (p.code i f))) : p.CodeLaw i where
  packed t := {
    lifts := l t
    bounded := let ⟨_, w⟩ := t.bounded; ⟨_, t.priced h i w⟩
    symm := code_symm t.symm i
    support _ _ := code_support i
    refrain := t.code_refrain h i
    period := t.code_old i
    hol := t.hol_vent h i }
  zero := code_zero p i
  add := code_add p i _ _
  sub := code_sub p i _ _
  site t := t.code_site h i
  priced t := t.priced h i
  cost t := t.cost h
  priced_roi t := t.priced_roi h i
  cost_roi t := t.cost_roi h
  pair t u := h.pair t u i
  targets t := h.targets t i _

end SetUp

/-! ### Nearby readings on one sheet -/

namespace SetUp.OK

variable [ArcTheory] [ElemTheory]
variable {p : SetUp} (h : p.OK)
variable {c : p.S.Clause} {ξ η : K} {z : K4}

include h

theorem near_allowed (l : p.Site c ξ η z) {f A} (u : p.Uses A f)
    {v r j} (dr : r ∈ disc p.t.F75 (p.localKey c ξ η z)) (i : IntK j)
    {X} (dx : X ∈ disc p.t.F75 ((p.stagePlate c).chart z))
    (nz : orbit f 0 v r j X ≠ 0) :
    p.Allowed A (p.attend c ξ η 0 z) j := by
  let n := p.attend c ξ η v z
  have s : p.Shelf n.q := (h.sitting l v).1.shelf
  have e : p.shift n = p.localKey c ξ η z := by unfold n shift; rw [star_attend]; rfl
  rw [← e] at dr
  have d := h.tune_tiny (n := n) s dx dr (mem_disc_self)
  have a : p.Allowed A n j := by
    by_contra b
    apply nz
    have x := (h.tiny_patch s dx).1
    change _ = p.t.b.pocketChart n.q + (X - p.t.b.pocketChart n.q) at x
    rw [add_sub_cancel] at x
    rw [← x]
    exact Matrix.ext fun i₁ i₂ => by_contra fun k =>
      b ((u i₁ i₂).cone_allowed h s (h.tiny_cone s d) i (by
        rw [← orbit_color, tune_shift]; exact k))
  exact a

theorem bill_site (l : p.Site c ξ η z) {m} (e : p.Also (p.attend c ξ η 0 z) m)
    (v : p.View m) : IntK (m.η-η) ∧ p.Site c ξ m.η z ∧ p.BillSite c ξ η m.η z := by
  have s := h.sitting l 0
  have u := h.hear s.1.shelf s.2
  have any {b} (w : p.here m (.ink b)) :
      p.S.ray b = p.S.ray c ∧ p.Site b ξ m.η z := by
    obtain ⟨r, x, y⟩ := h.hear_also s.1.shelf u e w
    have k := h.chair_site (c := b) ⟨h.core_also s.1 e, w⟩
    have a : p.chair b m = z := by
      rw [chair, y, show p.pane b = p.pane c by unfold pane; rw [r]]
      exact h.chair_attend l.1 _ _ _ _
    rw [a, x] at k
    exact ⟨r.symm, k⟩
  refine ⟨?_, (any (v ((On.here s.2).also e))).2, ?_⟩
  · obtain ⟨_, _, i, _, rfl⟩ := e
    rw [deck_η, show (p.attend c ξ η 0 z).η = η from rfl, add_sub_cancel_left]
    exact ints.mp i _
  intro f D t r _ _ j dr i _ dx b
  obtain ⟨a, k, d, w⟩ := v.allowed ((h.near_allowed l r dr i dx b).also e)
  cases a with
  | ink a => exact ⟨_, k, d, any w⟩
  | _ =>
    change 0 = j at d
    exact (b (by rw [← d, t.mean]; rfl)).elim

theorem library_ready [FourierTheory] [Pane.Factory]
    (clock : p.Sector p.ClockHard) (ax : p.Sector p.AxHard)
    (lifts : ∀ i, ∀ {f}, p.AxHard f → Lifts (Function.uncurry (p.code i f)))
    (enc : ∀ A, p.Packed A → ∃ f, p.AxHard f ∧ p.codeY f = A) :
    p.Library where
  clock := clock
  ax := ax
  law i := h.code_law i (lifts i)
  encode := enc _
  bill l :=
    let ⟨_, e, v⟩ := h.view (n := p.attend _ _ _ 0 _) (h.sitting l 0).1.shelf
    ⟨_, h.bill_site l e v⟩
  bill_slot l r d :=
    let s := h.sitting l 0
    (h.bill_site l .refl (h.view_slot s.1.shelf (r ▸ (h.hear s.1.shelf s.2)) d)).2.2
  bill_new l r :=
    let s := h.sitting l 0
    (h.bill_site l .refl (h.view_new s.1.shelf s.2 r)).2.2

end SetUp.OK

/-! ### Enlarging the reading mask

One cannot just use a cutoff for the coding sites in proving
liftability. Instead read on a larger set, checking that the
enlargement gives the same field. These enlarged tests are useful
for synthesis as well.
-/

namespace SetUp

variable {p : SetUp} {c : p.S.Clause} {n m : Spot}

/-- Mask at a spot. -/
def Mask (p : SetUp) (k : K) (c : p.S.Clause) (n : Spot) : Prop :=
  p.t.Reader (p.S.ray c) n.ξ (p.starPt n) k ∧
    ∀ t, p.S.atTx c = some t → |n.η - p.S.slot t| ≤ (1+k/2)*p.t.ticket

namespace OK

variable (h : p.OK)
include h

theorem mask_occurs (s : p.Shelf n.q) (l : p.here n (.ink c)) :
    p.Mask 0 c n :=
  ⟨h.ready.separation.heard (h.band (shelf_star.mpr s)) (here_ink.mp l),
    fun _ g => by simpa using h.slot l g⟩

theorem mask_unique (s : p.Core n.q) (k : p.Mask 2 c n)
    (l : p.On n (.ink c)) : p.Sitting c n := by
  refine ⟨s, ?_⟩
  cases g : p.S.atTx c with
  | none => exact h.hear_old s.shelf k.1 l g
  | some t =>
    have e := k.2 t g
    norm_num at e
    exact h.view_slot s.shelf ((h.book.roster.new g).1 ▸ k.1) e l

theorem mask_read {f} (t : p.AxHard f)
    (s : n.q ∈ p.t.b.pocketBand) (k : p.Mask 2 c n)
    (z : p.noteAt f (p.S.ax c) n ≠ 0) : p.Sitting c n := by
  have a : p.Core n.q := by
    by_contra b
    have x := mt (h.chart_core s) b
    apply z; rw [noteAt, orbit_mat]
    simp only [t.off x, fourierCoeffZ_zero]
  obtain ⟨m, e, v⟩ := h.view a.shelf
  rw [← t.note_also h a.shelf e] at z
  obtain ⟨d, j, r⟩ := t.slot (h.core_also a e) v (h.carrier c).index z
  have x := h.hear_also a.shelf k.1 e r.2
  obtain rfl := h.book.roster.unique x.1 j.symm
  exact h.mask_unique a k ⟨_, e, r.2⟩

variable {w : Air}

/-- Spot at the slice for requested label. -/
theorem visit_patch (s : stub w ∈ Glass.patch) (c) :
    (p.visit c w).q ∈ p.t.b.pocketBand :=
  (h.geometry c).band ((h.geometry c).into (h.site_spec c s).1)

theorem mask_code {f} (t : p.AxHard f) (s : stub w ∈ Glass.patch)
    (k : p.Mask 2 c (p.visit c w)) (i) :
    p.code i f c w = p.read i f c (w 1) (w 2) (w 3) (p.site c w) := by
  rw [code]; split
  · rfl
  rename_i a

  have b := (h.site_spec c s).1
  have z : p.noteAt f (p.S.ax c) (p.visit c w) = 0 := by
    by_contra v
    have l := h.chair_site (h.mask_read t (h.visit_patch s c) k v)
    rw [visit, h.chair_attend b] at l
    have x := (h.onAir (w 1)).mpr l
    apply a; rw [← h.air_site c s]; exact x
  rw [read_attend h b, ← visit, z, send, dress, wrap_zero, smul_zero]

end OK
end SetUp

namespace SetUp

variable {X R : Type} [Reps X R] {U : Set X}
variable {p : SetUp} {c : X → p.S.Clause} {n : X → Spot}

omit [Request] [Design] [Forecast] in
theorem barrier {Y S : Type} [Reps Y S] [Zero Y] {f : X → Y}
    {φ : X → K} {l r : K}
    (w : LiftsOn φ U) (e : l < r)
    (s : ∀ x ∈ U, f x ≠ 0 → φ x ≤ l)
    (a : LiftsOn f {x ∈ U | φ x ≤ r}) : LiftsOn f U :=
  .glue₂ (.lt w (.const r)) (.lt (.const l) w)
    (fun _ _ => (lt_or_ge _ _).imp id (e.trans_le ·))
    (a.mono (fun _ h => ⟨h.1, h.2.le⟩))
    ((LiftsOn.const 0).congr fun x h => by
      symm; by_contra z; exact h.2.not_ge (s x h.1 z))

def peg (p : SetUp) (c : p.S.Clause) : K :=
  (p.S.atTx c).elim 0 p.S.slot

def fresh (p : SetUp) (c : p.S.Clause) : K :=
  (p.S.atTx c).elim 0 (fun _ => 1)

omit [Zoom] [Request] [Design] [Forecast] in
theorem lifts_option {A U B T : Type} [Reps A U] [Reps B T] (x : B)
    {f : A → B} (hf : Lifts f) :
    Lifts (fun a => Option.elim a x f) := by
  refine ⟨fun z => Option.elim z (rep x) hf.model, ?_⟩
  intro a _ y hy
  cases a with
  | none =>
    exact (Reads.rep x).congr ((reads_none_iff.mp hy).mono fun e => by rw [e]; rfl)
  | some a =>
    obtain ⟨u, hu, e⟩ := reads_some_iff.mp hy
    exact (hf.models trivial hu).congr (e.mono fun k => by rw [k]; rfl)

namespace OK

variable (h : p.OK)
include h

theorem publish : p.S.Public := h.ready.stage.public_
theorem lifts_ray : Lifts p.S.ray := h.publish.part.post h.ready.cast.published.ray
theorem lifts_peg : Lifts p.peg := h.publish.atTx.post (lifts_option _ h.publish.slot)
theorem lifts_fresh : Lifts p.fresh := h.publish.atTx.post (lifts_option _ (.const _))

theorem lift_mask {Y S : Type} [Reps Y S] [Zero Y] {f : X → Y}
    (lc : LiftsOn c U) (ln : LiftsOn n U)
    (s : ∀ x ∈ U, f x ≠ 0 → p.Sitting (c x) (n x))
    (a : LiftsOn f {x ∈ U | p.t.Band (p.starPt (n x)) ∧ p.Mask 2 (c x) (n x)}) :
    LiftsOn f U := by
  let r x := p.S.ray (c x)
  let q x := p.starPt (n x)
  let dx x := |q x 2|
  let dy x := |q x 3 - p.C.angle (r x) (q x 2)|
  let dξ x := |(n x).ξ - p.C.slot (r x)|
  let dη x := |p.fresh (c x)*(n x).η - p.peg (c x)|
  have lr : LiftsOn r U := lc.post h.lifts_ray
  have lq : LiftsOn q U := ln.post p.lifts_star
  have lx : LiftsOn dx U := (lq.apply 2).abs
  have lξ : LiftsOn dξ U :=
    ((ln.fst.apply 0).sub (lr.post h.ready.cast.published.slot)).abs
  have lη : LiftsOn dη U :=
    (((lc.post h.lifts_fresh).mul (ln.fst.apply 1)).sub (lc.post h.lifts_peg)).abs
  have ly : LiftsOn dy {x ∈ U | dx x ≤ 2.9*p.t.L} := by
    refine ((lq.apply 3 |>.mono (fun _ e => e.1)).sub
      (h.ready.separation.angle_lifts.comp
        ((lr.pair (lq.apply 2)).mono (fun _ e => e.1)) ?_)).abs
    exact fun _ e => e.2.trans (mul_le_mul_of_nonneg_right (by norm_num) p.t.L_pos.le)

  -- Successively restrict by the various distances; the tighter
  -- reading mask already applies wherever the value is nonzero.
  have u (x) (hx : x ∈ U) (z : f x ≠ 0) := h.mask_occurs (s x hx z).1.shelf (s x hx z).2
  refine barrier lx
    (mul_lt_mul_of_pos_right (show (0.6:K) < 2.9 by norm_num) p.t.L_pos)
    (fun x hx z => ?_) ?_
  · unfold dx q; rw [starPt_x]
    exact p.scene.workX_bound (s x hx z).1.1
  refine barrier ly
    (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (show (1:K)+0 < 1+2 by norm_num)
        (K.sqrt_pos.mpr h.ready.stage.chart.pos))
      h.ready.pos)
    (fun x hx z => (u x hx.1 z).1.2) ?_
  refine barrier (lξ.mono (fun _ e => e.1.1))
    (mul_lt_mul_of_pos_right (show (0.91:K)+0.01*0 < 0.91+0.01*2 by norm_num)
      (show 0 < pulse p.t.y from mon_pos _))
    (fun x hx z => (u x hx.1.1 z).1.1) ?_
  have k : 0 < p.t.ticket := mon_pos _
  refine barrier (lη.mono (fun _ e => e.1.1.1))
    (mul_lt_mul_of_pos_right (show (1:K)+0/2 < 1+2/2 by norm_num) k)
    (fun x hx z => ?_) (a.mono ?_)
  · cases g : p.S.atTx (c x) with
    | some t => simpa [dη, fresh, peg, g] using (u x hx.1.1.1 z).2 t g
    | none => simpa [dη, fresh, peg, g] using k.le
  intro x hx
  refine ⟨hx.1.1.1.1, hx.1.1.1.2, ⟨hx.1.2, hx.1.1.2⟩, ?_⟩
  intro t g; simpa [dη, fresh, peg, g] using hx.2

end OK

namespace OK

variable (h : p.OK)
include h

section

variable (lc : LiftsOn c U) (ln : LiftsOn n U)
  (b : ∀ x ∈ U, p.starPt (n x) ∈ p.t.window (p.S.ray (c x)))
include lc ln b

theorem lift_chair : LiftsOn (fun x => p.chair (c x) (n x)) U :=
  h.ready.back_ray.comp ((lc.post h.lifts_ray).pair (ln.post p.lifts_star)) (fun _ => b _)

theorem lift_note : LiftsOn (fun x => p.note (c x) (n x)) U :=
  (((lc.pair (h.lift_chair lc ln b)).post
    (h.publish.phase.base (fun _ => (h.carrier _).degree))).add
    ((lc.post h.publish.phase.k).mul ((ln.post h.lifts_shift).apply 0))).wave

theorem lift_label : LiftsOn (fun x => p.label (c x) (n x)) U :=
  let l := h.lift_chair lc ln b
  vec6 ((ln.post p.lifts_star).apply 0) (ln.snd.fst.apply 1)
    (ln.fst.apply 0) (ln.fst.apply 1) (l.apply 2) (l.apply 3)

variable [Pane.Factory] [TransferTheory] [FilterTheory]

theorem lift_note_read [FourierTheory] {f} (t : p.Tone f) (i) :
    LiftsOn (fun x =>
      p.send i (c x) (n x) (p.noteAt f (p.S.ax (c x)) (n x))) U := by
  have l := lift_orbit t.lifts (ln.snd.fst.apply 0) (ln.snd.fst.apply 1)
    (ln.post h.lifts_shift) (lc.post h.publish.ax)
    (h.lifts_pocket.comp ln.snd.snd (fun x e =>
      (h.geometry (c x)).band (by
        rw [(h.geometry (c x)).eye_eq]
        simpa only [Theater.window, Glass.window, Set.mem_ofPred, starPt_x, starPt_y] using b x e)))

  exact ((h.lift_note lc ln b).inv (fun _ _ => p.note_ne _ _)).smul
    (h.lifts_dress i true (lc.post h.lifts_ray) (h.lift_chair lc ln b)
      (fun _ e => h.back _ (b _ e)) l)

theorem lift_take {x : X → KM} (l : LiftsOn x U) (i) :
    LiftsOn (fun a => p.take i (c a) (n a) (x a)) U :=
  (h.lift_note lc ln b).smul
    (h.lifts_dress i false (lc.post h.lifts_ray) (h.lift_chair lc ln b)
      (fun _ e => h.back _ (b _ e)) l)

end

theorem lift_visit {w : X → Air} (lc : LiftsOn c U) (lw : LiftsOn w U)
    (s : ∀ x ∈ U, stub (w x) ∈ Glass.patch) :
    LiftsOn (fun x => p.visit (c x) (w x)) U := by
  let n x := p.visit (c x) (w x)
  have g := h.ready.port_ray.comp
    ((lc.post h.lifts_ray).pair
      (vec4 (.const 0) (.const 0) (lw.apply 4) (lw.apply 5))) (fun _ => s _)
  have q : LiftsOn (fun x => (n x).q) U :=
    (vec4 (lw.apply 0) (.const 0) (g.apply 2) (g.apply 3)).congr
      (fun _ e => (h.site_spec _ (s _ e)).2.1.symm)
  exact (vec2 (lw.apply 2) (lw.apply 3)).pair ((vec2 (.const 0) (lw.apply 1)).pair q)

variable [FourierTheory] [Pane.Factory] [TransferTheory] [FilterTheory]

theorem lift_interior {w : X → Air} {f} (t : p.AxHard f) (i)
    (lc : LiftsOn c U) (lw : LiftsOn w U) (s : ∀ x ∈ U, stub (w x) ∈ Glass.patch) :
    LiftsOn (fun x => p.code i f (c x) (w x)) U := by
  have ln := h.lift_visit lc lw s
  refine h.lift_mask lc ln (fun _ _ z => h.sit_visit (code_support i z)) ?_
  refine (h.lift_note_read (lc.mono (fun _ e => e.1)) (ln.mono (fun _ e => e.1))
    (fun _ e => h.ready.separation.window e.2.1 e.2.2.1) t.toTone i).congr ?_
  intro x b
  exact ((h.mask_code t (s x b.1) b.2.2 i).trans
    (read_attend h (h.site_spec _ (s x b.1)).1 _ _ _ _ _ _)).symm

omit [FourierTheory] [Pane.Factory] [TransferTheory] [FilterTheory] in
theorem bound {d : p.S.Clause} {w} (l : p.OnAir d w) :
    |w 4| ≤ p.S.ε⁻¹ ∧ |w 5| ≤ p.S.ε⁻¹ := by
  rw [← h.visit_label l]
  have s := h.sit_visit l
  exact h.ready.ruling.bounded (h.band (shelf_star.mpr s.1.shelf))
    (h.hear s.1.shelf s.2)

theorem lift_code {f} (t : p.AxHard f) (i) : Lifts (Function.uncurry (p.code i f)) := by
  let s := p.S.ε⁻¹
  have e : s < s+1 := lt_add_one _
  refine barrier ((LiftsOn.id.snd.apply 4).abs) e
    (fun _ _ z => (h.bound (code_support i z)).1) ?_
  refine barrier ((LiftsOn.id.snd.apply 5).abs) e
    (fun _ _ z => (h.bound (code_support i z)).2) ?_
  refine h.lift_interior t i LiftsOn.id.fst LiftsOn.id.snd ?_
  have b : Price 0 (s+1) :=
    Price.add (by simpa using h.ready.stage.chart.exact.inv.price) .one
  intro x a
  exact ⟨b.of_abs_le (a.1.2.trans (le_abs_self _)), b.of_abs_le (a.2.trans (le_abs_self _))⟩

end OK
end SetUp

end
end

/-!
# Reconstructing axial Fourier coefficients

We place boosted amplitudes at spots as Fourier coefficients at
their assigned axial frequency. To check liftability we work one
clause at a time, with a sheet chosen *for that clause*, then
sum over the table.
-/

noncomputable section

section

open ZoomCalc T.Glide E.Place Pict
open scoped Matrix Classical ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

namespace SetUp

variable {p : SetUp}

section
omit [Request] [Design] [Forecast]
open Ultra

def Close (a z : K) := IntK z ∧ |a - z| ≤ 1/2

theorem reads_nearest {a : K} {x : Hy ℝ} (h : Reads a x) :
    ∃ z, Close a z ∧ Reads z ↑(round x) := by
  have m : Moderate ↑(round x) := by
    have : Moderate (x - round x) :=
      (Moderate.const (1/2)).of_bound (.of_abs_le
        (.of_forall ((abs_sub_round _).trans (le_abs_self _))))
    simpa only [sub_sub_cancel] using h.moderate.sub this
  obtain ⟨z, w⟩ := m.exists_value
  exact ⟨_, ⟨⟨_, w⟩, (h.sub w).abs.le
    (.div .one (.ofNat _) (by norm_num)) (.of_forall (abs_sub_round _))⟩, w⟩

theorem lift_nearest {X R Y S : Type} [Reps X R] [Reps Y S]
    {f : X → Y} {a b c : X → K}
    (u : Lifts a) (v : Lifts b) (w : Lifts c)
    (g : LiftsOn (fun z : X × K × K × K => f z.1)
      {z | Close (a z.1) z.2.1 ∧ Close (b z.1) z.2.2.1 ∧ Close (c z.1) z.2.2.2}) :
    Lifts f := by
  refine ⟨fun x => g.model (x, round (u.model x), round (v.model x), round (w.model x)), ?_⟩
  intro x _ y r
  obtain ⟨_, i, s⟩ := reads_nearest (u.models trivial r)
  obtain ⟨_, j, t⟩ := reads_nearest (v.models trivial r)
  obtain ⟨_, k, m⟩ := reads_nearest (w.models trivial r)
  exact g.models ⟨i, j, k⟩ (r.pair (s.pair (t.pair m)))

theorem tiny_close {x z : K} (i : IntK z) (s : |x| ≤ 1/2) (w : High 0 (x-z)) :
    z = 0 := by
  have b : |x-z| < 1/2 := by
    simpa using w.abs_lt (show Low 0 (1/2 : K) by zprice [])
  obtain ⟨s₁, s₂⟩ := abs_le.mp s
  obtain ⟨b₁, b₂⟩ := abs_lt.mp b
  rcases lt_trichotomy z 0 with e|e|e
  · linarith only [i.add_one_le .zero e, s₁, b₂]
  · exact e
  · linarith only [IntK.zero.add_one_le i e, s₂, b₁]

end

variable {c : p.S.Clause} {n m : Spot}

section

variable (p)

abbrev center₁ (c : p.S.Clause) (n : Spot) := p.C.slot (p.S.ray c) - n.ξ
abbrev center₂ (c : p.S.Clause) (n : Spot) := p.peg c - n.η
abbrev center₃ (c : p.S.Clause) (n : Spot) :=
  (p.C.eye (p.S.ray c) - n.q 3) / (p.t.b.a * (2*K.pi))

def Center (c : p.S.Clause) (n : Spot) : Prop :=
  |p.center₁ c n| ≤ 1/2 ∧ |p.center₂ c n| ≤ 1/2 ∧ |p.center₃ c n| ≤ 1/2

def Seat (c : p.S.Clause) (n : Spot) : Prop :=
  ∃ m, p.Also n m ∧ p.Sitting c m

end

theorem Seat.sit (s : p.Sitting c n) : p.Seat c n := ⟨_, .refl, s⟩

theorem Seat.also (s : p.Seat c n) (e : p.Also n m) : p.Seat c m :=
  let ⟨_, d, t⟩ := s; ⟨_, e.symm.trans d, t⟩

namespace OK

variable (h : p.OK)
include h

theorem Seat_core (s : p.Seat c n) : p.Core n.q :=
  let ⟨_, e, t⟩ := s; h.core_also t.1 e.symm

theorem tiny₁ (s : p.Sitting c n) : High 0 (p.center₁ c n) := by
  have w := (h.hear s.1.shelf s.2).1.trans (le_abs_self _)
  rw [abs_sub_comm] at w

  apply Price.high (p := p.t.y.f / ↑(p.t.y.page.v 242.4)) _ (by xpay p.t.y.pos [])
  exact Price.of_abs_le (by unfold pulse; zprice [ExactPrice.mon (p.t.y.f / ↑(p.t.y.page.v 242.4))]) w

theorem tiny₂ (s : p.Sitting c n) {t} (g : p.S.atTx c = some t) :
    High 0 (p.center₂ c n) := by
  unfold center₂ peg; rw [g, ← neg_sub]
  exact (h.ready.separation.slot s.atSite g).neg.high (by xpay p.t.y.pos [])

theorem tiny₃ (s : p.Sitting c n) : High 0 (p.center₃ c n) := by
  have x := (h.ready.separation.window (h.band (shelf_star.mpr s.1.shelf))
    (h.hear s.1.shelf s.2)).2
  rw [starPt_y] at x
  have w : Price p.t.db (p.C.eye (p.S.ray c)-n.q 3) := by rw [← neg_sub]; exact x.neg
  apply Price.high (p := p.t.db-p.t.w) _ (by xpay p.t.y.pos [])
  rw [center₃, div_eq_mul_inv, mul_inv_rev]
  have t : Price 0 ((2*K.pi)⁻¹) := by zprice [ExactPrice.pi_const]
  exact (w.mul (t.mul h.regular.a.inv)).mono (by simp only [sub_eq_add_neg, zero_add, le_refl])

theorem deck_center₃ (i v) :
    p.center₃ c (p.deck n i v) = p.center₃ c n - v/(2*K.pi) := by
  unfold center₃; rw [deck_q, Pi.add_apply, Pi.single_eq_same]
  have a := h.regular.a.pos.ne'
  have b := K.pi_ne_zero
  field_simp
  ring

theorem center_sit (b : p.Center c n) (l : p.Seat c n) :
    p.Sitting c n := by
  have core := h.Seat_core l
  obtain ⟨_, ⟨i, v, d, e, rfl⟩, s⟩ := l
  have x : i 0 = 0 :=
    tiny_close (ints.mp d _) b.1 (by rw [center₁, sub_sub]; exact h.tiny₁ s)
  have y := h.tiny₃ s
  rw [h.deck_center₃] at y
  obtain rfl : v = 0 := (div_eq_zero_iff.mp (tiny_close e b.2.2 y)).resolve_right
    (mul_ne_zero (by norm_num) K.pi_ne_zero)
  cases g : p.S.atTx c with
  | none =>
    have a := s.atSite
    simp only [deck_star, mul_zero, Pi.single_zero, deck_ξ, x, add_zero] at a
    exact ⟨core, here_ink.mpr (at_old a g _)⟩
  | some _ =>
    have z : i 1 = 0 :=
      tiny_close (ints.mp d _) b.2.1 (by rw [center₂, sub_sub]; exact h.tiny₂ s g)
    obtain rfl : i = 0 := by funext k; fin_cases k; exact x; exact z
    rwa [deck_zero] at s

end OK

abbrev roundSpot (p : SetUp) (n : Spot) (i j k : K) :=
  p.deck n ![i, j] (k * (2*K.pi))

namespace OK

variable (h : p.OK)
include h

theorem round_center {i j k}
    (u : Close (p.center₁ c n) i)
    (v : Close (p.center₂ c n) j)
    (w : Close (p.center₃ c n) k) :
    p.Also n (p.roundSpot n i j k) ∧ p.Center c (p.roundSpot n i j k) := by
  have t := mul_div_cancel_right₀ k (mul_ne_zero (show (2:K) ≠ 0 by norm_num) K.pi_ne_zero)
  refine ⟨.deck (ints.mpr ?_) (by rw [Turn, t]; exact w.1), ?_, ?_, ?_⟩
  · intro a; fin_cases a; exact u.1; exact v.1
  · rw [center₁, roundSpot, deck_ξ, ← sub_sub]; exact u.2
  · rw [center₂, roundSpot, deck_η, ← sub_sub]; exact v.2
  rw [roundSpot, h.deck_center₃, t]
  exact w.2

theorem lift_center {g : p.S.Clause × Spot → KM}
    (d : ∀ c, ∀ {n m}, p.Also n m → g (c, m) = g (c, n))
    (l : LiftsOn g {x | p.Center x.1 x.2}) : Lifts g := by
  apply lift_nearest (a := Function.uncurry p.center₁)
    (b := Function.uncurry p.center₂) (c := Function.uncurry p.center₃)
  · exact ((LiftsOn.id.fst.post h.lifts_ray).post h.ready.cast.published.slot).sub
      (LiftsOn.id.snd.fst.apply 0)
  · exact (LiftsOn.id.fst.post h.lifts_peg).sub (LiftsOn.id.snd.fst.apply 1)
  · exact (((LiftsOn.id.fst.post h.lifts_ray).post h.ready.cast.published.eye).sub
      (LiftsOn.id.snd.snd.snd.apply 3)).div (.const _)
      (fun _ _ => mul_ne_zero h.regular.a.pos.ne'
        (mul_ne_zero (by norm_num) K.pi_ne_zero))
  refine (l.comp (f := fun z => (z.1.1, p.roundSpot z.1.2 z.2.1 z.2.2.1 z.2.2.2))
    ?_ (fun _ e => (h.round_center e.1 e.2.1 e.2.2).2)).congr
    (fun _ e => d _ (h.round_center e.1 e.2.1 e.2.2).1)
  refine LiftsOn.id.fst.fst.pair ((LiftsOn.id.fst.snd.fst.add
    (vec2 LiftsOn.id.snd.fst LiftsOn.id.snd.snd.fst)).pair
    (LiftsOn.id.fst.snd.snd.fst.pair (LiftsOn.id.fst.snd.snd.snd.add ?_)))

  apply LiftsOn.pi
  intro i
  by_cases e : i = 3
  · subst i; simp only [Pi.single_eq_same]
    exact .mul (.const _) (LiftsOn.id.snd.snd.snd.mul (.const _))
  simp only [Pi.single_eq_of_ne e]
  exact .const _

end OK

/-! ### The contribution of one clause -/

section
variable (p)

def boxValue (A : p.Amp) (c : p.S.Clause) (n : Spot) :=
  p.take .metric c n (A c (p.label c n))

def line (A : p.Amp) (c : p.S.Clause) (n : Spot) :=
  if s : p.Seat c n then p.boxValue A c (Classical.choose s) else 0

end

variable {A : p.Amp}

theorem seat_line (z : p.line A c n ≠ 0) : p.Seat c n :=
  by_contra fun b => z (dite_eq_right b)

namespace OK

variable (h : p.OK) (w : p.Packed A)
include h w

theorem box_also (s : p.Sitting c n) (e : p.Also n m) (t : p.Sitting c m) :
    p.boxValue A c m = p.boxValue A c n := by
  have u := h.hear s.1.shelf s.2
  cases g : p.S.atTx c with
  | some _ =>
    obtain ⟨i, v, d, l, rfl⟩ := e
    rw [(h.book.roster.new g).1] at u
    have a := (h.slot s.2 g).trans (le_mul_of_one_le_left (mon_pos _).le
      (show (1:K) ≤ 2 by norm_num))
    obtain ⟨-, rfl, rfl⟩ := h.hear_slot s.1.shelf u a d l t.2 g
    rw [deck_zero]
  | none =>
    obtain ⟨-, x, y⟩ := h.hear_also s.1.shelf u e t.2
    have b : p.chair c m = p.chair c n := by unfold chair; rw [y]
    have k : p.note c m = p.note c n := by rw [note_eq, note_eq, x, y]

    obtain ⟨i, v, d, l, rfl⟩ := e
    have a : p.label c (p.deck n i v) = p.label c n + Pi.single 3 (i 1) := by
      rw [label, label, x, y, b, deck_η, show (p.deck n i v).v = n.v from rfl]
      funext o; fin_cases o <;> simp
    rw [boxValue, boxValue, a, w.period g _ (ints.mp d 1), take, take, b, k]

theorem line_sit (e : p.Also n m) (t : p.Sitting c m) :
    p.line A c n = p.boxValue A c m := by
  have s : p.Seat c n := ⟨_, e, t⟩
  rw [line, dite_eq_left s]
  exact h.box_also w t (e.symm.trans s.choose_spec.1) s.choose_spec.2

theorem line_also (e : p.Also n m) (c) : p.line A c m = p.line A c n := by
  by_cases l : p.Seat c m
  · obtain ⟨_, d, t⟩ := l
    rw [h.line_sit w d t, h.line_sit w (e.trans d) t]
  have a : ¬ p.Seat c n := fun k => l (k.also e)
  rw [line, line, dite_eq_right l, dite_eq_right a]

theorem box_sit (b : p.starPt n ∈ p.t.window (p.S.ray c))
    (z : p.boxValue A c n ≠ 0) : p.Sitting c n := by
  have l := w.support c (p.label c n) (fun e => z (by
    rw [boxValue, e, take, dress, wrap_zero, smul_zero]))
  have y := (h.site_fiber (z := stub (p.label c n)) (z' := p.chair c n) rfl rfl).mpr l
  have x : (p.pane c).port (p.chair c n) = p.starPt n := h.right c b
  have a := h.site_at y
  have d := h.site_core y
  rw [x] at a d
  exact ⟨core_star.mp d, here_ink.mpr a⟩

theorem lift_line [Pane.Factory] [TransferTheory] [FilterTheory] :
    Lifts (Function.uncurry (p.line A)) := by
  apply h.lift_center (fun _ {_ _} e => h.line_also w e _)
  apply h.lift_mask LiftsOn.id.fst LiftsOn.id.snd
    (fun _ b z => h.center_sit b (seat_line z))
  refine (h.lift_take LiftsOn.id.fst LiftsOn.id.snd
    (fun _ e => h.ready.separation.window e.2.1 e.2.2.1)
    ((LiftsOn.id.fst.pair (h.lift_label LiftsOn.id.fst LiftsOn.id.snd
      (fun _ e => h.ready.separation.window e.2.1 e.2.2.1))).post w.lifts) .metric).congr ?_
  rintro ⟨c, n⟩ ⟨b, u, v⟩
  by_cases s : p.Seat c n
  · exact (h.line_sit w .refl (h.center_sit b s)).symm

  change p.boxValue A c n = p.line A c n
  rw [line, dite_eq_right s]
  by_contra z; exact s (.sit (h.box_sit w (h.ready.separation.window u v.1) z))

end OK

/-! ### Sum over clauses -/

def notes (p : SetUp) (A : p.Amp) (n : Spot) (j : K) : KM :=
  ∫ᶻ c, max (1 - |p.S.ax c - j|) 0 • p.line A c n ∂tabZ _

theorem Seat.on (s : p.Seat c n) : p.On n (.ink c) :=
  let ⟨_, d, t⟩ := s; ⟨_, d, t.2⟩

namespace OK

variable {j : K}
variable (h : p.OK)
include h

theorem seat_unique {d} (s : p.Seat c n) (t : p.Seat d n) (e : p.S.ax c = p.S.ax d) :
    c = d := by
  cases h.on_unique (h.Seat_core s).shelf s.on t.on e
  rfl

theorem weight_seat (i : IntK j)
    (z : max (1 - |p.S.ax c - j|) 0 • p.line A c n ≠ 0) :
    p.S.ax c = j ∧ p.Seat c n := by
  refine ⟨?_, seat_line (fun e => z (by rw [e, smul_zero]))⟩
  by_contra e
  apply z
  rw [max_eq_right (sub_nonpos.mpr _), zero_smul]
  rcases lt_or_gt_of_ne e with d|d
  · refine le_trans ?_ (neg_le_abs _)
    linarith only [(h.carrier c).index.add_one_le i d]
  · exact (le_sub_iff_add_le'.mpr (i.add_one_le (h.carrier c).index d)).trans (le_abs_self _)

variable [GenericTheory]

theorem notes_seat (s : p.Seat c n) : p.notes A n (p.S.ax c) = p.line A c n := by
  rw [notes, tabInt_single c]
  · simp
  intro d v; by_contra z
  obtain ⟨e, t⟩ := h.weight_seat (h.carrier c).index z
  exact v (h.seat_unique t s e)

omit [GenericTheory] in
theorem seat_notes (i : IntK j) (z : p.notes A n j ≠ 0) :
    ∃ c, p.S.ax c = j ∧ p.Seat c n := by
  by_contra k
  apply z; exact tabInt_zero fun _ => by_contra fun b => k ⟨_, h.weight_seat i b⟩

variable (w : p.Packed A)
include w

theorem notes_sit (e : p.Also n m) (s : p.Sitting c m) :
    p.notes A n (p.S.ax c) = p.boxValue A c m :=
  (h.notes_seat ⟨_, e, s⟩).trans (h.line_sit w e s)

theorem lift_notes [Pane.Factory] [TransferTheory] [FilterTheory] :
    Lifts (Function.uncurry (p.notes A)) := by
  unfold Function.uncurry notes
  apply LiftsOn.tabInt
  exact (((LiftsOn.const 1).sub
    (((LiftsOn.id.snd.post h.publish.ax).sub LiftsOn.id.fst.snd).abs)).max
    (.const 0)).smul ((LiftsOn.id.snd.pair LiftsOn.id.fst.fst).post (h.lift_line w))

omit [GenericTheory] in
theorem notes_also (e : p.Also n m) : p.notes A m = p.notes A n := by
  funext j; simp only [notes, h.line_also w e]

theorem notes_symm (i : IntK j) : (p.notes A n j).IsSymm := by
  by_cases z : p.notes A n j = 0
  · rw [z]; exact Matrix.isSymm_zero
  obtain ⟨_, rfl, _, e, s⟩ := h.seat_notes i z
  rw [h.notes_sit w e s]
  exact (wrap_symm _ _ (w.symm _ _)).smul _

variable [Pane.Factory]

theorem notes_price {q} (b : Price q A) (i : IntK j) :
    Price (q - 600*p.t.db) (p.notes A n j) := by
  by_cases z : p.notes A n j = 0
  · rw [z]; exact Price.zero
  obtain ⟨_, rfl, _, e, s⟩ := h.seat_notes i z
  rw [h.notes_sit w e s]
  exact h.price_take s _ (b _ _)

variable {T Z : K}

omit h w [GenericTheory] [Pane.Factory] in
theorem swing_deck (d : p.Swing n m T Z) (i v) :
    p.Swing (p.deck n i v) (p.deck m i v) T Z where
  eq := congrArg (· + i) d.eq
  star := by rw [deck_star, deck_star, d.star]; exact add_right_comm ..
  round := d.round

omit w [GenericTheory] [Pane.Factory] in
theorem swing_seat (d : p.Swing n m T Z) (s : p.Seat c n) : p.Seat c m :=
  let ⟨_, ⟨_, _, i, l, e⟩, t⟩ := s
  ⟨_, .deck i l, h.swing_sit (e ▸ t) (swing_deck d _ _)⟩

theorem swing_notes (d : p.Swing n m T Z) (i : IntK j) :
    p.notes A m j = p.travel j Z (p.notes A n j) := by
  by_cases v : ∃ c, p.S.ax c = j ∧ p.Seat c n
  · obtain ⟨_, rfl, _, ⟨i, v, k, l, rfl⟩, s⟩ := v
    have d' := swing_deck d i v
    rw [h.notes_sit w (.deck k l) s, h.notes_sit w (.deck k l) (h.swing_sit s d'),
      boxValue, boxValue, h.swing_air s d', w.refrain d'.round]
    exact h.swing_take s d' _ _
  have l : p.notes A m j = 0 := by
    by_contra z
    obtain ⟨_, e, s⟩ := h.seat_notes i z
    exact v ⟨_, e, h.swing_seat d.symm s⟩
  rw [l, show p.notes A n j = 0 from by_contra fun z => v (h.seat_notes i z)]
  simp [travel]

end OK

/-! ### Synthesis of axial profiles -/

abbrev Player := Spot → K → KM

def play (p : SetUp) (A : p.Amp) : Player :=
  fun n ζ => Matrix.of fun a b => Card.synth (fun j => p.notes A n j a b) ζ

structure Plays (p : SetUp) (g : Player) : Prop where
  lifts : Lifts (Function.uncurry g)
  bounded : ∃ q, Price q g
  tune (n : Spot) : Tune (g n)
  symm (n : Spot) (ζ) : (g n ζ).IsSymm
  off {n : Spot} : ¬ p.Core n.q → g n = 0
  also {n m : Spot} : p.Also n m → g m = g n
  swing {n m : Spot} {T Z} : p.Swing n m T Z → g m = fun ζ => (p.rotor Z).mat (g n (ζ+p.angleZ Z))

namespace OK

variable (h : p.OK)
include h

theorem notes_bound {j} (i : IntK j) (z : p.notes A n j ≠ 0) : Price (-1.03*fast p.t.y) j :=
  let ⟨c, e, _⟩ := h.seat_notes i z; e ▸ h.ax_price (.ink c)

theorem grid_bound {a b j} (i : CartInt j) (z : p.notes A n j a b ≠ 0) :
    Price (-1.03*fast p.t.y) j :=
  h.notes_bound (cartInt_k.mp i) (fun e => z (congrArg (· a b) e))

variable [GenericTheory] [Pane.Factory] [TransferTheory] [FilterTheory]
variable (w : p.Packed A)
include w

theorem lift_grid (n a b) : LiftsOn (fun j => p.notes A n j a b) gridZ.set :=
  (((LiftsOn.const n).pair .id).post (h.lift_notes w)).entry _ _

variable [FourierTheory]

theorem play_tune (n) : Tune (p.play A n) :=
  fun _ _ => Card.regular_synth (h.lift_grid w ..) ⟨_, fun _ => h.grid_bound⟩

theorem play_coeff (n) {j} (i : IntK j) : lineCoeff (p.play A n) j = p.notes A n j :=
  Matrix.ext fun _ _ => (lineCoeff_entry ..).trans
    (Card.coeff_synth (h.lift_grid w ..) ⟨_, fun _ => h.grid_bound⟩ i)

theorem plays : p.Plays (p.play A) where
  lifts := by
    refine LiftsOn.matrix (fun a b => ?_)
    change LiftsOn (fun d : Spot × K => synthZ (fun j => p.notes A d.1 j a b) (d.2/(2*K.pi))) _
    exact liftsOn_synthZ (D := Spot × K) (g := fun d j => p.notes A d.1 j a b)
      (((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post (h.lift_notes w)).entry _ _)
      ⟨_, fun _ _ _ => h.grid_bound⟩
      (LiftsOn.id.snd.div (.const _) (fun _ _ => mul_ne_zero (by norm_num) K.pi_ne_zero))
  bounded := by
    obtain ⟨q, b⟩ := w.bounded
    refine ⟨_, fun n ζ => (h.play_tune w n).price
      (q := q-600*p.t.db) (r := -1.03*fast p.t.y)
      (fun _ i => ?_) (fun _ i => ?_) ζ⟩
    · rw [h.play_coeff w _ i]; exact h.notes_bound i
    · rw [h.play_coeff w _ i]; exact h.notes_price w b i
  tune := h.play_tune w
  symm n ζ := by
    apply Matrix.ext; intro a b
    refine congrFun ((h.play_tune w n b a).unique (h.play_tune w n a b) ?_) ζ
    intro j i
    rw [← lineCoeff_entry, ← lineCoeff_entry, h.play_coeff w _ i]
    exact (h.notes_symm w i).apply a b
  off b := by
    refine (h.play_tune w _).unique (fun _ _ => Card.Regular.const 0) ?_
    intro j i
    rw [h.play_coeff w _ i, show lineCoeff 0 j = 0 from fourierCoeffZ_zero j]
    by_contra z
    obtain ⟨_, _, s⟩ := h.seat_notes i z
    exact b (h.Seat_core s)
  also e := by unfold play; rw [h.notes_also w e]
  swing d := by
    rw [← heard_iff (h.play_tune w _) (h.play_tune w _)]
    intro j i
    rw [h.play_coeff w _ i, h.play_coeff w _ i, h.swing_notes w d i]

end OK

/-! ### Descent to Cartesian space -/

open Rotate

def recital (p : SetUp) (g : Player) (r : KV 2) (a : Sky) (q : K4) : KM :=
  g (p.pose r ![a 0, a 2] q) (a 1)

def repeats (p : SetUp) (g : Player) : Prop :=
  ∀ n ζ z, IntK (p.t.mz*z/(2*K.pi)) → g n (ζ+z) = g n ζ

omit [Request] [Design] [Forecast] in
theorem phase_turn {z} (e : Turn z) : KC.phase z = 1 := by
  have a := IntK.wave_eq_one e
  rwa [KC.wave, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) K.pi_ne_zero)] at a

omit [Request] [Design] [Forecast] in
theorem az_turn {z} (e : Turn z) : Iso.az 0 z = .ident := by
  rw [← Iso.az_zero]
  have x : z.cos = K.cos 0 := by rw [← KC.phase_re, ← KC.phase_re, phase_turn e, KC.phase_zero]
  have y : z.sin = K.sin 0 := by rw [← KC.phase_im, ← KC.phase_im, phase_turn e, KC.phase_zero]
  simp only [Iso.az, Iso.azMat, x, y]

theorem OK.play_repeats [FourierTheory] [GenericTheory]
    [Pane.Factory] [TransferTheory] [FilterTheory]
    (h : p.OK) (w : p.Packed A) : p.repeats (p.play A) := by
  intro n ζ z i
  have t := h.play_tune w n
  refine congrFun ((t.shift z).unique t (fun j k => ?_)) ζ
  rw [t.coeff_shift _ k, h.play_coeff w _ k]
  by_cases b : p.notes A n j = 0
  · rw [b, smul_zero]
  obtain ⟨c, rfl, _⟩ := h.seat_notes k b
  rw [phase_turn, one_smul]
  unfold Turn
  have e : p.t.mz ≠ 0 := h.valid.mz_pos.ne'
  rw [show p.S.ax c*z/(2*K.pi) =
    (p.S.ax c/p.t.mz)*(p.t.mz*z/(2*K.pi)) by field_simp]
  exact (h.spin_divides c).mul i

variable {g : Player}

namespace Plays

variable (t : p.Plays g)
include t

theorem period (r a q) {u} (i : CartInt u) :
    p.recital g (r+u) a q = p.recital g r a q := by
  unfold recital
  rw [t.also]
  · exact ⟨u, 0, i, turn_zero, by simp [deck, pose, add_right_comm r u, Spot.q]⟩

theorem congr (tv q) {x y} (e : CartInt (x-y)) : g (x, tv, q) = g (y, tv, q) :=
  t.also ⟨_, 0, e, turn_zero, by simp [deck, Spot.q]⟩

variable (h : p.OK)
include h

theorem swing_pose (r : KV 2) {q q' : K4} {a b : KV 2} {T Z}
    (s : starPoint p.t.b q' (b 0) = slide T Z (starPoint p.t.b q (a 0)))
    (d : p.refrain T (b 1 - a 1)) :
    g (p.pose r b q') = fun ζ => (p.rotor Z).mat (g (p.pose r a q) (ζ+p.angleZ Z)) := by
  refine (t.congr b q' (y := (p.pose r a q).1) ?_).trans (t.swing ⟨rfl, s, d⟩)
  simp only [pose, s, add_sub_add_left_eq_sub]
  exact h.clock_refrain _ d _

theorem turn (r) (a b : Sky) (q : K4) {Z} (l : p.angleZ Z = a 1) :
    p.recital g r b (slide (a 0/p.unitT) Z q) =
      a.turn.mat (p.recital g r (still a+b) q) := by
  have x : (still a+b) 2 = b 2 := zero_add _
  have s : starPoint p.t.b (slide (a 0/p.unitT) Z q) (b 0) =
      slide 0 Z (starPoint p.t.b q ((still a+b) 0)) := by
    unfold starPoint slide
    funext i; fin_cases i <;> simp [unitT, still, add_div, add_assoc]
  rw [recital, recital, t.swing_pose h (a := ![(still a+b) 0, (still a+b) 2]) _ s]
  · rw [turn_mat, rotor, l, add_comm]; rfl
  change p.refrain 0 (b 2 - (still a+b) 2)
  rw [x, sub_self]; exact p.refrain_zero

theorem beat (w : p.repeats g) (r) {a} (e : p.scene.beat a) (b q) :
    p.recital g r (a+b) q = p.recital g r b q := by
  obtain ⟨spin, time⟩ := OK.beat.mp e
  have s : starPoint p.t.b q ((a+b) 0) =
      slide (a 0/p.unitT) 0 (starPoint p.t.b q (b 0)) := by
    unfold starPoint slide
    funext i; simp only [Pi.add_apply]; fin_cases i <;> simp [unitT, add_div, add_assoc]
    abel

  rw [recital, recital, t.swing_pose h (a := ![b 0, b 2]) _ s]
  · simp [rotor, angleZ, add_comm (a 1), w _ _ _ spin]
  change p.refrain _ (a 2 + b 2 - b 2)
  have unit := h.unitT_pos.ne'
  rwa [refrain, add_sub_cancel_right, mul_assoc, mul_comm _ p.t.b.red,
    div_mul_cancel₀ _ unit]

theorem yturn (r a q) {v} (e : Turn v) :
    p.recital g r a (q + Pi.single 3 (p.t.b.a*v)) = p.recital g r a q := by
  unfold recital pose
  apply congrFun
  apply t.also
  let η : K4 := Pi.single (3 : Fin 4) (p.t.b.a*v)
  let z := starPoint p.t.b q (![a 0, a 2] 0)
  refine ⟨_, v, h.clock_turn z e, e, ?_⟩
  rw [show starPoint p.t.b (q+η) (![a 0, a 2] 0) = z+η from add_right_comm ..]
  simp only [deck]
  rw [add_assoc, add_sub_cancel]

theorem zturn (r a q) {Z} (e : Turn (p.angleZ Z)) :
    p.recital g r a (slide 0 Z q) = p.recital g r a q := by
  have s : starPoint p.t.b (slide 0 Z q) (a 0) = slide 0 Z (starPoint p.t.b q (a 0)) :=
    add_right_comm ..
  rw [recital, recital, t.swing_pose h (a := ![a 0, a 2]) _ s]
  · simp only [rotor, az_turn e, Iso.mat_ident]
    exact (t.tune _).turn _ e
  rw [sub_self]; exact p.refrain_zero

theorem listen (r a) {q q'} (u : q ∈ p.t.b.pocketBand) (v : q' ∈ p.t.b.pocketBand)
    (e : p.t.b.pocketChart q = p.t.b.pocketChart q') :
    p.recital g r a q = p.recital g r a q' := by
  have d := (h.regular.chart_eq u v).mp e
  have y := Geo.Peer.of_chart h.regular u v e

  have x : q 0 = q' 0 :=
    mul_right_cancel₀ h.regular.pocketUnit_pos.ne'
      (mul_right_cancel₀ h.regular.red_pos.ne' (sub_eq_zero.mp d.1))
  have z : Turn (p.angleZ (q 1 - q' 1)) := by
    rw [angleZ, sub_mul, sub_div]; exact d.2.1
  refine Eq.trans ?_ ((t.yturn h _ _ _ y.turn).trans (t.zturn h _ _ _ z))
  rw [mul_div_cancel₀ _ h.regular.a.pos.ne']
  congr 1
  funext i; simp only [slide, Pi.add_apply]
  fin_cases i <;> simp [x, y.depth]

end Plays

/-- Cartesian broadcast, with strict field cutoff. -/
def player (p : SetUp) (g : Player) : Braid :=
  fun k X => if e : X ∈ p.field then p.recital g (pass k) (sky k) (Classical.choose e) else 0

namespace Plays

variable (t : p.Plays g) (h : p.OK)
include t h

theorem player_chart (k) {q} (s : q ∈ p.t.b.pocketBand) :
    p.player g k (p.t.b.pocketChart q) = p.recital g (pass k) (sky k) q := by
  rw [player]; split
  · rename_i e
    exact t.listen h _ _ (h.shelf_pocket (Core.shelf e.choose_spec.1)) s e.choose_spec.2
  rename_i b
  rw [recital, t.off (fun w => b ⟨_, w, rfl⟩)]; rfl

theorem player_key (r a) {q} (s : q ∈ p.t.b.pocketBand) :
    p.player g (key r a) (p.t.b.pocketChart q) = p.recital g r a q :=
  t.player_chart h _ s

omit t in
theorem turn_field (a : Sky) {X} (s : X ∈ p.field) : a.turn.pos X ∈ p.field := by
  obtain ⟨q, (k : p.Core q), rfl⟩ := s
  obtain ⟨τ, ζ, e⟩ := Geo.Spring.exists_wheel h.regular (a 0) (a 1)
  exact ⟨_, h.core_peer k (Geo.Peer.of_slide τ ζ),
    by rw [Geo.Spring.slide_chart h.regular (h.shelf_pocket k.shelf), ← e]; rfl⟩

theorem player_turn (r a b) :
    p.player g (key r (still a+b)) = a.turn.pull (p.player g (key r b)) := by
  symm
  rw [Iso.pull_eq_iff]
  intro X
  by_cases s : X ∈ p.field
  · obtain ⟨q, k, rfl⟩ := s
    let Z := a 1 * 3 / p.t.b.pocketUnit
    have l : p.angleZ Z = a 1 := by
      rw [angleZ, show Z * _ = _ from div_mul_cancel₀ _ h.regular.pocketUnit_pos.ne',
        mul_div_cancel_right₀ _ (by norm_num)]
    have e : a.turn = Geo.wheel p.t.b (a 0 / p.unitT) Z := by
      change _ = Iso.az _ (p.angleZ Z)
      rw [l, mul_assoc, mul_comm _ p.t.b.red, div_mul_cancel₀ _ h.unitT_pos.ne']; rfl
    have v := h.shelf_pocket (Core.shelf k)
    rw [e, ← Geo.Spring.slide_chart h.regular v, ← e,
      t.player_key h _ _ ((Geo.Peer.of_slide _ _).mem v), t.player_key h _ _ v, t.turn h r a b q l]

  have e : a.turn.pos X ∉ p.field := by
    intro l
    have d := turn_field h (-a) l
    rw [show (-a).turn = a.turn.symm by rw [Sky.turn, Sky.turn, Iso.symm_az]; rfl,
      Iso.pos_symm_pos] at d
    exact s d
  simp [player, e, s]

omit t h in
theorem player_support {k X} (z : p.player g k X ≠ 0) : X ∈ p.field :=
  by_contra fun b => z (dite_eq_right b)

variable [Geo.Locate]

theorem player_lifts : Lifts (Function.uncurry (p.player g)) := by
  refine Stitch.desc h.regular ?_ ?_
  · let U := (Set.univ : Set (Key Feed)) ×ˢ p.t.b.pocketBand
    let tv (k : Key Feed) := ![sky k 0, sky k 2]
    have lk : LiftsOn Prod.fst U := .fst .id
    have lr : LiftsOn (fun z => pass z.1) U := .pi (fun i => lk.apply (.inr i))
    have la : LiftsOn (fun z => sky z.1) U := .pi (fun i => lk.apply (.inl i))
    have lt : LiftsOn (fun z => (tv z.1, z.2)) U :=
      (vec2 (la.apply 0) (la.apply 2)).pair LiftsOn.id.snd
    have ln : LiftsOn (fun z => p.pose (pass z.1) (tv z.1) z.2) U :=
      (lr.add (((lr.pair lt).post p.lifts_star).post h.lifts_clock)).pair lt
    exact (((ln.pair (la.apply 1)).post t.lifts)).congr
      (fun _ e => (t.player_chart h _ e.2).symm)
  · rintro ⟨k, X⟩ z
    obtain ⟨q, s, rfl⟩ := player_support z
    have s := Core.shelf s
    have w := h.valid.halo_le (p.t.db_halo₂ (h.depth s))
    rw [← Door.level_chart h.regular (h.shelf_pocket s)] at w
    exact (Door.quiet h.regular w).trans (by
      linarith only [h.regular.quiet_small, h.regular.quiet.pos])

theorem tone (w : p.repeats g) : p.Tone (p.player g) where
  support _ _ := player_support
  lifts := t.player_lifts h
  bounded := by
    obtain ⟨q, v⟩ := t.bounded
    refine ⟨q, fun k X => ?_⟩
    rw [player]; split
    · exact v _ _
    exact Price.zero
  symm _ _ := by
    rw [player]; split
    · exact t.symm _ _
    exact Matrix.isSymm_zero
  sync := ⟨t.player_turn h, by
    intro a e r b
    funext X
    rw [player, player]; split
    · exact t.beat h w r e b _
    rfl⟩
  period a r u i := by
    funext X
    rw [player, player]; split
    · exact t.period r a _ i
    rfl

omit [Geo.Locate] in
theorem player_song (s : p.Shelf n.q) : p.song (p.player g) n = g n := by
  funext ζ; rw [song, t.player_key h _ _ (h.shelf_pocket s), recital]
  change g (p.pose _ ![n.τ, n.v] _) ζ = _
  rw [show ![n.τ, n.v] = n.2.1 from funext fun i => by fin_cases i <;> rfl, pose_eta]

end Plays

/-! ### Range of the codec -/

structure Rendered (p : SetUp) (A : p.Amp) (f : Braid) : Prop extends p.Tone f where
  spec {n : Spot} : p.Shelf n.q → ∀ {j}, IntK j → p.noteAt f j n = p.notes A n j

theorem OK.render [FourierTheory] [GenericTheory] [Pane.Factory] [Geo.Locate]
    [TransferTheory] [FilterTheory] (h : p.OK) (w : p.Packed A) :
    ∃ f, p.Rendered A f := by
  have t := h.plays w
  refine ⟨_, t.tone h (h.play_repeats w), fun s _ i => ?_⟩
  rw [noteAt_eq, t.player_song h s, h.play_coeff w _ i]

namespace Rendered

variable {f : Braid} (t : p.Rendered A f) (h : p.OK)
include t h

theorem allowed (s : p.Shelf n.q) {j} (i : IntK j) (z : p.noteAt f j n ≠ 0) :
    p.Allowed Set.univ n j := by
  rw [t.spec s i] at z
  obtain ⟨c, e, b⟩ := h.seat_notes i z
  exact allowed_iff.mpr ⟨.ink c, trivial, e, b.on⟩

theorem mean (τ v r) : orbit f τ v r 0 = 0 := by
  funext X
  by_cases a : X ∈ p.field
  · obtain ⟨q, (b : p.Core _), rfl⟩ := a
    have y := t.spec (n := p.pose r ![τ, v] q) b.shelf IntK.zero
    rw [noteAt, pose_shift] at y
    refine y.trans ?_
    by_contra z
    obtain ⟨c, e, _⟩ := h.seat_notes IntK.zero z
    exact h.book.roster.ne _ e
  rw [orbit_mat]
  simp [t.off a, fourierCoeffZ_zero]

variable [GenericTheory] [Pane.Factory] (w : p.Packed A)
include w

theorem lists : p.Lists .metric A f := by
  intro c n s
  rw [t.spec s.1.shelf (h.carrier c).index, h.notes_sit w .refl s, boxValue, h.send_take s]

theorem codes : p.codeY f = A := by
  funext c u
  by_cases a : p.OnAir c u
  · have e := t.lists h w (h.sit_visit a)
    rw [h.visit_label a] at e
    exact (code_visit h a _ f).trans e.symm
  exact (ite_eq_right a).trans (by_contra (fun z => a (w.support _ _ z))).symm

theorem ax [ArcTheory] [ElemTheory] : p.AxHard f where
  toTone := t.toTone
  mean := t.mean h
  uses i j := {
    lifts := t.lifts.entry _ _
    period _ a r _ e := congrArg (fun F : MF => F _ i j) (t.period a r e)
    beat _ _ e r a := congrArg (fun F : MF => F _ i j) (t.sync.beat e r a)
    outer s o _ _ _ := by
      unfold entry
      simp only [t.outside h s (fun c => o c.2.2)]
    allowed s k z := t.allowed h s k (fun e => z (congrArg (· i j) e))
    hol := by
      intro n a s v
      cases a with
      | ink c =>
        by_cases b : p.Core n.q
        · exact fun _ u x => Lists.hol (t.lists h w) (c := c) h w ⟨b, v⟩ u x i j

        refine (Hol.const 0).congr ?_
        intro m d
        have l := h.cone_shelf s d
        have k : p.noteAt f (p.S.ax c) m = 0 := by
          rw [t.spec l (h.carrier c).index]
          by_contra z
          obtain ⟨_, _, a⟩ := h.seat_notes (h.carrier c).index z
          exact b ((h.cone_core d).mp (h.Seat_core a))
        rw [strip, Stage.Letter.ax,
          show p.color (entry f i j) (p.S.ax c) m = 0 from congrArg (· i j) k, mul_zero]
      | _ =>
        refine (Hol.const 0).congr ?_
        intro m d
        rw [strip, ← orbit_color]
        rw [Stage.Letter.ax, t.mean h]
        exact (mul_zero _).symm }

end Rendered

variable [ArcTheory] [ElemTheory] [FourierTheory] [GenericTheory]
variable [Pane.Factory] [Geo.Locate] [TransferTheory] [FilterTheory]

theorem OK.encode (h : p.OK) (w : p.Packed A) : ∃ f, p.AxHard f ∧ p.codeY f = A :=
  let ⟨_, t⟩ := h.render w
  ⟨_, t.ax h w, t.codes h w⟩

end SetUp
end

section

open ZoomCalc

public theorem codecs [Request] [Design] [Forecast] [Block]
    [ArcTheory] [ElemTheory] [FourierTheory] [IntegrationTheory] [GenericTheory]
    [Pane.Factory] [Geo.Locate] [TransferTheory] [FilterTheory]
    [ClockTheory] [RawTheory] [HullTheory] [EchoTheory] :
    CodecTheory where
  book h :=
    let w := EchoTheory.radio h
    h.library_ready (h.clock_sector w) (h.ax_sector w) (fun i {_} t => h.lift_code t i)
      (fun _ a => h.encode a)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Fan.codecs

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
