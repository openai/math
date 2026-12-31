module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearWork.HearMantle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysPhaseAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Changing cutoffs

Geometry behind changing the heat, or otherwise refining, in
the matched profile calculus of ADS qscreen.

To paste a center term we require, after cropping, the palette
condition in particular. We use a rectangular criterion;
on the relevant support the widths all line up. This also
works with a new, smaller cutoff scale (from heating or
additional marks), while allowing the original centered term
to have larger support.

The main lemma is `recrop`: a center term localized in
the previous scale, cropped in the new, gives a bulk term.

With this in hand we get the algebra operations on field
families and the stability under refinement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearWork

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

open scoped ZoomCalc.KGrow

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
variable {R : Range} {X RX : Type} [Reps X RX] {S : Scope X}
variable {m : K} {j v : ℝ} {u : TField A} {f : X → TField A}

variable {x y : KV 4} {R' : Range} {m' : K} {j' : ℝ}

/-! ## Rectangles -/

abbrev hotRect (R : Range) (j : ℝ) : KV 4 → Set (KV 4) := (hot R.P j).rect

/-- The temporal width at x. -/
def span (R : Range) (x : KV 4) : K :=
  mon R.P.p * (R.P.s.L (x 0) + krad (space x))

theorem x_high_iff :
    High 0 (xRat R.P.s j x) ↔ High 0 (krad (space x) / b R.P.s j (x 0)) := by
  unfold xRat rhoDisk
  zprice []

theorem hotRect_dark (hx : High 0 (xRat R.P.s j x)) :
    y ∈ hotRect R j x ↔ High 0 ((y 0 - x 0) / span R x) ∧
      High 0 ((b R.P.s j (x 0))⁻¹ • (space y - space x)) := by
  simp only [hotRect, Plan.rect, Set.mem_ofPred_eq]
  erw [Plan.spaceWidth_some _ rfl, ite_eq_left (x_high_iff.mp hx)]
  rfl

theorem hotRect_lit (hx : ¬ High 0 (xRat R.P.s j x)) :
    y ∈ hotRect R j x ↔ High 0 ((y 0 - x 0) / span R x) ∧ space y ∈ earDisc R.P.p x := by
  simp only [hotRect, Plan.rect, Set.mem_ofPred_eq]
  erw [Plan.spaceWidth_some _ rfl, ite_eq_right ((not_congr x_high_iff).mp hx)]
  refine and_congr Iff.rfl ?_
  change High 0 ((mon R.P.p * krad (space x))⁻¹ • (space y - space x)) ↔ High _ _
  unfold rhoDisk
  zprice []

theorem span_pos (hr : R.Valid j) (x) : 0 < span R x :=
  mul_pos (mon_pos _) (add_pos_of_pos_of_nonneg (hr.plan.strip.pos _) (krad_nonneg _))

theorem x_central (hr : R.Valid j) (hx : Price 0 (xRat R.P.s j x)) :
    High 0 (krad (space x) / R.P.s.L (x 0)) := by
  unfold xRat rhoDisk b at hx
  zprice [hx, hr.heat.1]

theorem span_time (hr : R.Valid j) (hx : Price 0 (xRat R.P.s j x)) {t : K} :
    High 0 ((t - x 0) / span R x) ↔ t ∈ timeDisc R.P (x 0) := by
  change _ ↔ High _ _
  unfold span
  zprice [x_central hr hx, hr.plan.strip.pos (x 0)]

theorem Tighten.span_time (h : Tighten R R' m m' j j') (hx : Price 0 (xRat R.P.s j x))
    {t : K} (ht : High 0 ((t - x 0) / span R' x)) :
    t ∈ timeDisc R.P (x 0) := by
  have hp := span_pos h.new x
  change High _ _
  unfold span at *
  zprice [ht, hp, h.plan.strip (x 0), h.plan.tier, x_central h.old hx]

theorem Tighten.patch (h : Tighten R R' m m' j j') (hx : Price 0 (xRat R.P.s j x))
    (hl : ¬ High 0 (xRat R'.P.s j' x)) :
    hotRect R' j' x ⊆ patch R.P x R.P.p :=
  fun _ hy =>
    let g := (hotRect_lit hl).mp hy
    ⟨h.span_time hx g.1, High.mono g.2 h.plan.tier.ge⟩

variable [ArcTheory] [ElemTheory] [Neck.ExpansionTheory] [Neck.NeckTheory]
  [PaletteTheory] [PhasePaletteTheory]

theorem Tighten.spot_lit (h : Tighten R R' m m' j j') (hx : Price 0 (xRat R.P.s j x))
    (hl : ¬ High 0 (xRat R'.P.s j' x)) :
    x ∈ R.spot m j ∧ High 0 (yRat m R.T x) :=
  let g := lit h.new h.mass hl
  ⟨⟨h.past ⟨g.2.1, .inl g.2.2.le⟩, hx⟩, h.far g.1⟩

theorem hotRect_zero (hr : R.Valid j) (hx : High 0 (xRat R.P.s j x))
    (hy : y ∈ hotRect R j x) :
    High 0 (xRat R.P.s j y) := by
  obtain ⟨ht, hd⟩ := (hotRect_dark hx).mp hy
  have hb := b_same hr ((span_time hr hx.price).mp ht)
  unfold xRat at *
  zprice [hx, hd, hb, radius_diff y x]

theorem price_of_small (hr : R.Valid j) (h : mask R.P.s j x ≠ 1) :
    Price 0 (xRat R.P.s j x) :=
  Price.one.of_le (x_nonneg hr _) (le_of_not_ge fun g => h (mask_one g))

theorem cap_space (hr : R.Valid j) (hp : Price 0 (xRat R.P.s j x)) :
    Price (3 * Jj) (space x) := by
  unfold xRat b at hp
  zprice [hp, radius_val x, hr.heat.1, hr.plan.strip.pos (x 0), hr.plan.strip.price (x 0)]

theorem mask_hol (hr : R.Valid j) (x) : Hol (mask R.P.s j) (hotRect R j x) := by
  by_cases he : ∃ y ∈ hotRect R j x, mask R.P.s j y ≠ 1
  swap
  · push Not at he
    exact (Hol.const 1).congr fun _ hy => (he _ hy).symm
  obtain ⟨y, hy, he⟩ := he
  rw [hotRect, ← (hot_valid hr).rect_eq hy]
  by_cases hl : High 0 (xRat R.P.s j y)
  · exact (Hol.const 0).congr fun _ hz => (mask_zero (hotRect_zero hr hl hz)).symm
  have hp := price_of_small hr he
  have tm := lit hr (.inr rfl) hl
  have hu : R.Mantle 0 j 0 (fun _ => mask R.P.s j) :=
    (mantle_mask (valid_single hr Price.zero) (.inr rfl)).mantle () trivial
  apply (patch_hol hu hr ⟨⟨tm.2.1, .inl tm.2.2.le⟩, hp⟩ (.inr ⟨rfl, tm.1⟩)).mono
  intro z hz
  obtain ⟨ht, hd⟩ := (hotRect_lit hl).mp hz
  exact ⟨(span_time hr hp).mp ht, hd⟩

variable {i : K → X} {g : K → K → K}

theorem Trip.oldX (p : Trip S j i g) {z} (hz : z ∈ delta) (x : KV 4) :
    valZ (xRat (S.F.plan (i z)).s j (Box.center (g z) x)) =
      valZ (xRat (S.F.plan (i 0)).s j x) := by
  simpa only [parts] using! p.x_same hz (x 0) (space x)

theorem Trip.xCheap (p : Trip S j i g) {z} (hz : z ∈ delta) (x : KV 4) :
    Price 0 (xRat (S.F.plan (i z)).s j (Box.center (g z) x)) ↔
      Price 0 (xRat (S.F.plan (i 0)).s j x) :=
  valZ_eq_valZ.mp (p.oldX hz x) 0

theorem Trip.xDark (p : Trip S j i g) {z} (hz : z ∈ delta) (x : KV 4) :
    High 0 (xRat (S.F.plan (i z)).s j (Box.center (g z) x)) ↔
      High 0 (xRat (S.F.plan (i 0)).s j x) := by
  zprice [p.oldX hz x]

theorem Trip.simple (p : Trip S j i g) (hu : S.Mantle m j v f)
    (hx : x ∈ (S.range (i 0)).spot m j)
    (hw : High 0 (yRat m S.T x)) :
    Arc (fun z => f (i z) 0 (Box.center (g z) x)) :=
  p.lab hu (t := x 0) (y := space x) (by rw [parts]; exact hx)
    (by rw [parts]; exact .inl hw)

theorem Trip.arc_mask (p : Trip S j i g) (x : KV 4) :
    Arc (fun z => mask (S.F.plan (i z)).s j (Box.center (g z) x)) := by
  by_cases h : High 0 (xRat (S.F.plan (i 0)).s j x)
  · exact (Arc.const 0).congr fun _ hz => (mask_zero ((p.xDark hz x).mpr h)).symm
  by_cases hp : Price 0 (xRat (S.F.plan (i 0)).s j x)
  · have q := lit (p.good zero_mem_delta) (.inr rfl) h
    exact p.simple (mantle_mask p.valid (.inr rfl))
      ⟨⟨q.2.1, .inl q.2.2.le⟩, hp⟩ q.1
  · exact (Arc.const 1).congr fun _ hz => Eq.symm (by
      by_contra hn
      exact hp ((p.xCheap hz x).mp (price_of_small (p.good hz) hn)))

theorem jointMask (hs : S.Valid j) {U : Set (X × KV 4)}
    (hd : Set.MapsTo Prod.fst U S.F.dom) :
    LiftsOn (fun p => mask (S.F.plan p.1).s j p.2) U :=
  (((LiftsOn.const _).mul (lifts_xRat hs LiftsOn.id.fst hd LiftsOn.id.snd)).sub
    (.const _)).smoothTransition

/-! ## Rectangle test -/

structure Rect (S : Scope X) (j v : ℝ) (w : X → KV 4 → A) : Prop where
  lifts : LiftsOn (Function.uncurry w) (S.F.dom ×ˢ kThick (2 * S.F.k) kTube)
  hol {a} : a ∈ S.F.dom → ∀ x ∈ kTube, Hol (w a) (hotRect (S.range a) j x)
  price {a} : a ∈ S.F.dom → ∀ x ∈ kTube, Price v (w a x)
  period {a} : a ∈ S.F.dom → ∀ t z n, IntK n →
    w a (ktx (t + K.pi * n) z) = w a (ktx t z)
  agree {a b r} : S.sync a b r → ∀ x, w a x = w b x

namespace Rect

variable {w : X → KV 4 → A}

theorem per (hw : Rect S j v w) (a) (ha : a ∈ S.F.dom) :
    PerT (fun _ => w a) kTube where
  phase _ _ _ _ _ := rfl
  time _ t z _ n hn := by
    rw [show 2 * K.pi * n = K.pi * (n + n) by ring]
    exact hw.period ha t z _ (hn.add hn)

theorem finish (hw : Rect S j v w)
    (h : (S.hot j).Bulk v (fun a _ => w a)) : S.Bulk j v (fun a _ => w a) :=
  ⟨h, fun _ ha _ t z _ => by simpa only [mul_one] using hw.period ha t z 1 .one,
    fun hr _ _ _ x _ => hw.agree hr x⟩

theorem of_center (hw : Rect S j v w) (hs : S.Valid j)
    (hp : ∀ a ∈ S.F.dom, ∀ x, w a x ≠ 0 → Price (3 * Jj) (space x))
    (ha : ∀ {i g}, Trip S j i g → ∀ x, Arc (fun z => w (i z) (Box.center (g z) x))) :
    S.Bulk j v (fun a _ => w a) :=
  hw.finish (Family.Bulk.of_rect (hot_scope hs) hw.per hw.lifts
    (fun _ => hw.hol) (fun _ => hw.price)
    (fun _ h _ _ => hp _ h _) (fun h _ _ => ha ⟨hs, h⟩ _))

theorem of_turn (hw : Rect S j v w) (hs : S.Valid j)
    (ha : ∀ {i g}, Trip S j i g → ∀ x ∈ kTube, Arc (fun z => w (i z) (Box.turnT (g z) x))) :
    S.Bulk j v (fun a _ => w a) := by
  apply hw.finish
  refine Family.Bulk.mk ?_ (fun _ h _ => hw.price h) ?_ (fun h _ => ha ⟨hs, h⟩)
  · intro a h
    exact Plan.Bulk.of_rect (hot_valid (hs.range a h)) (hw.per a h)
      (hw.lifts.comp (.pair (.const a) .id) (fun _ hx => ⟨h, hx⟩))
      (hw.hol h)
  · exact hw.lifts.comp (.pair LiftsOn.id.fst LiftsOn.id.snd.snd)
      (fun _ hp => ⟨hp.1, subset_kThick hp.2.2⟩)

end Rect

/-! ## Bulk operations -/

section
variable {f' : X → TField A}

theorem bulk_const (hs : S.Valid j) {c : A} (hc : Price v c) :
    S.Bulk j v (fun _ _ _ => c) :=
  ⟨.const (hot_scope hs) hc, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

theorem bulk_add (h : S.Bulk j v f) (h' : S.Bulk j v f') :
    S.Bulk j v (fun a θ x => f a θ x + f' a θ x) :=
  ⟨h.bulk.add h'.bulk,
    fun _ ha _ _ _ hx => congrArg₂ _ (h.deck _ ha _ _ _ hx) (h'.deck _ ha _ _ _ hx),
    fun r _ _ e _ hx => congrArg₂ _ (h.agree r e hx) (h'.agree r e hx)⟩

theorem bulk_sub (h : S.Bulk j v f) (h' : S.Bulk j v f') :
    S.Bulk j v (fun a θ x => f a θ x - f' a θ x) :=
  ⟨h.bulk.sub h'.bulk,
    fun _ ha _ _ _ hx => congrArg₂ _ (h.deck _ ha _ _ _ hx) (h'.deck _ ha _ _ _ hx),
    fun r _ _ e _ hx => congrArg₂ _ (h.agree r e hx) (h'.agree r e hx)⟩

theorem bulk_smul (hs : S.Valid j) {q} {w : X → TField K}
    (hw : S.Bulk j q w) (h : S.Bulk j v f) :
    S.Bulk j (q + v) (fun a θ x => w a θ x • f a θ x) :=
  ⟨hw.bulk.smul h.bulk (hot_scope hs),
    fun _ ha _ _ _ hx => congrArg₂ _ (hw.deck _ ha _ _ _ hx) (h.deck _ ha _ _ _ hx),
    fun r _ _ e _ hx => congrArg₂ _ (hw.agree r e hx) (h.agree r e hx)⟩

theorem bulk_congr (hs : S.Valid j) (h : S.Bulk j v f)
    (he : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ kThick (2 * S.F.k) kTube → f a θ x = f' a θ x) :
    S.Bulk j v f' where
  bulk := h.bulk.congr (hot_scope hs) he
  deck a ha θ t z hx := by
    have hy : ktx (t + K.pi) z ∈ kTube := by
      rw [tube_iff, spatial] at hx ⊢
      exact hx
    rw [← he _ ha _ _ (subset_kThick hx), ← he _ ha _ _ (subset_kThick hy),
      h.deck _ ha _ _ _ hx]
  agree r _ _ e _ hx := by
    rw [← he _ (hs.sync r).left _ _ (subset_kThick hx),
      ← he _ (hs.sync r).right _ _ (subset_kThick hx), h.agree r e hx]

end

theorem bulk_antimask (hs : S.Valid j) :
    S.Bulk j 0 (fun a _ x => 1 - mask (S.F.plan a).s j x) := by
  have hr : Rect S j 0 (fun a x => 1 - mask (S.F.plan a).s j x) :=
    { lifts := .sub (.const _) (jointMask hs (fun _ h => h.1))
      hol := fun ha _ _ => (Hol.const _).sub (mask_hol (hs.range _ ha) _)
      price := fun _ _ _ => Price.one.sub (mask_price ..)
      period := fun ha _ _ _ hn => congrArg _ (mask_period (hs.range _ ha) _ _ hn)
      agree := fun he _ => by rw [(hs.sync he).strip] }
  exact hr.of_center hs (fun _ ha _ h =>
    let hj := hs.range _ ha
    cap_space hj (price_of_small hj (Ne.symm (sub_ne_zero.mp h))))
    (fun p x => (Arc.const _).sub (p.arc_mask x))

theorem bulk_mask (hs : S.Valid j) :
    S.Bulk j 0 (fun a _ x => mask (S.F.plan a).s j x) := by
  simpa only [sub_sub_cancel] using bulk_sub (bulk_const hs Price.one) (bulk_antimask hs)

theorem bulk_crop (hs : S.Valid j) (hf : S.Bulk j v f) :
    S.Bulk j v (fun a => crop (S.F.plan a).s j (f a)) := by
  simpa only [zero_add] using! bulk_smul hs (bulk_mask hs) hf

theorem Trip.turn_mask (p : Trip S j i g) (hx : x ∈ kTube) :
    Arc (fun z => mask (S.F.plan (i z)).s j (Box.turnT (g z) x)) :=
  (bulk_mask p.valid).bulk.arc p.path 0 x hx

/-- To lift a masked term it suffices to lift the other factor
where the mask might be nonzero (using an overlapping cover). -/
theorem lifts_masked (hs : S.Valid j) {g : X → KV 4 → A}
    {U : Set (X × KV 4)} (hu : Set.MapsTo Prod.fst U S.F.dom)
    (hg : LiftsOn (Function.uncurry g)
      {p ∈ U | ¬ High 0 (xRat (S.F.plan p.1).s j p.2)}) :
    LiftsOn (fun p => mask (S.F.plan p.1).s j p.2 • g p.1 p.2) U := by
  have hx := lifts_xRat hs LiftsOn.id.fst hu LiftsOn.id.snd
  refine LiftsOn.glue₂ (.lt hx (.const (1/2))) (.lt (.const (1/4)) hx)
    (fun _ _ => or_iff_not_imp_left.mpr fun h => lt_of_lt_of_le (by norm_num) (not_lt.mp h)) ?_ ?_
  · refine (LiftsOn.const 0).congr fun p h => ?_
    have he : mask (S.F.plan p.1).s j p.2 = 0 :=
      K.smoothTransition.zero_of_nonpos (by linarith only [h.2])
    rw [he, zero_smul]
  · exact ((jointMask hs hu).mono (fun _ h => h.1)).smul
      (hg.mono (fun _ h => ⟨h.1, fun he => (not_lt.mpr h.2.le) (by kgrow [he])⟩))

theorem crop_congr (hs : S.Valid j) (hm : Mass m) {f' : X → TField A}
    (h : S.Bulk j v (fun a => crop (S.F.plan a).s j (f a)))
    (he : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ S.thru m → f a θ x = f' a θ x) :
    S.Bulk j v (fun a => crop (S.F.plan a).s j (f' a)) := by
  refine bulk_congr hs h ?_
  intro a ha θ x hx
  change mask (S.range a).P.s j x • _ = mask (S.range a).P.s j x • _
  rcases lit_thru (hs.range a ha) hm hx with h₀|hp
  · rw [h₀, zero_smul, zero_smul]
  · rw [he a ha θ x hp]

/-! ## Localized terms -/

/-- A convenient representative on the full spacetime,
globally localized, neutral, and lifting past screen everywhere. -/
structure Shade (S : Scope X) (m : K) (j v : ℝ) (w : X → KV 4 → A) : Prop where
  core : S.Mantle m j v (fun a _ => w a)
  lifts : LiftsOn (Function.uncurry w)
    {p | p.1 ∈ S.F.dom ∧ p.2 ∈ (S.range p.1).pastScreen m}
  tiny {a x} : w a x ≠ 0 → x ∈ (S.range a).spot m j

theorem exists_shade (hf : S.Mantle m j v f) (hs : S.Valid j)
    (hv : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ S.thru m → 2 ≤ xRat (S.F.plan a).s j x →
      f a θ x = 0) :
    ∃ w, Shade S m j v w ∧ ∀ a ∈ S.F.dom, ∀ θ x, x ∈ S.thru m → w a x = f a θ x := by
  classical
  let w a x := if x ∈ (S.range a).spot m j then f a 0 x else 0
  have he (a) (ha : a ∈ S.F.dom) (θ x) (hx : x ∈ (S.range a).spot m j) :
      f a θ x = w a x :=
    ((hf.mantle a ha).neutral x hx θ).trans (ite_eq_left hx).symm
  have hlt (a) (ha : a ∈ S.F.dom) (x) (hx : x ∈ (S.range a).pastScreen m)
      (hd : xRat (S.F.plan a).s j x < 3) :
      x ∈ (S.range a).spot m j :=
    ⟨hx, (by zprice [] : Price 0 (3:K)).of_le (x_nonneg (hs.range a ha) _) hd.le⟩
  refine ⟨w, ⟨mantle_congr hf hs he, ?_, fun h => by_contra fun h' => h (ite_eq_right h')⟩, ?_⟩
  · let U := {p : X × KV 4 | p.1 ∈ S.F.dom ∧ p.2 ∈ (S.range p.1).pastScreen m}
    have hx := lifts_xRat hs (U := U) LiftsOn.id.fst (fun _ h => h.1) LiftsOn.id.snd
    refine LiftsOn.glue₂ (.lt hx (.const 3)) (.lt (.const 2) hx)
      (fun _ _ => or_iff_not_imp_left.mpr fun h => lt_of_lt_of_le (by norm_num) (not_lt.mp h)) ?_ ?_
    · exact (hf.joint.mono (fun _ h => ⟨h.1.1, hlt _ h.1.1 _ h.1.2 h.2⟩)).congr
        (fun _ h => he _ h.1.1 _ _ (hlt _ h.1.1 _ h.1.2 h.2))
    · refine (LiftsOn.const 0).congr fun p h => Eq.symm ?_
      unfold Function.uncurry w
      split
      · exact hv _ h.1.1 _ _ (spot_thru (hs.range _ h.1.1) m ‹_›) h.2.le
      · rfl
  · intro a ha θ x hx
    unfold w
    split
    · exact ((hf.mantle a ha).neutral x ‹_› θ).symm
    · exact (hv a ha θ x hx (le_of_not_gt fun e =>
        ‹¬ _› (hlt a ha x hx.1 (e.trans (by norm_num))))).symm

variable {Y RY : Type} [Reps Y RY] {S' : Scope Y} {q : Y → X}

namespace Shade

variable {w : X → KV 4 → A} (hw : Shade S m j v w)
include hw

theorem price {a} (ha : a ∈ S.F.dom) (x) : Price v (w a x) := by
  by_cases h : w a x = 0
  · rw [h]; exact .zero
  exact (hw.core.mantle a ha).price x (hw.tiny h)

theorem period (hs : S.Valid j) {a} (ha : a ∈ S.F.dom) (t z n) (hn : IntK n) :
    w a (ktx (t + K.pi * n) z) = w a (ktx t z) := by
  by_cases h : ktx t z ∈ (S.range a).spot m j
  · exact (hw.core.mantle a ha).period t z h n hn
  refine Eq.trans (b := 0) ?_ (by_contra fun he => h (hw.tiny (Ne.symm he)))
  exact by_contra fun he =>
    h (spot_radius (hw.tiny he) (by simp only [rhoDisk, spatial])
      (congrArg _ (b_period (hs.range a ha) t hn).symm))

theorem agree (hs : S.Valid j) {a b r} (hr : S.sync a b r) (x) : w a x = w b x := by
  by_cases h : x ∈ (S.range a).spot m j
  · exact hw.core.agree hr h
  refine Eq.trans (b := 0) (by_contra fun he => h (hw.tiny he)) ?_
  rw [spot_sync (hs.sync hr)] at h
  exact by_contra fun he => h (hw.tiny (Ne.symm he))

variable (h : Refocus S S' m m' j j' q)
include h

theorem rect : Rect S' j' v (fun a x => mask (S'.F.plan a).s j' x • w (q a) x) where
  lifts := by
    refine lifts_masked h.new (g := fun a => w (q a)) (fun _ hp => hp.1) ?_
    refine hw.lifts.comp (.pair (h.lifts.comp LiftsOn.id.fst
      (fun _ hp => hp.1.1)) LiftsOn.id.snd) ?_
    exact fun _ hp =>
      let ht := h.point hp.1.1
      let hl := lit ht.new h.mass hp.2
      ⟨h.mapsTo hp.1.1, ht.past ⟨hl.2.1, .inl hl.2.2.le⟩⟩
  hol {a} ha x _ := by
    by_cases he : ∃ y ∈ hotRect (S'.range a) j' x,
        mask (S'.F.plan a).s j' y • w (q a) y ≠ 0
    swap
    · push Not at he
      exact (Hol.const _).congr fun _ hy => (he _ hy).symm
    obtain ⟨y, hy, he⟩ := he
    have hl : ¬ High 0 (xRat (S'.F.plan a).s j' y) :=
      fun hh => he (by rw [mask_zero hh, zero_smul])
    have ht := h.point ha
    rw [hotRect, ← (hot_valid ht.new).rect_eq hy]
    have hn := hw.tiny (right_ne_zero_of_smul he)
    exact (mask_hol ht.new y).smul
      ((patch_hol (hw.core.mantle (q a) (h.mapsTo ha)) ht.old hn
        (.inr ⟨rfl, (ht.spot_lit hn.2 hl).2⟩)).mono (ht.patch hn.2 hl))
  price {a} ha x _ := by
    simpa only [zero_add] using (mask_price (S'.F.plan a).s j' x).smul (hw.price (h.mapsTo ha) x)
  period ha _ _ _ hn := congrArg₂ _ (mask_period (h.point ha).new _ _ hn)
    (hw.period h.old (h.mapsTo ha) _ _ _ hn)
  agree hr x := by rw [(h.new.sync hr).strip, hw.agree h.old (h.sync hr) x]

theorem crop :
    S'.Bulk j' v (fun a _ x => mask (S'.F.plan a).s j' x • w (q a) x) := by
  refine (hw.rect h).of_center h.new
    (fun _ ha _ he => cap_space (h.point ha).old (hw.tiny (right_ne_zero_of_smul he)).2) ?_
  intro i g p x
  let ro := S.range (q (i 0))
  let rn := S'.range (i 0)
  let o : Trip S j (fun z => q (i z)) g := ⟨h.old, h.paths p.path⟩
  by_cases hx : High 0 (xRat rn.P.s j' x)
  · refine (Arc.const 0).congr fun _ hz => ?_
    rw [mask_zero ((p.xDark hz x).mpr hx), zero_smul]
  refine (p.arc_mask x).smul ?_
  by_cases hp : Price 0 (xRat ro.P.s j x)
  · have hd := (h.point (p.mem zero_mem_delta)).spot_lit hp hx
    exact o.simple hw.core hd.1 hd.2
  exact (Arc.const 0).congr fun _ hz => Eq.symm (by_contra fun he =>
    hp ((o.xCheap hz x).mp (hw.tiny he).2))

end Shade

theorem recrop (h : Refocus S S' m m' j j' q) (hf : S.Mantle m j v f)
    (hv : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ S.thru m → 2 ≤ xRat (S.F.plan a).s j x →
      f a θ x = 0) :
    S'.Bulk j' v (fun a => crop (S'.F.plan a).s j' (f (q a))) := by
  obtain ⟨w, hw, e⟩ := exists_shade hf h.old hv
  exact crop_congr h.new h.mass (f := fun a _ => w (q a)) (hw.crop h)
    (fun _ ha _ _ hx => e _ (h.mapsTo ha) _ _ ((h.point ha).thru hx))

/-! ## Annular generators -/

def column (x : KV 4) : Set (KV 4) :=
  {y | space y ∈ earDisc 0 x}

structure Stationary (g : KV 4 → A) : Prop where
  fixed {x y : KV 4} : space x = space y → g x = g y
  lifts : LiftsOn g {x | rhoDisk x ∈ radiusInterval ∧ 0 < rhoDisk x}
  hol {x : KV 4} : x ∈ kTube → 0 < rhoDisk x → Hol g (column x)

theorem tube_radius_set (hx : x ∈ kTube) : rhoDisk x ∈ Set.Icc 0 2 :=
  ⟨rho_nonneg _, tube_radius.mp hx⟩

theorem thick_radius_set {d} (hd : 0 ≤ d) (hx : x ∈ kThick d kTube) :
    rhoDisk x ∈ radiusInterval := by
  obtain ⟨y, hy, h⟩ := hx
  refine ⟨rhoDisk y, tube_radius_set hy, ?_⟩
  change High 0 _
  zprice [space_high h, radius_diff x y, hd]

variable [Box.StepTheory]

theorem turn_column {f} (hf : Box.Step f) (hx : x ∈ kTube)
    (hp : 0 < rhoDisk x) : Box.turnT f x ∈ column x := by
  obtain ⟨d, hd⟩ := exists_exact hp.ne'
  have hw : Price d (space x) := by zprice [hd, radius_val x]
  have h := (hf.price_turnT_center hx hw).ksp
  rw [ksp_sub, Box.ksp_center] at h
  change Price _ (space _ - space _) at h
  change High 0 _
  zprice [h, hd]

theorem lit_pos (hr : R.Valid j) (hl : ¬ High 0 (xRat R.P.s j x)) :
    0 < rhoDisk x :=
  (lit hr (.inr rfl) hl).2.1

theorem Stationary.crop {w : KV 4 → A} (hw : Stationary w) (hs : S.Valid j)
    (hp : ∀ a ∈ S.F.dom, ∀ x ∈ kTube, ¬ High 0 (xRat (S.F.plan a).s j x) → Price v (w x)) :
    S.Bulk j v (fun a => crop (S.F.plan a).s j (fun _ => w)) := by
  have hr : Rect S j v (fun a x => mask (S.F.plan a).s j x • w x) := by
    refine ⟨?_, ?_, ?_, ?_, fun he _ => by rw [(hs.sync he).strip]⟩
    · exact lifts_masked hs (g := fun _ => w) (fun _ h => h.1)
        (hw.lifts.comp LiftsOn.id.snd (fun _ h =>
          ⟨thick_radius_set (by zprice [hs.family.lower]) h.1.2, lit_pos (hs.range _ h.1.1) h.2⟩))
    · intro a ha x hx
      have hr := hs.range a ha
      by_cases hl : High 0 (xRat (S.F.plan a).s j x)
      · exact (Hol.const _).congr fun _ hy =>
          ((congrArg (· • w _) (mask_zero (hotRect_zero hr hl hy))).trans (zero_smul ..)).symm
      exact (mask_hol hr x).smul ((hw.hol hx (lit_pos hr hl)).mono fun _ hy =>
        High.mono ((hotRect_lit hl).mp hy).2 (p_nonneg hr))
    · intro a ha x hx
      by_cases hl : High 0 (xRat (S.F.plan a).s j x)
      · rw [mask_zero hl, zero_smul]
        exact .zero
      simpa only [zero_add] using (mask_price (S.F.plan a).s j x).smul (hp a ha x hx hl)
    · exact fun ha _ _ _ hn => congrArg₂ _ (mask_period (hs.range _ ha) _ _ hn)
        (hw.fixed (by rw [spatial, spatial]))
  refine hr.of_turn hs ?_
  intro i g p x hx
  refine (p.turn_mask hx).smul ?_
  by_cases hd : 0 < rhoDisk x
  · exact hw.hol hx hd (p.slide.step.walk.arc_turnT (subset_kThick hx))
      fun _ hz => turn_column (p.slide.step.ok hz) hx hd
  have hz : rhoDisk x = 0 := le_antisymm (not_lt.mp hd) (rho_nonneg _)
  have he : space x = 0 := by zprice [hz, radius_val x]
  exact (Arc.const (w x)).congr fun _ hy => hw.fixed (by
    rw [(p.slide.step.ok hy).turnT_axis he]
    exact (Box.ksp_center _ _).symm)

theorem column_radius (hx : x ∈ kTube) (hp : 0 < rhoDisk x) (hy : y ∈ column x) :
    rhoDisk y ∈ disc 0 (rhoDisk x) := by
  have h := radius_close (show space y ∈ earDisc 0 x from hy)
  rw [mem_disc]
  zprice +sign [h, hp, tube_radius.mp hx]

theorem column_scale (hp : 0 < rhoDisk x) {y : K → KV 4}
    (ha : Arc y) (hy : Set.MapsTo y delta (column x)) :
    Scale (fun z => rhoDisk (y z)) :=
  let h z hz := radius_near le_rfl hp (radius_close (y := y z) (hy hz))
  radius_scale ha (fun _ hz => pos_move hp (h _ hz))
    fun _ hz => (h _ hz).trans (h _ zero_mem_delta).symm

theorem Radial.stationary {g : K → A} (hg : Radial v g) :
    Stationary (fun x => g (rhoDisk x)) where
  fixed e := by rw [rhoDisk, rhoDisk, e]
  lifts := hg.lifts.comp (lifts_radius .id) fun _ h => h.1
  hol hx hp _ ha hy := hg.hol _ (tube_radius_set hx) (column_scale hp ha hy).arc
    (fun _ hz => column_radius hx hp (hy hz))

theorem Radial.field {g : K → A} (hg : Radial v g) (hs : S.Valid j) (hm : Mass m) :
    S.FieldOK m j v (fun _ _ x => g (rhoDisk x)) :=
  ⟨hg.mantle hs hm, hg.stationary.crop hs (fun _ _ _ hx _ =>
    hg.price _ (subset_kThick (tube_radius_set hx)))⟩

theorem stat_inv : Stationary (fun x => (rhoDisk x)⁻¹) where
  fixed e := by rw [rhoDisk, rhoDisk, e]
  lifts := (lifts_radius .id).inv (fun _ h => h.2.ne')
  hol _ hp _ ha hy := (column_scale hp ha hy).arc_inv

theorem stat_space : Stationary space where
  fixed e := e
  lifts := lifts_space .id
  hol _ _ _ ha _ := arc_space ha

theorem Stationary.smul {w : KV 4 → K} {g : KV 4 → A}
    (hw : Stationary w) (hg : Stationary g) :
    Stationary (fun x => w x • g x) where
  fixed e := by rw [hw.fixed e, hg.fixed e]
  lifts := hw.lifts.smul hg.lifts
  hol hx hp := (hw.hol hx hp).smul (hg.hol hx hp)

theorem dir_field (hs : S.Valid j) (hm : Mass m) :
    S.FieldOK m j 0 (fun _ _ x => (rhoDisk x)⁻¹ • space x) :=
  ⟨mantle_dir hs hm, (stat_inv.smul stat_space).crop hs fun _ _ x _ _ =>
    by zprice [radius_val x]⟩

theorem inv_lit (hr : R.Valid j) (hl : ¬ High 0 (xRat R.P.s j x)) :
    Price (-j - R.k) (rhoDisk x)⁻¹ := by
  unfold xRat at hl
  zprice [hl, inv_b hr (x 0)]

theorem inv_crop (hs : S.Valid j) :
    S.Bulk j (-j - S.F.k) (fun a => crop (S.F.plan a).s j (fun _ x => (rhoDisk x)⁻¹)) :=
  stat_inv.crop hs fun _ ha _ _ => inv_lit (hs.range _ ha)

theorem ratio_field (hs : S.Valid j) (hm : Mass m) :
    S.FieldOK m j 0 (fun _ _ x => m / rhoDisk x) := by
  have h : Stationary (fun x => m / rhoDisk x) := by
    simp_rw [div_eq_mul_inv]
    have hc : Stationary (fun _ => m) :=
      ⟨fun _ => rfl, .const _, fun _ _ => Hol.const _⟩
    exact hc.smul stat_inv
  exact ⟨mantle_ratio hs hm, h.crop hs fun _ ha _ _ hl =>
    let hr := hs.range _ ha
    let hp := lit hr hm hl
    past_ratio hr hm ⟨hp.2.1, .inl hp.2.2.le⟩⟩

/-! ## From bulk to mantle -/

theorem halves {n : K} (hn : IntK n) :
    ∃ z, IntK z ∧ (n = z + z ∨ n = z + z + 1) := by
  obtain ⟨z, hz, hlo, hhi⟩ := IntK.exists_floor (n / 2)
  refine ⟨z, hz, ?_⟩
  have h : z + z ≤ n := by linarith only [hlo]
  rcases h.eq_or_lt with he | he
  · exact .inl he.symm
  · refine .inr (le_antisymm ?_ ((hz.add hz).add_one_le hn he))
    exact le_of_not_gt fun h' => by
      linarith only [((hz.add hz).add .one).add_one_le hn h', hhi]

theorem turn_price {φ : K} {q} (h : Price q (φ - 0)) :
    Price q (turntable φ - 1) := by
  have hs := h.sin_sub
  have hc := h.cos_sub
  rw [K.cos_zero] at hc
  rw [K.sin_zero, sub_zero] at hs
  intro i k
  fin_cases i <;> fin_cases k <;> simp [turntable]
    <;> first | exact .zero | exact hs | exact hc

theorem yaw_high (hr : R.Valid j) {φ} {p} (h : φ ∈ disc p 0) :
    High p (yawM R.Q φ - 1) := by
  have hp : Price 0 (R.Q)ᵀ := fun i k => (axes_price hr) k i
  obtain ⟨q, hq, hφ⟩ := mem_disc.mp h
  have he : yawM R.Q φ - 1 = R.Q * (turntable φ - 1) * R.Qᵀ := by
    rw [yawM, mul_sub, sub_mul, mul_one, mul_eq_one_comm.mpr hr.axes.1]
  rw [he]
  zprice [hp, axes_price hr, turn_price hφ, hq]

theorem ear_push {M : KMat 3 3} {p} (h : High p (M - 1)) (x : KV 4) :
    M *ᵥ space x ∈ earDisc p x := by
  have he : M *ᵥ space x - space x = (M - 1) *ᵥ space x := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  change High p _
  rw [he]
  zprice [h, radius_val x]

theorem patch_rect (hr : R.Valid j) (hx : x ∈ R.spot m j)
    {q} (hq : R.P.p ≤ q) :
    patch R.P x q ⊆ hotRect R j x := by
  rintro y ⟨ht, he⟩
  have ht' := (span_time hr hx.2).mpr ht
  have he' := High.mono he hq
  by_cases hl : High 0 (xRat R.P.s j x)
  · refine (hotRect_dark hl).mpr ⟨ht', ?_⟩
    unfold xRat at hl
    zprice [he', hl, p_nonneg hr, hx.1.1]
  · exact (hotRect_lit hl).mpr ⟨ht', he'⟩

theorem yaw_rect (hr : R.Valid j) (hx : x ∈ R.spot m j)
    {φ} (hφ : φ ∈ disc R.P.p 0) :
    yawPt R.Q φ x ∈ hotRect R j x :=
  patch_rect hr hx le_rfl
    (patch_point (time_self _ _) (ear_push (yaw_high hr hφ) x))

theorem central_spot (hr : R.Valid j) (hx : x ∈ R.spot m j) :
    (hot R.P j).Central x :=
  x_central hr hx.2

theorem axis_dark (R : Range) (j t) :
    High 0 (xRat R.P.s j (ktx t 0)) := by
  rw [xRat, rhoDisk, spatial, krad_zero, mul_zero, zero_div]
  exact .zero

theorem axis_ray (_hr : R.Valid j) (t) (n : KS2) {ξ} (hξ : ξ ∈ delta) :
    rayPt R.P.s j t n ξ ∈ hotRect R j (ktx t 0) := by
  refine (hotRect_dark (axis_dark ..)).mpr ⟨?_, ?_⟩
  · rw [rayPt, temporal, temporal, sub_self, zero_div]
    exact .zero
  rw [rayPt, spatial, spatial, sub_zero, temporal]
  zprice [mem_delta.mp hξ, n.exactPrice_val]

section
variable (hs : S.Valid j) (hf : S.Bulk j v f) {a : X}
include hs hf

theorem bulk_rect (ha : a ∈ S.F.dom) (hx : x ∈ (S.range a).spot m j) :
    Hol (f a 0) (hotRect (S.range a) j x) :=
  let hr := hs.range _ ha
  (hf.bulk.bulk a ha).hol_rect (hot_valid hr) (central_spot hr hx) 0

theorem bulk_neutral (ha : a ∈ S.F.dom) (hx : x ∈ (S.range a).spot m j) (θ) :
    f a θ x = f a 0 x :=
  let hr := hs.range _ ha
  (hf.bulk.bulk a ha).neutral_core (hot_valid hr) (central_spot hr hx) θ

theorem bulk_trip (p : Trip S j i g)
    {t y} (hy : ktx t y ∈ (S.range (i 0)).spot m j) :
    Arc (fun z => f (i z) 0 (ktx (g z t) (S.Q (i z) *ᵥ y))) := by
  refine arc_diag (fun z w => f (i z) 0 (ktx (g z t) (S.Q (i w) *ᵥ y))) ?_ ?_
  · intro z hz
    have hx := p.spot hz hy
    refine bulk_rect hs hf (p.mem hz) hx
      (arc_point (.const _) (arc_rot (hs.axes.arc p.path) (.const _))) ?_
    intro w hw
    let hr := p.good hz
    have h : High (S.range (i z)).P.p (S.Q (i w) - 1) :=
      ⟨20, by zprice [hr.plan.tier.2], (p.good hw).upright⟩
    refine patch_rect hr hx le_rfl (patch_point (time_self _ _) ?_)
    simpa only [spatial] using ear_push h (ktx (g z t) y)
  · intro w hw
    have hx := spot_rot (p.orth hw) hy
    have hu := hf.bulk.arc_core (hot_scope hs) p.path 0
      (central_spot (p.good zero_mem_delta) hx)
    simpa only [Box.center, temporal, ksp_ktx] using hu

theorem bulk_period (ha : a ∈ S.F.dom) {t y} (hx : ktx t y ∈ (S.range a).spot m j)
    {n} (hn : IntK n) : f a 0 (ktx (t + K.pi * n) y) = f a 0 (ktx t y) := by
  have hr := hs.range _ ha
  have hu := spot_tube hr m hx
  obtain ⟨z, hz, e⟩ := halves hn
  have hp := (hf.bulk.bulk a ha).perT.time 0 t y hu z hz
  rcases e with h|h
  · rwa [show K.pi * n = 2 * K.pi * z by rw [h]; ring]
  · have ht : ktx (t + 2 * K.pi * z) y ∈ kTube := by
      rw [tube_iff, spatial] at hu ⊢
      exact hu
    rw [← bulk_neutral hs hf ha (spot_period hr hx hn) (0 + Phase.deck),
      show t + K.pi * n = t + 2 * K.pi * z + K.pi by rw [h]; ring,
      hf.deck _ ha _ _ _ ht, hp]

theorem bulk_center : Center S m j f where
  neutral := bulk_neutral hs hf
  period ha hx hn := bulk_period hs hf ha hx hn
  joint := hf.bulk.joint.comp (.pair LiftsOn.id.fst (.pair (.const 0) LiftsOn.id.snd))
    (fun _ h => ⟨h.1, trivial, spot_tube (hs.range _ h.1) m h.2⟩)
  agree h x hx := by
    have hm := hs.sync h
    obtain ⟨θ, φ, e⟩ := hm.rel.nonempty
    rw [← bulk_neutral hs hf hm.left hx θ, hf.agree h e
      (spot_tube (hs.range _ hm.left) m hx)]
    rw [spot_sync hm] at hx
    exact bulk_neutral hs hf hm.right hx φ
  arc h := by
    have he := h.point_arc hs
    cases h with
    | box ha hx hfoc _ hy =>
      refine bulk_rect hs hf ha hx he fun _ hz => patch_rect (hs.range _ ha) hx ?_ (hy hz)
      rcases hfoc with rfl|⟨rfl,_⟩
      · exact pw (hs.range _ ha)
      · exact le_rfl
    | yaw ha hx _ hφ =>
      exact bulk_rect hs hf ha hx he fun _ hz => yaw_rect (hs.range _ ha) hx (hφ hz)
    | trip hp hy => exact bulk_trip hs hf ⟨hs, hp⟩ hy

theorem bulk_neck (ha : a ∈ S.F.dom) (t) (n : KS2) :
    Neck.End (ray (S.F.plan a).s j (f a) 0 t n) := by
  have hr := hs.range _ ha
  have hh := axis_dark (S.range a) j t
  have hc := x_central hr hh.price
  have hw := (hf.bulk.bulk a ha).hol_rect (hot_valid hr) hc 0
  refine Neck.Both.of_arc ?_ ⟨v, ?_⟩
  · refine hw (arc_point (.const _) ?_) (fun _ hz => axis_ray hr t n hz)
    simp_rw [div_eq_mul_inv]
    exact (((Arc.const _).mul Arc.id).mul (.const _)).smul (.const _)
  · exact fun _ hz => hf.bulk.price a ha 0 _
      (tube_high (spot_high hr (hotRect_zero hr hh (axis_ray hr t n hz)).price))

theorem bulk_mantle (hm : Mass m) : S.Mantle m j v f :=
  (bulk_center hs hf).mantle
    (fun _ ha _ hx => hf.bulk.price _ ha 0 _ (spot_tube (hs.range _ ha) m hx))
    (fun _ ha t n => (bulk_neck hs hf ha t n).restrict_end (gap (hs.range _ ha) hm t))

theorem field_bulk (hm : Mass m) : S.FieldOK m j v f :=
  ⟨bulk_mantle hs hf hm, bulk_crop hs hf⟩

end

/-! ## Pasting and refinement -/

theorem bulk_mono {v'} (hf : S.Bulk j v f) (hv : v' ≤ v) : S.Bulk j v' f :=
  { hf with bulk := hf.bulk.mono hv }

include B in
theorem Refocus.bulk (h : Refocus S S' m m' j j' q) (hf : S.Bulk j v f) :
    S'.Bulk j' v (fun a => f (q a)) where
  bulk := .mk
    (fun _ ha =>
      let ht := h.point ha
      ((hf.bulk.bulk _ (h.mapsTo ha)).mono h.k).refine ((hot_valid ht.old).mono h.k)
        (hot_valid ht.new) ht.hot_refine)
    (fun _ ha => hf.bulk.price _ (h.mapsTo ha))
    (hf.bulk.joint.comp (.pair (h.lifts.comp LiftsOn.id.fst
      (fun _ hp => hp.1)) LiftsOn.id.snd) (fun _ hp => ⟨h.mapsTo hp.1, hp.2⟩))
    (fun hp => hf.bulk.arc (h.paths hp))
  deck _ ha := hf.deck _ (h.mapsTo ha)
  agree hr := hf.agree (h.sync hr)

include B in
theorem face_adapt {w : X → WField A} (hw : S.Face v w)
    (hs : S.Valid j) (hs' : S'.Valid j') (h : S.Adapt S' q) :
    S'.Face v (fun a => w (q a)) where
  face := .mk
    (fun _ ha =>
      ((hw.face.face _ (h.mapsTo ha)).mono h.k).refine
        ((hs.family.plan _ (h.mapsTo ha)).mono h.k)
        (hs'.family.plan _ ha) (h.plan ha))
    (fun _ ha => hw.face.price _ (h.mapsTo ha))
    (hw.face.joint.comp (.pair (h.lifts.comp LiftsOn.id.fst
      (fun _ hp => hp.1)) LiftsOn.id.snd) (fun _ hp => ⟨h.mapsTo hp.1, hp.2⟩))
    (fun hp => hw.face.arc (h.paths hp))
  deck _ ha := hw.deck _ (h.mapsTo ha)
  agree hr := hw.agree (h.sync hr)

def Out (S : Scope X) (m : K) (j : ℝ) (f w : X → TField A) : Prop :=
  ∀ a ∈ S.F.dom, ∀ θ x, x ∈ S.thru m → 2 ≤ xRat (S.F.plan a).s j x →
    f a θ x = w a θ x

theorem beyond {s : Strip} (h : 2 ≤ xRat s j x) : mask s j x = 1 :=
  mask_one ((by norm_num : (1:K) ≤ 2).trans h)

theorem crop_out (S : Scope X) (m) (j) (f : X → TField A) :
    Out S m j f (fun a => crop (S.F.plan a).s j (f a)) :=
  fun _ _ _ _ _ h => (crop_eq _ (beyond h) _).symm

variable {w : X → TField A}

theorem Refocus.old_mass (h : Refocus S S' m m' j j' q) : Mass m :=
  h.scale.elim (fun e => e ▸ h.mass) Or.inr

theorem Refocus.paste (h : Refocus S S' m m' j j' q)
    (hf : S.Mantle m j v f) (hw : S.Bulk j v w) (he : Out S m j f w) :
    S'.FieldOK m' j' v (fun a => f (q a)) := by
  have hn := mantle_neg (bulk_mantle h.old hw h.old_mass) h.old
  have hc := recrop h (mantle_add hf hn h.old) (fun _ ha _ _ hx hl => by
    rw [he _ ha _ _ hx hl, add_neg_cancel])
  exact ⟨h.mantle hf, bulk_congr h.new (bulk_add hc (bulk_crop h.new (h.bulk hw)))
    (fun _ _ _ _ _ => by rw [crop, crop, crop, ← smul_add, add_assoc, neg_add_cancel, add_zero])⟩

theorem Refocus.field (h : Refocus S S' m m' j j' q) (hf : S.FieldOK m j v f) :
    S'.FieldOK m' j' v (fun a => f (q a)) :=
  h.paste hf.mantle hf.crop (crop_out S m j f)

theorem paste (hs : S.Valid j) (hm : Mass m)
    (hf : S.Mantle m j v f) (hw : S.Bulk j v w) (he : Out S m j f w) :
    S.FieldOK m j v f :=
  (refocus_id hs hm).paste hf hw he

theorem cut (hs : S.Valid j) (hm : Mass m) (hf : S.Mantle m j v f) :
    S.FieldOK m j v (fun a θ x => (1 - mask (S.F.plan a).s j x) • f a θ x) := by
  have hn := mantle_smul (bulk_mantle hs (bulk_antimask hs) hm) hf hs
  rw [zero_add] at hn
  refine paste hs hm hn (bulk_const hs Price.zero) ?_
  intro a ha θ x hx hl
  dsimp only
  rw [beyond hl, sub_self, zero_smul]

variable [KmanTheory]

theorem zero_field_spot (hr : R.Valid j) (hx : x ∈ R.spot 0 j) : x ∈ fieldSet 0 :=
  ⟨hx.1.1, by rw [mul_zero]; exact hx.1.1.le, spot_tube hr 0 hx⟩

/-- When pasting in an exterior witness we need only some
uniform price on it. The result reprices if required. -/
theorem paste_loose (hs : S.Valid j) (hm : Mass m) {v'}
    (hf : S.Mantle m j v f) (hw : S.Bulk j v' w) (he : Out S m j f w)
    (hp : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet m → Price v (f a θ x)) :
    S.FieldOK m j v f :=
  reprice_scope (paste hs hm (mantle_mono hf (min_le_left _ v'))
    (bulk_mono hw (min_le_right ..)) he) hs hm hp

theorem div_rho (hf : S.Front j v f) (hs : S.Valid j) {q}
    (hp : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet 0 →
      Price q ((rhoDisk x)⁻¹ • f a θ x)) :
    S.Front j q (fun a θ x => (rhoDisk x)⁻¹ • f a θ x) := by
  refine paste_loose hs (.inr rfl) (mantle_div_rho hf.mantle hs ?_)
    (bulk_smul hs (inv_crop hs) hf.crop) ?_ hp
  · exact fun _ ha _ hx => hp _ ha _ _ (zero_field_spot (hs.range _ ha) hx)
  · intro a ha θ x hx hl
    dsimp only
    rw [crop_eq _ (beyond hl), crop_eq _ (beyond hl)]

theorem makePlant : HearAPI.Plant where
  bulk hs hm hw := field_bulk hs hw hm
  paste hs hm hf hw := paste hs hm hf hw
  cut := cut
  cropped hf hs hm := field_bulk hs hf.crop hm
  rho hs hm := radial_id.field hs hm
  dir := dir_field
  mass_ratio := ratio_field
  xRat := mantle_x
  zCoord hs hm := by simpa only [zOf_radius] using radial_z.field hs hm
  inv_z := mantle_inv_z
  cropped_invr := inv_crop
  div_rho hf hs := div_rho hf hs

/-! ## Closure and algebra -/

theorem bulk_limit (hs : S.Valid j)
    (h : ∀ p, ∃ w, S.Bulk j v w ∧
      ∀ a ∈ S.F.dom, ∀ θ x, x ∈ kThick (2*S.F.k) kTube → Price p (w a θ x - f a θ x)) :
    S.Bulk j v f := by
  choose g hg hp using h
  have eq {a b x y θ φ} (ha : a ∈ S.F.dom) (hx : x ∈ kTube) (hb : b ∈ S.F.dom)
      (hy : y ∈ kTube) (he : ∀ p, g p a θ x = g p b φ y) : f a θ x = f b φ y := by
    refine sub_eq_zero.mp (zero_of_price fun p =>
      (hp p _ ha θ _ (subset_kThick hx)).sub_symm.sub_trans ?_)
    rw [he]
    exact hp p _ hb _ _ (subset_kThick hy)
  exact ⟨.limit (hot_scope hs) (fun p => ⟨_, (hg p).bulk, hp p⟩),
    fun _ ha _ _ _ hx =>
      eq ha (by rw [tube_iff, spatial] at hx ⊢; exact hx)
        ha hx (fun p => (hg p).deck _ ha _ _ _ hx),
    fun hr _ _ e _ hx => eq (hs.sync hr).left hx (hs.sync hr).right hx
      (fun p => (hg p).agree hr e hx)⟩

theorem field_limit (hs : S.Valid j) (hm : Mass m)
    (h : ∀ p, ∃ g, S.FieldOK m j v g ∧
      ∀ a ∈ S.F.dom, ∀ θ x, x ∈ S.thru m → Price p (g a θ x - f a θ x)) :
    S.FieldOK m j v f := by
  choose g hg hp using h
  refine ⟨mantle_limit hs (fun p => ⟨_, (hg p).mantle, fun _ ha _ _ hx =>
    hp p _ ha _ _ (spot_thru (hs.range _ ha) m hx)⟩),
    bulk_limit hs (fun p => ⟨_, (hg p).crop, ?_⟩)⟩
  intro a ha θ x hx
  rw [crop, crop, ← smul_sub]
  rcases lit_thru (hs.range _ ha) hm hx with h₀|hy
  · change mask (S.F.plan a).s j x = 0 at h₀
    rw [h₀, zero_smul]
    exact .zero
  · simpa only [zero_add] using
      (mask_price (S.F.plan a).s j x).smul (hp p a ha θ x hy)

theorem field_congr (hf : S.FieldOK m j v f) (hs : S.Valid j) (hm : Mass m)
    (he : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ S.thru m → f a θ x = w a θ x) :
    S.FieldOK m j v w :=
  field_limit hs hm fun _ => ⟨_, hf, fun _ ha _ _ hx => by
    rw [he _ ha _ _ hx, sub_self]; exact .zero⟩

theorem field_mono (hf : S.FieldOK m j v f) {v'} (hv : v' ≤ v) :
    S.FieldOK m j v' f :=
  ⟨mantle_mono hf.mantle hv, bulk_mono hf.crop hv⟩

theorem field_add (hf : S.FieldOK m j v f) (hw : S.FieldOK m j v w)
    (hs : S.Valid j) :
    S.FieldOK m j v (fun a θ x => f a θ x + w a θ x) :=
  ⟨mantle_add hf.mantle hw.mantle hs, by
    simpa only [crop, ← smul_add] using! bulk_add hf.crop hw.crop⟩

variable {C D : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    [Reps C D] [AddCommGroup D] [Module ℝ D] [RepsCart C D]

theorem bulk_linear (hf : S.Bulk j v f) (L : A →ₗ[K] C) (hl : Cheap L) :
    S.Bulk j v (fun a θ x => L (f a θ x)) :=
  ⟨hf.bulk.linear L hl,
    fun _ ha _ _ _ hx => congrArg L (hf.deck _ ha _ _ _ hx),
    fun hr _ _ e _ hx => congrArg L (hf.agree hr e hx)⟩

theorem field_linear (hf : S.FieldOK m j v f) (hs : S.Valid j)
    (L : A →ₗ[K] C) (hl : Cheap L) :
    S.FieldOK m j v (fun a θ x => L (f a θ x)) :=
  ⟨mantle_linear hf.mantle hs L hl, by
    simpa only [crop, map_smul] using! bulk_linear hf.crop L hl⟩

theorem field_neg (hf : S.FieldOK m j v f) (hs : S.Valid j) :
    S.FieldOK m j v (fun a θ x => -f a θ x) :=
  field_linear hf hs (-LinearMap.id) fun _ h => h.neg

theorem field_const (hs : S.Valid j) (hm : Mass m) {c : A} (hc : Price v c) :
    S.FieldOK m j v (fun _ _ _ => c) :=
  field_bulk hs (bulk_const hs hc) hm

theorem field_smul {p} {g : X → TField K}
    (hg : S.FieldOK m j p g) (hf : S.FieldOK m j v f)
    (hs : S.Valid j) (hm : Mass m) :
    S.FieldOK m j (p + v) (fun a θ x => g a θ x • f a θ x) := by
  refine paste hs hm (mantle_smul hg.mantle hf.mantle hs) (bulk_smul hs hg.crop hf.crop) ?_
  intro a ha θ x hx hl
  dsimp only
  rw [crop_eq _ (beyond hl), crop_eq _ (beyond hl)]

theorem bulk_item (hs : S.Valid j) {g : X → A} (hg : S.Item v g) :
    S.Bulk j v (fun a _ _ => g a) :=
  ⟨.of_item ⟨hg.item.price, hg.item.lifts, fun hp => hg.item.arc hp⟩ (hot_scope hs),
    fun _ _ _ _ _ _ => rfl,
    fun hr _ _ _ _ _ => hg.agree hr⟩

theorem makeAlgebra : HearAPI.Algebra where
  mono hf := field_mono hf
  congr := field_congr
  const hs hm := field_const hs hm
  zero hs hm := field_const hs hm .zero
  add hf hg hs _ := field_add hf hg hs
  neg hf hs _ := field_neg hf hs
  sub hf hg hs _ := by simpa only [sub_eq_add_neg] using field_add hf (field_neg hg hs) hs
  smul := field_smul
  coord hf hs _ i := field_linear hf hs _ (cheap_readout i)
  of_coord hs hm h := put_together (field_const hs hm .zero)
    (fun hf hg => field_add hf hg hs) (fun i => field_linear (h i) hs)
  linear hf hs _ := field_linear hf hs
  of_item hs hm hg := field_bulk hs (bulk_item hs hg) hm
  approx := field_limit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearWork
