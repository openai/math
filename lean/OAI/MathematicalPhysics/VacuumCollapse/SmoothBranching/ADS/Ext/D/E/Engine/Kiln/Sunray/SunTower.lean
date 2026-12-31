module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Dawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Apothecary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnMusterTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherCalder
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Sunray.SunToken
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.BandPreMatchClip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse.Proof

/-!
# Receipts for reserves

F D7–10: intervening between the equations on specific chips and
the final control calculations, we want to add up the exact meetings
that are contributing.

* Register: the integrals, reindexing, sign and fee calculus.
* Dial: how the cutting responses end up precisely billing coherent
  meetings. The tokens and positive cone from `Token` get animated
  by conservation in the solve.
* Optical receipts: here we can use Apothecary's resonance analysis.
* Assembly: `assemble` supplies `Dawn` and the single-meeting
  warranties (`Ore.Grain`, `Ore.Vega`).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Sunray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open ZoomCalc Place Aurora
open scoped Classical ArrayFast ZoomCalc.Tablet
open Kiln.Dawn
variable [Request] [Design] [Forecast] [Zoom] {b : Book}

/-! # Register -/

section

variable {ι : Type} {C S : Type} [Reps C S] [Tabular C]
variable {m : Menu}

section Pile

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [Fintype ι]
variable {W P P' : ι → C → Chit m K → A}

def pile (W : ι → C → Chit m K → A) : A :=
  ∑ t, ∫ᶻ c, (∫ᶻ x, W t c x ∂gridZ) ∂tabZ _

lemma pile_congr (h : ∀ t c x, CartInt x → W t c x = P t c x) :
    pile W = pile P :=
  Finset.sum_congr rfl fun t _ => integralZ_congr fun c _ => integralZ_congr' (h t c)

lemma pile_sub :
    pile P - pile P' = pile (fun t c x => P t c x - P' t c x) := by
  simp only [pile, integralZ_sub, Finset.sum_sub_distrib]

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

lemma pile_mirror [IntegrationTheory] (L : A →ₗ[K] A)
    (h : ∀ t c x, CartInt x → W t c x = P t c x + L (P' t c (-x)))
    (hi : ∀ t c, IntegrableZ (P' t c) gridZ) :
    pile W = pile P + L (pile P') := by
  simp only [pile, map_sum, ← Finset.sum_add_distrib, map_integralZ, ← integralZ_add]
  refine Finset.sum_congr rfl fun t _ => integralZ_congr fun c _ => ?_
  conv => rhs; rw [integralZ_add, ← map_integralZ, ← gridZ_neg (hi t c), map_integralZ,
    ← integralZ_add]
  exact integralZ_congr' (h t c)

end Pile

/-! ## Split on the head by a scalar weight

On a live chip we will know there's a positive or a negative head;
then this operation selects the positive ones.
-/

def weight (d : Date m) (x : Chit m K) := (1 + x (d, .head)) * (2:K)⁻¹

lemma weight_pos {d : Date m} {x : Chit m K} (h : x (d, .head) = 1) : weight d x = 1 := by
  rw [weight, h, one_add_one_eq_two, mul_inv_cancel₀ (by norm_num)]

lemma weight_neg {d : Date m} {x : Chit m K} (h : x (d, .head) = -1) : weight d x = 0 := by
  rw [weight, h, add_neg_cancel, zero_mul]

lemma weight_split (d : Date m) (x : Chit m K) : weight d x + weight d (-x) = 1 := by
  rw [weight, weight, Pi.neg_apply]
  ring

lemma weight_lift (d : Date m) : Lifts (weight d) :=
  ((LiftsOn.const 1).add (LiftsOn.id.apply _)).mul (.const _)

section

variable {A : Type} [AddCommGroup A] [Module K A]

lemma weight_select {d : Date m} {x : Chit m K} {y : A}
    (h : y ≠ 0 → x (d, .head) = 1 ∨ x (d, .head) = -1) :
    (if x (d, .head) = 1 then y else 0) = weight d x • y := by
  split
  · rw [weight_pos ‹_›, one_smul]
  · by_cases hy : y = 0
    · rw [hy, smul_zero]
    rw [weight_neg ((h hy).resolve_left ‹_›), zero_smul]

lemma weight_pair (L : A →ₗ[K] A) (d : Date m) (x : Chit m K) {y z : A} (h : y = L z) :
    y = weight d x • y + L (weight d (-x) • z) := by
  rw [map_smul, ← h, ← add_smul, weight_split, one_smul]

end

/-! ## Piles made of axial fees

Take an arbitrary parameter space Y. -/

variable {Y R : Type} [Reps Y R]

omit [Tabular C] in
structure Ready (q : ℝ) (W : Y → ι → C → Chit m K → KC) (s : Set Y) : Prop where
  lift (t) : LiftsOn
    (fun z : (Y × C) × Chit m K => W z.1.1 t z.1.2 z.2) {z | z.1.1 ∈ s ∧ CartInt z.2}
  cap ⦃y t c x⦄ : y ∈ s → CartInt x → W y t c x ≠ 0 → Price q x

namespace Ready

variable {q : ℝ} {W : Y → ι → C → Chit m K → KC} {s : Set Y}
variable [IntegrationTheory]

section
omit [Tabular C]

omit [IntegrationTheory] in
lemma comp {X T : Type} [Reps X T] (h : Ready q W s) {g : X → Y} {r : Set X}
    (hg : LiftsOn g r) (hr : Set.MapsTo g r s) : Ready q (W ∘ g) r where
  lift t :=
    (h.lift t).comp (((hg.comp LiftsOn.id.fst.fst (fun _ hx => hx.1)).pair
      LiftsOn.id.fst.snd).pair LiftsOn.id.snd) fun _ hx => ⟨hr hx.1, hx.2⟩
  cap _ _ _ _ hy := h.cap (hr hy)

omit [IntegrationTheory] in
lemma weight (h : Ready q W s) (d : Date m) :
    Ready q (fun y t c x => Sunray.weight d x • W y t c x) s where
  lift t := (LiftsOn.id.snd.post (weight_lift d)).smul (h.lift t)
  cap _ _ _ _ hy hx ne := h.cap hy hx (fun he => ne (by rw [he, smul_zero]))

lemma int (h : Ready q W s) {y} (hy : y ∈ s) (t c) : IntegrableZ (W y t c) gridZ :=
  LiftsOn.integrable_gridZ ((h.lift t).comp ((LiftsOn.const (y, c)).pair .id)
    (fun _ hx => ⟨hy, hx⟩)) ⟨q, fun _ => h.cap hy⟩

lemma supports {X : Type} {g : X → Chit m K → KC} {r : Set X}
    (h : ∀ y ∈ r, ∀ x, CartInt x → g y x ≠ 0 → Price q x) : SupportFamilyZ g r gridZ.set := by
  let M := mon (q - 1)
  refine ⟨_, (gridBoxZ (Cart.const (-M)) (Cart.const M)).compact_set,
    fun _ hx => (mem_gridBoxZ_set.mp hx).1, ?_⟩
  intro y hy x hx hne
  have hx' (i) : -M ≤ Cart.coord x i ∧ Cart.coord x i ≤ M :=
    abs_le.mp (((Cart.price_iff.mp (h _ hy _ hx hne) i).high (sub_one_lt _)).abs_lt_mon.le)
  exact mem_gridBoxZ_set.mpr
    ⟨hx, fun i => (Cart.coord_const _ _).trans_le (hx' i).1,
       fun i => (hx' i).2.trans_eq (Cart.coord_const _ _).symm⟩

end

variable [GenericTheory]

lemma inner (h : Ready q W s) (t) :
    LiftsOn (Function.uncurry fun y c => integralZ gridZ (W y t c)) (s ×ˢ (tabZ C).set) :=
  LiftsOn.integralZ ((h.lift t).mono (fun _ hx => ⟨hx.1.1, hx.2⟩))
    (supports fun _ hy _ => h.cap hy.1)

lemma lifts [Fintype ι] (h : Ready q W s) : LiftsOn (fun y => pile (W y)) s :=
  LiftsOn.sum fun t _ => LiftsOn.integralZ_finite (h.inner t)

lemma commute [Fintype ι] (μ : MeasureZ Y) [μ.Finite] (h : Ready q W μ.set) :
    (∫ᶻ y, pile (W y) ∂μ) = pile (fun t c x => ∫ᶻ y, W y t c x ∂μ) := by
  rw [show (fun y => pile (W y)) =
    (fun y => ∑ t, ∫ᶻ c, integralZ gridZ (W y t c) ∂tabZ C) from rfl, integralZ_sum]
  refine Finset.sum_congr rfl fun t _ =>
    (integralZ_swap_finite (h.inner t)).trans (integralZ_congr fun c _ => integralZ_swap ?_ ?_)
  · exact (h.lift t).comp ((LiftsOn.id.fst.pair (.const c)).pair LiftsOn.id.snd)
      (fun _ hx => hx)
  · exact (supports (fun _ hy _ => h.cap hy)).uncurry_of_compact μ.compact_set

end Ready

open Microwave

def shift (b : Book) (p : KV 4) (z : K) := T.Glide.slide 0 (zstep b * z) p

lemma walk_shift {p : KV 4} (hp : Walk b p) (z) : Walk b (shift b p z) := by
  change b.dial.Ap b.ann 550 (p 3 + 0) ∧ Price (2*b.d) (p 2 + 0)
  rw [add_zero, add_zero]
  exact hp

lemma shift_lift (b : Book) (p : KV 4) {s} : LiftsOn (shift b p) s := by
  refine (LiftsOn.const p).add (LiftsOn.pi (p := fun z => ![0, zstep b * z, 0, 0]) ?_)
  intro i
  fin_cases i
  · exact .const 0
  · exact (LiftsOn.const (zstep b)).mul .id
  · exact .const 0
  · exact .const 0

lemma fee_pile [IntegrationTheory] [GenericTheory] [Fintype ι] {F : AXJet b.page}
    {i} {q} (W : (K × KV 4) → ι → C → Chit m K → KC) {p : KV 4} {v : K}
    (hp : Walk b p) (hr : Ready q W {s | Walk b s.2})
    (he : ∀ p, Walk b p → F v p i = pile (W (v, p))) :
    feeZ b F v p i = pile (fun t c x => W (v, p) t c x -
      ∫ᶻ z, W (v, shift b p z) t c x ∂unitZ) := by
  have hm : (∫ᶻ z, F v (shift b p z) i ∂unitZ) = pile
      (fun t c x => ∫ᶻ z, W (v, shift b p z) t c x ∂unitZ) :=
    (integralZ_congr (g := fun z => pile (W (v, shift b p z))) (fun z _ => he _ (walk_shift hp z))).trans
      ((hr.comp ((LiftsOn.const v).pair (shift_lift b p)) (fun z _ => walk_shift hp z)).commute _)
  exact (congrArg₂ (·-·) (he p hp) hm).trans pile_sub

def mirror : KC →ₗ[K] KC where
  toFun := star
  map_add' := star_add
  map_smul' x y := by rw [star_smul, star_trivial]; rfl

def mirrorM : KM →ₗ[K] KM where
  toFun X := X.map star
  map_add' := Matrix.map_add star star_add
  map_smul' x _ := Matrix.ext fun _ _ => mirror.map_smul x _

omit [Zoom] in
lemma dated_neg {A : Type} [AddCommGroup A] (n : Node m) (x : Chit m A) :
    n.Dated (-x) ↔ n.Dated x := by simp only [Node.Dated, Pi.neg_apply, neg_eq_zero]

variable [E.Size] [Place.Socket]
variable {o : Office b} {e : Age} {F : Batch o.a}

/-! ## Solar -/

section
variable (o) (r : Route b) (z : K) (a : Air) (X : K4) (F)

abbrev bill (G : Batch o.a) := charge o G r.t r.k r.T z a X

-- batch argument last

abbrev line (r : Route b) (z : K) (a : Air) (X : K4) (F : Batch o.a) :=
  Dawn.coin o F r.t r.k r.T z a X

def sunChip (r : Route b) (z : K) (a : Air) (X : K4) (F : Batch o.a) :=
  chipValue (r.mask F) (sun r.t) (bill o r z a X)

/-- Facts we need for billing at a spoke, on the batch masked to the
paying address. `eq` is the demand calculation in isolation; `cashed`
and `live` then pass to individual chips and post exactly the active
meeting tickets. Need this packet of facts also for the opposite spoke.
-/
structure Noon (e : Age) (r : Route b) (z : K) (a : Air) (X : K4) (F : Batch o.a) : Prop where
  cut : F.Cut
  eq : bill o r z a X F = bill o r z a X (r.mask F)
  cashed : Cashed (r.mask F) Finset.univ (sun r.t) (bill o r z a X)
  live {k} : (∀ i, r.mask F i (k i) ≠ 0) →
    bill o r z a X ((r.mask F).chooseAt k) ≠ 0 →
    (∑ i, (k i).word) = (0, r.spoke z) ∧
      ∃ θ, ∀ i, (e.showing o.toJar).Speaks (a, θ, X) (k i)
  pair : F.Self → ∀ c h x,
    bill o r z a X ((r.mask F).focus c (sun r.t h) x) =
    (bill o (-r) (-z) a X (((-r).mask F).focus c (sun r.t h) (-x))).map star

end

namespace Noon
variable {r : Route b} {z : K} {a : Air} {X : K4} (H : Noon o e r z a X F)
variable {h : Bool} {c : o.a.Cell} {x : Chit b.page K}

lemma line_eq :
    line o r z a X F h c x =
      if Igniter.Order r.t r.k r.T z x then sunChip o r z a X F h c x else 0 := by
  rw [line, Dawn.coin]
  split
  · rename_i h
    rw [sunChip, chipValue, ite_eq_left h.dated, Route.focus h.knot h.tick]
  · rfl

include H
variable [Wire]

lemma speaks (ne : sunChip o r z a X F h c x ≠ 0) :
    (∀ i, F.strike c (sun r.t h) x i ≠ 0) ∧ Price (-b.i 3) x ∧
    (∃ θ, ∀ i, (e.showing o.toJar).Speaks (a, θ, X) (leg c (sun r.t h) x i)) ∧
    (Igniter.Order r.t r.k r.T z x ∨ x (0, .head) = -1) := by
  rw [sunChip, chipValue] at ne
  split at ne
  · rename_i hd
    have active (i) : r.mask F i (leg c (sun r.t h) x i) ≠ 0 := H.cashed.play ne i (Finset.mem_univ _)
    obtain ⟨hs, hθ⟩ := H.live active ne
    rw [Route.sum_word c _ _ hd] at hs
    obtain ⟨k, t, w⟩ := r.t.spoke_inj (congrArg Prod.snd hs)
    refine ⟨fun i => (used (active i)).1, (H.cashed.cap hd ne).2, hθ, ?_⟩
    exact (Route.pass_mask H.cut (active dims.mark)).head_of.imp_left fun head => ⟨hd, head, k, t, w⟩
  · exact False.elim (ne rfl)

lemma select :
    line o r z a X F h c x = weight 0 x • sunChip o r z a X F h c x := by
  rw [line_eq]
  split
  · rename_i h
    rw [weight_pos h.head, one_smul]
  by_cases h0 : sunChip o r z a X F h c x = 0
  · rw [h0, smul_zero]
  rw [weight_neg ((H.speaks h0).2.2.2.resolve_left ‹_›), zero_smul]

lemma lifts (h) :
    LiftsOn (Function.uncurry (line o r z a X F h)) {u | CartInt u.2} :=
  ((LiftsOn.id.snd.post (weight_lift 0)).smul (H.cashed.masked h)).congr
    (fun _ _ => H.select.symm)

lemma int [IntegrationTheory] (h c) : IntegrableZ (line o r z a X F h c) gridZ := by
  refine LiftsOn.integrable_gridZ ((H.lifts h).comp ((LiftsOn.const c).pair .id) (fun _ hx => hx))
    ⟨-b.i 3, fun x _ ne => ?_⟩
  refine (H.speaks (h := h) (c := c) ?_).2.1
  exact fun e => ne (by rw [H.select, e, smul_zero])

omit [Wire] in
lemma pair_chip (self : F.Self) :
    sunChip o r z a X F h c x = mirrorM (sunChip o (-r) (-z) a X F h c (-x)) := by
  rw [sunChip, sunChip, chipValue, chipValue, dated_neg, show (-r).t = r.t from rfl]
  split
  · exact H.pair self _ _ _
  · rw [map_zero]

lemma invoice [IntegrationTheory] (H' : Noon o e (-r) (-z) a X F) :
    Invoice o e F r.t r.k r.T z a X where
  lift := H.lifts
  live {h c x} _ ne := by
    have hn : sunChip o r z a X F h c x ≠ 0 :=
      fun e => ne ((H.select (h := h)).trans (by rw [e, smul_zero]))
    obtain ⟨act, hp, hθ, -⟩ := H.speaks hn
    exact ⟨act, hp, hθ⟩
  total self := by
    have he : bill o r z a X F = pile (sunChip o r z a X F) := H.eq.trans H.cashed.total
    refine he.trans (pile_mirror (P := line o r z a X F) (P' := line o (-r) (-z) a X F)
      mirrorM (fun h c x _ => ?_) H'.int)
    rw [H.select, H'.select]
    exact weight_pair _ _ _ (H.pair_chip self)

end Noon

/-! ## Lunar -/

/-- Facts we need for billing the optical bid at pilot: add to the
optical quote the reduction on each chip to a glint, and pairing. -/
structure Midnight (o : Office b) (e : Age) (d : Date b.page) (F : Batch o.a) : Prop where
  night : F.Night d
  quote : MoonQuote o F e d 0
  eq {c k x v p} : CartInt x → (moon d k).node.Dated x → Walk b p →
    F.glint o d e.j c k x v p = (F.focus c (moon d k) x).bid o 0 e.j v p
  pair : F.Self → ∀ c k x v p, Walk b p → ∀ i,
    (F.focus c (moon d k) x).bid o 0 e.j v p i =
      star ((F.focus c (moon d k) (-x)).bid o 0 e.j v p i)

namespace Midnight
omit [Place.Socket]
variable {d : Date b.page} (H : Midnight o e d F)

def chip (o : Office b) (e : Age) (d : Date b.page) (F : Batch o.a)
    (i) (s : K × KV 4) :=
  chipValue F (moon d) (fun G => G.bid o 0 e.j s.1 s.2 i)

def plus (o : Office b) (e : Age) (d : Date b.page) (F : Batch o.a)
    (i) (s : K × KV 4) k c x :=
  weight d x • chip o e d F i s k c x

variable {p : KV 4} {x : Chit b.page K}

include H
lemma ready (i) : Ready (-b.i 3) (chip o e d F i) {s | Walk b s.2} where
  lift t := by
    simp only [chip, chipValue]
    refine LiftsOn.if_then_else (lifts_dated _ LiftsOn.id.snd (fun _ h => h.2)) ?_ (.const 0)
    exact ((H.quote.lifts (moon d t)).apply i).comp
      (f := fun z : ((K × KV 4) × o.a.Cell) × Chit b.page K => ((z.1.2, z.2), z.1.1))
      ((LiftsOn.id.fst.snd.pair LiftsOn.id.snd).pair LiftsOn.id.fst.fst)
      (fun _ h => ⟨h.2, h.1⟩)
  cap y t c x hy _ ne := by
    rw [chip, chipValue] at ne
    split at ne
    · exact ((H.quote.raw hy _ i).cap ‹_› ne).2
    · exact (ne rfl).elim

lemma ready_plus (i) : Ready (-b.i 3) (plus o e d F i) {s | Walk b s.2} :=
  (H.ready i).weight d

lemma tally (hp : Walk b p) (v i) :
    F.tally o d e.j v p i = pile (plus o e d F i (v, p)) := by
  rw [Batch.tally]
  refine pile_congr (W := fun k c x => if (moon d k).node.Dated x ∧ x (d, .head) = 1 then
    F.glint o d e.j c k x v p i else 0) (fun k c x hx => ?_)
  rw [plus, chip, chipValue]
  by_cases hd : (moon d k).node.Dated x
  · rw [ite_eq_left hd, H.eq hx hd hp]
    simp only [and_iff_right hd]
    refine weight_select (fun ne => ?_)
    have used := (H.quote.raw hp v i).play ne dims.mark (Finset.mem_univ _)
    set r := (moon d k).hit dims.mark
    rw [show x (d, .head) = r.cap x (d, .head) from by rw [Ray.cap_at, ite_eq_left ⟨le_rfl, trivial⟩]]
    exact (H.night used).2
  · rw [ite_eq_right (fun h => hd h.1), ite_eq_right hd, smul_zero]

variable [IntegrationTheory]

lemma raw_pile (self : F.Self) (hp : Walk b p) (v i) :
    F.tally o d e.j v p i + star (F.tally o d e.j v p i) = pile (chip o e d F i (v, p)) := by
  rw [H.tally hp]
  refine (pile_mirror mirror (fun t c x _ => ?_) ((H.ready_plus i).int hp)).symm
  refine weight_pair _ d x ?_
  rw [chip, chipValue, chipValue, dated_neg]
  split
  · exact H.pair self _ _ _ _ _ hp _
  · rw [map_zero]

variable [GenericTheory]

lemma receipt : Receipt o e d F where
  lift k :=
    ((H.quote.lifts (moon d k)).comp
      (f := fun z : o.a.Cell × Chit b.page K × K × KV 4 => ((z.1, z.2.1), z.2.2))
      ((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).pair LiftsOn.id.snd.snd)
      (fun _ hz => ⟨hz.1, hz.2.2⟩)).congr (fun _ hz => (H.eq hz.1 hz.2.1 hz.2.2).symm)
  live {k c x v p} hx hd hp ne := by
    rw [H.eq hx hd hp] at ne
    obtain ⟨i, ni⟩ := Function.ne_iff.mp ne
    have cash := H.quote.raw hp v i
    exact ⟨fun j => cash.play ni j (Finset.mem_univ _), (cash.cap hd ni).2⟩
  tally_lift := LiftsOn.pi (fun i => (H.ready_plus i).lifts.congr
    (fun _ hp => (H.tally hp _ i).symm))
  total self p hp v := by
    funext i
    set w := fun G : Batch o.a => feeZ b (G.bid o 0 e.j) v p i
    have l : fee o e F 0 v p i = pile (chipValue F (moon d) w) :=
      (H.quote.fee hp v i).total
    rw [l, fee_pile (F := F.tally o d e.j + star (F.tally o d e.j)) (i := i) (v := v)
      (chip o e d F i) hp (H.ready i) (fun _ hp => H.raw_pile self hp v i)]
    refine pile_congr (fun t c x _ => ?_)
    simp only [chip, chipValue]
    split
    · rfl
    · rw [integralZ_zero, sub_zero]

end Midnight

end

variable [E.Size] [Socket]

/-! # Dial -/

section

/-! ## The address split

Suppose a statistic on batches is additive across the address split
in each slot and demands a specific token value to be nonzero when
that slot has pure token. Then only its masked part matters at all.
We set this up once to apply to several readouts.
-/

section
omit [Socket]
variable {i : Part} {u : Address b}

section
omit [E.Size]
variable {a : Atlas b} {F : Batch a}

def switch (F : Batch a) (i : Part) (u : Address b) : Batch a :=
  Function.update F i (piece (F i) u)

lemma switch_self (F : Batch a) (i u) :
    switch F i u i = piece (F i) u :=
  Function.update_self ..

lemma switch_other {j} (hne : j ≠ i) :
    switch F i u j = F j := Function.update_of_ne hne ..
end

variable {o : Office b} {e : Age} {F : Batch o.a}

lemma solar_switch (sol : Solar o e F) (i) (int : CartInt u.2) :
    Solar o e (switch F i u) where
  valid := sol.valid
  cut := sol.cut
  good j := by
    rcases eq_or_ne j i with rfl | h
    · rw [switch_self]
      exact piece_contract (sol.good _) int
    · rw [switch_other h]; exact sol.good j
  shape {j k} ne := by
    apply sol.shape
    rcases eq_or_ne j i with rfl | h
    · rw [switch_self] at ne
      exact (used ne).1
    · rwa [switch_other h] at ne
  bound := by
    obtain ⟨q, hq⟩ := sol.bound
    refine ⟨q, fun j => ?_⟩
    rcases eq_or_ne j i with rfl | h
    · rw [switch_self]
      exact piece_price (hq _) _
    · rw [switch_other h]; exact hq _

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

variable (o e) in
structure Impact (f : Batch o.a → A) (c : Label b.page) : Prop where
  split {F : Batch o.a} : Solar o e F → ∀ i, ∀ {r}, Covers (e.showing o.toJar) r →
    f F = ∫ᶻ t : Window b r, f (switch F i (openAt t)) ∂tabZ _
  demand {F : Batch o.a} : Solar o e F → ∀ {i w},
    (∀ k, F i k ≠ 0 → token i k.word = w) → f F ≠ 0 → w = c

namespace Impact
variable {f : Batch o.a → A} {c : Label b.page} (I : Impact o e f c)

omit [E.Size] in
lemma labels {m : Menu} : ∃ x : Label m, x ≠ 0 := by
  obtain ⟨r⟩ := (inferInstance : Nonempty (Ray m))
  refine ⟨(((fun _ _ => 1), 0), 0), fun e => one_ne_zero (α := K) ?_⟩
  exact congrArg (fun x => x.1.1 r (0, .head)) e

include I in
lemma active (sol : Solar o e F) (ne : f F ≠ 0) (i : Part) : ∃ k, F i k ≠ 0 := by
  by_contra! h
  have one (w) : w = c := I.demand sol (i := i) (fun k hk => (hk (h k)).elim) ne
  obtain ⟨x, hx⟩ := labels (m := b.page)
  exact hx ((one x).trans (one 0).symm)

variable [Wire]

include I in
lemma survivor (sol : Solar o e F) (int : CartInt u.2)
    (ne : f (switch F i u) ≠ 0) :
    ∃ r : Route b, u = r.dest ∧ c = r.weight := by
  have sol' := solar_switch sol i int
  obtain ⟨k, h⟩ := I.active sol' ne i
  obtain ⟨r, p⟩ := Route.exists_pass sol'.good sol'.shape h
  rw [switch_self] at h
  cases (used h).2.symm.trans p.address
  refine ⟨r, rfl, (I.demand sol' (i := i) ?_ ne).symm⟩
  rw [switch_self]
  exact fun _ h => (Route.pass_mask sol.shape h).token_eq

lemma zero (hz : Impact o e f 0) (sol : Solar o e F) : f F = 0 := by
  obtain ⟨_, m⟩ := window_any (e.showing o.toJar)
  rw [hz.split sol dims.mark m]
  apply tabInt_zero
  intro t
  by_contra ne
  obtain ⟨r, -, e⟩ := hz.survivor sol (integral t) ne
  exact r.weight_ne e.symm

variable [GenericTheory] {r : Route b}

lemma one (hz : Impact o e f r.weight) (sol : Solar o e F) (i) :
    f F = f (switch F i r.dest) := by
  obtain ⟨_, m, t, ht⟩ := window_of (e.showing o.toJar) _ r.int
  rw [hz.split sol i m, tabInt_single t, ht]
  intro u ne
  by_contra h
  obtain ⟨r', hu, e⟩ := hz.survivor sol (integral u) h
  cases Route.weight_injective e
  exact ne (open_injective (hu.trans ht.symm))

lemma mask (hz : Impact o e f r.weight) (sol : Solar o e F) :
    f F = f (r.mask F) := by
  suffices ∀ S : Finset Part, ∃ G : Batch o.a, Solar o e G ∧ f F = f G ∧
      (∀ i ∈ S, G i = r.mask F i) ∧ (∀ i ∉ S, G i = F i) by
    obtain ⟨G, -, h, eq, -⟩ := this Finset.univ
    exact h.trans (congrArg f (funext (fun i => eq i (Finset.mem_univ i))))
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨F, sol, rfl, fun _ h => (Finset.notMem_empty _ h).elim, fun _ _ => rfl⟩
  | insert i S hi ih =>
    obtain ⟨G, sol', h, e, e'⟩ := ih
    refine ⟨_, solar_switch sol' i r.int, h.trans (hz.one sol' i), ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [switch_self, e' _ hi]
        rfl
      rw [switch_other (ne_of_mem_of_not_mem hj hi), e _ hj]
    · intro j hj
      have h := not_or.mp (mt Finset.mem_insert.mpr hj)
      rw [switch_other h.1, e' _ h.2]

end Impact
end

/-! ## What we can claim about a single experiment after masking -/

open scoped BigOperators
open Finset (univ)
open Band

variable {o : Office b} {e : Age} {r : Route b} {F : Batch o.a} {k : Part → Stem o.a}

/-- Play just `k` after we mask. It certifies at its cellar show; the
cone describes permissions even with the original show as reference. -/
structure Masked (o : Office b) (e : Age) (r : Route b) (k : Part → Stem o.a)
    (P : Batch o.a) : Prop where
  valid : (r.room o.toJar e).Valid
  contract (i) : (r.room o.toJar e).Contract (P i)
  pass (i) : r.Pass i (k i)
  nugget : Ore.Nugget o (r.room o.toJar e) (P.sunPack o) (fun i => (k i).word)
  visits (I d) {l} : CartInt l →
    (Packet.seats (((P.sunPack o).grit o.rig I).y) d l ≠ 0 ∨
     Packet.seats (((P.sunPack o).grit o.rig I).F) d l ≠ 0) →
    cone (e.showing o.toJar) k d l

namespace Masked
variable {P : Batch o.a} (m : Masked o e r k P)
include m
variable [Wire]

lemma resonance {d : SeatPoint} {z} (hz : IntK z)
    (hit : Packet.seats ((P.fac o).F) d (0, r.spoke z) ≠ 0) :
    (∑ i, (k i).word) = (0, r.spoke z) ∧
    ∃ θ, ∀ i, (e.showing o.toJar).Speaks (d.1, θ, d.2.2) (k i) := by
  have int : CartInt ((0, r.spoke z) : Label b.page) := cartInt_prod.mpr ⟨.zero, r.spoke_int hz⟩
  have eq := (m.nugget.den Finset.univ_nonempty).label int hit
  exact ⟨eq.symm, (Route.tickets (j := o.toJar) m.pass).meet (d := d) (eq ▸ m.visits univ d int (.inr hit))⟩

lemma coherent (seat : o.toJar.Seating) (sound : (e.showing o.toJar).Sound)
    {d} (eq : (∑ i, (k i).word).1 = 0)
    (all : ∀ i, (e.showing o.toJar).Speaks d (k i)) :
    InTune univ (sun r.t) k := by
  obtain ⟨h, x, dated, same⟩ := Route.coherent m.pass (fun i => (all i).visible)
    (fun i => (seat.unique sound sound (all i).active (all dims.mark).active).1) eq
  exact ⟨h, _, x, dated, fun i _ => congrFun same i⟩

end Masked

omit [E.Size] [Socket] in
lemma room_valid (hf : 0 < b.f) {e : Age} (v : e.Valid b) (cut : e.stage = .cut)
    (j : Jar b) (r : Route b) :
    (r.room j e).Valid where
  sound := r.sound (v.showing hf j).sound cut
  timed := ⟨e, v, rfl, rfl, rfl, fun h => h.1⟩

omit [Socket] in
lemma pin [Wire] (sol : Solar o e F) (r : Route b) (k i) :
    (r.room o.toJar e).Contract ((r.mask F).chooseAt k i) :=
  Muster.pin_contract (r.contract sol.good sol.shape i) (by intro h; cases h) _

/-- Use the masked test to certify the pilot sample on a specific coherent chip. -/
lemma to_oar [Wire] (hf : 0 < b.f) (reg : o.g.Register b.f)
    (test : ∀ {e F}, Solar o e F → ∀ r k, (∀ i, r.mask F i (k i) ≠ 0) →
      Masked o e r k ((r.mask F).chooseAt k))
    (s : Ore.Sun o) (h : s.Right) : s.Oar Show.Valid := by
  have sol : Solar o Pre.age s.F :=
    ⟨Age.cut_valid _ ⟨by norm_num, by norm_num⟩, rfl, h.good, h.cut, h.bound⟩
  have sound := (sol.valid.showing hf o.toJar).sound
  have int (i) : IntK (s.x i) := cartInt_k.mp (cartInt_pi.mp h.int i)
  let r : Route b := ⟨s.t, s.k, s.T, h.knot, h.order.knot ▸ int _, h.order.tick ▸ int _⟩
  have active (i) : r.mask s.F i (s.key i) ≠ 0 := by
    have addr := Route.address_of (r := r) h.order.knot h.order.tick s.c s.e i
    exact (ite_eq_left addr).trans_ne (h.active i)
  have m : Masked o Pre.age r s.key s.tap := by
    rw [show s.tap = (r.mask s.F).chooseAt s.key from
      (Route.focus (r := r) h.order.knot h.order.tick _ s.c s.e).symm]
    exact test sol r _ active
  have ticket := Route.tickets (j := o.toJar) m.pass
  have ints (I) : CartInt (s.line I) :=
    Finset.sum_induction _ _ (fun _ _ => CartInt.add) .zero (fun i _ => m.nugget.cart i)
  exact {
    nugget := m.nugget
    contract := m.contract
    legal := m.valid
    price := (chip_bound (I := univ) hf sound h.good (by rw [Finset.card_univ]; exact Nat.le_succ _)
      (h := s.ask) (c := s.c) h.order.dated (fun i _ => h.active i)).2
    range := by
      have bd := Route.budget _ h.good (k := s.key) h.active univ
      have eq : (∑ i, (s.key i).word) = (0, s.t.spoke s.k s.T s.z) := by
        simp only [Ore.Sun.key, Ore.Sun.ask, Route.sum_word s.c _ _ h.order.dated,
            h.order.knot, h.order.tick, h.order.mask]
      rw [eq] at bd
      exact bd.range reg sound.program.raw (s.t.unison_spoke h.knot _ _)
    wafer I _ proper d ne := ticket.speaks proper (m.visits I d (ints I) (.inl ne))
    full d ne := ticket.meet (m.visits univ d (ints _) (.inl ne))
  }

/-! ## Wall readout at a spoke (or at zero) -/

abbrev scan (o : Office b) (a : Air) (g : G.Head.Score b.page K) (X : K4) (F : Batch o.a) :=
  Clock.mode ((F.fac o).F a) (enc 0 g 0) X

omit [Socket] in
lemma mode_mirror {m : Menu} (Y : Packet m) (a w X) :
    Clock.mode (Y a) w X =
      (Clock.mode (companion Y a) (-w) X).map star := by
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply, Clock.mode_entry, Clock.mode_entry]
  rw [← star_star (Clock.mode _ w X)]
  exact congrArg star (conj_fourierCoeffZ _ w)

lemma bill_mirror {G : Batch o.a} (h : (G.fac o).F = companion (F.fac o).F)
    (r : Route b) (z a X) :
    bill o r z a X F = (bill o (-r) (-z) a X G).map star := by
  change scan o a _ X F = (scan o a (r.t.spoke (-r.k) (-r.T) (-z)) X G).map star
  rw [r.t.spoke_neg, scan, scan, h, mode_mirror, ← enc_neg, neg_zero, neg_zero]

open Apothecary (Pantry)

/-- One chamber authorizing a batch and solution thermodynamics for it.
Used for both ordinary cut and cellar chambers. -/
structure Chamber (o : Office b) (s : Show o.toJar) (F : Batch o.a) : Prop where
  pantry : Pantry o
  valid : s.Valid
  stage : s.program.stage ≠ .idle
  contract (i) : s.Contract (F i)

namespace Chamber
variable {s : Show o.toJar} (h : Chamber o s F)
include h

lemma kettle : Kettle o s := h.pantry.kettle h.valid h.stage

lemma thermal : Thermal o s .warm .wall := h.pantry.thermal h.valid (by intro e; cases e)

abbrev seeds (o : Office b) (F : Batch o.a) := (F.sunPack o).seed

lemma fuel (i) : MetB (o.house s .warm) (seeds o F i) := h.kettle.seed.fuel (h.contract i)

lemma pair {G : Batch o.a} (h' : Chamber o s G) (p : ∀ i, Kick.Pair (F i) (G i)) :
    (G.fac o).F = companion (F.fac o).F :=
  (h.thermal.companion h.thermal.zero h.thermal.zero h.fuel h'.fuel (by simp)
    (fun i => (h.kettle.seed_pair (h.contract i) (h'.contract i) (p i)).symm) univ).F.symm

lemma speaks {i d l} (int : CartInt l) (ne : Packet.seats (seeds o F i) d l ≠ 0) :
    ∃ k, F i k ≠ 0 ∧ s.Speaks d k ∧ l = k.word :=
  h.kettle.speaks (h.contract _) int ne

lemma dyed (c : Label b.page →ₗ[K] Label b.page) (w : Part → Label b.page)
    (pure : ∀ i k, F i k ≠ 0 → c k.word = w i) :
    Dyed o c (∑ i, w i) (F.fac o) (F.arrowFac o) := by
  refine (h.pantry.dye h.valid).color (w := w) (τ := .warm) trivial (t := .wall) (by intro e; cases e)
    h.thermal.zero.met .zero (fun i => (h.fuel i).met) (fun i => (h.fuel i).bd)
    (fun _ _ _ n => (n (by rw [seats_zero]; rfl)).elim) ?_ univ
  intro i d l int ne
  obtain ⟨k, ha, -, rfl⟩ := h.speaks int ne
  exact pure _ _ ha

variable (r' : J.Zed) (i : Part)

lemma switch_lift (j) :
    LiftsKick (fun t : Window b r' => switch F i (openAt t) j) := by
  rcases eq_or_ne j i with rfl|ne
  · simp only [switch_self]
    exact (piece_lift (h.contract j).call).comp ((LiftsOn.id.fst.post open_lifts).pair LiftsOn.id.snd)
      (fun _ hx => ⟨integral _, hx⟩)
  · simp only [switch_other ne]
    exact (h.contract j).call.setUp.lift.comp LiftsOn.id.snd (fun _ hx => hx)

lemma switch_contract (j) (t : Window b r') : s.Contract (switch F i (openAt t) j) := by
  rcases eq_or_ne j i with rfl|ne
  · rw [switch_self]; exact piece_contract (h.contract j) (integral t)
  · rw [switch_other ne]; exact h.contract j

lemma bunch (j) :
    Bunch (o.house s .warm) (fun t : Window b r' => seeds o (switch F i (openAt t)) j) :=
  h.kettle.seed.bunch (h.switch_lift _ _ _) (h.switch_contract _ _ _)

lemma switch_den :
    LiftsPacket (m := b.page) (fun t : Window b r' => ((switch F i (openAt t)).fac o).F) :=
  h.thermal.F.lifts (fun _ => h.thermal.zero) (LiftsOn.const _) (h.bunch _ _) univ

lemma scan_hit [IntegrationTheory] [FourierTheory] {a g X}
    (ne : scan o a g X F ≠ 0) :
    ∃ θ, Packet.seats ((F.fac o).F) (a, θ, X) (0, g) ≠ 0 := by
  have lift := (h.thermal.mold h.thermal.zero h.fuel univ).graded.F.lifts_uncurry h.thermal.stable
  have h := exists_seat_of_mode lift (a := a) (x := X) (k := enc 0 g 0) ne
  rw [eh_enc, gh_enc] at h
  exact h

variable [GenericTheory] {r'}

lemma split (d : Covers s r') :
    seeds o F i = packetSum (m := b.page) (fun t : Window b r' => seeds o (switch F i (openAt t)) i) :=
  (congrArg o.seed (show F i = fun k z =>
    ∫ᶻ t : Window b r', switch F i (openAt t) i k z ∂tabZ _ from by
      funext k z
      simp only [switch_self]
      exact (d.split (h.contract i).call _ _).symm)).trans
    (h.kettle.seed.tab (h.switch_lift _ _ _) (h.switch_contract _ _ _))

lemma rider {A : Type} [AddCommGroup A] [Prices A] [Arcs A] [Module K A] [Module KC A]
    {spec : TabSpec A} {f} {J : Slots b A} (C : Calorie b (o.house s .warm) spec f J)
    (d : Covers s r') :
    J Part 0 (seeds o F) univ =
      spec.sum (fun t : Window b r' => J Part 0 (seeds o (switch F i (openAt t))) univ) := by
  have eq (u) :
      Function.update (seeds o F) i (seeds o (switch F i u) i) = seeds o (switch F i u) := by
    funext j
    rcases eq_or_ne j i with rfl|ne
    · exact Function.update_self ..
    · rw [Function.update_of_ne ne]
      exact congrArg o.seed (switch_other ne).symm
  simpa only [eq] using C.rider h.thermal.zero h.fuel (Finset.mem_univ i)
    (h.bunch _ _ _) (h.split i d)

lemma split_scan [IntegrationTheory] (d : Covers s r') (a g X) :
    scan o a g X F =
      ∫ᶻ t : Window b r', scan o a g X (switch F i (openAt t)) ∂tabZ _ := by
  have eq : (F.fac o).F = packetSum _ := h.rider i h.thermal.F d
  rw [scan, eq]
  exact mode_packetSum (h.switch_den r' i) _ _ _

end Chamber

namespace SolarBeam

omit [Socket] in
lemma stage (sol : Solar o e F) : e.stage ≠ .idle := by rw [sol.cut]; intro e; cases e

variable (P : Pantry o)
include P

lemma chamber (sol : Solar o e F) : Chamber o (e.showing o.toJar) F :=
  ⟨P, P.timed sol.valid, stage sol, sol.good⟩

variable [Wire]

lemma color (sol : Solar o e F) {i w}
    (pure : ∀ k, F i k ≠ 0 → token i k.word = w) :
    Dyed o (token i) w (F.fac o) (F.arrowFac o) := by
  let u := fun j => if j = i then w else 0
  have eq : (∑ j, u j) = w := Finset.sum_ite_eq' univ _ _ |>.trans (ite_eq_left (Finset.mem_univ _))
  rw [← eq]
  refine (chamber P sol).dyed _ _ (fun j k ne => ?_)
  obtain ⟨_, h⟩ := Route.exists_pass sol.good sol.shape ne
  unfold u
  split
  · subst j; exact pure k ne
  · exact h.token_zero ‹_›

section
variable [GenericTheory]

lemma arrow (sol : Solar o e F) {p} (hp : Walk b p) (v) :
    F.arrowFac o v p = 0 := by
  funext i
  suffices Impact o e (fun G => G.arrowFac o v p i) 0 from this.zero sol
  exact {
    split sun j _ d := (chamber P sun).rider j ((chamber P sun).thermal.arrow v hp i) d
    demand sun _ _ pure ne := by
      by_contra nz
      exact ne (congrFun ((color P sun pure).ticket nz v hp) i)
  }

variable [IntegrationTheory] [FourierTheory]

/-- Demand calculation. For a seed split by reading the i-th token,
dye the solve with that token. The other seeds are color 0; thus the
taken token, if we register on this mode, must equal the required
reading at that mode. -/
lemma impact (e : Age) {g} (int : CartInt g) (a X) :
    Impact o e (scan o a g X) (liftScore g) := by
  constructor
  · intro _ sol i _ d
    exact (chamber P sol).split_scan i d a g X
  intro _ sol i _ pure ne
  obtain ⟨θ, h⟩ := (chamber P sol).scan_hit (g := g) (a := a) (X := X) ne
  have c : CartInt ((0, g) : Label b.page) := cartInt_prod.mpr ⟨.zero, int⟩
  exact ((color P sol pure).F c h).symm.trans (token_zero i g)

set_option synthInstance.maxSize 512 in
lemma eff (sol : Solar o e F) : (F.fac o).eff = 0 := by
  funext a X
  have h := impact P e .zero a X
  rw [map_zero] at h
  change Clock.mean ((F.fac o).F a) X = 0
  simpa only [scan, enc_zero, Clock.mode_DC] using h.zero sol

lemma bill_eq (sol : Solar o e F) (r : Route b) {z} (hz : IntK z) (a X) :
    bill o r z a X F = bill o r z a X (r.mask F) := by
  have h := impact P e (r.spoke_int hz) a X
  rw [r.lift_score] at h
  exact h.mask sol
end

/-! ## Mesh on a cohort

Starting on one token at nonzero knot, we can follow the speaking
geometry of all the interactions in a pinned batch. Throughout, the
mesh uses the speaking status in the original show: this gives the
final result where we'll need it.
-/

lemma mesh (sol : Solar o e F) (pass : ∀ i, r.Pass i (k i)) :
    Mesh (r.room o.toJar e) .wall (cone (e.showing o.toJar) k) := by
  have T := Route.tickets (j := o.toJar) pass
  have admission := P.scene.admission sol.valid
  have sound := (P.timed sol.valid).sound
  have move {x y} (p : Price (101*b.d) (y-x)) (a θ l) :
      cone (e.showing o.toJar) k (a, θ, x) l ↔ cone (e.showing o.toJar) k (a, θ, y) l :=
    ⟨cone_small admission.sturdy P.scene.tariff.d rfl rfl p,
     cone_small admission.sturdy P.scene.tariff.d rfl rfl
       (show Price _ (x-y) from by rw [← neg_sub]; exact p.neg)⟩
  have ne : (e.showing o.toJar).program.stage ≠ .late := by
    change e.stage ≠ .late; rw [sol.cut]; intro h; cases h
  exact {
    zero _ := cone_zero ..
    add := fun _ _ _ _ => cone_add
    fixed := ⟨_, fun _ _ p a θ => funext fun l => propext (move p a θ l)⟩
    band p a θ θ' g := (move p a θ _).trans ⟨T.clock θ', T.clock θ⟩
    ride t _ _ _ := T.ride admission.grammar (fun a b => (P.seating.unique sound sound a b).1)
      (.inl ne) (Route.speaks t.child) (Route.speaks t.speaks)
  }

lemma room (sol : Solar o e F) (r : Route b) (k) :
    Chamber o (r.room o.toJar e) ((r.mask F).chooseAt k) :=
  ⟨P, room_valid P.pos sol.valid sol.cut _ _, stage sol, pin sol r k⟩

lemma masked (sol : Solar o e F) (r : Route b) (k)
    (live : ∀ i, r.mask F i (k i) ≠ 0) :
    Masked o e r k ((r.mask F).chooseAt k) := by
  have pass := fun i => Route.pass_mask sol.shape (live i)
  have h := room P sol r k
  let p := ((r.mask F).chooseAt k).sunPack o
  have speaks (i d l) (c : CartInt l) (ne : Packet.seats (p.seed i) d l ≠ 0) :
      (e.showing o.toJar).Speaks d (k i) ∧ l = (k i).word := by
    obtain ⟨v, use', a, rfl⟩ := h.speaks c ne
    cases show v = k i from by_contra fun e => use' (Pi.single_eq_of_ne e _)
    exact ⟨Route.speaks a, rfl⟩
  refine ⟨h.valid, h.contract, pass, ?_, ?_⟩
  · exact P.nugget h.valid (by nofun)
      (fun i => h.kettle.seed.wave (h.contract i)) (fun i => (h.fuel i).bd)
      (fun i => Apothecary.word_int P.scene.venue (sol.good i) (used (live i)).1)
      (fun i _ _ c ne => (speaks i _ _ c ne).2)
  intro I
  have carry : Carried o (cone (e.showing o.toJar) k) (p.grit o.rig I) := by
    refine P.truck.mesh h.valid (by nofun) (mesh P sol pass) h.thermal.zero h.fuel .zero ?_
    intro i _ d l c ne
    obtain ⟨a, rfl⟩ := speaks i d l c ne
    exact cone_here i a
  exact fun _ _ c n => n.elim (carry.y c) (carry.den c)

/-! ## Noon and invoices -/

lemma pair (sol : Solar o e F) (self : F.Self) (r : Route b) (c t x) :
    ((((-r).mask F).focus c t (-x)).fac o).F =
      companion (((r.mask F).focus c t x).fac o).F := by
  refine (room P sol r (leg c t x)).pair (G := ((-r).mask F).focus c t (-x)) ?_
    (focus_pair (r.mask_pair self) c t x)
  rw [← r.room_neg]
  exact room P sol (-r) (leg c t (-x))

variable [IntegrationTheory] [FourierTheory]

lemma resonance (sol : Solar o e F) (active : ∀ i, r.mask F i (k i) ≠ 0)
    {a X z} (hz : IntK z)
    (hit : bill o r z a X ((r.mask F).chooseAt k) ≠ 0) :
    (∑ i, (k i).word) = (0, r.spoke z) ∧
    ∃ θ, ∀ i, (e.showing o.toJar).Speaks (a, θ, X) (k i) := by
  obtain ⟨_, h⟩ := (room P sol r k).scan_hit hit
  exact (masked P sol r k active).resonance hz h

variable [GenericTheory]

lemma noon (M : Muster o Show.Valid) (sol : Solar o e F) (r : Route b)
    {z} (hz : IntK z) (a X) :
    Noon o e r z a X F where
  cut := sol.shape
  eq := bill_eq P sol r hz a X
  cashed := by
    refine M.sun sol.valid sol.cut (room_valid P.pos sol.valid sol.cut _ r)
      (r.contract sol.good sol.shape) ?_ a (enc 0 (r.spoke z) 0) X ?_
    · obtain ⟨p, h⟩ := sol.bound
      exact ⟨p, Route.price_mask h r⟩
    · intro k active hit
      obtain ⟨eq, _, all⟩ := resonance P sol active hz hit
      exact (masked P sol r k active).coherent P.seating (P.timed sol.valid).sound
        (congrArg Prod.fst eq) all
  live active hit := resonance P sol active hz hit
  pair self _ _ _ := bill_mirror (pair P sol self r _ _ _) r z a X

lemma invoice (M : Muster o Show.Valid) (sol : Solar o e F)
    {k T z : K} (ne : k ≠ 0) (ik : IntK k) (it : IntK T) (iz : IntK z) (t a X) :
    Invoice o e F t k T z a X :=
  (noon P M sol ⟨t, k, T, ne, ik, it⟩ iz a X).invoice (noon P M sol _ iz.neg a X)

end SolarBeam

end

/-! # Optical receipts -/

open Apothecary (Pantry)
variable {o : Office b} {e : Age} {d : Date b.page} {F : Batch o.a} {u : Packet b.page}

/-! ## Optical fee shepherd

The slotwise subtraction and pilot comparison work for general good
batches. For lunar batches, use Inn to read the bid as a bolt and to
charge depth.
-/

structure Camp (o : Office b) (e : Age) : Prop where
  kettle : Kettle o (e.showing o.toJar)
  thermal : Thermal o (e.showing o.toJar) .warm (.mac none)

namespace Camp
variable (h : Camp o e) {G H : Batch o.a} {p : KV 4}
include h

lemma fire (hu : Kindling b (o.hearth e) u) :
    FireLaw o (e.showing o.toJar) (foam o e.j u) :=
  h.kettle.foam hu _

lemma fuel (hu : Kindling b (o.hearth e) u) (f : F.Good o.toJar e) (i) :
    MetB (o.hearth e) (F.HP o u e.j i) :=
  (h.fire hu).fuel (f i)

lemma pair (f : F.Good o.toJar e) (g : G.Good o.toJar e)
    (hpair : ∀ i, Kick.Pair (F i) (G i)) (hp : Walk b p) (v i) :
    F.bid o 0 e.j v p i = star (G.bid o 0 e.j v p i) := by
  have z := h.thermal.zero
  have e0 : companion (0 : Packet b.page) = 0 := by simp
  have eq : star (F.bid o 0 e.j v p) = G.bid o 0 e.j v p :=
    (h.thermal.companion z z (h.fuel z f) (h.fuel z g) e0
      (fun i => (h.kettle.foam_pair z e0 (f i) (g i) (hpair i) _).symm)
      Finset.univ).ticket v hp
  rw [← eq]
  exact (star_star _).symm

lemma glint (C : Cookie o e d F) (hp : Walk b p) (c k x v) :
    F.glint o d e.j c k x v p = (F.focus c (moon d k) x).bid o 0 e.j v p :=
  (h.thermal.refract_ticket (h.fuel h.thermal.zero (C.chooseAt (leg c (moon d k) x)))
    Finset.univ_nonempty v hp
    (fun _ sub ne _ hz _ => C.proper _ ne (ne_of_lt sub) _ _ hz)).symm

lemma sub (hu : Kindling b (o.hearth e) u)
    (f : F.Good o.toJar e) (g : G.Good o.toJar e) (j : H.Good o.toJar e)
    {i} (eq : ∀ n ≠ i, F n = G n ∧ F n = H n) (at_i : F i = G i - H i)
    (hp : Walk b p) (v) :
    fee o e F u v p = fee o e G u v p - fee o e H u v p := by
  have he : G.HP o u e.j i - H.HP o u e.j i = F.HP o u e.j i :=
    ((h.fire hu).sub (g i) (j i)).symm.trans (congrArg _ at_i.symm)
  have upd (B : Batch o.a) (a : ∀ n ≠ i, F n = B n) :
      Function.update (F.HP o u e.j) i (B.HP o u e.j i) = B.HP o u e.j := by
    funext n
    rcases eq_or_ne n i with rfl|ne
    · exact Function.update_self ..
    rw [Function.update_of_ne ne]
    exact congrArg (foam o _ _) (a n ne)
  funext k
  have l := (h.thermal.fee v hp k).slot_sub hu (h.fuel hu f) (Finset.mem_univ i)
    (h.fuel hu g i) (h.fuel hu j i)
  rw [he, upd _ (fun _ _ => rfl), upd _ (fun _ n => (eq _ n).1), upd _ (fun _ n => (eq _ n).2)] at l
  exact l

omit h [E.Size] [Socket] in
lemma boost (hf : 0 < b.f) (i : Part) (q r : ℝ) :
    q + ((Rung.order : ℝ)-1)*r + b.i 8 ≤
      b.hostFloor + (∑ n, ((if n=i then q else r) - 6*b.f)) -
        (((Finset.univ : Finset Part).card : ℝ)+1)*b.f := by
  have save : b.i 8 ≤ b.hostFloor - (7*(Rung.order : ℝ)+1)*b.f := by eprice [hf]
  have point (n) : (if n=i then q else r) = r + if n=i then q-r else 0 := by
    split
    · exact (add_sub_cancel r q).symm
    · exact (add_zero _).symm
  simp_rw [point]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ]
  rw [show Fintype.card Part = Rung.order from ZMod.card _]
  linear_combination save

lemma lip (hu : Kindling b (o.hearth e) u) (floor : Price b.hostFloor u)
    (f : F.Good o.toJar e) {q r : ℝ} {i}
    (pq : Price q (F i)) (pr : ∀ j ≠ i, Price r (F j)) (hp : Walk b p) (v) :
    Price (q + ((Rung.order : ℝ)-1)*r + b.i 8) (fee o e F u v p - fee o e F 0 v p) := by
  let a j := if j=i then q else r
  have prices (j) : Price (a j) (F j) := by
    unfold a
    split
    · subst j; exact pq
    · exact pr _ ‹_›
  have du : Price b.hostFloor (u-0) := by rwa [sub_zero]
  have z := h.thermal.zero
  intro k
  refine ((h.thermal.fee v hp k).delta_j hu z
    (fun j => (h.fuel hu f j).met) (fun j => (h.fuel z f j).met)
    (p := fun j => a j - 6*b.f)
    (fun j => (h.fire hu).price (f j) (prices j)) (fun j => (h.fire z).price (f j) (prices j))
    du ?_ Finset.univ).mono (boost h.thermal.pos i q r)
  intro j
  rw [add_comm, ← add_sub_assoc]
  exact h.kettle.lip hu z du (f j) (prices j) _

end Camp

omit [Socket] in
lemma locality (Q : MoonQuote o F e d u) (C : Crust o e d F u)
    {p} (hp : Walk b p) {v} (ne : fee o e F u v p ≠ 0) (i : Part) :
    ∃ k, F i k ≠ 0 ∧ High (2*b.d) (o.a.depth (o.a.rho k.c) - p 2) := by
  by_contra not
  apply ne
  funext j
  refine (Q.fee hp v j).total.trans (Finset.sum_eq_zero (fun t _ => tabInt_zero (fun c => ?_)))
  refine (integralZ_congr ?_).trans (integralZ_zero _)
  intro x _
  simp only [chipValue]
  split
  · by_contra used
    let k := leg c (moon d t) x
    have active : ∀ i, F i (k i) ≠ 0 :=
      fun i => (Q.fee hp v j).play used i (Finset.mem_univ _)
    exact not ⟨_, active i, (C.fee active hp (v := v) (fun z => used (congrFun z j))).2 i⟩
  · rfl

namespace LunarBeam
variable (P : Pantry o) (I : Inn o) (M : Muster o Show.Valid) (l : Lunar o e d F)
include P l

lemma camp : Camp o e :=
  ⟨P.kettle (P.timed l.valid) l.stage, P.thermal (P.timed l.valid) (by nofun)⟩

include I M

lemma midnight : Midnight o e d F :=
  let C := I.pilot l.valid l.stage l.le l.good l.night
  ⟨l.night, M.pilot l.valid l.stage l.le l.good l.night l.bound,
    fun _ _ hp => (camp P l).glint C hp ..,
    fun self _ _ x _ _ hp => (camp P l).pair (C.chooseAt _) (C.chooseAt _) (focus_pair self _ _ x) hp _⟩

lemma basis (h : Basis o e u) :
    Kindling b (o.hearth e) u ∧ Price b.hostFloor u ∧ MoonQuote o F e d u ∧ Crust o e d F u := by
  rcases h with rfl | ⟨j, hj, rfl, inc⟩
  · exact ⟨(camp P l).thermal.zero, .zero, (midnight P I M l).quote,
      (I.pilot l.valid l.stage l.le l.good l.night).toCrust⟩
  · have cap := (P.bridge hj (l.le.trans (Nat.le_of_lt_succ d.isLt))).cap inc
    exact ⟨cap.kindling, inc.price, (M.wage hj l.le cap l.good l.night l.bound).toMoonQuote,
      (I.wage hj l.le l.good l.night cap).toCrust⟩

lemma point (h : Basis o e u) {p} (hp : Walk b p) (i v) :
    Point o e d F u i v p :=
  let ⟨hu, floor, q, c⟩ := basis P I M l h
  ⟨fun ne => locality q c hp ne i,
   fun g j eq e => (camp P l).sub hu l.good g.good j.good eq e hp v,
   fun pq pr => (camp P l).lip hu floor l.good pq pr hp v⟩

end LunarBeam

variable [GenericTheory] [IntegrationTheory] [FourierTheory] [Wire]

/-! # Assembly -/

lemma dawn (P : Pantry o) (M : Muster o Show.Valid) : Dawn o where
  eff := SolarBeam.eff P
  arrow sol _ := SolarBeam.arrow P sol
  invoice sol _ _ _ := SolarBeam.invoice P M sol
  receipt l := (LunarBeam.midnight P P.inn M l).receipt
  point l h _ := LunarBeam.point P P.inn M l h

open Elastic Elastic.Symbol G.Head

variable [Touch.Battery]
variable [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]
variable [Geo.Camera] [G.Bank] [Pen.Press] [G.Heads]
variable [Charter] [Calder]
variable [ButterflyTheory] [KettleTheory] [Archery] [ClaspTheory] [MusterTheory]

/-- Supply receipts and grading. -/
public theorem assemble {i z o} (h : Office.Honest i z o) :
    Dawn o ∧ Ore.Grain o Show.Valid ∧
      ∀ m : Ore.Moon o, m.Right → Ore.Vega o m.e m.sample m.key := by
  have P := Apothecary.pantry h
  have reg : o.g.Register (Place.Book.openSet i.y i.h).f := by
    rw [h.package.guide.roll]
    exact h.package.guide.credible.receipt.well.register
  exact ⟨dawn P (MusterTheory.muster h), {
      moon m r := P.moon r (Fuse.moon_word _ _ _ _)
      sun := to_oar P.pos reg (SolarBeam.masked P)
      wage w r := (Apothecary.stand h (w := w) r).wage
    }, fun m r => (Apothecary.meeting P r).vega m.key r.active h.package.cap.now⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Sunray
