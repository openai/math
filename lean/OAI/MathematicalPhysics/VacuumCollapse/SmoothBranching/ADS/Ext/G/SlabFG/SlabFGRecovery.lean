module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFG.SlabFGOuter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
Two steps in the passage argument:
first the preparatory cutoffs/reductions, then the recovery of
regularity in the solution.

# Cutting away the boundary

Some cutoffs and splicing operations compatible with radial gauges,
to keep control of both residual and regularity. Use them for:
* the wall cutoff lemma;
* reducing the slab problem to the case of an input source supported
  well away from the collar, the 'outer problem'.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFG

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith RealLinear

section

open ZoomCalc AxK
open Set
open scoped Matrix FastOrder FastAdd

variable [Zoom]

open scoped Tools

variable {l l' : Lace} {s t u : Set (KV 4)} {x y : KV 4} {p q r ℓ : ℝ} {d : Day}

/-! ## Regions -/

theorem Lace.Near.price (n : l.Near x y) (u : 0 ≤ l.u) (le : ℓ ≤ l.c)
    (hx : Price ℓ (z x)) : Price ℓ (z y) :=
  price_recover hx (n.zed le (hx.mono (by rlinear [u]))).price

def pocket (ℓ : ℝ) := {x : KV 4 | Price ℓ (z x)}

theorem slot_pocket : slot ℓ ⊆ pocket ℓ := fun _ hx => High.price hx

theorem pocket_slot (lt : ℓ < r) : pocket r ⊆ slot ℓ := fun _ hx => Price.high hx lt

namespace Brim

variable (h : Brim l s)
include h

theorem pocket (le : ℓ ≤ l.c) : Brim l (s ∩ pocket ℓ) where
  fit := h.fit
  cl _ _ hx n := ⟨h.cl hx.1 n, n.price h.fit.u0 le hx.2⟩
  exact _ hx := h.exact hx.1

theorem sat (t : Set (KV 4)) : (l.mesh t).Sat s :=
  fun _ _ _ n =>
    let k : l.Near _ _ := n
    ⟨fun hy => h.cl hy (k.symm h.fit.u0), fun hx => h.cl hx n⟩

theorem diff (g : Brim l t) : Brim l (s \ t) where
  fit := h.fit
  cl _ _ hx n := ⟨h.cl hx.1 n, fun yt => hx.2 (g.cl yt (n.symm h.fit.u0))⟩
  exact _ hx := h.exact hx.1

theorem daylit (le : ℓ ≤ l.c) : Brim l (s ∩ plus ℓ) where
  fit := h.fit
  cl _ _ hx n := ⟨h.cl hx.1 n, n.plus h.fit.u0 le hx.2⟩
  exact _ hx := h.exact hx.1

end Brim

theorem Reach.crop (h : Reach d l s) (g : Brim l t) (sub : t ⊆ s) :
    Reach d l t where
  toSheet := h.toSheet
  toBrim := g
  rate := h.rate
  sub := sub.trans h.sub

theorem Bay.crop (h : Bay d l s ℓ) (g : Zone l t) (sub : t ⊆ s) :
    Bay d l t ℓ where
  toReach := h.toReach.crop g.toBrim sub
  contract := g.contract
  gap := h.gap
  priceZ _ hx := h.priceZ (sub hx)

variable [Tools]

theorem Zone.pocket (h : Zone l s) (le : ℓ ≤ l.c) : Zone l (s ∩ pocket ℓ) where
  toBrim := h.toBrim.pocket le
  contract x b hx hb := ⟨h.contract hx.1 hb, by
    change Price ℓ (z (SlabFG.contract b x))
    rw [h.z_contract hx.1 hb]
    exact ((price_t hb).mul hx.2).mono (zero_add _).ge⟩

theorem Reach.bay (h : Reach d l s) (g : Zone l s) (lo : l.r < ℓ) (hi : ℓ ≤ l.c) :
    Bay d l (s ∩ pocket ℓ) ℓ where
  toReach := h.crop (g.toBrim.pocket hi) inter_subset_left
  contract := (g.pocket hi).contract
  gap := lo
  priceZ _ hx := hx.2

theorem Bay.daylit (h : Bay d l s ℓ) (le : r ≤ l.c) :
    Bay d l (s ∩ plus r) ℓ := h.crop (h.plus le) inter_subset_left

/-! ## Flaps -/

abbrev Dye := KV 4 → K

/-- On s, this cutoff masks t (and is one on u). The sets are
already closed out by hoods, so restrictions are honest restrictions
of germs. -/
structure Flap (l : Lace) (s t u : Set (KV 4)) (a : Dye) : Prop where
  inner : Brim l u
  outer : Brim l t
  small : u ⊆ t
  sub : t ⊆ s
  hem : Hem (l.pad s) t 0 a
  one ⦃x : KV 4⦄ : x ∈ u → a x = 1

def mask {B : Type} [SMul K B] (a : Dye) (f : KV 4 → B) := fun x => a x • f x

variable {a : Dye}

namespace Flap

omit [Tools]

variable (w : Flap l s t u a)
include w

section
omit [Tools]

theorem cut {v : Set (KV 4)} (bu : Brim l (u ∩ v)) (bt : Brim l (t ∩ v)) :
    Flap l (s ∩ v) (t ∩ v) (u ∩ v) a where
  inner := bu
  outer := bt
  small _ hx := ⟨w.small hx.1, hx.2⟩
  sub _ hx := ⟨w.sub hx.1, hx.2⟩
  hem := ⟨w.hem.toFringe.restrict (Lace.pad_set inter_subset_left),
    fun hx n => w.hem.vanish hx.1 (fun m => n ⟨m, hx.2⟩)⟩
  one _ hx := w.one hx.1

theorem daylit (le : r ≤ l.c) :
    Flap l (s ∩ plus r) (t ∩ plus r) (u ∩ plus r) a :=
  w.cut (w.inner.daylit le) (w.outer.daylit le)

variable {B : Type} [AddCommGroup B] [Module K B]

theorem on (f : KV 4 → B) : EqOn (mask a f) f u :=
  fun _ hx => by rw [mask, w.one hx, one_smul]

theorem off (f : KV 4 → B) : EqOn (mask a f) 0 (s \ t) :=
  fun _ hx => by rw [mask, w.hem.vanish hx.1 hx.2, zero_smul, Pi.zero_apply]

theorem loops {f : KV 4 → B} (la : Loops d s a) (lf : Loops d t f) :
    Loops d s (mask a f) := by
  intro b hb x hx
  specialize la hb hx
  simp only [mask, Function.comp_apply] at *
  rw [la]
  by_cases m : x ∈ t
  · exact congrArg _ (lf hb m)
  · rw [w.hem.vanish hx m, zero_smul, zero_smul]

end

section

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {R : Type} [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]

theorem fr {f : KV 4 → B} (hf : Fringe (l.pad t) p f) :
    Fringe (l.pad s) p (mask a f) :=
  (w.hem.smul_cut (hf.restrict (Lace.pad_set inter_subset_right))
    (w.outer.sat _).still).toFringe.zleft

end

theorem roll {f : Field4} (hf : Roll l t p f) : Roll l s p (mask a f) := by
  refine ⟨w.fr hf.fr, fun x hx => ?_⟩
  by_cases m : x ∈ t
  · exact (hf.sym m).smul _
  rw [w.off f ⟨hx, m⟩, Pi.zero_apply]
  exact Matrix.isSymm_zero

end Flap

/-! ## Depth cutoffs -/

def fall (i j : K) (w : K) : K :=
  K.smoothTransition ((j - w) / (j - i))

variable {i j : K}

section
variable {w : K}
omit [Tools]

theorem fall_one (ij : i < j) (gap : Low ℓ (j-i)) (hz : Haze ℓ w i) :
    fall i j w = 1 := by
  rcases hz with h | h
  · exact K.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr ij)).mpr (by karith [h]))
  · refine K.smoothTransition.one_of_small ?_
    rw [one_sub_div gap.ne_zero, sub_sub_sub_cancel_left]
    exact (h.div gap).mono (sub_self _).ge

theorem fall_zero (ij : i < j) (gap : Low ℓ (j-i)) (hz : Haze ℓ j w) :
    fall i j w = 0 := by
  rcases hz with h | h
  · exact K.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr ij.le))
  · exact K.smoothTransition.zero_of_small ((h.div gap).mono (sub_self _).ge)

theorem fall_outer (ij : i < j) (gap : Low ℓ (j-i)) (pj : Price ℓ j)
    (pos : x ∈ plus ℓ) (hz : ¬ Price ℓ (z x)) : fall i j (z x) = 0 := by
  rcases pos with h | h
  · exact fall_zero ij gap (.inl (le_of_not_gt (fun lt => hz (pj.of_le h.le lt.le))))
  exact (hz h.price).elim

end

theorem Brim.fr_fall (h : Brim l s) (le : ℓ ≤ l.c)
    (ij : i < j) (gap : Low ℓ (j-i)) (pj : Price ℓ j) (i0 : 0 ≤ i) :
    Fringe (l.pad s) 0 (fun x => fall i j (z x)) := by
  refine ⟨(((LiftsOn.const _).sub h.fr_z.lift).div (.const _)
    (fun _ _ => gap.ne_zero)).smoothTransition, fun _ => .smoothTransition _, ?_⟩
  intro g pg
  by_cases hz : Price ℓ (z (g 0))
  · have b := h.pocket le
    have fz := b.fr_z.reprice (q := ℓ) (fun _ hx => hx.2)
    exact (((Fringe.const pj).sub fz).div
      (.const (pj.sub (pj.of_le i0 ij.le))) (fun _ _ => gap) |>.mono (sub_self _).ge
      ).smoothTransition.arc ⟨pg.plot, fun _ ht => b.cl ⟨pg.zero, hz⟩ (pg.plot.2 ht)⟩
  by_cases pos : g 0 ∈ plus ℓ
  · refine (Arc.const 0).congr fun t ht => (fall_outer ij gap pj ?_ ?_).symm
    · exact Lace.Near.plus (pg.plot.2 ht) h.fit.u0 le pos
    · exact fun p => hz ((Lace.Near.symm (pg.plot.2 ht) h.fit.u0).price h.fit.u0 le p)
  · refine (Arc.const 1).congr fun t ht => (fall_one ij gap (.inl ?_)).symm
    exact le_of_not_gt fun lt => pos ((Lace.Near.symm (pg.plot.2 ht) h.fit.u0).plus
      h.fit.u0 le (.inl (i0.trans_lt lt)))

def dusk (ℓ : ℝ) : Dye := fun x => fall 0 (mon ℓ) (z x)

def dawn (ℓ : ℝ) : Dye := fun x => 1 - dusk ℓ x

section
omit [Tools]

theorem dusk_low (ℓ : ℝ) : Low ℓ (mon ℓ - 0) := by rw [sub_zero]; exact (ExactPrice.mon ℓ).low

theorem dusk_one (hx : High ℓ (z x)) : dusk ℓ x = 1 :=
  fall_one (mon_pos _) (dusk_low _) (.inr (by rw [sub_zero]; exact hx))

theorem dusk_full (hx : z x ≤ 0) (ℓ : ℝ) : dusk ℓ x = 1 :=
  fall_one (mon_pos _) (dusk_low _) (.inl hx)

theorem dusk_zero (pos : x ∈ plus ℓ) (hx : ¬ Price ℓ (z x)) : dusk ℓ x = 0 :=
  fall_outer (mon_pos _) (dusk_low _) (Price.mon _) pos hx

theorem loops_dusk : Loops d s (dusk ℓ) := fun _ _ _ _ => rfl

end

theorem Brim.fr_dusk (h : Brim l s) (le : ℓ ≤ l.c) :
    Fringe (l.pad s) 0 (dusk ℓ) :=
  h.fr_fall le (mon_pos _) (dusk_low _) (Price.mon _) le_rfl

theorem Brim.flap (h : Brim l s) (le : ℓ ≤ l.c) (pos : s ⊆ plus ℓ) :
    Flap l s (s ∩ SlabFG.pocket ℓ) (s ∩ SlabFG.slot ℓ) (dusk ℓ) where
  inner := h.slot le
  outer := h.pocket le
  small _ hx := ⟨hx.1, slot_pocket hx.2⟩
  sub := inter_subset_left
  hem := ⟨h.fr_dusk le, fun hx n => dusk_zero (pos hx) (fun p => n ⟨hx, p⟩)⟩
  one _ hx := dusk_one hx.2

/-! ## Splicing -/

theorem local_halt {B : Type} [AddCommGroup B] [Module K B] [Arcs B]
    {C : Type} [AddCommGroup C] [Module K C] {T : (KV 4 → B) → KV 4 → C}
    {f : KV 4 → B} (L : ∀ x, Local T x) (b : Brim l s) (e : EqOn f 0 s) :
    EqOn (T f) 0 s :=
  fun x hx =>
    ((L x).congr (f := 0) (.const 0) ((b.evs hx).mono fun _ hy => (e hy).symm)
    ).symm.trans (L x).zero

/-- Erase inner values, by subtracting a gauge variation plus a cut
of the metric variation minus that gauge. Thus if it is (approximately)
pure gauge, we subtract (approximately) pure gauge. -/
def erase (d : Day) (a : Dye) (f : Field4) (v : Arrow) : Field4 :=
  f - (gauge d (mask a v) + mask a (f - gauge d v))

/-- In return for a correction `mask a f`, change the input source g,
with a simple error supported where f was designed for g. This leaves
the new source actually vanishing on the inner set. -/
def ship (d : Day) (a : Dye) (g f : Field4) : Field4 :=
  g + vary d (mask a f) - mask a (g + vary d f)

variable {f g k : Field4} {v : Arrow}

namespace Flap

variable (w : Flap l s t u a) (h : Reach d l s)
include w

theorem ship_on (d : Day) (g : Field4) (hf : Roll l t p f) :
    EqOn (ship d a g f) 0 u := by
  intro x hx
  rw [ship, Pi.sub_apply, w.on _ hx, Pi.add_apply, Pi.add_apply,
    ← (locally_vary d).eq w.inner (hf.crop w.small).fr hx (w.on f).symm,
    sub_self, Pi.zero_apply]

theorem erase_on (d : Day) (f : Field4) (hv : Fringe (l.pad t) p v) :
    EqOn (erase d a f v) 0 u := by
  intro x hx
  rw [erase, Pi.sub_apply, Pi.add_apply, w.on _ hx, Pi.sub_apply,
    ← (locally_gauge d).eq w.inner (hv.restrict (Lace.pad_set w.small)) hx (w.on v).symm,
    add_sub_cancel, sub_self, Pi.zero_apply]

include h

omit [Tools] in
theorem reach : Reach d l t := h.crop w.outer w.sub

theorem erased (hf : Roll l s p f) (hv : Fringe (l.pad t) q v) :
    Roll l s (min p (q-l.fee)) (erase d a f v) :=
  (hf.mono (min_le_left ..)).sub
    (((h.roll_gauge (w.fr hv)).mono (min_le_right ..)).add
      (w.roll ((hf.crop w.sub).dif ((w.reach h).roll_gauge hv))))

theorem erase_off (f : Field4) (v : Arrow) : EqOn (erase d a f v) f (s \ t) := by
  intro x hx
  have b := h.toBrim.diff w.outer
  rw [erase, Pi.sub_apply, Pi.add_apply,
    local_halt (fun _ => locally_gauge d) b (w.off v) hx, w.off _ hx,
    Pi.zero_apply, add_zero, sub_zero]

theorem shipped (hg : Roll l s p g) (hf : Roll l t q f) :
    Roll l s (min p (q-2*l.fee)) (ship d a g f) :=
  (hg.sum ((w.roll hf).vary h)).sub (w.roll ((hg.crop w.sub).sum (hf.vary (w.reach h))))

theorem gauge_mask_vac (hv : Fringe (l.pad t) q v) (near : t ⊆ pocket σG) :
    EqOn (vary d (gauge d (mask a v))) 0 s := by
  intro x hx
  by_cases xt : x ∈ t
  · exact h.vac_gauge (w.fr hv) hx (near xt)
  · have b := h.toBrim.diff w.outer
    exact local_halt (fun _ => locally_vary d) b
      (local_halt (fun _ => locally_gauge d) b (w.off v)) ⟨hx, xt⟩

/-- A simple estimate for erasing. Even if v and the subtracted
field are poorly controlled in size, we only pay for the corrected
difference. k is another field the caller may wish to include in
the comparison (e.g., a regular solution). -/
theorem erase_price (near : t ⊆ pocket σG) (hv : Fringe (l.pad t) q v)
    (small : Roll l t p (f-gauge d v-k)) :
    Fringe (l.pad s) (p-2*l.fee) (vary d (erase d a f v + mask a k - f)) := by
  have e : erase d a f v + mask a k - f =
      0 - (gauge d (mask a v) + mask a (f-gauge d v-k)) := by
    funext x
    simp only [erase, mask, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, smul_sub]
    abel
  rw [e]
  have z : Roll l s 0 0 := .zero
  have g := h.roll_gauge (w.fr hv)
  have m := w.roll small
  refine (m.vary h).fr.neg.congr fun x hx => ?_
  rw [h.vary_sub z (g.sum m) hx, Pi.sub_apply, (locally_vary d).zero,
    h.vary_add g m hx, Pi.add_apply, w.gauge_mask_vac h hv near hx, Pi.zero_apply,
    zero_add, zero_sub]

theorem loops_erase (hv : Fringe (l.pad t) p v)
    (la : Loops d s a) (lf : Loops d s f) (lv : Loops d t v) :
    Loops d s (erase d a f v) :=
  lf.sub (((w.loops la lv).gauge h (w.fr hv)).plus
    (w.loops la ((lf.crop w.sub).sub (lv.gauge (w.reach h) hv))))

theorem loops_ship (hf : Roll l t q f)
    (la : Loops d s a) (lg : Loops d s g) (lf : Loops d t f) :
    Loops d s (ship d a g f) :=
  (lg.plus ((w.loops la lf).vary h (w.roll hf))).sub
    (w.loops la ((lg.crop w.sub).plus (lf.vary (w.reach h) hf)))

end Flap

/-! ## Ice and wall bookkeeping -/

def wall (r : ℝ) := Lace.cord r wallFee

/-- Soft widths. -/
def Width (r : ℝ) := r ∈ Icc σG (3*σG)

variable {e : K}

section
omit [Tools]

omit [Zoom] in
theorem Width.ok (g : Width r) : r ∈ Icc 0 wallFee := by
  rlinear (expand := [Width, wallFee]) [g]

omit [Zoom] in
theorem Width.lt (g : Width r) : r < wallFee := by
  rlinear (expand := [Width, wallFee]) [g]

omit [Zoom] in
theorem wall_c (r : ℝ) : (wall r).c = wallFee := rfl

omit [Zoom] in
theorem Width.fee (g : Width r) : (wall r).fee = r :=
  max_eq_left g.ok.1

theorem pad_wall : (Mesh.wall r s).pad = (wall r).pad s :=
  (Lace.pad_cord ..).symm

theorem Lace.pad_le (r : l'.r ≤ l.r) (u : l'.u ≤ l.u) (c : l'.c ≤ l.c) (sub : s ⊆ t) :
    l.pad s ≤ l'.pad t :=
  fun _ p => ⟨⟨p.plot.1, fun _ ht => Lace.Near.mono (p.plot.2 ht) r u c⟩,
    fun _ ht => sub (p.maps ht)⟩

theorem wall_le (le : ℓ ≤ r) (sub : s ⊆ t) : (wall r).pad s ≤ (wall ℓ).pad t :=
  Lace.pad_le le le_rfl le_rfl sub

theorem Suits.roll (hf : Suits d e r p f) : Roll (wall r) (d.booth.Ice e) p f :=
  ⟨by rw [← pad_wall]; exact hf.fringe, fun _ hx => hf.symm _ hx⟩

theorem Suits.loops (hf : Suits d e r p f) : Loops d (d.booth.Ice e) f :=
  .from_tiles hf.tiles

theorem Roll.suits (hf : Roll (wall r) (d.booth.Ice e) p f)
    (lf : Loops d (d.booth.Ice e) f) : Suits d e r p f :=
  ⟨by rw [pad_wall]; exact hf.fr, lf.tiles, fun _ hx => hf.sym hx⟩

structure Weather (d : Day) (e : K) (r : ℝ) : Prop extends Sheet d where
  ap : e ∈ Icc d.ret 1
  width : Width r

theorem Weather.fee (h : Weather d e r) : (wall r).fee = r := h.width.fee

theorem doors_step (h : Sheet d) {e' : K} (le : e ≤ e') :
    d.booth.Ice e' ⊆ d.booth.Ice e := ice_mono h.good.ticks le

theorem foam_wall (hz : z x = 0) (i0 : 0 ≤ i) : x ∈ Foam i :=
  foam_haze.mpr (.inl (by rw [hz]; exact mul_nonneg i0 (mon_pos _).le))

theorem foam_pocket (hi : i ≤ 8) (hx : x ∈ d.booth.Ice e ∩ Foam i) :
    x ∈ pocket wallFee :=
  price_z_yard (ice_foam_yard ⟨hx.1, foam_mono hi hx.2⟩)

theorem tiny_foam (i0 : 0 ≤ i) : pocket (2*wallFee) ⊆ Foam i :=
  fun _ hx => foam_haze.mpr
    ((Haze.trans (.inr (by rw [sub_zero]; exact pocket_slot (by
      rlinear (expand := [wallFee])) hx)))
      (.inl (mul_nonneg i0 (mon_pos _).le)))

end

namespace Weather

variable (h : Weather d e r)
include h

theorem zone : Zone (wall r) (d.booth.Ice e) :=
  h.zone_ice h.ap h.width.ok

theorem reach : Reach d (wall r) (d.booth.Ice e) where
  toSheet := h.toSheet
  toBrim := h.zone.toBrim
  sub := h.ice_le h.ap
  rate := h.width.1

theorem pos (w : Width ℓ) : d.booth.Ice e ⊆ plus ℓ :=
  fun _ hx => h.ice_plus h.ap hx w.lt

theorem bay (w : Width ℓ) (lt : r < ℓ) :
    Bay d (wall r) (d.booth.Ice e ∩ pocket ℓ) ℓ :=
  h.reach.bay h.zone lt w.ok.2

theorem flap (w : Width ℓ) :
    Flap (wall r) (d.booth.Ice e) (d.booth.Ice e ∩ pocket ℓ)
      (d.booth.Ice e ∩ slot ℓ) (dusk ℓ) :=
  h.zone.flap w.ok.2 (h.pos w)

omit h [Tools] in
theorem price_i (hi : i ∈ Icc 0 8) : Price 0 i :=
  (Price.ofNat _).of_le hi.1 hi.2

theorem foam (hi : i ∈ Icc 0 8) :
    Bay d (wall r) (d.booth.Ice e ∩ Foam i) wallFee := by
  have sat : ((wall r).mesh (d.booth.Ice e)).Sat (Foam i) := by
    unfold wall
    rw [Lace.mesh_cord]
    exact sat_foam (price_i hi)
  have b : Brim (wall r) (d.booth.Ice e ∩ Foam i) :=
    ⟨h.zone.fit, fun _ _ hx n => ⟨h.zone.cl hx.1 n, (sat hx.1 n).mpr hx.2⟩,
      fun _ hx => h.zone.exact hx.1⟩
  refine {
    toReach := h.reach.crop b inter_subset_left
    gap := h.width.lt
    priceZ := fun _ hx => foam_pocket hi.2 hx
    contract := ?_ }
  intro x c hx hc
  refine ⟨h.zone.contract hx.1 hc, foam_haze.mpr ?_⟩
  rw [h.zone.z_contract hx.1 hc]
  rcases le_total 0 (z x) with hz|hz
  · exact .trans (.inl (by karith [hc.2 * hz])) (foam_haze.mp hx.2)
  · exact .inl ((mul_nonpos_of_nonneg_of_nonpos hc.1 hz).trans
      (mul_nonneg hi.1 (mon_pos _).le))

theorem flap_foam (i0 : 0 ≤ i) (ij : i < j) (j8 : j ≤ 8) (gap : Low 0 (j-i)) :
    ∃ a, Flap (wall r) (d.booth.Ice e) (d.booth.Ice e ∩ Foam j)
      (d.booth.Ice e ∩ Foam i) a ∧ Loops d (d.booth.Ice e) a := by
  have ji : j ∈ Icc 0 8 := ⟨i0.trans ij.le, j8⟩
  have lt : i*wallUnit < j*wallUnit := mul_lt_mul_of_pos_right ij (mon_pos _)
  have g : Low wallFee (j*wallUnit - i*wallUnit) := by
    rw [← sub_mul]
    exact (gap.mul wallUnit_exact.low).mono (zero_add _).le
  have pj := ((price_i ji).mul wallUnit_exact.price).mono (zero_add _).ge
  refine ⟨fun x => fall _ _ (z x), ⟨(h.foam ⟨i0, ij.le.trans j8⟩).toBrim,
    (h.foam ji).toBrim, fun _ hx => ⟨hx.1, foam_mono ij.le hx.2⟩, inter_subset_left,
    ⟨h.zone.fr_fall (le_rfl : wallFee ≤ _) lt g pj (mul_nonneg i0 (mon_pos _).le), ?_⟩,
    fun _ hx => fall_one lt g (foam_haze.mp hx.2)⟩, fun _ _ _ _ => rfl⟩
  intro x hx n
  exact fall_zero lt g (.inl (le_of_not_gt (fun k => n ⟨hx, mem_foam k.le⟩)))

end Weather

/-! ## Simple aperture consequences -/

theorem Hush.upgrade (a : Hush s ℓ f)
    (hf : Fringe ((wall r).pad s) p f) (le : r ≤ ℓ) :
    Fringe (Mesh.disc ℓ s).pad p f := by
  refine ⟨hf.lift, hf.price, fun {g} pg => ?_⟩
  by_cases hz : High ℓ (z (g 0))
  · refine (Arc.const 0).congr fun t ht => (a.here (pg.maps ht) ?_).symm
    have k := (z_high_sub (pg.plot.2 ht)).add hz
    rwa [sub_add_cancel] at k
  exact hf.arc ⟨⟨pg.plot.1, fun _ ht =>
    Lace.disc_near_of_low (pg.plot.2 ht) hz le (zero_add _).le⟩, pg.maps⟩

theorem Suits.no_fuzz (hf : Suits d e r p f)
    (z' : ∀ x ∈ d.booth.Ice e, z x ≤ mon r → f x = 0) :
    Fringe (Mesh.disc r (d.booth.Ice e)).pad p f :=
  Hush.upgrade (fun x hx => z' x hx.1
    (abs_lt.mp (High.abs_lt_mon hx.2)).2.le) hf.roll.fr le_rfl

theorem Weather.vary_suits (h : Weather d e r) (hf : Suits d e r p f) :
    Suits d e r (p - 1) (vary d f) :=
  ((hf.roll.vary h.reach).mono (by rlinear (expand := [Width]) [h.fee, h.width])).suits
    (hf.loops.vary h.reach hf.roll)

def fine := Lace.cord fineRate fineRate

theorem Sheet.fine_reach (h : Sheet d) (he : e ∈ Icc d.ret 1) :
    Reach d fine (d.booth.Ice e) := by
  have w : Weather d e σG := ⟨h, he, by rlinear (expand := [Width])⟩
  have rate : σG ≤ fineRate := by rlinear (expand := [fineRate])
  have c : wallFee ≤ fineRate := by rlinear (expand := [fineRate, wallFee])
  exact {
    toSheet := h
    fit := cord_fit ⟨w.width.ok.1.trans rate, le_rfl⟩
    exact := w.zone.exact
    cl := fun _ _ hx n => w.zone.cl hx (n.mono rate le_rfl c)
    sub := h.ice_le he
    rate := rate }

theorem Sheet.fine_drain_vary (h : Sheet d) (he : e ∈ Icc d.ret 1)
    (hf : Fringe (Mesh.disc fineRate (d.booth.Ice e)).pad p f)
    (sym : ∀ x ∈ d.booth.Ice e, (f x).IsSymm) (hx : x ∈ d.booth.Ice e) :
    Price (p + d.k - debit d) (drain d (vary d f) x) :=
  ((h.fine_reach he).drain_vary (hf.restrict (Lace.pad_le_disc le_rfl Subset.rfl)) sym hx).mono
    (by change _ ≤ p+_ - 3*max fineRate 0; rlinear (expand := [debit, fineRate]) [h.high])

/-! ## Wall cut -/

theorem Bay.invariant (h : Bay d l s ℓ) (hf : Roll l s p f) (hv : Fringe (l.pad s) q v) :
    EqOn (vary d (f - gauge d v)) (vary d f) s :=
  fun _ hx => by
    rw [h.vary_sub hf (h.roll_gauge hv) hx, Pi.sub_apply, h.gauge_vac hv hx,
      Pi.zero_apply, sub_zero]

theorem Weather.cut (h : Weather d e r) (i0 : 0 ≤ i) (ij : i < j) (j8 : j ≤ 8)
    (gap : Low 0 (j-i)) (hf : Suits d e r p f)
    (jets : ∀ x, z x = 0 → ∀ n ≤ 3, inwardJet n f x = 0)
    (small : ∀ x ∈ d.booth.Ice e, x ∈ Foam j → 0 ≤ z x → Price q (vary d f x)) :
    ∃ β : Field4,
      Suits d e r (p - debit d) β ∧
      (∀ x ∈ d.booth.Ice e, x ∈ Foam i → β x = 0) ∧
      (∀ x ∈ d.booth.Ice e, x ∉ Foam j → β x = f x) ∧
      (∀ x ∈ d.booth.Ice e, 0 ≤ z x → Price (q - debit d) (vary d (β - f) x)) := by
  obtain ⟨a, w, la⟩ := h.flap_foam i0 ij j8 gap
  have b := h.foam ⟨i0.trans ij.le, j8⟩
  have g := hf.roll.crop w.sub
  have rf := b.jet_rain (n := 4) g.fr (fun x _ hz n hn => jets x hz n (by omega))
  rw [wall_c] at rf
  push_cast at rf
  obtain ⟨v, hv, lev⟩ := b.radialize (by decide : 0 < 4) g rf
  have u := fr_coat b.toBrim hv 4
  have lu := (b.loops_fix (fun _ _ _ hx => hx) (by decide : 0 < 4)
    (hf.loops.crop w.sub) hv lev).coated 4
  refine ⟨_, ((w.erased h.reach hf.roll u).mono (by
      rlinear (expand := [Width, debit, wallFee]) [h.width, h.high, h.fee])).suits
        (w.loops_erase h.reach u la hf.loops lu),
    fun _ hx m => w.erase_on d f u ⟨hx, m⟩, fun _ hx m =>
      w.erase_off h.reach f _ ⟨hx, fun k => m k.2⟩, ?_⟩
  have d₁ := g.dif (b.roll_gauge u)
  have d₂ := (rf.mono (show _ - (wall r).fee ≤ _ by rlinear [b.fit.fee])).sub
    (b.rain_gauge hv 4)
  have d₃ := b.extend_plus (d₁.vary b.toReach).fr (q := q) (fun _ hx pos => by
    rw [b.invariant g u hx]
    exact small _ hx.1 hx.2 pos.le)
  have w' := w.daylit le_rfl
  have b' := b.daylit le_rfl
  have est := b'.fourth_est (d₁.crop inter_subset_left).fr
    (fun _ hx => lev _ hx.1) (fun x hx => d₂ x hx.1) (b'.fr_readout d₃)
  have c := h.reach.crop (h.zone.daylit le_rfl) inter_subset_left
  have est₀ := w'.erase_price c (p := q-4*wallFee) (k := 0) (f := f)
    (fun _ hx => (b.priceZ hx.1).mono (h.width.1.trans h.width.ok.2))
    (u.restrict (Lace.pad_set inter_subset_left))
    (by rw [sub_zero]; exact ⟨est, fun _ hx => d₁.sym hx.1⟩)
  rw [show mask a (0 : Field4) = 0 from funext fun _ => smul_zero _, add_zero] at est₀
  exact fun _ hx hz => (est₀.price ⟨hx, plus_of_nonneg hz⟩).mono (by
    rlinear (expand := [Width, wallFee, debit]) [h.width, h.high, h.fee])

/-! ## Tracking residual errors -/

structure Accounts (d : Day) (s : Set (KV 4)) (q : ℝ) (f g k : Field4) : Prop where
  error : ∀ x ∈ s, Price q (f x + vary d k x - g x)

def Paid (d : Day) (s : Set (KV 4)) (q : ℝ) (f : Field4) :=
  ∀ ⦃x⦄, x ∈ s → Price q (drain d f x)

namespace Paid

omit [Tools]

theorem crop (h : Paid d s q f) (sub : t ⊆ s) : Paid d t q f :=
  fun _ hx => h (sub hx)

theorem mono (h : Paid d s q f) (le : p ≤ q) : Paid d s p f :=
  fun _ hx => (h hx).mono le

end Paid

namespace Reach

variable (h : Reach d l s)
include h

theorem paid_vary (hk : Roll l s p k) (le : q ≤ p+d.k-3*l.fee) :
    Paid d s q (vary d k) :=
  fun _ hx => (h.drain_vary hk.fr (fun _ hy => hk.sym hy) hx).mono le

theorem paid_add (hf : Roll l s p f) (hg : Roll l s r g)
    (a : Paid d s q f) (b : Paid d s q g) : Paid d s q (f+g) := by
  intro x hx
  rw [h.drain_add hf hg hx]
  exact (a hx).add (b hx)

theorem audit_vary (hf : Roll l s p f) (hk : Roll l s r k)
    (a : Paid d s q f) (le : q ≤ r+d.k-3*l.fee) :
    Paid d s q (f+vary d k) :=
  h.paid_add hf (hk.vary h) a (h.paid_vary hk le)

end Reach

namespace Accounts

variable (z' : Accounts d s q f g k)
include z'

omit [Tools] in
theorem crop (sub : t ⊆ s) : Accounts d t q f g k :=
  ⟨fun _ hx => z'.error _ (sub hx)⟩

omit [Tools] in
theorem mono (le : p ≤ q) : Accounts d s p f g k :=
  ⟨fun _ hx => (z'.error _ hx).mono le⟩

theorem trans {g' k' : Field4} (z₂ : Accounts d s q g g' k')
    (h : Reach d l s) (hk : Roll l s p k) (hk' : Roll l s r k') :
    Accounts d s q f g' (k+k') := by
  refine ⟨fun x hx => ?_⟩
  rw [h.vary_add hk hk' hx, Pi.add_apply, show f x + (_ + _) - _ =
    (f x + vary d k x - g x)+(g x + vary d k' x - g' x) by abel]
  exact (z'.error x hx).add (z₂.error x hx)

theorem paid (h : Reach d l s) {t : ℝ}
    (hf : Roll l s p f) (hg : Roll l s r g) (hk : Roll l s t k)
    (a : Paid d s (q-l.fee) f) (le : q-l.fee ≤ t+d.k-3*l.fee) :
    Paid d s (q-l.fee) g := by
  have r := hf.sum (hk.vary h)
  have e : Fringe (l.pad s) q _ := (r.dif hg).fr.reprice (fun _ hx => z'.error _ hx)
  intro x hx
  refine price_recover (h.audit_vary hf hk a le hx) (.sub_symm ?_)
  have j := (h.fr_drain e).price hx
  rwa [h.drain_sub r hg hx] at j

end Accounts

/-- A source prepared for outer passages. -/
structure Freight (d : Day) (e : K) (r p q : ℝ) (f : Field4) : Prop
    extends Suits d e r p f where
  hush : Hush (d.booth.Ice e) r f
  paid : Paid d (d.booth.Ice e) q f

omit [Tools] in
theorem Suits.mono (hf : Suits d e r p f) (le : q ≤ p) :
    Suits d e r q f := (hf.roll.mono le).suits hf.loops

omit [Tools] in
theorem Suits.add (hf : Suits d e r p f) (hg : Suits d e r p g) :
    Suits d e r p (f+g) :=
  (hf.roll.add hg.roll).suits (hf.loops.plus hg.loops)

omit [Tools] in
theorem Suits.restrict {e' : K} (hf : Suits d e r p f)
    (sub : d.booth.Ice e' ⊆ d.booth.Ice e) (le : r ≤ ℓ) :
    Suits d e' ℓ p f :=
  (hf.roll.restrict (wall_le le sub)).suits (hf.loops.crop sub)

omit [Tools] in
theorem Freight.restrict {e' : K} (hf : Freight d e r p q f)
    (sub : d.booth.Ice e' ⊆ d.booth.Ice e) (le : r ≤ ℓ) :
    Freight d e' ℓ p q f :=
  ⟨hf.toSuits.restrict sub le,
    fun _ hx => hf.hush ⟨sub hx.1, High.mono hx.2 le⟩,
    hf.paid.crop sub⟩

omit [Tools] in
theorem Flap.accounts (w : Flap l s t u a) (hg : Fringe (l.pad t) p (g + vary d f)) :
    Accounts d s p g (ship d a g f) (mask a f) := by
  refine ⟨fun x hx => ?_⟩
  rw [ship, Pi.sub_apply, Pi.add_apply, sub_sub_cancel]
  exact (w.fr hg).price hx

/-! ## Reduction to the outer problem -/

namespace Weather

variable (h : Weather d e r)
include h

omit h [Tools] in
theorem half_in : (1/2:K) ∈ Icc 0 8 := ⟨by karith, by karith⟩

variable (silent : EqOn f 0 (d.booth.Ice e ∩ Foam (1/2)))
include silent

theorem paid_from_sea (sea : Paid d (d.booth.Sea e) q f) :
    Paid d (d.booth.Ice e) q f := by
  intro x hx
  rcases le_total (1/8 * wallUnit) (z x) with hi|hi
  · exact sea (mem_sea hx hi)
  · have m : x ∈ Foam (1/2) := mem_foam (hi.trans
      (mul_le_mul_of_nonneg_right (by karith) (mon_pos _).le))
    rw [local_halt (fun _ => locally_drain d) (h.foam half_in).toBrim silent ⟨hx, m⟩]
    exact .zero

omit h [Tools] in
theorem half_rain (hf : Suits d e r p f) :
    Rain (d.booth.Ice e) 4 (p-8*wallFee) f := by
  intro x hx b hb
  by_cases hz : Price (2*wallFee) (z x)
  · rw [silent ⟨hx, tiny_foam half_in.1 hz⟩]
    exact .zero
  exact (hf.roll.fr.price hx).mono
    (by push_cast; rlinear [hb.price.le (Low.of_not hz)])

variable (w : Width ℓ) (lt : r < ℓ)

omit silent h [Tools] in
theorem foam_pocket_sub (w' : Width ℓ) (hi : i ≤ 8) :
    d.booth.Ice e ∩ Foam i ⊆ d.booth.Ice e ∩ pocket ℓ :=
  fun _ hx => ⟨hx.1, High.price (show High ℓ _ from pocket_slot w'.lt (SlabFG.foam_pocket hi hx))⟩

include w lt

theorem prepare (hf : Suits d e r p f) (sea : Paid d (d.booth.Sea e) q f)
    (hi : q ≤ p + d.k - 1) :
    ∃ g k, Freight d e ℓ (p-1) (q-1) g ∧
      Suits d e ℓ (p-1) k ∧
      EqOn k 0 (d.booth.Ice e ∩ Foam (1/2)) ∧
      Accounts d (d.booth.Ice e) (q-1) f g k := by
  have a := h.paid_from_sea silent sea
  have b := h.bay w lt
  have c := h.flap w
  have base := hf.roll.crop c.sub
  obtain ⟨v, hv⟩ := b.force base
    (fun x hx => half_rain silent hf x (c.sub hx))
  have vk := hv.roll b.toBrim
  have lv := (b.loops_forced (fun _ _ _ hx => hx) hv (hf.loops.crop c.sub)).coated 3
  have sub := foam_pocket_sub (d := d) (e := e) w half_in.2
  have state := (hv.crop sub).silent (h.foam half_in) silent
  have zero : EqOn (f + vary d (coat 3 v)) 0 (d.booth.Ice e ∩ Foam (1/2)) :=
    fun _ hx => by
      rw [Pi.add_apply, silent hx,
        local_halt (fun _ => locally_vary d) (h.foam half_in).toBrim state hx, Pi.zero_apply,
        add_zero]
  have le : q ≤ p - 8 * wallFee + d.k - 3 * (wall r).fee := by
    rlinear (expand := [Width, wallFee]) [hi, h.fee, h.width]
  have paid := b.audit_vary base vk (a.crop c.sub) le
  have acc := c.accounts (b.propagate (base.sum (vk.vary b.toReach)).fr
    (hv.residual b.toReach base) (c := 2*wallFee) (by rlinear (expand := [wallFee]))
    (fun _ hx hz => by rw [zero ⟨hx.1, tiny_foam half_in.1 hz⟩]; exact .zero)
    (fun _ hx => paid hx))
  have sg := (c.shipped h.reach hf.roll vk).suits (c.loops_ship h.reach vk loops_dusk hf.loops lv)
  have sk := (c.roll vk).suits (c.loops loops_dusk lv)
  have loss : q-4*(2*wallFee)-(wall r).fee ≤ q := by
    rlinear (expand := [Width, wallFee]) [h.fee, h.width]
  have pg := acc.paid h.reach hf.roll sg.roll sk.roll (a.mono loss) (loss.trans le)
  refine ⟨_, _, ⟨(sg.restrict Subset.rfl lt.le).mono ?_, c.ship_on d f vk, pg.mono ?_⟩,
    (sk.restrict Subset.rfl lt.le).mono ?_,
    (fun _ hx => by rw [mask, state hx, Pi.zero_apply, smul_zero]),
    acc.mono ?_⟩
  all_goals rlinear (expand := [Width, wallFee]) [h.width, h.fee]

end Weather

/-! ## Propagation from the Markable stencil -/

variable {μ : KV 4 → Potential K}

theorem Prints.congr (hf : Prints d μ f) (h : Brim l s)
    (allWall : ∀ x, z x = 0 → x ∈ s) (eq : EqOn f g s) :
    Prints d μ g :=
  fun x hz n hn => (iterZ_congr
    ((h.evs (allWall x hz)).mono (fun _ hy => (eq hy).symm)) _ _).trans (hf x hz n hn)

omit [Tools] in
theorem wall_slot (ℓ : ℝ) (hz : z x = 0) : x ∈ slot ℓ := by
  change High _ _
  rw [hz]
  exact .zero

theorem Weather.from_markable (h : Weather d e r) (w : Width ℓ) (lt : r < ℓ)
    (hf : Sails d (wall r) (d.booth.Ice e ∩ pocket ℓ) p f)
    (pf : Prints d μ (coat 3 f)) (mk : Markable d μ q) (le : q ≤ p + d.k - 1) :
    Fringe ((wall r).pad (d.booth.Ice e ∩ pocket ℓ)) (q-1) (vary d (coat 3 f)) := by
  have b := h.bay w lt
  have top : Weather d e (3 * σG) := ⟨h.toSheet, h.ap, by rlinear (expand := [Width])⟩
  have i : (1/4:K) ∈ Icc 0 8 := ⟨by karith, by karith⟩
  have u := top.foam i
  have sub : d.booth.Ice e ∩ Foam (1/4) ⊆ Yard ∩ Foam (1/4) :=
    fun _ hx => ⟨ice_foam_yard ⟨hx.1, foam_mono i.2 hx.2⟩, hx.2⟩
  have fs := hf.restrict (wall_le h.width.2 (foam_pocket_sub w i.2))
  obtain ⟨v, _, print, hv, good⟩ := mk
  rw [pad_wall] at hv
  have k : Roll (wall (3 * σG)) (d.booth.Ice e ∩ Foam (1/4)) _ v :=
    ⟨hv.restrict (Lace.pad_set sub), fun _ hx => (good _ (sub hx)).1⟩
  have seed := u.compatible (fs.roll u.toBrim) k pf print fs.eqn
    ((k.vary u.toReach).fr.reprice (fun _ hx => (good _ (sub hx)).2))
  rw [wall_c, top.fee] at seed
  have vk := hf.roll b.toBrim
  have pa := b.paid_vary vk
    (show q - 4*wallFee - 2*(3*σG) ≤ _ by
      rlinear (expand := [wallFee, Width]) [le, h.width, h.fee])
  exact (b.propagate (vk.vary b.toReach).fr (hf.residual b.toReach)
    (c := 2*wallFee) (by rlinear (expand := [wallFee]))
    (fun _ hx hz => seed.price ⟨hx.1, tiny_foam i.1 hz⟩) (fun _ hx => pa hx)).mono
    (by rlinear (expand := [wallFee]))

end

/-!
# Recover regular solutions

A passage solution solves with the right precision, through all
positive depths, but not with the needed regularity. Here we improve it
*modulo gauge*, with a cubic trace on the wall. We work on the whole
unfolded set of slabs; importantly, the argument in the collar works
on any early sub-slab in isolation, preserving early-vanishing
cubic data for the next step.

* truncate at extremely small depth;
* radialize at the wall and match a regular sail to it at an outer
  anchor in the collar (two-end estimate);
* erase the collar and invoke outer regularization.
-/

open ZoomCalc AxK
open Set
open scoped Matrix FastOrder FastAdd

variable [Zoom]

open scoped Tools

variable {l l' : Lace} {s t : Set (KV 4)} {d : Day} {x : KV 4} {e : K}
  {p q r ℓ u : ℝ} {f g k : Field4}

/-! ## Domains of regular solutions -/

abbrev iso (r : ℝ) := Lace.cord r r

def itinerary (d : Day) (e : K) (r : ℝ) : Set (KV 4) :=
  glacier d e r ∩ {x | x 0 ∈ plate d (-99) 99}

def early (d : Day) := {x : KV 4 | x 0 ∈ plate d (-99) (-95)}

theorem Sheet.high_ice (h : Sheet d) (he : e ∈ Icc d.ret 1)
    (hz : High 0 (z x)) (nn : 0 ≤ z x) : x ∈ d.booth.Ice e :=
  (ice_haze h.good.ticks h.good.frugal (h.e_safe he)).mpr
    ⟨Haze.trans (.inl ((laneLow_mem h.good.ticks (h.e_safe he)).2.trans
      ((show (1/2:K) ≤ 1 by karith).trans piHalf_mem.1))) (.inr hz),
    .inl ((neg_nonpos.mpr (mul_nonneg (by karith) (mon_pos _).le)).trans nn)⟩

theorem set_time (x : KV 4) (c : K) : setZ c x 0 = x 0 := by
  change x 0 + _ * 0 = _
  rw [mul_zero, add_zero]

def Mosaic (I : Set K) := ∀ ⦃a⦄, a ∈ I → disc 0 a ⊆ I

theorem plate_mosaic (d : Day) (a b : K) : Mosaic (plate d a b) :=
  fun _ => disc_plate

variable {I : Set K}

theorem Brim.time (h : Brim l s) (m : Mosaic I) :
    Brim l (s ∩ {x | x 0 ∈ I}) where
  fit := h.fit
  cl _ _ hx n := ⟨h.cl hx.1 n, m hx.2 ((n.high.mono h.fit.r0).apply 0)⟩
  exact _ hx := h.exact hx.1

theorem Zone.time (h : Zone l s) (m : Mosaic I) :
    Zone l (s ∩ {x | x 0 ∈ I}) where
  toBrim := h.toBrim.time m
  contract _ _ hx hb := ⟨h.contract hx.1 hb, by change setZ _ _ _ ∈ I; rw [set_time]; exact hx.2⟩

theorem Anchor.time {c : K} (a : Anchor s c) (I : Set K) :
    Anchor (s ∩ {x | x 0 ∈ I}) c where
  price := a.price
  lt := a.lt
  set _ hx := ⟨a.set hx.1, by change setZ _ _ _ ∈ I; rw [set_time]; exact hx.2⟩

theorem Bay.time (h : Bay d l s ℓ) (m : Mosaic I) :
    Bay d l (s ∩ {x | x 0 ∈ I}) ℓ :=
  h.crop (h.toZone.time m) inter_subset_left

theorem plus_mono (le : r ≤ u) : plus u ⊆ plus r :=
  fun _ hx => Or.imp_right (fun g => High.mono g le) hx

theorem tube_itinerary : tube d e (-99) 99 ⊆ itinerary d e r :=
  fun _ hx => ⟨.inl hx.1, hx.2⟩

variable [Tools]

namespace Weather
variable (h : Weather d e u)
include h

theorem half : itinerary d e u ⊆ plus u :=
  fun _ hx => hx.1.elim (fun i => h.pos h.width i) Or.inr

omit [Tools] in
theorem surface_mem (hx : x ∈ itinerary d e u) (pos : 0 < z x) : x ∈ surface d e :=
  ⟨⟨hx.1.elim id (fun k => h.high_ice h.ap (High.mono k h.width.ok.1) pos.le), hx.2⟩, pos⟩

theorem itinerary_fit (fit : l.Fit) (uc : u ≤ l.c) : Zone l (itinerary d e u) :=
  (h.zone_glacier h.ap fit ⟨h.width.ok.1, uc⟩).time (plate_mosaic ..)

theorem itinerary_zone : Zone (iso u) (itinerary d e u) :=
  h.itinerary_fit (cord_fit ⟨h.width.ok.1, le_rfl⟩) le_rfl

theorem itinerary_reach : Reach d (iso u) (itinerary d e u) where
  toSheet := h.toSheet
  toBrim := h.itinerary_zone.toBrim
  sub := inter_subset_left.trans (h.glacier_le h.ap h.width.1)
  rate := h.width.1

theorem itinerary_anchor (hp : 0 < ℓ) :
    Anchor (itinerary d e u ∩ pocket ℓ) (mon ℓ) := by
  have hh := (Price.mon ℓ).high hp
  have k : mon ℓ < K.pi/2 := lt_of_le_of_lt (le_abs_self _) ((hh.abs_lt
    (show Low 0 (K.pi/2) by zprice [])).trans_eq (abs_of_pos (half_pos K.pi_pos)))
  refine ⟨hh.price, k, fun x hx => ?_⟩
  have zz := z_setZ (h.itinerary_zone.pos hx.1) k
  exact ⟨⟨.inl (h.high_ice h.ap (zz.symm ▸ hh) (zz.symm ▸ (mon_pos _).le)),
    by change setZ _ _ _ ∈ plate d _ _; rw [set_time]; exact hx.1.2⟩,
    by change Price _ (z _); rw [zz]; exact .mon _⟩

end Weather

theorem Lace.from_disc (lr : l.r ≤ r) (lc : l.c ≤ r) (sub : s ⊆ t) :
    (Mesh.disc r s).pad ≤ l.pad t :=
  fun _ p => ⟨⟨p.plot.1, fun _ ht => Lace.disc_near (p.plot.2 ht) lr lc⟩,
    fun _ ht => sub (p.maps ht)⟩

theorem iso_lace (lr : l.r ≤ r) (lc : l.c ≤ r) (sub : s ⊆ t) :
    (iso r).pad s ≤ l.pad t :=
  (Lace.pad_le_disc le_rfl Subset.rfl).trans (Lace.from_disc lr lc sub)

/-- Improved solution, and sail in the very innermost part.
No early condition on the solution itself. -/
structure Volume (d : Day) (e : K) (r p q : ℝ) (g k v : Field4) : Prop where
  roll : Roll (iso r) (itinerary d e r) p k
  ok : Fringe ((iso r).pad (itinerary d e r)) q (g + vary d k)
  sails : Sails d (iso r) (itinerary d e r ∩ slot r) p v
  inner : EqOn k (coat 3 v) (itinerary d e r ∩ slot r)
  quiet : EqOn v 0 ((itinerary d e r ∩ slot r) ∩ early d)

structure Voyage (d : Day) (e : K) (r ℓ u : ℝ) : Prop extends Weather d e u where
  base : σG ≤ r
  inner : r < ℓ
  next : ℓ < u

def dust (d : Day) : ℝ := 100 * d.k

def rough (d : Day) (r u : ℝ) : Lace := ⟨r, u, dust d + r⟩

namespace Voyage

variable (h : Voyage d e r ℓ u)
include h

section
omit [Tools]

theorem ru : r < u := h.inner.trans h.next

theorem r0 : 0 ≤ r := by rlinear [h.base]

theorem u0 : 0 ≤ u := h.r0.trans h.ru.le

theorem deep : u ≤ dust d := by rlinear (expand := [Width, dust]) [h.width, h.high]

theorem cap : dust d ≤ (rough d r u).c := le_add_of_nonneg_right h.r0

theorem fee : (rough d r u).fee = u := max_eq_right h.ru.le

theorem polished_fit : (rough d r u).polish.Fit := ⟨h.r0, h.u0, h.ru.le, le_rfl⟩

end

theorem loft : SailLoft d (rough d r u) (itinerary d e u) ℓ where
  toSheet := h.toSheet
  toZone := h.itinerary_fit h.polished_fit le_rfl
  rl := h.inner.le
  gap := h.next
  uc := h.deep.trans h.cap
  half := h.half.trans (plus_mono h.next.le)
  rate := h.base
  sub := h.itinerary_reach.sub

end Voyage

/-! ## Truncating the draft -/

def sun (s : Set (KV 4)) (r : ℝ) := (s ∩ plus r) \ (s ∩ slot r)
def midday (s : Set (KV 4)) (r : ℝ) := (s ∩ plus r) \ (s ∩ pocket r)

omit [Tools] in
theorem sun_pos (hx : x ∈ sun s r) : 0 < z x ∧ Low r (z x) :=
  have n : Low r (z x) := fun hz => hx.2 ⟨hx.1.1, hz⟩
  ⟨Or.resolve_right hx.1.2 n, n⟩

theorem Brim.dawn (h : Brim l s) (le : r ≤ l.c) :
    Flap l s (sun s r) (midday s r) (dawn r) where
  inner := (h.daylit le).diff (h.pocket le)
  outer := (h.daylit le).diff (h.slot le)
  small _ hx := ⟨hx.1, fun k => hx.2 ⟨k.1, slot_pocket k.2⟩⟩
  sub _ hx := hx.1.1
  hem := ⟨(Fringe.const .one).sub (h.fr_dusk le), fun {x} hx n =>
    sub_eq_zero.mpr (by
      rcases le_or_gt (z x) 0 with nn|pos
      · exact (dusk_full nn r).symm
      · exact (dusk_one (Classical.byContradiction fun nz =>
          n ⟨⟨hx, .inl pos⟩, fun k => nz k.2⟩)).symm)⟩
  one x hx := by
    rw [SlabFG.dawn, dusk_zero hx.1.2 (fun p => hx.2 ⟨hx.1.1, p⟩), sub_zero]

variable {e₀ : K}

omit [Tools] in
theorem Paper.roll (pg : Paper d e₀ r p g) (rl : r ≤ l.r) (s : Set (KV 4)) :
    Roll l s p g :=
  ⟨pg.stored.fringe_disc.restrict (Lace.pad_le_disc rl (subset_univ s)),
    fun _ _ => pg.symm _⟩

omit [Tools] in
theorem Paper.at_slot (pg : Paper d e₀ r p g) (hx : x ∈ slot r) : g x = 0 :=
  pg.hole x (abs_lt.mp (High.abs_lt_mon hx)).2.le

namespace Voyage

variable (h : Voyage d e r ℓ u)
include h

local notation "S" => itinerary d e u
local notation "L" => rough d r u
local notation "b" => dust d

section
omit [Tools]

theorem sun_surface : sun S b ⊆ surface d e :=
  fun _ hx => h.surface_mem hx.1.1 (sun_pos hx).1

theorem raw_pad : (L).pad (sun S b) ≤ (raw r r 0 (surface d e)).pad := by
  intro a w
  refine ⟨⟨w.plot.1, fun t ht => ?_⟩, fun _ ht => h.sun_surface (w.maps ht)⟩
  have n : (L).Near _ _ := w.plot.2 ht
  have hz := (sun_pos w.zero).2
  obtain ⟨c, hc⟩ := exists_exact hz.ne_zero
  have z' := n.zed (a := c + r) (add_le_add_left (hc.price.le hz) r)
    (hc.price.mono (by change c + r - u ≤ c; rlinear [h.ru]))
  exact ⟨n.high, (z'.div hc.low).mono (by rlinear)⟩

end

theorem truncate (pg : Paper d e₀ r p g) (df : Draft d e r p g f) :
    ∃ k, Roll L S (p-d.tickCost) k ∧
      Rain S 1 (p-d.tickCost) k ∧ EqOn k 0 (S ∩ early d) ∧
      Fringe ((L).pad S) (p+0.56*d.k) (g + vary d k) := by
  let a := mask (dawn b) (fun x => (z x)⁻¹ • f x)
  have j := h.loft.reach
  have w := j.dawn h.cap
  have i : Roll L S _ a := w.roll
    ⟨df.fringe.restrict h.raw_pad, fun _ hx => (df.symm _ (h.sun_surface hx)).smul _⟩
  have k := i.coated j.toBrim 1
  have outside : EqOn (coat 1 a) 0 (S \ sun S b) :=
    fun x hx => by
      have ax : a x = 0 := w.off _ hx
      rw [coat, ax, smul_zero, Pi.zero_apply]
  refine ⟨_, k, rain_coat i.fr 1, fun x hx => ?_, ?_⟩
  · by_cases pos : x ∈ sun S b
    · simp only [coat, a, mask, df.early _ (h.sun_surface pos) hx.2, smul_zero, Pi.zero_apply]
    · exact outside ⟨hx.1, pos⟩
  refine ((pg.roll (show r ≤ (L).r from le_rfl) S).sum (k.vary j)).fr.reprice fun x hx => ?_
  rw [Pi.add_apply]
  by_cases tiny : x ∈ pocket b
  · have r₀ := j.crop (j.pocket h.cap) inter_subset_left
    have k₀ := i.crop (show S ∩ pocket b ⊆ S from inter_subset_left)
    rw [pg.at_slot (pocket_slot (h.ru.trans_le h.deep) tiny), zero_add]
    exact ((r₀.fr_vary (fr_coat' (r₀.fr_z.reprice (q := b) (fun _ y => y.2))
      k₀.fr 1)).price ⟨hx, tiny⟩).mono (by
        push_cast
        rlinear (expand := [Width, Day.tickCost, dust]) [h.high, h.width, h.fee])
  rcases lt_or_ge 0 (z x) with pos|nn
  · have m : x ∈ midday S b := ⟨⟨hx, .inl pos⟩, fun g => tiny g.2⟩
    have same : EqOn (coat 1 a) f (midday S b) := by
      intro y hy
      have ay : a y = _ := w.on _ hy
      rw [coat, ay, pow_one, smul_smul, mul_inv_cancel₀ (sun_pos (w.small hy)).1.ne', one_smul]
    have incl := w.small.trans w.sub
    rw [(j.crop w.inner incl).vary_eq (k.crop incl) same m]
    exact df.solved x (h.surface_mem hx pos)
  · rw [pg.hole _ (nn.trans (mon_pos r).le), zero_add,
      local_halt (fun _ => locally_vary d) (j.diff w.outer) outside
        ⟨hx, fun y => (sun_pos y).1.not_ge nn⟩]
    exact .zero

end Voyage

/-! ## Matching on a collar -/

/-- We can roughen the target pad in a pullback resetting the depth. -/
theorem Brim.reset {c : K} (h : Brim l s) (a : Anchor s c) (le : l'.r ≤ l.r) :
    (l.pad s).Map (l'.pad s) (setZ c) where
  lift := (h.map_set a).lift
  path m := by
    have k := (h.map_set a).path m
    exact ⟨⟨k.plot.1, fun _ ht => Lace.Near.same_z
      ((Lace.Near.high (k.plot.2 ht)).mono le)
      ((h.z_set (m.maps ht) a).trans (h.z_set m.zero a).symm)⟩, k.maps⟩

namespace Bay

variable (h : Bay d l s ℓ)
include h

theorem undisturbed {n : ℕ} {v : Arrow} (hn : 0 < n) (hv : Fringe (l.pad s) p v)
    (lev : Levelled s (f - gauge d (coat n v))) (e : EqOn f 0 s) :
    EqOn (f - gauge d (coat n v)) 0 s := by
  have i : EqOn v 0 s := h.grab_unique hn hv (q := 0) .zero (fun _ hx => by
    rw [grip lev hx]
    dsimp only
    rw [e hx, Pi.zero_apply, coat_nil, (locally_grab d).zero]
    rw [button, chin_zero, Matrix.mulVec_zero])
  have j : EqOn (coat n v) 0 s :=
    fun _ hx => by rw [coat, i hx, Pi.zero_apply, smul_zero]
  intro x hx
  rw [Pi.sub_apply, e hx, local_halt (fun _ => locally_gauge d) h.toBrim j hx,
    Pi.zero_apply, sub_zero]

theorem lift_anchor (a : Anchor s (mon ℓ))
    (le : l'.r ≤ l.r) (hf : Fringe (l'.pad s) p f) (lev : Levelled s f)
    (e : EqOn f 0 (s ∩ early d)) :
    ∃ v, Sails d l s (p-3*ℓ) v ∧ Trace s (mon ℓ) f (coat 3 v) ∧
      EqOn v 0 (s ∩ early d) := by
  let datum (x : KV 4) := (mon ℓ ^ 3)⁻¹ • f (setZ (mon ℓ) x)
  have hd : Fringe (l.pad s) (p-3*ℓ) datum :=
    ((Fringe.const (((ExactPrice.mon ℓ).pow 3).inv.price)).smul
      (hf.comp (h.reset a le))).mono (by push_cast; rlinear)
  have ld : Levelled s datum := by
    intro x hx
    exact ((h.inward_set hx a) ▸ (lev _ (a.set hx)).smul _)
  obtain ⟨v, v₁, tr⟩ := h.sail a hd ld
  have i (x) (hx : x ∈ s) (hz : z x = mon ℓ) :
      v x = (mon ℓ ^ 3)⁻¹ • f x := by
    rw [tr x hx hz]
    dsimp only [datum]
    rw [← hz, setZ_self]
  refine ⟨_, v₁, fun x hx hz => ?_, ?_⟩
  · rw [coat, hz, i x hx hz, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero _ (mon_pos _).ne'), one_smul]
  · exact (v₁.restrict (Lace.pad_set inter_subset_left)).unique
      (h.time (plate_mosaic ..)) (a.time _) (q := 0) .zero
      (fun _ hx hz => by rw [i _ hx.1 hz, e hx, Pi.zero_apply, smul_zero])

theorem compare_sail (a : Anchor s (mon ℓ)) {v : Field4}
    (hf : Fringe (l.pad s) p f) (lev : Levelled s f) (start : Trace s 0 f 0)
    (hv : Sails d l s r v) (tr : Trace s (mon ℓ) f (coat 3 v))
    (ok : Fringe (l.pad s) q (vary d f)) :
    Roll l (s ∩ plus l.c) q (f-coat 3 v) ∧ Sunny s (q-2*l.fee) (vary d (coat 3 v)) := by
  have i := lev.roll hf
  have j := hv.roll h.toBrim
  have dif := i.dif j
  have cmp : Sunny s q (f-coat 3 v) := by
    refine h.two_ends dif.fr (lev.sub (hv.lev.coated _)) (fun x hx hz => ?_)
      a (mon_pos _) (ExactPrice.mon _) (fun x hx hz => ?_) (fun x hx _ => ?_)
    · simp only [Pi.sub_apply, start x hx hz, coat, hz, zero_pow (by decide : 3 ≠ 0),
        zero_smul, Pi.zero_apply, sub_zero]
      exact .zero
    · rw [Pi.sub_apply, tr x hx hz, sub_self]
      exact .zero
    · rw [(locally_test d).sub (i.hol h.toBrim hx) (j.hol h.toBrim hx),
        hv.eqn hx, Pi.zero_apply, sub_zero]
      exact (h.fr_readout ok).price hx
  have win := h.extend_plus dif.fr cmp
  refine ⟨⟨win, fun _ hx => dif.sym hx.1⟩, fun _ hx pos => ?_⟩
  have e := ((h.daylit le_rfl).fr_vary win).price ⟨hx, .inl pos⟩
  rw [h.vary_sub i j hx] at e
  exact price_recover ((ok.price hx).mono (by rlinear [h.fit.fee])) e.sub_symm

theorem mend (a : Anchor s (mon ℓ)) (b : Bay d l.polish s ℓ) (half : s ⊆ plus l.u)
    (hf : Roll l s p f) (rf : Rain s 1 p f) (e : EqOn f 0 (s ∩ early d))
    (ok : Fringe (l.pad s) q (vary d f)) :
    ∃ v w, Sails d l.polish s (p-l.fee-3*ℓ) v ∧ EqOn v 0 (s ∩ early d) ∧
      Fringe (l.polish.pad s) (q-2*l.fee) (vary d (coat 3 v)) ∧
      Fringe (l.pad s) p w ∧
      Roll l (s ∩ plus l.c) q (f - gauge d w - coat 3 v) := by
  obtain ⟨w, hw, lev⟩ := h.radialize (by decide : 0 < 1) hf rf
  have i := fr_coat h.toBrim hw 1
  have cost := sub_le_self p h.fit.fee
  have j := (hf.mono cost).sub (h.roll_gauge i)
  have rain := (rf.mono cost).sub (h.rain_gauge hw 1)
  obtain ⟨v, hv, tr, quiet⟩ := b.lift_anchor (l' := l) a le_rfl j.fr lev
    ((h.time (plate_mosaic ..)).undisturbed (by decide : 0 < 1)
      (hw.restrict (Lace.pad_set inter_subset_left)) (fun _ hx => lev _ hx.1) e)
  obtain ⟨cmp, sunny⟩ := h.compare_sail a j.fr lev
    (fun _ hx hz => rain.zero h.toBrim j.fr hx hz)
    (hv.restrict (Lace.pad_le le_rfl le_rfl h.fit.uc Subset.rfl)) tr
    (ok.congr (h.invariant hf i).symm)
  exact ⟨_, _, hv, quiet, (b.extend_plus ((hv.roll b.toBrim).vary b.toReach).fr sunny).restrict
    (Lace.pad_set (subset_inter Subset.rfl half)), i, cmp⟩

end Bay

/-! ## Erase the collar and polish -/

omit [Zoom] [Tools] in
theorem price_eq {B : Type} [Prices B] {a b : B} (h : Price p a) (e : a = b) :
    Price p b := e ▸ h

theorem Flap.cross {U : Set (KV 4)} {a : Dye} {w : Arrow} {m n : ℝ} (c : Flap l s t U a)
    (h : Reach d l s) (near : t ⊆ pocket σG) (cover : s ⊆ plus l.c ∪ U)
    (hf : Roll l s p f) (hw : Fringe (l.pad t) m w)
    (hk : Roll l t n k) (hg : Roll l s r g)
    (acc : Accounts d s (q-2*l.fee) g (ship d a g k) (mask a k))
    (ok : Fringe (l.pad s) q (g + vary d f))
    (cmp : Roll l (t ∩ plus l.c) q (f-gauge d w-k)) :
    Fringe (l.pad s) (q-2*l.fee) (ship d a g k + vary d (erase d a f w)) := by
  have i := c.erased h hf hw
  have j := c.shipped h hg hk
  have m₁ := c.roll hk
  refine (j.sum (i.vary h)).fr.reprice fun x hx => ?_
  rw [Pi.add_apply]
  rcases cover hx with pos|u
  · have v := ((c.daylit le_rfl).erase_price
      (h.crop (h.daylit le_rfl) inter_subset_left) (inter_subset_left.trans near)
      (hw.restrict (Lace.pad_set inter_subset_left)) cmp).price ⟨hx, pos⟩
    rw [h.vary_sub (i.sum m₁) hf hx, Pi.sub_apply, h.vary_add i m₁ hx, Pi.add_apply] at v
    have p₁ := (ok.price hx).mono (show q-2*l.fee ≤ q by rlinear [h.fit.fee])
    rw [Pi.add_apply] at p₁
    exact price_eq ((p₁.add v).sub (acc.error _ hx)) (by abel)
  · rw [c.ship_on d g hk u]
    rw [Pi.zero_apply, zero_add,
      local_halt (fun _ => locally_vary d) c.inner (c.erase_on d f hw) u]
    exact .zero

theorem Accounts.solve {g' k' : Field4} {n : ℝ} (acc : Accounts d s q g g' k)
    (h : Reach d l s) (hk : Roll l s p k) (hk' : Roll l s n k')
    (hg : Roll l s r g) (ok : Fringe (l.pad s) q (g' + vary d k')) :
    Fringe (l.pad s) q (g + vary d (k+k')) := by
  refine (hg.sum ((hk.sum hk').vary h)).fr.reprice fun x hx => ?_
  rw [Pi.add_apply, h.vary_add hk hk' hx, Pi.add_apply]
  exact price_eq ((acc.error x hx).add (ok.price hx)) (by rw [Pi.add_apply]; abel)

omit [Tools] in
theorem Sails.mono (v : Sails d l s p f) (le : q ≤ p) :
    Sails d l s q f := ⟨v.fr.mono le, v.lev, v.eqn⟩

theorem SailLoft.restore (h : SailLoft d l s ℓ)
    (gap : l.r < ℓ) (pos : s ⊆ plus l.u) (anchor : Anchor (s ∩ pocket ℓ) (mon ℓ))
    (hg : Roll l.polish s r g) (hole : EqOn g 0 (s ∩ pocket ℓ))
    (hf : Roll l s p f) (rf : Rain s 1 p f) (quiet : EqOn f 0 (s ∩ early d))
    (ok : Fringe (l.pad s) q (g + vary d f))
    (lo : p + 4*l.u ≤ q) (hi : q ≤ p + d.k - l.u) :
    ∃ k v, Roll l.polish s (p-4*l.u) k ∧
      Fringe (l.polish.pad s) (q-6*l.u) (g + vary d k) ∧
      Sails d l.polish (s ∩ pocket ℓ) (p-4*l.u) v ∧
      EqOn k (coat 3 v) (s ∩ slot ℓ) ∧ EqOn v 0 ((s ∩ pocket ℓ) ∩ early d) := by
  have r₁ := h.reach
  have c := r₁.flap h.lc h.half
  have e := h.flap h.gap.le h.half
  have b := r₁.bay h.rough gap h.lc
  have b' := h.bay h.toZone gap h.gap.le
  obtain ⟨v, w, hv, qu, inn, hw, cmp⟩ := b.mend anchor b' (e.sub.trans pos)
    (hf.crop c.sub) (fun _ hx => rf _ hx.1) (fun _ hx => quiet ⟨hx.1.1, hx.2⟩)
    ((ok.restrict (Lace.pad_set c.sub)).congr
      (fun _ hx => by rw [Pi.add_apply, hole hx, Pi.zero_apply, zero_add]))
  have acc := e.accounts (g := g) (f := coat 3 v)
    (inn.congr (fun _ hx => by rw [Pi.add_apply, hole hx, Pi.zero_apply, zero_add]))
  have sc := hv.roll b'.toBrim
  have near : s ∩ pocket ℓ ⊆ pocket σG := fun _ hx =>
    (b.priceZ hx).mono (b.rate.trans gap.le)
  have cover : s ⊆ plus l.c ∪ (s ∩ slot ℓ) :=
    fun _ hx => (h.half hx).elim (fun z' => .inl (.inl z')) (fun z' => .inr ⟨hx, z'⟩)
  have out := c.cross r₁ near cover hf hw
    (sc.restrict (Lace.pad_le le_rfl le_rfl h.uc Subset.rfl)) (hg.restrict h.pads)
    acc ok cmp
  have u0 : 0 ≤ l.u := h.fit.u0
  obtain ⟨k, hk, z', yes⟩ := h.regain (c.erased r₁ hf hw) (c.erase_on d f hw)
    (e.shipped h.toReach hg sc).fr (e.ship_on d g sc) out
    (by rlinear [lo, h.fee, u0]) (by rlinear [hi, h.fee, u0])
  have m := e.roll sc
  have good := (acc.mono (sub_le_self _ (show 0 ≤ 4*l.u by rlinear [u0]))).solve h.toReach m hk hg yes
  refine ⟨_, _, (m.sum hk).mono ?_, good.mono ?_, hv.mono ?_,
    fun _ hx => by rw [Pi.add_apply, z' hx, Pi.zero_apply, add_zero, e.on _ hx], qu⟩
  all_goals rlinear [h.fee, h.gap, u0]

theorem Weather.recover (w : Weather d e u) (base : σG ≤ r) (lt : r < u)
    (pg : Paper d e₀ r (p-d.tickCost) g) (df : Draft d e r (p-d.tickCost) g f) :
    ∃ k v, Volume d e u (p-3*d.tickCost) (p+0.55*d.k) g k v := by
  obtain ⟨ℓ, i, n⟩ := exists_between lt
  have h : Voyage d e r ℓ u := ⟨w, base, i, n⟩
  obtain ⟨f₀, hf, rf, quiet, ok⟩ := h.truncate pg df
  have uu : (rough d r u).u = u := rfl
  obtain ⟨k, v, hk, sol, hv, inr, early₀⟩ := h.loft.restore i w.half
    (w.itinerary_anchor (h.r0.trans_lt i)) (pg.roll le_rfl _)
    (fun _ hx => pg.at_slot (pocket_slot i hx.2)) hf rf quiet ok
    (by rlinear (expand := [Width, Day.tickCost]) [w.width, w.high, uu])
    (by rlinear (expand := [Width, Day.tickCost]) [w.width, w.high, uu])
  have pads {s t} (sub : s ⊆ t) : (iso u).pad s ≤ (rough d r u).polish.pad t :=
    iso_lace lt.le le_rfl sub
  have s₁ : itinerary d e u ∩ slot u ⊆ itinerary d e u ∩ slot ℓ :=
    fun _ hx => ⟨hx.1, High.mono hx.2 n.le⟩
  have s₂ := s₁.trans (inter_subset_inter_right _ slot_pocket)
  refine ⟨_, _, (hk.restrict (pads Subset.rfl)).mono ?_, (sol.restrict (pads Subset.rfl)).mono ?_,
    (hv.restrict (pads s₂)).mono ?_, inr.mono s₁,
    fun _ hx => early₀ ⟨s₂ hx.1, hx.2⟩⟩
  all_goals rlinear (expand := [Width, Day.tickCost]) [w.width, w.high, uu]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFG
