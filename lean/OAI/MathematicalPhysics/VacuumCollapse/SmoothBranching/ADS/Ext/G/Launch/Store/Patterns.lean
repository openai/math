module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store.Impacts

/-!
# Pasting the wall fields

Reflecting proof (ADS G end). Yang–Mills amplitudes across the lot.
For each label we paste the capsules at possible impact, and have
silence off-impact. We check regularity and the collapsed wall
traces.

* `Bolt`: storing a family of fields in a collar.
* `Backing`, `paste`: extend paint from the capsule to each possible
  impact. Joint lifting uses overlapping tests with a separating
  radius.
* `coat`, `soft`, `cross`: the Yang–Mills amplitudes for each label.
* `impact_leg`, `impact_mixed`, `impact_soft`: replay at impact.
* `collapse_leg`, `collapse_soft`: exact Cauchy compatibility per label.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Wave Wave.Pr Screen Drums
open scoped Matrix

variable [Request] [Design] [Block]

/-!
## Bolts of collar fields

Join, split, and store collar fields.
-/

section

variable [Aria]

variable {A B I J : Type} [Prices A] [Arcs A] [Reps A B] [Reps I J]
  {w p q : ℝ} {D : Set I} {f g : I → KV 4 → A} {x : KV 4}

/-- Fields stored on the wall collar. -/
structure Bolt (D : Set I) (w p : ℝ) (f : I → KV 4 → A) : Prop where
  price {i x} : i ∈ D → x ∈ story → Price p (f i x)
  hol {i x} : i ∈ D → x ∈ story → Hol (f i) (disc w x)
  deck {i x n} : i ∈ D → x ∈ story → IntK n →
    f i (shiftT (n*ticks.period) x) = f i x
  lift : LiftsOn (Function.uncurry f) (D ×ˢ story)

theorem Bolt.slice (h : Bolt D w p f) (a : x ∈ story) :
    LiftsOn (fun i => f i x) D :=
  h.lift.comp (f:=fun i => (i, x)) (LiftsOn.id.pair (.const _)) (fun _ b => ⟨b, a⟩)

theorem Bolt.mono (h : Bolt D w p f) (le : q ≤ p) : Bolt D w q f :=
  { h with price := fun a b => (h.price a b).mono le }

theorem Bolt.narrow (h : Bolt D w p f) (le : w ≤ q) : Bolt D q p f :=
  { h with hol := fun a b => (h.hol a b).mono (disc_anti le) }

theorem Bolt.scalar {k : I → A} (h : LiftsOn k D) (a : ∀ i ∈ D, Price p (k i)) :
    Bolt D w p (fun i _ => k i) :=
  ⟨fun b _ => a _ b, fun _ _ => .const _, fun _ _ _ => rfl,
    h.comp LiftsOn.id.fst (fun _ e => e.1)⟩

theorem Bolt.pi {u : I → KV 4 → Bool → A} (h : ∀ j, Bolt D w p (fun i x => u i x j)) :
    Bolt D w p u :=
  ⟨fun e a j => (h j).price e a, fun e a => hol_pi_iff.mpr (fun j => (h j).hol e a),
    fun e a n => funext fun j => (h j).deck e a n, .pi (fun j => (h j).lift)⟩

variable {Z Z' : Type} [Prices Z] [Arcs Z] [Reps Z Z']

theorem Bolt.pair {k : I → KV 4 → Z} (h : Bolt D w p f) (b : Bolt D w p k) :
    Bolt D w p (fun i x => (f i x, k i x)) :=
  ⟨fun e a => ⟨h.price e a, b.price e a⟩, fun e a => (h.hol e a).pair (b.hol e a),
    fun e a n => congrArg₂ _ (h.deck e a n) (b.deck e a n), h.lift.pair b.lift⟩

section

variable [AddCommGroup A] [Module K A] [Cart A] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
  [AddCommGroup Z] [Module K Z] [Cart Z] [AddCommGroup Z'] [Module ℝ Z'] [RepsCart Z Z']

theorem Bolt.linear (h : Bolt D w p f) (L : A →ₗ[K] Z) (a : ∀ y, Price p y → Price p (L y)) :
    Bolt D w p (fun i x => L (f i x)) :=
  ⟨fun b e => a _ (h.price b e), fun b e => (h.hol b e).linear L,
    fun b e n => congrArg _ (h.deck b e n), h.lift.linear L⟩

variable [Tint Z A] [Tint.Priced Z A] [Tint.Plus Z A] [Tint.Via K Z A]

theorem Bolt.axis {k : I → KV 4 → Z} (h : Bolt D w p k) (b) :
    Bolt D w p (fun i x => Store.axis b (k i x)) :=
  h.linear _ (fun _ e => axis_price e b)

theorem Bolt.pack (h : Bolt D w p f) (k : Bolt D w p g) :
    Bolt D w p (fun i x => (Tint.pack (f i x) (g i x) : Z)) := by
  refine (h.pair k).linear (Tint.axes K Z).symm.toLinearMap fun y e => ?_
  change Price _ (Tint.pack y.1 y.2 : Z)
  rw [Tint.price_iff (A:=A), Tint.re_pack, Tint.im_pack]; exact ⟨e.1, e.2⟩

end

section

variable [AddCommGroup A] [Module K A] [Cart A]

theorem Bolt.smul [Ring Z] [Module K Z] [Cart Z] [Module Z A]
    [IsScalarTower K Z A] [SMulCommClass K Z A] [SMul Z' B] [PriceSMul Z A]
    [RepsSMul Z Z' A B]
    {k : I → KV 4 → Z}
    (h : Bolt D w p k) (b : Bolt D w q f) :
    Bolt D w (p+q) (fun i x => k i x • f i x) :=
  ⟨fun e a => (h.price e a).smul (b.price e a), fun e a => (h.hol e a).smul' (b.hol e a),
    fun e a n => congrArg₂ _ (h.deck e a n) (b.deck e a n), h.lift.smul b.lift⟩

end

theorem Bolt.token [FrameTheory] [ArcTheory] (h : Bolt D w p f) (b : R ≤ w)
    {i} (hi : i ∈ D) (a : x ∈ story) : Metro.Token w p (f i) x :=
  ⟨h.hol hi a, fun _ c => h.price hi (story_disc a (disc_anti b c))⟩

theorem Bolt.choir [AddCommGroup A] [Module K A] [Cart A] [FrameTheory] [ArcTheory]
    {μ : MeasureZ I} (h : Bolt μ.set w p f) (b : R ≤ w) (a : x ∈ story) :
    Choir μ (disc w x) f (fun y => ∫ᶻ i, f i y ∂μ) :=
  ⟨fun c => ⟨h.slice (story_disc a (disc_anti b c)), rfl⟩, fun _ e => h.hol e a, .disc ..⟩

/-- A single field on the story. -/
structure Row (p : ℝ) (u : KV 4 → A) : Prop where
  price {x : KV 4} : x ∈ story → Price p (u x)
  hol {x : KV 4} : x ∈ story → Hol u (disc R x)
  deck {x : KV 4} {n} : x ∈ story → IntK n → u (shiftT (n*ticks.period) x) = u x
  lift : LiftsOn u story

variable {u v : KV 4 → A}

theorem Row.mono (h : Row p u) (b : q ≤ p) : Row q u :=
  { h with price := fun a => (h.price a).mono b }

theorem Row.token [FrameTheory] [ArcTheory] (h : Row p u) (a : x ∈ story) :
    Metro.Token R p u x :=
  ⟨h.hol a, fun _ c => h.price (story_disc a c)⟩

section
variable [AxK.Theory] [Aurora] [Aria.Sound]

theorem Piece.row (h : Piece p u) : Row p u :=
  ⟨fun a => h.price (story_floor a), fun a => h.hol (story_floor a),
    fun a n => h.deck (story_floor a) _ n, h.lift.mono story_floor⟩

theorem Pack.bolt (h : Pack D p f) : Bolt D R p f :=
  ⟨fun a => (h.each a).row.price, fun a => (h.each a).row.hol,
    fun a => (h.each a).row.deck, h.lift.mono fun _ a => ⟨a.1, story_floor a.2⟩⟩

end

variable [AddCommGroup A] [Module K A] [Cart A]

section
variable [AddCommGroup B] [RepsGroup A B]

theorem Row.add (h : Row p u) (k : Row p v) : Row p (u + v) :=
  ⟨fun a => (h.price a).add (k.price a), fun a => (h.hol a).add (k.hol a),
    fun a n => congrArg₂ (· + ·) (h.deck a n) (k.deck a n), h.lift.add k.lift⟩

theorem Row.sub (h : Row p u) (k : Row p v) : Row p (u - v) :=
  ⟨fun a => (h.price a).sub (k.price a), fun a => (h.hol a).sub (k.hol a),
    fun a n => congrArg₂ (· - ·) (h.deck a n) (k.deck a n), h.lift.sub k.lift⟩

end

variable [ArcTheory]

theorem Bolt.total [FrameTheory] [GenericTheory] [IntegrationTheory]
    [AddCommGroup B] [Module ℝ B] [RepsCart A B] {μ : MeasureZ I} [μ.Finite]
    (h : Bolt μ.set R p f) (m : Price q μ.mass) :
    Row (q+p) (fun x => ∫ᶻ i, f i x ∂μ) :=
  ⟨fun a => price_integralZ_finite m (h.slice a) fun _ e => h.price e a,
    fun a => hol_integralZ (fun _ e => h.hol e a)
      (fun _ b => (h.slice (story_disc a b)).integrableZ),
    fun a n => integralZ_congr fun _ e => h.deck e a n,
    LiftsOn.integralZ_finite (μ:=μ) (f:=fun x i => f i x) (s:=story)
      (h.lift.comp (f:=fun y : KV 4 × I => (y.2, y.1))
      (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ e => ⟨e.2, e.1⟩))⟩

abbrev neck := Bed.neck pos

variable [AxK.Theory] [ElemTheory] [SMul ℝ B] [RepsSMul K ℝ A B]

theorem Row.stored (h : Row p u) :
    Stored p (2*R) ticks.spacePer (neck.store u) :=
  neck.stored le_rfl (fun _ a => h.price (Bed.band pos a))
    (fun _ a => (h.hol (Bed.band pos a)).mono (disc_anti (by linarith only [pos])))
    (Bed.Stock.tile fun a _ n => h.deck (Bed.band pos a) n)
    (h.lift.mono (Bed.band pos))

theorem Bolt.stored (h : Bolt D R p f) :
    StoredOn D p (2*R) ticks.spacePer (fun i => neck.store (f i)) :=
  neck.storedOn le_rfl (fun _ e _ a => h.price e (Bed.band pos a))
    (fun _ e _ a => (h.hol e (Bed.band pos a)).mono (disc_anti (by linarith only [pos])))
    (fun _ e => Bed.Stock.tile fun a _ n => h.deck e (Bed.band pos a) n)
    (h.lift.mono fun _ a => ⟨a.1, Bed.band pos a.2⟩)

end

/-!
## Handling movement of the capsule

Lifts for rigid motions and label-dependent coefficients.
-/

section

section
variable {I J : Type} [Reps I J] {U : Set I} {T : I → Rigid}

/-- A family of moving boxes. -/
structure Sail (U : Set I) (T : I → Rigid) : Prop where
  space : LiftsOn (fun i => (T i).ortho) U
  time : LiftsOn (fun i => (T i).shift) U

lemma extend_lifts {n : ℕ} {f : I → Sq n K} (h : LiftsOn f U) :
    LiftsOn (fun i => Rigid.extend (f i)) U := by
  refine .matrix fun a b => ?_
  cases a using Fin.cases <;> cases b using Fin.cases <;> simp
  all_goals first | exact .const _ | exact h.entry _ _

lemma Sail.mat4 (h : Sail U T) : LiftsOn (fun i => (T i).mat4) U :=
  extend_lifts h.space

lemma Sail.mat5 (h : Sail U T) : LiftsOn (fun i => (T i).mat5) U :=
  extend_lifts h.mat4

lemma Sail.move {x : I → KV 4} (h : Sail U T) (g : LiftsOn x U) :
    LiftsOn (fun i => (T i).φ (x i)) U := by
  simp only [Rigid.φ_affine]
  exact (h.mat4.mulVec g).add ((h.time.pair (.const _)).post (Pulse.lifts_ktx 3))

lemma Sail.paint {x : I → Paint K} (h : Sail U T) (g : LiftsOn x U) :
    LiftsOn (fun i => (T i).paint (x i)) U := by
  have tr : LiftsOn (fun i => (T i).mat5ᵀ) U := .matrix fun _ _ => h.mat5.entry _ _
  refine .pi fun k => ?_
  simp only [Rigid.paint_apply, Rigid.ink_apply]
  exact .sum fun j _ => (h.mat4.entry j k).smul ((tr.matMul (g.apply j)).matMul h.mat5)

lemma yaw_lifts {x : I → K} (h : LiftsOn x U) : LiftsOn (fun i => yaw (x i)) U := by
  simp only [yaw, Rigid.yaw3_poly]
  exact ((LiftsOn.const _).add (h.sin.smul (.const _))).add
    (((LiftsOn.const _).sub h.cos).smul (.const _))

end

abbrev direction (l : Label K) : K := 1 - l.slot.copyNum - l.slot.copyNum

lemma direction_lift : Lifts direction :=
  let h := LiftsOn.id (A:=Label K) (U:=Set.univ)
  let g := h.fst.snd.snd.snd.snd
  ((LiftsOn.const _).sub g).sub g

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

section
omit [Aria]

lemma direction_eq {l} (a : l ∈ d.grid.set) :
    direction l = bif Slices.reverse l then -1 else 1 := by
  classical
  rcases (d.kit.label a).slotFacts.copy with e | e <;> simp [direction, Slices.reverse, e]

lemma mirror_lift : LiftsOn (fun l => (mirror l).ortho) d.grid.set := by
  refine (((direction_lift.restrict _).smul (.const (1 : Sq 3 K)))).congr (fun l a => ?_)
  simp only [mirror, d.direction_eq a]
  cases Slices.reverse l <;> simp

lemma song_lift : LiftsOn d.song d.grid.set := by
  have h := d.balance.recipe
  refine ((h.fst.fst.pair ((direction_lift.restrict _).smul h.fst.snd)).pair h.snd).congr
    (fun l a => ?_)
  simp only [song, Slices.recipe, d.direction_eq a]
  cases Slices.reverse l <;> simp [Catalyst.Recipe.turn]

end

theorem box_sail {I J : Type} [Reps I J] {U : Set I} {m : I → Label K} {j : I → K}
    (h : LiftsOn m U) (p : Set.MapsTo m U d.grid.set) (a : LiftsOn j U) :
    Sail U (fun i => box (m i) (j i)) := by
  constructor
  · simp only [box_ortho, backAngle]
    exact (yaw_lifts ((LiftsOn.const _).mul (a.mul (.const _))).neg).matMul
      (d.mirror_lift.comp h p)
  · simp only [box_shift]
    exact ((LiftsOn.const _).mul (a.mul (.const _))).neg

end Lot

theorem paint_price {p} (T : Rigid) {m : Paint K} (h : Price p m) :
    Price p (T.paint m) := by
  intro i
  rw [Rigid.paint_apply]
  refine .sum fun j _ => ?_
  have tr : Price 0 T.mat5ᵀ := fun _ _ => T.price_mat5 _ _
  simpa only [zero_add, add_zero, Rigid.ink_apply] using
    (T.price_mat4 j i).smul ((tr.matMul (h j)).matMul T.price_mat5)

theorem paint_delay (t m) : (Rigid.delay t).paint m = m := by
  funext i
  simp [Rigid.paint_apply, Rigid.ink_apply, Matrix.one_apply]

end

/-!
## Skew paint

Rigid transport of skew tensors.
-/

section

open Drum

theorem form_mat5 (T : Rigid) : form * T.mat5 = T.mat5 * form := by
  ext i j
  simp only [form, Rigid.mat5, Rigid.mat4, Matrix.diagonal_mul, Matrix.mul_diagonal]
  cases i using Fin.cases with
  | zero => cases j using Fin.cases <;> simp
  | succ i =>
    cases j using Fin.cases with
    | zero => simp
    | succ j => rw [Rigid.extend_succ_succ]; cases i using Fin.cases <;> cases j using Fin.cases <;> simp

theorem ink_sk (T : Rigid) (a) : sk (T.ink a) = T.ink (sk a) := by
  have e : form * T.mat5ᵀ = T.mat5ᵀ * form := by
    rw [← T.mat5_inv]
    exact form_mat5 _
  rw [sk, sk, map_smul, map_sub]
  congr 2
  rw [Rigid.ink_apply, Rigid.ink_apply, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, ← mul_assoc form, e]
  simp only [mul_assoc, form_mat5]

theorem paint_sk (T : Rigid) (a) : skew (T.paint a) = T.paint (skew a) := by
  funext i
  change skLinear _ = _
  simp only [Rigid.paint_apply, map_sum, map_smul]
  simp only [skLinear_apply, ink_sk, skew]

lemma axis_paint (b) (a : Paint KC) (i j k) :
    axis b a i j k = axis b (a i j k) := by cases b <;> rfl

theorem axis_sk (b) (a : Paint KC) : axis b (skew a) = skew (axis b a) := by
  ext i j k
  simp only [axis_paint, skew, sk, form, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  rw [show (2:KC)⁻¹ = algebraMap K KC 2⁻¹ by rw [map_inv₀, map_ofNat],
    ← Algebra.smul_def, map_smul, smul_eq_mul, map_sub]
  split_ifs <;> simp

theorem skew_pack {a : Paint KC} (h : ∀ b, skew (axis b a) = axis b a) :
    skew a = a :=
  Tint.ext ((axis_sk true a).trans (h true)) ((axis_sk false a).trans (h false))

theorem skew_smul (a : Paint KC) (t : K) : skew (t • a) = t • skew a :=
  skewLinear.map_smul_of_tower _ _

end

/-!
## Pasting a capsule field

Real paint amplitudes from pasting a single encounter across impact zones.
-/

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

open Drum (skew)
open Catalyst (Boll)

/-- Skew, supported, slow amplitude in the capsule. -/
structure Backing {α : Type} [Field α] [Prices α] [Arcs α] {β : Type} [Reps α β]
    (f : Clip (Paint α)) : Prop extends Slow (-d.C*d.r) f where
  skew_eq {r x} : r ∈ Boll → x ∈ Capsule.badge → skew (f d.ξ r x) = f d.ξ r x
  off {r x} : r ∈ Boll → x ∈ Capsule.badge →
    0.45 < |Capsule.offset x| → f d.ξ r x = 0

/-- Skew, supported, slow amplitude on the story. -/
structure Dyeing {α : Type} [Field α] [Prices α] [Arcs α] {β : Type} [Reps α β]
    (p : ℝ) (f : Label K → KV 4 → Paint α) : Prop extends Bolt d.grid.set R p f where
  skew_eq {l x} : l ∈ d.grid.set → x ∈ story → skew (f l x) = f l x
  off {l x} : l ∈ d.grid.set → x ∈ story → 0.45 < radius l x → f l x = 0

def stitch (f : Clip (Paint K)) (l j x) :=
  (box l j).paint (f d.ξ (d.song l) (seat l j x))

def paste (f : Clip (Paint K)) (l x) :=
  if radius l x ≤ 1 then d.stitch f l (address l x) x else 0

variable {d} {f : Clip (Paint K)} {l : Label K} {x : KV 4} {j : K}

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [Capsule.Fitted] [Spoke]

theorem Backing.stitch_off (h : d.Backing f) (hl : l ∈ d.grid.set)
    (a : Zone l j x) (g : 0.45 < radius l x) : d.stitch f l j x = 0 := by
  rw [stitch, h.off (d.boll hl) a.badge, map_zero]
  rwa [offset_seat a.mem, ← a.radius_eq]

theorem Backing.replay (h : d.Backing f) (hl : l ∈ d.grid.set) (a : Zone l j x) :
    d.paste f l x = d.stitch f l j x := by
  rw [paste, a.index]
  split
  · rfl
  · rename_i g
    exact (h.stitch_off hl a (lt_trans (by norm_num) (not_le.mp g))).symm

variable [Nest] [Tor.Actual] [Nest.OK] [ArcTheory] [FrameTheory]

theorem Backing.paste_off (h : d.Backing f) (hl : l ∈ d.grid.set)
    (a : x ∈ story) (g : 0.45 < radius l x) : d.paste f l x = 0 := by
  unfold paste
  split
  · rename_i k
    exact h.stitch_off hl (zone a (k.trans (by norm_num))) g
  · rfl

theorem Backing.paste_mute (h : d.Backing f) (hl : l ∈ d.grid.set)
    (a : Mute l x) : d.paste f l x = 0 :=
  h.paste_off hl a.mem (lt_of_lt_of_le (by norm_num) a.bound)

theorem Backing.at_paste (h : d.Backing f) (hl : l ∈ d.grid.set) (a : x ∈ story) :
    Price (-d.C*d.r) (d.paste f l x) ∧ skew (d.paste f l x) = d.paste f l x := by
  rcases split_zone a l with ⟨⟨j, c⟩⟩ | c
  · rw [h.replay hl c, stitch, paint_sk, h.skew_eq (d.boll hl) c.badge]
    exact ⟨paint_price _ (h.price d.vol (d.boll hl) c.badge), rfl⟩
  · rw [h.paste_mute hl c]
    exact ⟨.zero, Drum.skewLinear.map_zero⟩

theorem Backing.paste_hol (h : d.Backing f) (hl : l ∈ d.grid.set) (a : x ∈ story) :
    Hol (d.paste f l) (disc R x) := by
  rcases split_zone a l with ⟨⟨j, c⟩⟩ | c
  · have t := (h.hol d.vol (d.boll hl) c.badge).mono
      (disc_anti (by unfold R; price [] : s 861 ≤ R))
    let T := box l j
    exact ((t.comp T.hol_φ (T.mapsTo_φ R x)).linear T.paint).congr
      (fun _ b => (h.replay hl (c.next b)).symm)
  · exact (Hol.const 0).congr (fun _ b => (h.paste_mute hl (c.next b)).symm)

theorem Backing.paste_lift (h : d.Backing f) :
    LiftsOn (Function.uncurry (d.paste f)) (d.grid.set ×ˢ story) := by
  refine .glue₂ (.lt (radius_lifts.restrict _) (.const 1))
    (.lt (.const 0.45) (radius_lifts.restrict _))
    (fun _ _ => (lt_or_ge _ _).imp_right (lt_of_lt_of_le (by norm_num))) ?_ ?_
  · let U := {y ∈ d.grid.set ×ˢ story | radius y.1 y.2 < 1}
    have H {y} (m : y ∈ U) : Zone y.1 (address y.1 y.2) y.2 :=
      zone m.1.2 (m.2.le.trans (by norm_num))
    have hfst : Set.MapsTo Prod.fst U d.grid.set := fun _ m => m.1.1
    have T := d.box_sail LiftsOn.id.fst hfst (address_lifts.mono
      (fun _ m => m.2.le.trans (by norm_num)))
    have r := d.song_lift.comp LiftsOn.id.fst hfst
    have k := (h.lifts d.vol).comp (r.pair (T.move LiftsOn.id.snd))
      (fun _ m => ⟨d.boll (hfst m), (H m).badge⟩)
    exact (T.paint k).congr fun _ m => (h.replay (hfst m) (H m)).symm
  · exact (LiftsOn.const 0).congr fun _ m => (h.paste_off m.1.1 m.1.2 m.2).symm

omit [AxK.Theory] [Aria.OK] [Capsule.Fitted] [Spoke] [ArcTheory] [FrameTheory] in
theorem paste_deck {n} (a : IntK n) :
    d.paste f l (shiftT (n*ticks.period) x) = d.paste f l x := by
  rw [paste, paste, radius_shift _ _ a, address_shift _ _ a]
  suffices d.stitch f l (address l x+n*ticks.beats) (shiftT (n*ticks.period) x) =
      d.stitch f l (address l x) x by rw [this]
  unfold stitch seat
  rw [← box_period l (address l x) a, Rigid.φ_mul, Rigid.φ_delay, Rigid.paint_mul, paint_delay]

theorem Backing.dyed (h : d.Backing f) : d.Dyeing (-d.C*d.r) (d.paste f) where
  price hl a := (h.at_paste hl a).1
  hol := h.paste_hol
  deck _ _ := paste_deck
  lift := h.paste_lift
  skew_eq hl a := (h.at_paste hl a).2
  off := h.paste_off

end Lot

/-!
## Mixing colors

Complex pasting and pulse weights.
-/

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

open Drum (skew skewLinear)

section
variable {d} {f : Clip (Paint KC)}

def half (f : Clip (Paint KC)) (b : Bool) : Clip (Paint K) := fun ξ r x => axis b (f ξ r x)

omit [Aria] in
lemma Backing.half (h : d.Backing f) (b) : d.Backing (half f b) where
  lifts a := (h.lifts a).linear (axis b)
  hol a _ e _ g := (h.hol a e g).linear (axis b)
  price a _ e _ g := axis_price (h.price a e g) b
  skew_eq e g := (axis_sk b _).symm.trans (congrArg _ (h.skew_eq e g))
  off e g k := (congrArg _ (h.off e g k)).trans (map_zero (axis b))

variable (d) in
def paint (f : Clip (Paint KC)) (l : Label K) (x : KV 4) : Paint KC :=
  Tint.pack (d.paste (half f true) l x) (d.paste (half f false) l x)

theorem axis_pasted (b l x) : axis b (d.paint f l x) = d.paste (half f b) l x := by
  cases b
  · rw [axis_im, paint, Tint.im_pack]
  · rw [axis_re, paint, Tint.re_pack]

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [Capsule.Fitted] [Spoke]
variable {l : Label K} {x : KV 4}

theorem Backing.paint (h : d.Backing f) {j} (hl : l ∈ d.grid.set) (a : Zone l j x) :
    d.paint f l x = dye (box l j).paint (f d.ξ (d.song l) (seat l j x)) := by
  apply Tint.ext
  · rw [re_dye, ← axis_re, axis_pasted]
    exact (h.half true).replay hl a
  · rw [im_dye, ← axis_im, axis_pasted]
    exact (h.half false).replay hl a

variable [Nest] [Tor.Actual] [Nest.OK] [ArcTheory] [FrameTheory]

theorem Backing.dyeing (h : d.Backing f) : d.Dyeing (-d.C*d.r) (d.paint f) where
  toBolt := (h.half true).dyed.toBolt.pack (h.half false).dyed.toBolt
  skew_eq e g := skew_pack fun b => by
    rw [axis_pasted]
    exact (h.half b).dyed.skew_eq e g
  off e g k := by
    apply Tint.ext
    · rw [← axis_re, axis_pasted, (h.half true).dyed.off e g k]; simp
    · rw [← axis_im, axis_pasted, (h.half false).dyed.off e g k]; simp

end

/-- The painted amplitudes. The fast phase factors are not yet attached. -/
def coat (l i x) := d.slider l • d.paint (d.w.coat i) l x
def cross (l x) := d.bill l • d.paint d.w.cross l x
def soft (l x) := d.bill l • d.paste d.w.soft l x

abbrev first := 985*d.e/1000
abbrev second := 197*d.e/100

theorem slider_bolt : Bolt d.grid.set R (99*d.e/100) (fun l _ => d.slider l) := by
  simp only [slider_eq]
  exact .scalar (d.kit.weight _) fun _ h => ((d.kit.label h).weight _).mono (d.stake' _)

theorem bill_bolt : Bolt d.grid.set R (2*(99*d.e/100)) (fun l _ => d.bill l) :=
  .scalar (d.balance.bill_lifts _) fun _ h =>
    (d.balance.bill_price _ _ h).mono (by gcongr; apply d.stake')

section
omit [Aria]

theorem coat_basis (i) : d.Backing (d.w.coat i) where
  toSlow := d.music.coat i
  skew_eq e g := (d.music.show_badge d.vol e g).coat_skew i
  off e g k := ((d.music.show_badge d.vol e g).off k).1 i

theorem cross_basis : d.Backing d.w.cross where
  toSlow := d.music.cross
  skew_eq e g := (d.music.show_badge d.vol e g).cross_skew
  off e g k := ((d.music.show_badge d.vol e g).off k).2.1

theorem soft_basis : d.Backing d.w.soft where
  toSlow := d.music.soft
  skew_eq e g := (d.music.show_badge d.vol e g).soft_skew
  off e g k := ((d.music.show_badge d.vol e g).off k).2.2

theorem margin' :
    d.first ≤ 99*d.e/100+ -d.C*d.r ∧ d.second ≤ 2*(99*d.e/100)+ -d.C*d.r := by
  unfold first second
  constructor <;> linarith only [d.kit.pos, d.cash.2.2.1, d.overhead]

end

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [Capsule.Fitted] [Spoke]
variable [Nest] [Tor.Actual] [Nest.OK] [ArcTheory] [FrameTheory]

theorem coat_dyed (i) : d.Dyeing d.first (fun l => d.coat l i) := by
  have a := (d.coat_basis i).dyeing
  refine ⟨(d.slider_bolt.smul a.toBolt).mono d.margin'.1, fun e g => ?_, fun e g k => ?_⟩
  · rw [coat, ← Drum.skewLinear_apply, map_smul, Drum.skewLinear_apply, a.skew_eq e g]
  · rw [coat, a.off e g k, smul_zero]

theorem cross_dyed : d.Dyeing d.second d.cross := by
  have a := d.cross_basis.dyeing
  refine ⟨(d.bill_bolt.smul a.toBolt).mono d.margin'.2, fun e g => ?_, fun e g k => ?_⟩
  · rw [cross, skew_smul, a.skew_eq e g]
  · rw [cross, a.off e g k, smul_zero]

theorem soft_dyed : d.Dyeing d.second d.soft := by
  have a := d.soft_basis.dyed
  refine ⟨(d.bill_bolt.smul a.toBolt).mono d.margin'.2, fun e g => ?_, fun e g k => ?_⟩
  · rw [soft, ← Drum.skewLinear_apply, map_smul, Drum.skewLinear_apply, a.skew_eq e g]
  · rw [soft, a.off e g k, smul_zero]

end Lot

/-!
## Legs and mixtures

Carrying the full oscillating connections in a launch.
-/

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

def leg (l i x) := KC.wave (d.phase l i x) • d.coat l i x

def mixed (l x) := KC.wave (d.phase l true x - d.phase l false x) • d.cross l x

variable {l : Label K} {x : KV 4}

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [Capsule.Fitted] [Spoke]

section

variable {j : K}

theorem impact_soft (hl : l ∈ d.grid.set) (a : Zone l j x) :
    d.soft l x = d.bill l • (box l j).paint (d.w.soft d.ξ (d.song l) (seat l j x)) :=
  congrArg _ (d.soft_basis.replay hl a)

variable [Capsule.Chart] [Capsule.Theory] [Capsule.Pin]

theorem impact_leg (hl : l ∈ d.grid.set) (a : Zone l j x) (i) :
    d.leg l i x = d.slider l • dye (box l j).paint (d.w.leg d.ξ (d.song l) i (seat l j x)) := by
  rw [leg, coat, (d.coat_basis i).paint hl a, d.impact_phase hl a, Ribbon.leg, map_smul, smul_comm]

theorem impact_mixed (hl : l ∈ d.grid.set) (a : Zone l j x) :
    d.mixed l x = d.bill l • dye (box l j).paint (d.w.mixed d.ξ (d.song l) (seat l j x)) := by
  rw [mixed, cross, d.cross_basis.paint hl a, d.impact_phase hl a, d.impact_phase hl a,
    Ribbon.mixed, map_smul, smul_comm]

end

section
open scoped RealArith

omit [Capsule.Fitted] [Spoke]
variable [ArcTheory] [ElemTheory]

theorem wave_bolt (i) :
    Bolt d.grid.set d.band 0 (fun l x => KC.wave (d.phase l i x)) :=
  let u := (d.phase_pack i).bolt
  ⟨fun _ _ => .wave _, fun e a => d.carrier e i (story_floor a),
    fun e a n => congrArg _ (u.deck e a n), u.lift.wave⟩

theorem diff_bolt :
    Bolt d.grid.set d.band 0 (fun l x => KC.wave (d.phase l true x - d.phase l false x)) := by
  have u := (d.phase_pack true).bolt
  have v := (d.phase_pack false).bolt
  refine ⟨fun _ _ => .wave _, ?_, fun e a n =>
    congrArg _ (congrArg₂ _ (u.deck e a n) (v.deck e a n)), (u.lift.sub v.lift).wave⟩
  intro l x e a
  have g := ((d.phase_pack true).each e).sub ((d.phase_pack false).each e)
  have h := (g.token (story_floor a)).narrow (by rarith [d.cash] : R ≤ 2*d.r)
  have b : FairZ (2*d.r) x (fun y => d.phase l true y - d.phase l false y) :=
    ⟨by rarith [d.cash], h.hol, fun _ t => (h.paid _ t).mono (by rarith [d.cash])⟩
  exact b.wave.hol

end

variable [Nest] [Tor.Actual] [Nest.OK] [ArcTheory] [FrameTheory]

theorem off (hl : l ∈ d.grid.set) (a : x ∈ story) (g : 0.45 < radius l x) :
    d.soft l x = 0 ∧ (∀ i, d.leg l i x = 0) ∧ d.mixed l x = 0 :=
  ⟨d.soft_dyed.off hl a g, fun i => by rw [leg, (d.coat_dyed i).off hl a g, smul_zero],
    by rw [mixed, d.cross_dyed.off hl a g, smul_zero]⟩

theorem away (hl : l ∈ d.grid.set) (a : x ∈ story) {i} (g : ¬ Here l i 0.5 x) :
    d.leg l i x = 0 ∧ d.mixed l x = 0 := by
  have k := d.off hl a (show 0.45 < radius l x by
    by_contra! e
    exact g ((zone a (e.trans (by norm_num))).here e i))
  exact ⟨k.2.1 i, k.2.2⟩

theorem silence (hl : l ∈ d.grid.set) (a : Mute l x) :
    d.soft l x = 0 ∧ (∀ i, d.leg l i x = 0) ∧ d.mixed l x = 0 :=
  d.off hl a.mem (lt_of_lt_of_le (by norm_num) a.bound)

variable [ElemTheory]

theorem leg_bolt (i) : Bolt d.grid.set d.band d.first (fun l => d.leg l i) :=
  ((d.wave_bolt i).smul ((d.coat_dyed i).toBolt.narrow d.thin.1)).mono (zero_add _).ge

theorem mixed_bolt : Bolt d.grid.set d.band d.second d.mixed :=
  (d.diff_bolt.smul (d.cross_dyed.toBolt.narrow d.thin.1)).mono (zero_add _).ge

end Lot

/-!
## Badge fields at an impact

Regularity at a replay site.
-/

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

abbrev legOne (l) := d.w.leg d.ξ (d.song l)
abbrev softOne (l) := d.w.soft d.ξ (d.song l)
abbrev mixedOne (l) := d.w.mixed d.ξ (d.song l)
abbrev dgOne (l) := d.w.dgCapsule d.ξ (d.song l)
abbrev play (l) := d.w.Show d.ξ (d.song l)

variable {l : Label K} {x : KV 4} {j : K}

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [Capsule.Fitted] [Spoke]

theorem played (hl : l ∈ d.grid.set) (a : Zone l j x) :
    d.play l (seat l j x) :=
  d.music.show_badge d.vol (d.boll hl) a.badge

theorem listen_soft (hl : l ∈ d.grid.set) (a : Zone l j x) :
    HolAt (d.softOne l) (seat l j x) :=
  ⟨_, d.music.soft.hol d.vol (d.boll hl) a.badge⟩

variable [ArcTheory] [Capsule.Chart] [Capsule.Theory] [Capsule.Pin]

abbrev note (l) := d.w.note d.ξ (d.song l)

theorem listen (hl : l ∈ d.grid.set) (a : Zone l j x) (i) :
    HolAt (d.note l i) (seat l j x) := by
  let T := box l j
  have p := ((d.phase_pack i).each hl).hol (story_floor a.mem)
  have s := T⁻¹.mapsTo_φ R (T.φ x)
  rw [T.φ_inv_φ] at s
  refine ⟨R, (p.comp T⁻¹.hol_φ s).congr (fun y e => ?_)⟩
  exact (d.impact_phase hl (a.next (s e)) i).trans (congrArg _ (T.φ_φ_inv y))

variable [ElemTheory]

theorem listen_leg (hl : l ∈ d.grid.set) (a : Zone l j x) (i) :
    HolAt (d.legOne l i) (seat l j x) := by
  have h := HolAt.comp ⟨_, hol_wave _⟩ (d.listen hl a i)
  exact h.smul' ⟨_, (d.music.coat i).hol d.vol (d.boll hl) a.badge⟩

theorem listen_mixed (hl : l ∈ d.grid.set) (a : Zone l j x) :
    HolAt (d.mixedOne l) (seat l j x) := by
  have h := HolAt.comp ⟨_, hol_wave _⟩
    ((d.listen hl a true).sub (d.listen hl a false))
  exact h.smul' ⟨_, d.music.cross.hol d.vol (d.boll hl) a.badge⟩

end Lot

/-!
## Cauchy data at an impact

Reading the trace from a capsule.
-/

section

open Cache (traceZ)
open Filter

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {f g : KV 4 → A} {x : KV 4}

theorem trace_congr (e : f =ᶠ[nhdsZ x] g) :
    traceZ f x = traceZ g x :=
  Prod.ext (mem_of_mem_nhdsZ (S:={y | f y = g y}) e) (difZ_congr e _)

theorem trace_zero (e : f =ᶠ[nhdsZ x] 0) : traceZ f x = 0 := by
  rw [trace_congr e]; simp [traceZ]
  exact difZ_const 0 _ _

def twin (L : A →ₗ[K] A) := L.prodMap L

variable [ArcTheory]

theorem trace_pull (T : Rigid) (L : A →ₗ[K] A) (h : HolAt g (T.φ x))
    (e : f =ᶠ[nhdsZ x] fun y => L (g (T.φ y))) :
    traceZ f x = twin L (traceZ g (T.φ x)) := by
  rw [trace_congr e, traceZ, (h.comp T.holAt_φ).difZ_linear,
    h.difZ_comp T.holAt_φ, T.difZ_φ, Matrix.mulVec_neg, ← T.dr_φ]
  rfl

end

def blue (T : Rigid) (s : KC) : Paint KC →ₗ[K] Paint KC :=
  (s • (dye T.paint)).restrictScalars K

def red (T : Rigid) (s : K) : Paint KC →ₗ[K] Paint KC :=
  s • (dye T.paint).restrictScalars K

lemma twin_red (T : Rigid) (s : K) (p : Paint KC × Paint KC) :
    Tint.re (twin (red T s) p) = twin (s • T.paint) (Tint.re p) := by
  apply Prod.ext
  · change Tint.re (s • dye T.paint p.1) = _
    rw [Tint.re_smul, re_dye]; rfl
  · change Tint.re (s • dye T.paint p.2) = _
    rw [Tint.re_smul, re_dye]; rfl

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [Capsule.Fitted] [Spoke]
variable [Nest] [Tor.Actual] [Nest.OK] [ArcTheory] [FrameTheory]
variable [ElemTheory] [Capsule.Chart] [Capsule.Theory] [Capsule.Pin]

variable {l : Label K} {x : KV 4}

theorem collapse_soft (hl : l ∈ d.grid.set) (a : z x = 0) :
    traceZ (d.soft l) x + (2:K) • Tint.re (traceZ (d.mixed l) x) = 0 := by
  rcases split_zone (Bed.wall a) l with ⟨⟨j, c⟩⟩ | c
  · let T := box l j
    rw [trace_pull T (d.bill l • T.paint) (d.listen_soft hl c)
        (c.often.mono fun _ e => d.impact_soft hl e),
      trace_pull T (red T (d.bill l)) (d.listen_mixed hl c)
        (c.often.mono fun _ e => d.impact_mixed hl e),
      twin_red, ← map_smul, ← map_add]
    exact (congrArg _ (d.impact_kiss hl c a).collapseSoft).trans (map_zero _)
  · rw [trace_zero (c.often.mono fun _ e => (d.silence hl e).1),
      trace_zero (c.often.mono fun _ e => (d.silence hl e).2.2)]
    simp

variable [Silk.Ward] [Drums.Theory]

theorem collapse_leg (hl : l ∈ d.grid.set) (a : z x = 0) :
    traceZ (d.leg l true) x + traceZ (d.leg l false) x = (0, d.slope l x) := by
  rcases split_zone (Bed.wall a) l with ⟨⟨j, c⟩⟩ | c
  · let L := blue (box l j) (d.slider l)
    have e (i) : traceZ (d.leg l i) x = twin L (traceZ (d.legOne l i) (seat l j x)) :=
      trace_pull _ _ (d.listen_leg hl c i) (c.often.mono fun _ m => d.impact_leg hl m i)
    rw [e, e, ← map_add, d.slope_impact hl c]
    refine (congrArg (twin L) (d.impact_kiss hl c a).collapse).trans ?_
    exact Prod.ext (map_zero L) rfl
  · have e (i) : traceZ (d.leg l i) x = 0 :=
      trace_zero (c.often.mono fun _ m => (d.silence hl m).2.1 i)
    rw [e, e, zero_add, d.slope_mute c]
    rfl

end Lot

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store
