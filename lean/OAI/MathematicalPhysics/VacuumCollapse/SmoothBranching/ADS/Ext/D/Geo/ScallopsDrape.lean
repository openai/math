module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsPulse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GeoScallopsVisor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Raster

/-!
# Aperture cutoff construction

Insert the aperture test with some room on both sides at a
single rung step, and a smooth transition at intermediate step.
Even at the center use a symmetric slot; thus no extra restriction
is needed that the rung radius be positive or far from zero.

For pullback, use a wide symmetric slot in depth and descend.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped Shore

/-!
## Mask construction and partition

Masks on zoom spaces, with an analytic width. For building angle
weights and shutters on the short-chord D/G bands of ADS `dann`.
-/

section

open ZoomCalc

open T.Glide Set

variable [Zoom]

/-- A mask with uniform fee. -/
structure Blind {A R : Type} [Sub A] [Prices A] [Arcs A] [Reps A R]
    (p : ℝ) (f : A → K) : Prop extends UniformZ p f where
  range (x) : f x ∈ Icc 0 1

namespace Blind

variable {A R : Type} [Prices A] [Arcs A] [Reps A R] {p q : ℝ} {f g : A → K}

section
variable [Sub A]

theorem mono (h : Blind p f) (hp : p ≤ q) : Blind q f :=
  ⟨⟨h.lifts, fun x => (h.hol x).mono (disc_anti hp)⟩, h.range⟩

theorem const {c} (h : c ∈ Icc (0 : K) 1) : Blind p (fun _ : A => c) :=
  ⟨⟨.const _, fun _ => .const _⟩, fun _ => h⟩

theorem zero : Blind p (fun _ : A => 0) :=
  const ⟨le_rfl, zero_le_one⟩

theorem one : Blind p (fun _ : A => 1) :=
  const ⟨zero_le_one, le_rfl⟩

theorem inv (h : Blind p f) : Blind p (fun x => 1 - f x) :=
  ⟨⟨.sub (.const _) h.lifts, fun x => .sub (.const _) (h.hol x)⟩,
   fun x => ⟨sub_nonneg.mpr (h.range x).2, sub_le_self _ (h.range x).1⟩⟩

theorem range_mul {x y : K} (h : x ∈ Icc 0 1) (k : y ∈ Icc 0 1) :
    x*y ∈ Icc 0 1 :=
  ⟨mul_nonneg h.1 k.1, (mul_le_of_le_one_left k.1 h.2).trans k.2⟩

theorem mul (h : Blind p f) (k : Blind p g) : Blind p (fun x => f x * g x) :=
  ⟨⟨.mul h.lifts k.lifts, fun x => .mul (h.hol x) (k.hol x)⟩,
   fun x => range_mul (h.range x) (k.range x)⟩

theorem prod {ι : Type*} {s : Finset ι} {f : ι → A → K}
    (h : ∀ i ∈ s, Blind p (f i)) : Blind p (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (one (A := A) (p := p))
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem adapted (h : Blind p f) : Adapted p univ f :=
  ⟨h.lifts, fun x _ => h.hol x⟩

theorem price (h : Blind p f) (x : A) : Price 0 (f x) :=
  Price.one.of_le (h.range x).1 (h.range x).2

end

section

variable {B S : Type} [Prices B] [Arcs B] [Reps B S]

theorem pre [Sub A] [Sub B] (h : Blind p f) {r : B → A}
    (k : Adapted q univ r) (m : ∀ x, MapsTo r (disc q x) (disc p (r x))) :
    Blind q (fun x => f (r x)) :=
  let z := h.adapted.comp_of_disc k (mapsTo_univ ..) (fun x _ => m x)
  ⟨⟨z.lifts, fun x => z.hol x trivial⟩, fun _ => h.range _⟩

theorem fst [Sub A] [Sub B] (h : Blind p f) : Blind p (fun x : A × B => f x.1) :=
  h.pre (.fst .id) fun x => by
    rw [disc_prod]
    exact fun _ hx => hx.1

theorem snd [Sub A] [Sub B] (h : Blind p f) : Blind p (fun x : B × A => f x.2) :=
  h.pre (.snd .id) fun x => by
    rw [disc_prod]
    exact fun _ hx => hx.2

variable [ArcTheory] [AddCommGroup A] [Module K A] [Cart A]
  [AddCommGroup B] [Module K B] [Cart B]

theorem shift (h : Blind p f) : ShiftRate p univ f :=
  ⟨h.adapted, fun x _ _ hy => by
    simpa only [zero_add, sub_self] using
      (h.hol x).high_sub_disc (fun z _ => h.price z) hy mem_disc_self (mem_disc.mp hy)⟩

theorem comp (h : Blind p f) {r : B → A} (k : ShiftRate q univ r) (hp : 0 ≤ p) :
    Blind (q+p) (fun x => f (r x)) :=
  h.pre (k.toAdapted.mono (le_add_of_nonneg_right hp)) (fun _ => k.mapsTo_disc trivial hp)

end

/-! ## Pulses -/

section
variable [ElemTheory] {a b : K}

theorem smooth : Blind 0 K.smoothTransition :=
  ⟨⟨LiftsOn.id.smoothTransition, hol_smoothTransition⟩,
   fun x => ⟨K.smoothTransition.nonneg x, K.smoothTransition.le_one x⟩⟩

theorem rise (h : Low p (b-a)) : Blind p (Signals.rise a b) := by
  unfold Signals.rise
  simp only [div_eq_mul_inv]
  refine smooth.pre ((Adapted.id.sub (.const a)).mul (.const (b-a)⁻¹)) ?_
  intro x y hy
  apply mem_disc.mpr
  dsimp only
  rw [← sub_mul, sub_sub_sub_cancel_right, ← div_eq_mul_inv]
  exact ((mem_disc.mp hy).div h).mono (sub_self _).ge

theorem fall (h : Low p (b-a)) : Blind p (Signals.fall a b) := (rise h).inv

end

theorem pre_neg {f : K → K} (h : Blind p f) : Blind p (fun x => f (-x)) :=
  h.pre (.neg .id) fun _ _ g => by
    apply mem_disc.mpr
    rw [neg_sub_neg]
    exact (mem_disc.mp g).sub_symm

theorem sub_const {f : K → K} (h : Blind p f) (a : K) : Blind p (fun x => f (x-a)) :=
  h.pre (.sub .id (.const _)) fun _ _ g => by
    apply mem_disc.mpr
    rwa [sub_sub_sub_cancel_right]

end Blind

namespace Signals

variable {a b x : K}

/-- Symmetric slot. The inner endpoint may even be negative. -/
def slot (a b x : K) : K := fall a b x * fall a b (-x)

theorem slot_range (a b x : K) : slot a b x ∈ Icc 0 1 :=
  Blind.range_mul (fall_range ..) (fall_range ..)

theorem slot_one (g : a < b) (h : |x| ≤ a) : slot a b x = 1 := by
  rw [slot, fall_one g ((le_abs_self _).trans h), fall_one g ((neg_le_abs _).trans h), mul_one]

theorem slot_support (g : a < b) (h : slot a b x ≠ 0) : |x| < b := by
  unfold slot at h
  rw [abs_lt, ← neg_lt_neg_iff (b := -b), neg_neg]
  constructor
  · exact lt_of_not_ge fun k => h (by rw [fall_zero g k, mul_zero])
  · exact lt_of_not_ge fun k => h (by rw [fall_zero g k, zero_mul])

theorem slot_zero (g : a < b) (h : b ≤ |x|) : slot a b x = 0 :=
  by_contradiction fun k => h.not_gt (slot_support g k)

theorem slot_rev (a b x : K) : slot a b (-x) = slot a b x := by
  rw [slot, slot, neg_neg, mul_comm]

theorem slot_abs (a b x : K) : slot a b |x| = slot a b x := by
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h, slot_rev]
  · rw [abs_of_nonneg h]

end Signals

theorem Blind.slot [ElemTheory] {p : ℝ} {a b : K} (h : Low p (b-a)) :
    Blind p (Signals.slot a b) :=
  .mul (fall h) (fall h).pre_neg

/-! ## Allocating overlaps -/

namespace Blind

variable {A R : Type} [Sub A] [Prices A] [Arcs A] [Reps A R]
  {p : ℝ} {ι : Type*} {s : Finset ι} {f : ι → A → K}

/-- Distribute between finitely many masks, with any undistributed
mass given by the product of the complementary masks. Thus where
at least one mask was fully on we get a partition of unity. -/
theorem allocate (h : ∀ i ∈ s, Blind p (f i)) :
    ∃ g : ι → A → K, (∀ i ∈ s, Blind p (g i)) ∧
      (∀ i ∈ s, ∀ x, g i x ≤ f i x) ∧
      (∀ i ∈ s, ∀ x y, (∀ j ∈ s, f j x = f j y) → g i x = g i y) ∧
      ∀ x, ∑ i ∈ s, g i x = 1 - ∏ i ∈ s, (1 - f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨f,h, fun _ _ _ => le_rfl, fun i hi _ _ e => e i hi, fun _ => ?_⟩
    rw [Finset.sum_empty, Finset.prod_empty, sub_self]
  | @insert i s hi ih =>
    have b := h i (Finset.mem_insert_self ..)
    have b' := fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨g,hg,m,r,k⟩ := ih b'
    let c := fun x => ∏ j ∈ s, (1 - f j x)
    have bc : Blind p c := .prod fun j hj => (b' j hj).inv
    let g' := fun j => if j = i then (fun x => c x * f i x) else g j
    have on : g' i = _ := ite_eq_left rfl
    have off (j) (hj : j ∈ s) : g' j = g j := ite_eq_right (ne_of_mem_of_not_mem hj hi)
    refine ⟨g', ?_, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|u
      · exact on ▸ bc.mul b
      · exact off j u ▸ hg j u
    · intro j hj x
      rcases Finset.mem_insert.mp hj with rfl|u
      · rw [on]
        exact mul_le_of_le_one_left (b.range x).1 (bc.range x).2
      · rw [off j u]
        exact m j u x
    · intro j hj x y e
      have rest := fun l hl => e l (Finset.mem_insert_of_mem hl)
      rcases Finset.mem_insert.mp hj with rfl|u
      · have hc : c x = c y := Finset.prod_congr rfl fun l hl => by rw [rest l hl]
        simp only [on, hc, e j hj]
      · rw [off j u]
        exact r j u x y rest
    · intro x
      have rest : ∑ j ∈ s, g' j x = 1 - c x :=
        (Finset.sum_congr rfl fun j hj => congrFun (off j hj) x).trans (k x)
      rw [Finset.sum_insert hi, on, rest, Finset.prod_insert hi]
      change _ = 1 - (1 - f i x) * c x
      ring

end Blind

end

/-!
## Descending profiles on the annulus

Points near the annulus have pocket sightings. Evaluate a periodic
profile there; use an arbitrary fallback angle away from the annulus.
We include criteria for lifting, for uniformity of a descended profile,
and quantitative movement of sightings modulo turns.

For masks etc. in ADS `dann` we work particularly close to the middle,
so we'll also have plenty of room in the annulus chart for other moves.
-/

section

open ZoomCalc

open T.Glide

namespace Viewfinder

variable [Zoom] {a : Ann K} {w : ℝ} {X X' : Vec K} {Y Y' : K}

theorem sight_exists (ha : a.Regular w) : (∃ Y, Sight a X Y) ↔ X ∈ a.tube := by
  constructor
  · rintro ⟨_, q, h, rfl, _⟩
    exact ha.toCharted.into h
  · intro h
    obtain ⟨q,hq,rfl⟩ := ha.onto h
    exact ⟨_, _, hq, rfl, rfl⟩

theorem sight_turn (ha : a.Regular w) (h : Sight a X Y) (g : Sight a X Y') :
    ∃ v, Turn v ∧ Y + a.a * v = Y' := by
  obtain ⟨q,hq,rfl,rfl⟩ := h
  obtain ⟨r,hr,e,rfl⟩ := g
  exact ⟨r 3 - q 3, ((ha.chart_eq hr hq).mp e).2.2.2, by ring⟩

private theorem shift_zero (X : Vec K) : AxK.shiftT 0 X = X := by
  unfold AxK.shiftT
  rw [add_zero]
  ext i
  fin_cases i <;> rfl

private theorem rot_zero (X : Vec K) : AxK.rot 0 X = X := by
  simp only [AxK.rot, K.cos_zero, K.sin_zero, one_mul, zero_mul, sub_zero, zero_add]
  ext i
  fin_cases i <;> rfl

theorem sight_slide (ha : a.Regular w) (h : Sight a X Y) (t z : K) :
    Sight a (AxK.shiftT t (AxK.rot z X)) Y := by
  obtain ⟨q,hq,rfl,rfl⟩ := h
  refine ⟨slide t z q, ?_, ha.chart_slide hq t z, ?_⟩
  · change a.Wide (q 2 + 0)
    rwa [add_zero]
  exact congrArg _ (add_zero (q 3))

theorem sight_rev (ha : a.Regular w) (h : Sight a X Y) :
    Sight a (AxK.rev X) (-Y) := by
  obtain ⟨q,hq,rfl,rfl⟩ := h
  exact ⟨T.Glide.flip q, hq, ha.chart_flip hq, mul_neg ..⟩

open Classical in
@[no_expose] def az (a : Ann K) (X : Vec K) : K :=
  if h : ∃ Y, Sight a X Y then h.choose else 0

theorem sight_az (ha : a.Regular w) (h : X ∈ a.tube) : Sight a X (az a X) := by
  rw [az, dite_eq_left ((sight_exists ha).mpr h)]
  exact Exists.choose_spec _

theorem az_off (ha : a.Regular w) (h : X ∉ a.tube) : az a X = 0 := by
  rw [az, dite_eq_right ((sight_exists ha).not.mpr h)]

def see (a : Ann K) (F : K × K → K) (X : Vec K) : K := F (a.level X, az a X)

def Seam (a : Ann K) (F : K × K → K) : Prop :=
  ∀ x y, ∀ {v}, Turn v → F (x, y + a.a*v) = F (x,y)

variable {F : K × K → K}

theorem Seam.eval (h : Seam a F) (ha : a.Regular w) (g : Sight a X Y) :
    see a F X = F (a.level X,Y) := by
  obtain ⟨v,hv,e⟩ := sight_turn ha g (sight_az ha ((sight_exists ha).mp ⟨_,g⟩))
  rw [see, ←e, h _ _ hv]

theorem Seam.chart (h : Seam a F) (ha : a.Regular w) {q} (hq : q ∈ a.band) :
    see a F (a.chart q) = F (a.x (q 2), a.a * q 3) := by
  rw [h.eval ha ⟨q,hq,rfl,rfl⟩, Ann.level, ha.pitch_chart hq]

theorem Seam.slide (h : Seam a F) (ha : a.Regular w) (t z : K) (X : Vec K) :
    see a F (AxK.shiftT t (AxK.rot z X)) = see a F X := by
  by_cases g : X ∈ a.tube
  · rw [h.eval ha (sight_slide ha (sight_az ha g) t z), Ann.level, ha.pitch_time, ha.pitch_rot]
    rfl
  have k : AxK.shiftT t (AxK.rot z X) ∉ a.tube := by
    change ¬ a.Wide (a.pitch _)
    rwa [ha.pitch_time, ha.pitch_rot]
  rw [see, see, az_off ha g, az_off ha k, Ann.level, ha.pitch_time, ha.pitch_rot]
  rfl

theorem Seam.time (h : Seam a F) (ha : a.Regular w) (t : K) (X : Vec K) :
    see a F (AxK.shiftT t X) = see a F X := by
  simpa only [rot_zero] using h.slide ha t 0 X

theorem Seam.rot (h : Seam a F) (ha : a.Regular w) (z : K) (X : Vec K) :
    see a F (AxK.rot z X) = see a F X := by
  simpa only [shift_zero] using h.slide ha 0 z X

theorem Seam.rev (h : Seam a F) (ha : a.Regular w)
    (e : ∀ x y, F (x,-y) = F (x,y)) (X : Vec K) :
    see a F (AxK.rev X) = see a F X := by
  by_cases g : X ∈ a.tube
  · rw [h.eval ha (sight_rev ha (sight_az ha g)), e, Ann.level, ha.pitch_rev]
    rfl
  have k : AxK.rev X ∉ a.tube := by
    change ¬ a.Wide (a.pitch _)
    rwa [ha.pitch_rev]
  rw [see, see, az_off ha g, az_off ha k, Ann.level, ha.pitch_rev]
  rfl

def Short (a : Ann K) (off : K) (F : K × K → K) : Prop :=
  ∀ x y, F (x,y) ≠ off → |a.atDepth x - a.p₀| < 0.4 * a.wide

variable {off : K}

theorem Short.away (g : Short a off F) (ha : a.Regular w)
    (h : 0.4 * a.wide ≤ |a.pitch X - a.p₀|) : see a F X = off := by
  by_contra k
  replace k := g _ _ k
  rw [Ann.level, a.atDepth_x ha.a.pos.ne'] at k
  exact k.not_ge h

private def frame (a : Ann K) (q : Vec K) : K × K := (a.x (q 2), a.a * q 3)

theorem Seam.lifts [Locate] (h : Seam a F) (ha : a.Regular w)
    (g : Short a off F) (hf : Lifts F) : Lifts (see a F) := by
  have tube : LiftsOn (see a F) a.tube := by
    have u : LiftsOn (frame a) a.band :=
      .pair (.mul (.const _) (.sub (.apply .id 2) (.const _)))
        (.mul (.const _) (.apply .id 3))
    exact ha.toRegular.liftsOn_tube
      ((hf.comp u (Set.mapsTo_univ _ _)).congr fun _ hq => (h.chart ha hq).symm)
  have u : Lifts (fun X => |a.pitch X - a.p₀|) :=
    (ha.pitch_lifts.sub (.const _)).abs
  apply LiftsOn.glue₂ (.lt u (.const a.wide)) (.lt (.const (0.4 * a.wide)) u)
  · intro X _
    rcases lt_or_ge |a.pitch X - a.p₀| a.wide with H | H
    · exact Or.inl H
    · exact Or.inr ((show 0.4 * a.wide < a.wide by kshore [ha.wide.pos]).trans_le H)
  · exact tube.mono (fun _ h => h.2)
  · exact (LiftsOn.const off).congr fun _ h => (g.away ha h.2.le).symm

/-! ## Moving -/

variable {p : ℝ}

private theorem small (ha : a.Regular w) (h : High p (X' - X)) :
    ∃ r, (∀ i, |X' i - X i| ≤ r) ∧ High (p-w) (100*r/a.len) := by
  refine ⟨∑ i, |X' i - X i|, fun i =>
    Finset.single_le_sum (fun j _ => abs_nonneg (X' j - X j)) (Finset.mem_univ i), ?_⟩
  refine High.div ?_ (Cove.pos_low ha.len)
  rw [←zero_add p]
  exact Price.mul_high (.ofNat _) (.sum fun i _ => (h.apply i).abs)

theorem pitch_high (ha : a.Regular w) (h : High p (X' - X)) :
    High (p-w) (a.pitch X' - a.pitch X) := by
  obtain ⟨r,hr,k⟩ := small ha h
  exact k.of_abs_le ((ha.pitch_lip X' X r hr).trans (le_abs_self _))

theorem price_a (ha : a.Regular w) : Price 0 a.a :=
  Price.one.of_le ha.a.pos.le ha.a_le

theorem level_high (ha : a.Regular w) (h : High p (X' - X)) :
    High (p-w) (a.level X' - a.level X) := by
  rw [Ann.level, Ann.level, Ann.x, Ann.x, ← mul_sub, sub_sub_sub_cancel_right]
  exact ((price_a ha).mul_high (pitch_high ha h)).mono (zero_add _).ge

def Safe (a : Ann K) (X : Vec K) : Prop :=
  |a.pitch X - a.p₀| ≤ 0.5 * a.wide

theorem Safe.tube (h : Safe a X) (ha : a.Regular w) : X ∈ a.tube :=
  h.trans_lt (by kshore [ha.wide.pos])

theorem pitch_lap (ha : a.Regular w) (h : High w (X' - X)) :
    LapEq a.wide (a.pitch X') (a.pitch X) :=
  .of_high ((pitch_high ha h).mono (sub_self _).ge) (Cove.pos_low ha.wide)

theorem Safe.near (h : Safe a X) (ha : a.Regular w)
    (k : High w (X' - X)) : X' ∈ a.tube := by
  unfold Safe at h
  change |a.pitch X' - a.p₀| < a.wide
  kshore [h, pitch_lap ha k, ha.wide.pos]

theorem branch (ha : a.Regular w) (hp : w ≤ p) {q} (hq : q ∈ a.band)
    (h' : X' ∈ a.tube) (k : High p (X' - a.chart q)) :
    ∃ q' ∈ a.band, a.chart q' = X' ∧ High (p-w) (q'-q) := by
  obtain ⟨r,hr,g⟩ := small ha k
  have hi := g.mono (sub_nonneg.mpr hp)
  obtain ⟨q',hq',e,b⟩ := ha.branch_near r hq h' hr
    ((div_lt_one ha.len.pos).mp (by kshore [lap_unit hi]))
  exact ⟨q',hq',e,high_pi_iff.mpr fun i =>
    g.of_abs_le ((b i).trans (le_abs_self _))⟩

theorem Safe.move (h : Safe a X) (ha : a.Regular w) (s : Sight a X Y)
    (hp : w ≤ p) (k : High p (X' - X)) :
    ∃ Y', Sight a X' Y' ∧ High (p-w) (Y'-Y) := by
  obtain ⟨q,hq,rfl,rfl⟩ := s
  obtain ⟨q',hq',e,g⟩ := branch ha hp hq (h.near ha (k.mono hp)) k
  refine ⟨_, ⟨_,hq',e,rfl⟩, ?_⟩
  rw [← mul_sub]
  exact ((price_a ha).mul_high (g.apply 3)).mono (zero_add _).ge

private theorem hol_chart [ArcTheory] (ha : a.Regular w)
    (hp : 0 ≤ p) (hf : UniformZ p F) (c : K × K)
    (h : a.Branch c X) :
    Hol (fun Y => F (frame a (a.unchart c Y))) (disc (w+p) X) := by
  have hu := ha.unchart_reg.slice (U := {z | a.Branch c z}) c (fun _ hz => hz)
  have ha0 : Price (-0) a.a := by simpa only [neg_zero] using price_a ha
  have j : ShiftRate w {z | a.Branch c z} (fun Y => frame a (a.unchart c Y)) :=
    ((((hu.apply 2).sub (.const _)).const_smul ha0 le_rfl).pair
      ((hu.apply 3).const_smul ha0 le_rfl)).mono (add_zero w).le
  exact (hf.hol _).comp ((j.mono (le_add_of_nonneg_right hp)).hol X h)
    (j.mapsTo_disc h hp)

theorem Seam.uniform [Locate] [ArcTheory] (h : Seam a F) (ha : a.Regular w)
    (g : Short a off F) (hp : 0 ≤ p) (hf : UniformZ p F) : UniformZ (w+p) (see a F) := by
  refine ⟨h.lifts ha g hf.lifts, fun X => ?_⟩
  by_cases k : Safe a X
  · obtain ⟨q,hq,rfl⟩ := ha.onto (k.tube ha)
    let c := (q 1, q 3)
    have b : a.Branch c (a.chart q) :=
      ⟨q,hq, by norm_num [c], by norm_num [c], rfl⟩
    refine (hol_chart ha hp hf c b).congr (fun Y hy => ?_)
    have hw := (mem_disc.mp hy).mono (le_add_of_nonneg_right hp)
    obtain ⟨q',hq',rfl,u⟩ := branch ha le_rfl hq (k.near ha hw) hw
    have near (i) : |q' i - q i| < 2 := by
      have v : High 0 (q' i - q i) := (u.apply i).mono (sub_self _).ge
      kshore [lap_unit v]
    dsimp only
    rw [ha.unchart_chart (c := c) hq' (near 1) (near 3), h.chart ha hq']
    rfl
  · refine (Hol.const off).congr (fun Y hy => (g.away ha (X := Y) ?_).symm)
    have v := pitch_lap ha ((mem_disc.mp hy).mono (le_add_of_nonneg_right hp))
    unfold Safe at k
    kshore [ha.wide.pos, k, v]

/-! ## Shortness and sights automatically in the shallow zone -/

theorem centered (ha : a.Regular w) {x : K} (hx : High w x) :
    |a.atDepth x - a.p₀| < 0.4 * a.wide := by
  have high : High 0 (x / a.a) :=
    (hx.div (Cove.pos_low ha.a)).mono (sub_self w).ge
  unfold Ann.atDepth
  kshore [lap_zero high (Cove.pos_low ha.wide), ha.wide.pos, ha.pdag,
    ha.quiet_small, ha.near_small]

theorem short_high (ha : a.Regular w)
    (g : ∀ x y, F (x,y) ≠ off → High w x) : Short a off F :=
  fun x y h => centered ha (g x y h)

theorem safe_high (ha : a.Regular w) (hx : High w (a.level X)) :
    Safe a X := by
  have := centered ha hx
  rw [Ann.level, a.atDepth_x ha.a.pos.ne'] at this
  unfold Safe
  kshore [ha.wide.pos, this]

theorem sight_high (ha : a.Regular w) (hx : High w (a.level X)) :
    Sight a X (az a X) :=
  sight_az ha (Cove.tube ha hx)

end Viewfinder

end

/-! ## Aperture cutoff -/

open ZoomCalc

open T.Glide

variable [Zoom]

open Viewfinder

section Drape

private theorem drape [Locate] [ArcTheory] [ElemTheory] {a : Ann K} {p w : ℝ}
    (ha : a.Regular w) (hp : 0 ≤ p)
    {φ : K → K} (uniform : UniformZ p φ) (range : ∀ y, φ y ∈ Set.Icc 0 1)
    (turn : ∀ y, ∀ {v}, Turn v → φ (y + a.a*v) = φ y)
    (rev : ∀ y, φ (-y) = φ y) :
    ∃ β, Draped a (p+2*w) φ β := by
  let d := a.wide * a.a
  let l := d / 8
  let u := d / 4
  let c := a.x a.p₀
  let F := fun r : K × K => Signals.slot l u (r.1 - c) * φ r.2
  have hd : 0 < d := mul_pos ha.wide.pos ha.a.pos
  have k : l < u := by unfold l u; kshore [hd]
  have g : Low w d :=
    ((Cove.pos_low ha.wide).mul (Cove.pos_low ha.a)).mono (zero_add _).le
  have span : Low w (u-l) := by
    rw [show u-l = d/8 by unfold u l; ring]
    exact (g.div (.ofNat _) (by norm_num)).mono (sub_zero _).le
  have short : Short a 0 F := by
    intro x y n
    have b := Signals.slot_support k (show Signals.slot l u (x-c) ≠ 0 from left_ne_zero_of_mul n)
    unfold c Ann.x u d at b
    unfold Ann.atDepth
    apply lt_of_mul_lt_mul_left _ ha.a.pos.le
    rw [← abs_of_pos ha.a.pos, ← abs_mul]
    -- simplify under the absolute value
    simp only [abs_of_pos ha.a.pos]
    rw [mul_sub, mul_add, mul_div_cancel₀ _ ha.a.pos.ne']
    kshore [b, ha.a.pos * ha.wide.pos]
  have seam : Seam a F :=
    fun _ _ _ hv => congrArg (_ * ·) (turn _ hv)
  have even : ∀ x y, F (x,-y) = F (x,y) :=
    fun _ _ => congrArg (_ * ·) (rev _)
  have b : Blind p φ := ⟨uniform, range⟩
  have mask : Blind (p+w) F :=
    (((Blind.slot span).sub_const c).fst.mono (le_add_of_nonneg_left hp)).mul
      (b.snd.mono (le_add_of_nonneg_right ha.width))
  refine ⟨see a F, ?_, fun _ => mask.range _, seam.time ha, seam.rot ha, seam.rev ha even,
    ?_, ?_, ?_⟩
  · rw [show p+2*w = w+(p+w) by ring]
    exact seam.uniform ha short (add_nonneg hp ha.width) mask.toUniformZ
  · intro X hn
    have h := short _ _ hn
    rw [Ann.level, a.atDepth_x ha.a.pos.ne'] at h
    exact h.trans (by kshore [ha.wide.pos])
  · intro q hq
    rw [seam.chart ha hq]
    exact mul_le_of_le_one_left (range _).1 (Signals.slot_range ..).2
  · intro q hq
    rw [seam.chart ha (ha.near_wide hq)]
    have h : |a.x (q 2) - c| ≤ l := by
      unfold c Ann.x l d
      unfold Spine.Near at hq
      kshore [(abs_lt.mp hq) * ha.a.pos, ha.wide.pos * ha.a.pos, ha.near_small * ha.a.pos]
    have u := Signals.slot_one k h
    dsimp only [F]
    rw [u, one_mul]

end Drape

section Aperture

open Signals Ultra Set

private def lo {R : Type} [Field R] (a : Ann R) (d : Dial R) (j : R) :=
  d.edge a j - 3 * d.Δ / 4

private def hi {R : Type} [Field R] (a : Ann R) (d : Dial R) (j : R) :=
  d.edge a j - d.Δ / 4

private def mask (a : Ann K) (d : Dial K) (j : K) (gap : K → K) (y : K) :=
  if a.orient < 0 then slot (lo a d j) (hi a d j) (gap y) else 1

private def rawSlot (l u x : ℝ) :=
  (1 - Real.smoothTransition ((x-l)/(u-l))) * (1 - Real.smoothTransition ((-x-l)/(u-l)))

private def rawMask (a : Ann ℝ) (d : Dial ℝ) (j : ℝ) (gap : ℝ → ℝ) (y : ℝ) :=
  if a.orient < 0 then rawSlot (lo a d j) (hi a d j) (gap y) else 1

private theorem readSlot {l u x : K} {a b y : Hy ℝ}
    (hl : Reads l a) (hu : Reads u b) (hx : Reads x y) (k : l < u) :
    Reads (slot l u x) (rawSlot a b y) :=
  let g : u-l ≠ 0 := sub_ne_zero.mpr k.ne'
  .mul (.sub .one (((hx.sub hl).div (hu.sub hl) g).smoothTransition))
    (.sub .one (((hx.neg.sub hl).div (hu.sub hl) g).smoothTransition))

variable {a : Ann K} {d : Dial K} {j : K} {gap : K → K} {p w : ℝ}

private theorem step (hd : 0 < d.Δ) : lo a d j < hi a d j := by
  unfold lo hi
  kshore [hd]

private theorem readMask (ha : a.Regular w) (hd : 0 < d.Δ)
    {r : Hy (Ann ℝ)} {u : Hy (Dial ℝ)} {t : Hy ℝ} {f : Hy (ℝ → ℝ)}
    (hr : a.Link r) (hu : Reads d u) (ht : Reads j t)
    (hg : a.orient = -1 → Models gap f) :
    Models (mask a d j gap) (rawMask r u t f) := by
  intro y _ z hz
  rcases ha.orient with k|k
  · have h : 0 < a.orient := k.symm ▸ one_pos
    rw [mask, ite_eq_right h.not_gt]
    exact Reads.one.congr ((Reads.zero.ev_lt hr.orient h).mono fun g =>
      (ite_eq_right g.not_gt).symm)
  have h : a.orient < 0 := by rw [k]; norm_num
  rw [mask, ite_eq_left h]
  have g := Dial.Renders.Δ hu
  have e : Reads (d.edge a j) (u.edge r t) :=
    .sub ((hr.a.mul hr.door).div (.ofNat _) (by norm_num)) (ht.mul g)
  have l : Reads (lo a d j) (lo r u t) :=
    e.sub ((Reads.mul (.ofNat _) g).div (.ofNat _) (by norm_num))
  have b : Reads (hi a d j) (hi r u t) :=
    e.sub (g.div (.ofNat _) (by norm_num))
  exact (readSlot l b (hg k trivial hz) (step hd)).congr
    ((hr.orient.ev_lt .zero h).mono fun n => (ite_eq_left n).symm)

theorem post_slot [ElemTheory] {P : K → Prop} {l r : K}
    (step : l < r) (span : Low p (r-l))
    (room : r + (r-l)/10 ≤ a.a * a.door / 2)
    (nearest : ∀ y, ∃ z, P z ∧ gap y = |y-z|)
    (near : ∀ {y z}, P z → |y-z| ≤ 4 * (a.a * a.door) → gap y = |y-z|)
    (lift : Lifts gap) :
    UniformZ p (fun y => slot l r (gap y)) := by
  have b := Blind.slot span
  refine ⟨b.lifts.comp lift (mapsTo_univ ..), fun x => ?_⟩
  by_cases h : ∃ y ∈ disc p x, slot l r (gap y) ≠ 0
  · obtain ⟨y,hy,hn⟩ := h
    obtain ⟨z,hz,e⟩ := nearest y
    have k := slot_support step hn
    rw [e, abs_abs] at k
    apply ((b.sub_const z).hol x).congr
    intro u hu
    have move : High p (u-y) :=
      (sub_sub_sub_cancel_right u y x) ▸ (mem_disc.mp hu).sub (mem_disc.mp hy)
    have close : |u-z| ≤ 4 * (a.a * a.door) := by
      kshore [lap_zero move span, k, step, room]
    dsimp only
    rw [near hz close, slot_abs]
  · exact (Hol.const 0).congr fun y hy =>
      (not_ne_iff.mp fun g => h ⟨y,hy,g⟩).symm

private theorem uniform [ElemTheory] {P : K → Prop}
    (hd : 0 < d.Δ) (hj : 0 ≤ j) (hD : Low p d.Δ)
    (nearest : ∀ y, ∃ z, P z ∧ gap y = |y-z|)
    (near : ∀ {y z}, P z → |y-z| ≤ 4 * (a.a * a.door) → gap y = |y-z|)
    (lift : Lifts gap) :
    UniformZ p (fun y => slot (lo a d j) (hi a d j) (gap y)) := by
  have span : Low p (hi a d j - lo a d j) := by
    rw [show hi a d j - lo a d j = d.Δ / 2 by unfold lo hi; ring]
    exact (hD.div (.ofNat _) (by norm_num)).mono (sub_zero _).le
  apply post_slot (step hd) span _ nearest near lift
  unfold lo hi Dial.edge
  kshore [hj * hd,hd]

private theorem visor [ElemTheory]
    (ha : a.Regular w) (ps : Posts a)
    (hd : 0 < d.Δ) (hD : Low p d.Δ) (hj : 0 ≤ j) :
    Visor d a j p (mask a d j (apGap a)) := by
  unfold mask
  by_cases h : a.orient < 0
  swap
  · have r : a.orient = 1 :=
      ha.orient.resolve_right (fun e => h (by rw [e]; norm_num))
    simp only [ite_eq_right h]
    exact ⟨⟨.const _, fun _ => .const _⟩, fun _ => ⟨zero_le_one, le_rfl⟩,
      fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => Or.inl r⟩
  simp only [ite_eq_left h]
  refine ⟨uniform hd hj hD ps.nearest ps.near ps.lifts, fun _ => slot_range ..,
    fun _ _ hv => congrArg _ (ps.turn _ hv), fun _ => congrArg _ (ps.rev _), ?_, ?_⟩
  · intro y g
    apply slot_one (step hd)
    obtain ⟨_,_,e⟩ := ps.nearest y
    rw [abs_of_nonneg (e.symm ▸ abs_nonneg _)]
    rcases (ps.ap _ _ _).mp g with k | k
    · kshore [h, k]
    specialize k (1/4) (by norm_num)
    unfold Dial.edge at k
    unfold lo Dial.edge
    kshore [k]
  · intro y g
    rw [ps.ap]
    right
    intro r hr
    have k := slot_support (step hd) g
    unfold hi at k
    have p : 0 < K.real r := (map_zero K.real) ▸ K.real_strictMono hr
    kshore [hd, k, p * hd]

end Aperture

omit [Zoom] in
theorem makeVisor [Locate] [ArcTheory] [ElemTheory] [PostTheory] : VisorTheory where
  visor := by intro _ _ _ _ _ ha _ hd hD _ hj; exact ⟨_, visor ha (PostTheory.posts ha) hd hD hj⟩
  decoder := by
    obtain ⟨f,hf⟩ := PostTheory.reader
    refine ⟨fun a d j => rawMask a d j (f a), ?_⟩
    intro _ _ _ _ _ ha _ hd hD _ hj _ _ _ hr hu ht
    exact ⟨_, visor ha (PostTheory.posts ha) hd hD hj,
      readMask ha hd hr hu ht (fun _ => hf ha hr)⟩
  drape := drape

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.makeVisor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
