module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutGrid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The stencil

Seed velocities, addressing rules, program design with palette of sizes,
and collision geometry through a scheduled snapshot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

/-!
# Seed template

One standard planar seed suffices uniformly. We need velocities
in a narrow positive range, and also nonzero cubic moment
(for polarization calculations).
-/

section

open ZoomCalc Set RoadRates
open J hiding Plane
open Pencil (Plane)
open Geo (MeridianTheory Short)
open scoped Matrix

variable [Request] [Design]

open Filter Topology

abbrev band := Ioo (2 : ℝ) 2.25

omit [Request] [Design] in
private theorem model {n : ℕ} (l : 4 ≤ n) :
    ∃ u w : Fin n → ℝ, Gen.Balance u w ∧ Function.Injective u ∧
      (∀ i, u i ∈ band) ∧ ∑ i, w i * u i ^ 3 ≠ 0 := by
  obtain ⟨d,rfl⟩ : ∃ d, n = d+4 := ⟨n-4,by omega⟩
  let h := (0.01 : ℝ) / (d+4)
  have p : 0 < h := by unfold h; positivity
  let u (i : Fin (d+4)) := 2.1 + h * (i : ℕ)
  let w : Fin (d+4) → ℝ := Fin.cons (-1) (Fin.cons 3 (Fin.cons (-3) (Fin.cons 1 0)))
  refine ⟨u,w,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · simp [w,Fin.sum_univ_succ]
  · simp [w,u,Fin.sum_univ_succ]; karith
  · simp [w,u,Fin.sum_univ_succ]; karith
  · intro i j e
    unfold u at e
    exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ p.ne' (add_left_cancel e)))
  · intro i
    have a : 0 ≤ h * (i : ℕ) := by positivity
    have z : ((i : ℕ) : ℝ) < d+4 := by exact_mod_cast i.isLt
    have b : h * (i : ℕ) < 0.01 :=
      (mul_lt_mul_of_pos_left z p).trans_eq (div_mul_cancel₀ _ (by positivity))
    unfold u
    constructor <;> karith [a,b]
  · rw [show ∑ i, w i * u i ^ 3 = 6*h^3 by simp [w,u,Fin.sum_univ_succ]; karith]
    positivity

theorem count_large : 6 ≤ count := by eprice []

omit [Request] [Design] in
theorem separate {I : Type} [Finite I] {f : I → ℝ} (h : Function.Injective f) :
    ∃ M : ℕ, 2 ≤ (M : ℝ) ∧ ∀ i j, i ≠ j → 1 ≤ M * |f i - f j| := by
  obtain ⟨x,b⟩ := (finite_range (fun p : I × I => 1 / |f p.1 - f p.2|)).bddAbove
  obtain ⟨M,l⟩ := exists_nat_gt (max 2 x)
  exact ⟨M,(le_max_left _ _).trans l.le,fun i j e =>
    (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (h.ne e)))).mp
      ((b ⟨(i,j),rfl⟩).trans ((le_max_right _ _).trans l.le))⟩

structure Seed where
  vel : Index → ℝ
  weight : Index → ℝ
  physical : Gen.Physical vel weight
  cubic : ∑ i, weight i * vel i ^ 3 ≠ 0
  band (i) : vel i ∈ band
  rule : Rule
  gap {i j} : i ≠ j → 1 ≤ rule.factor * |vel i - vel j|

theorem seed_exists [Gen.Planar] : Nonempty Seed := by
  obtain ⟨u,w,B,I,R,C⟩ := model (show 4 ≤ count by eprice [])
  have f := Gen.Planar.physical (by rw [Fintype.card_fin,count]; exact even_two_mul _)
    (by rw [Fintype.card_fin]; exact count_large) B
    (by rw [Finset.card_image_of_injective _ I,Finset.card_univ,Fintype.card_fin]; eprice [])
  have room : ∀ᶠ z in 𝓝 (u,w), ∀ i, z.1 i ∈ band :=
    eventually_all.mpr fun i =>
      ((continuous_apply i).comp continuous_fst).continuousAt (isOpen_Ioo.mem_nhds (R i))
  have cub : ContinuousAt (fun z => ∑ i, z.2 i * z.1 i ^ 3) (u,w) := by fun_prop
  obtain ⟨_,g,r,b⟩ := (f.and_eventually (room.and (cub.eventually_ne C))).exists
  obtain ⟨M,l,m⟩ := separate g.distinct
  exact ⟨⟨_,_,g,b,r,⟨M,by karith [l]⟩,m _ _⟩⟩

theorem Seed.shade (b : Seed) (R : Type) [Finite R] :
    ∃ t : R → ℝ, (∀ i, t i ∈ Icc 0 (1/4)) ∧
      Function.Injective (fun p : R × Index => b.vel p.2 + t p.1) := by
  let x := (1/4) / b.rule.factor
  have a := b.rule.enough
  have p : 0 < b.rule.factor := zero_lt_one.trans_le a
  let : Infinite (Icc 0 x) :=
    (Icc_infinite (show 0 < x from div_pos (by norm_num) p)).to_subtype
  obtain ⟨i⟩ := nonempty_embedding_nat R
  let f := i.trans (Infinite.natEmbedding (Icc 0 x))
  have hi : x ≤ 1/4 := (div_le_iff₀ p).mpr (by karith [a])
  refine ⟨fun r => (f r).val, fun r => ⟨(f r).property.1,(f r).property.2.trans hi⟩,?_⟩
  rintro ⟨r,m⟩ ⟨s,n⟩ e
  dsimp only at e
  by_cases h : m = n
  · subst n; exact Prod.ext (f.injective (Subtype.ext (add_left_cancel e))) rfl
  have d : |b.vel m-b.vel n| ≤ x := by
    rw [abs_le]
    constructor <;> karith [e,(f r).property.1,(f r).property.2,(f s).property.1,(f s).property.2]
  linarith only [(le_div_iff₀' p).mp d,b.gap h]

theorem Seed.physical_on (b : Seed) (S) : Gen.Physical b.vel b.weight S :=
  { b.physical with
    longitudinal := fun z _ => b.physical.longitudinal z trivial
    transverse := fun z _ => b.physical.transverse z trivial }

variable [Zoom] [Forecast]

structure Stencil (c : Chance) extends Seed where
  colors : ℕ
  many : 1000 * rule.width c.wall ≤ colors
  tilt : Face c × Fin colors → ℝ
  tone (r) : tilt r ∈ Icc 0 (1/4)
  M : ℕ
  base : 2 ≤ (M : ℝ)
  split {r s i j} : (r,i) ≠ (s,j) →
    1 ≤ M * |(vel i + tilt r) - (vel j + tilt s)|

theorem stencil_exists [Gen.Planar] (c : Chance) : Nonempty (Stencil c) := by
  obtain ⟨b⟩ := seed_exists
  obtain ⟨C,u⟩ := exists_nat_ge (1000*b.rule.width c.wall)
  obtain ⟨t,h,i⟩ := b.shade (Face c × Fin C)
  obtain ⟨M,l,m⟩ := separate i
  exact ⟨⟨b,C,u,t,h,M,l,m _ _⟩⟩

namespace Stencil
variable {c : Chance} (s : Stencil c)

theorem many_pos : 1 ≤ (s.colors : ℝ) := by
  karith [s.rule.width_lower c.wall,s.many]

instance : NeZero s.colors := ⟨(show 0 < s.colors by exact_mod_cast zero_lt_one.trans_le s.many_pos).ne'⟩

abbrev Role := Face c × Fin s.colors

def pitch (r : s.Role) i := s.vel i + s.tilt r
def note (r : s.Role) i := K.real (s.pitch r i)

theorem color : (1 : K) ≤ s.colors := by
  simpa using K.real_strictMono.monotone s.many_pos

theorem rank : (2 : K) ≤ s.M := by
  simpa only [map_ofNat,map_natCast] using K.real_strictMono.monotone s.base

theorem pitch_bounds (r i) : s.pitch r i ∈ Icc 2 (5/2) := by
  unfold pitch
  constructor <;> karith [(s.band i).1,(s.band i).2,(s.tone r).1,(s.tone r).2]

theorem note_bounds (r i) : s.note r i ∈ Icc 2 (5/2) :=
  ⟨by simpa [note,map_ofNat] using K.real_strictMono.monotone (s.pitch_bounds r i).1,
    by simpa [note,map_ofNat] using K.real_strictMono.monotone (s.pitch_bounds r i).2⟩

theorem apart {r t i j} (n : (r,i) ≠ (t,j)) :
    1 ≤ s.M * |s.note r i - s.note t j| := by
  have d : 1 ≤ s.M * |s.pitch r i - s.pitch t j| := s.split n
  have e := K.real_strictMono.monotone d
  simpa [note,abs_eq_max_neg,K.real_strictMono.monotone.map_max] using e

theorem shade_ne {r t} (n : r ≠ t) : s.tilt r ≠ s.tilt t := by
  intro e
  have d := s.split (show (r,lead) ≠ (t,lead) from (by simp [n]))
  rw [e,sub_self,abs_zero,mul_zero] at d
  exact not_le_of_gt zero_lt_one d

end Stencil
end

/-!
# Division of integer addresses

Elementary Euclidean divisions, and the stencil block, role and
offset.
-/

section

open ZoomCalc Set RoadRates
open J hiding Plane
open Pencil (Plane)
open Geo (MeridianTheory Short)
open scoped Matrix

variable [Zoom]

open ZoomCalc.LiftsOn renaming id → lid

theorem zadd_le {x y : Zed} (h : x < y) : x+1 ≤ y := x.int.add_one_le y.int h

theorem zsep {x y : Zed} (h : x ≠ y) : 1 ≤ |x-y| := by
  simpa using zadd_le (abs_pos.mpr (sub_ne_zero.mpr h))

theorem zsep_val {x y : Zed} (h : x ≠ y) : 1 ≤ |x.val-y.val| := by
  simpa only [Zed.val_one,Zed.val_abs,Zed.val_sub] using (Zed.val_le.mpr (zsep h))

def quo (n x : Zed) := Zed.floor (x.val/n.val)

def rem (n x : Zed) := x - quo n x * n

theorem split_z (n x : Zed) : quo n x * n + rem n x = x := add_sub_cancel ..

theorem remainder {n} (p : 0 < n) (x) : rem n x ∈ Ico 0 n := by
  have m : (0:K) < n.val := p
  have a := (le_div_iff₀ m).mp (K.floor_le (x.val / n.val))
  have b := (div_lt_iff₀ m).mp (K.lt_floor_add_one (x.val / n.val))
  rw [add_mul,one_mul] at b
  exact ⟨sub_nonneg.mpr a,sub_lt_iff_lt_add'.mpr b⟩

variable {n x y : Zed}

theorem zdvd_abs (p : 0 < n) {a : Zed} (b : |a*n| < n) : a = 0 := by
  rw [abs_mul,abs_of_pos p] at b
  by_contra e
  exact not_lt_of_ge (by
    simpa using mul_le_mul_of_nonneg_right (zadd_le (abs_pos.mpr e)) p.le) b

theorem residue_inj (e : rem n x = rem n y) (b : |x-y| < n) : x = y := by
  have p := (abs_nonneg _).trans_lt b
  rw [← split_z n x, ← split_z n y,e,add_sub_add_right_eq_sub,← sub_mul] at b
  rw [← split_z n x, ← split_z n y,e,sub_eq_zero.mp (zdvd_abs p b)]

theorem quo_unique (p : 0 < n) (h : x - y*n ∈ Ico 0 n) : quo n x = y := by
  obtain ⟨a,b⟩ := remainder p x
  refine sub_eq_zero.mp (zdvd_abs p ?_)
  unfold rem at a b
  rw [sub_mul,abs_lt]
  constructor <;> linarith only [h.1,h.2,a,b]

theorem residue_shift (p : 0 < n) (a x) : rem n (a*n+x) = rem n x := by
  have e : quo n (a*n+x) = a + quo n x :=
    quo_unique p (by rw [add_mul,add_sub_add_left_eq_sub]; exact remainder p x)
  rw [rem,e,add_mul,add_sub_add_left_eq_sub]; rfl

theorem residue_add (p : 0 < n) (x y) : rem n (rem n x + y) = rem n (x+y) := by
  conv_rhs => rw [← split_z n x,add_assoc,residue_shift p]

theorem lifts_val : Lifts Zed.val := Zed.lifts_val_iff.mpr lid

theorem lifts_quo (p : 0 < n) : Lifts (quo n) := by
  have m : (0:K) < n.val := p
  obtain ⟨z,l,b⟩ := rounded (lifts_val.div (.const n.val) (fun _ _ => m.ne'))
  refine ((Zed.lifts_le (l.mul (.const n)) lid).if_then_else
    l (l.sub (.const 1))).congr ?_
  intro x _
  obtain ⟨a,b⟩ := abs_le.mp (b x)
  rw [le_sub_iff_add_le, le_div_iff₀ m] at a
  rw [sub_le_iff_le_add, div_le_iff₀ m] at b
  have r : |x-z x*n| < n := by
    rw [abs_lt]
    change (-(n.val) < x.val - (z x).val*n.val) ∧
      (x.val - (z x).val*n.val < n.val)
    constructor <;> karith [a,b,m]
  dsimp only
  split
  next e => exact (quo_unique p ⟨sub_nonneg.mpr e,(abs_lt.mp r).2⟩).symm
  next e =>
    symm
    refine quo_unique p ?_
    rw [sub_mul,one_mul]
    constructor <;> linarith only [lt_of_not_ge e,abs_lt.mp r]

theorem lifts_rem (p : 0 < n) : Lifts (rem n) :=
  lid.sub ((lifts_quo p).mul (.const n))

theorem small_z {u : Zed} (h : 0 ≤ u) {m : ℕ} (l : u < m) : ∃ i : Fin m, (i : ℕ) = u := by
  induction m with
  | zero => simp at l; exact (not_lt_of_ge h l).elim
  | succ m ih =>
    rw [Nat.cast_succ] at l
    rcases lt_trichotomy u (m : Zed) with a|a|a
    · obtain ⟨i,e⟩ := ih a
      exact ⟨i.castSucc,e⟩
    · exact ⟨Fin.last _,a.symm⟩
    · exact (not_lt_of_ge (zadd_le a) l).elim

open Ultra

omit [Zoom] in
theorem standard_pi {I B : Type} [Finite I] [Reps B B] [StandardZ B] :
    StandardZ (I → B) := by
  constructor
  intro a x
  simp only [funext_iff]
  exact (forall_congr' (fun _ => StandardZ.reads_iff)).trans Filter.eventually_all.symm

def dye (m : ℕ) [NeZero m] (x : Zed) : Fin m :=
  Classical.epsilon fun i => (i : ℕ) = rem m x

theorem nat_pos (m : ℕ) [NeZero m] : (0 : Zed) < m := by exact_mod_cast NeZero.pos m

theorem dye_val (m : ℕ) [NeZero m] (x) : (dye m x : ℕ) = rem m x :=
  let b := remainder (nat_pos m) x
  Classical.epsilon_spec (small_z b.1 b.2)

theorem lifts_dye (m : ℕ) [NeZero m] : Lifts (dye m) := by
  let : StandardZ (Fin m → Prop) := standard_pi
  exact (LiftsOn.pi (fun i : Fin m => (LiftsOn.const ((i : ℕ) : Zed)).eq (lifts_rem (nat_pos m)))).standard
    Classical.epsilon

theorem dyed {m : ℕ} [NeZero m] (e : dye m x = dye m y) (b : |x-y| < m) : x = y :=
  residue_inj (n := m) (by rw [← dye_val,← dye_val,e]) b

def tall (p : ℝ) : Zed := ⟨height p,height_int p⟩

theorem tall_val (p) : (tall p).val = height p := rfl

theorem tall_pos (p) : 0 < tall p := height_pos p

variable [Request] [Design] [Forecast] {c : Chance}

abbrev mesh (c : Chance) := tall (raster c)

namespace Address

def block (a : Address c) := quo (mesh c) a.2
def slot (a : Address c) := rem (mesh c) a.2
def offset (a : Address c) := a.slot.val / N c

theorem decompose (a : Address c) : a.block * mesh c + a.slot = a.2 := split_z ..

theorem lifts_block : Lifts (block (c := c)) :=
  lid.snd.post (lifts_quo (tall_pos _))

theorem lifts_slot : Lifts (slot (c := c)) :=
  lid.snd.post (lifts_rem (tall_pos _))

theorem lifts_offset : Lifts (offset (c := c)) :=
  (lifts_slot.post lifts_val).div (.const _) (fun _ _ => (height_pos _).ne')

theorem coord (a : Address c) :
    a.2.val * step c / c.dSlope = a.block.val + a.offset := by
  have e := congrArg Zed.val a.decompose
  change a.block.val * N c + a.slot.val = a.2.val at e
  rw [← e,step,offset]
  field_simp [(mon_pos c.dWidth).ne',(height_pos (raster c)).ne']

theorem zone (a : Address c) : a.offset ∈ Ico 0 1 :=
  let h := remainder (tall_pos (raster c)) a.2
  ⟨div_nonneg h.1 (height_pos _).le,(div_lt_one (height_pos _)).mpr h.2⟩

end Address

namespace Stencil
variable (s : Stencil c)

def role (a : Address c) : s.Role := (a.1,dye s.colors a.slot)
def shift (a) := K.real (s.tilt (s.role a)) + a.offset

theorem lifts_role : Lifts s.role :=
  lid.fst.pair (Address.lifts_slot.post (lifts_dye _))

theorem lifts_shift : Lifts s.shift :=
  (s.lifts_role.standard (fun r => K.real (s.tilt r))).add Address.lifts_offset

theorem shift_price (a) : Price 0 (s.shift a) :=
  (Price.real _).add (Price.one.of_le a.zone.1 a.zone.2.le)

theorem split_twin {x y} (n : x ≠ y) (t) :
    Low 0 (s.shift (x,t) - s.shift (y,t)) := by
  rw [shift,shift,show Address.offset (c := c) (x,t) = Address.offset (y,t) from rfl,
    add_sub_add_right_eq_sub, ← map_sub]
  exact (ExactPrice.real (sub_ne_zero.mpr (s.shade_ne
    (fun e => n (congrArg Prod.fst e))))).low

/-- Cutoff for near scene velocity. -/
def cut := 100*s.M

/-- Range in blocks for near scenes. -/
def span := 8*s.cut

def period := 2*s.span

/-- Key = block residue, role and slot. -/
abbrev Key := Zed × s.Role × Zed

def key (a : Address c) : s.Key :=
  (rem s.period a.block,s.role a,a.slot)

theorem period_pos : 0 < s.period := by
  have p : 0 < s.M := by exact_mod_cast (show (0 : K) < s.M from zero_lt_two.trans_le s.rank)
  unfold period span cut
  positivity

instance : NeZero s.period := ⟨s.period_pos.ne'⟩

theorem lifts_key : Lifts s.key :=
  (Address.lifts_block.post (lifts_rem (nat_pos _))).pair (s.lifts_role.pair Address.lifts_slot)

theorem inj {a b} (e : s.role a = s.role b) (x : a.block = b.block) (y : a.slot = b.slot) :
    a = b :=
  Prod.ext (congrArg (fun r : s.Role => r.1) e) (by rw [← a.decompose, ← b.decompose,x,y])

theorem color_inj {a b} (e : s.role a = s.role b) (x : a.block = b.block)
    (d : |a.slot.val - b.slot.val| < s.colors) : a = b :=
  s.inj e x (dyed (congrArg Prod.snd e) (Zed.val_lt.mp (by
    rwa [Zed.val_abs,Zed.val_sub,Zed.val_natCast])))

theorem key_inj {a b} (e : s.key a = s.key b) (x : |a.block - b.block| ≤ s.span) : a = b := by
  simp only [key,Prod.mk.injEq] at e
  refine s.inj e.2.1 (residue_inj e.1 (x.trans_lt ?_)) e.2.2
  have p := nat_pos s.period
  rw [period,Nat.cast_mul,Nat.cast_ofNat] at *
  linarith only [p]

end Stencil

/-! ## Two size scales -/

abbrev fine (c : Chance) := 0.068*c.ω
abbrev fee (c : Chance) := 0.0001*c.ω
abbrev fineRange (c : Chance) := tall (0.066*c.ω)

/-- Secondary correction separates remote counter-propagating legs. -/
def shim (c : Chance) (x : Zed) := mon (fine c) * (rem (fineRange c) x).val

theorem lifts_shim : Lifts (shim c) :=
  (LiftsOn.const _).mul ((lifts_rem (tall_pos _)).post lifts_val)

theorem fine_range_exact : ExactPrice (-(0.066*c.ω)) (fineRange c).val :=
  height_exact (by eprice [c.y.pos])

theorem shim_price (x) : Price (0.002*c.ω) (shim c x) :=
  let b := remainder (n := fineRange c) (tall_pos _) x
  ((Price.mon (fine c)).mul (fine_range_exact.price.of_le b.1 b.2.le)).mono
    (by unfold fine; linarith)

theorem shim_gap (n : x ≠ y) (d : |x-y| < fineRange c) :
    Low (fine c) (shim c x - shim c y) := by
  have e : rem (fineRange c) x ≠ rem (fineRange c) y := fun h => n (residue_inj h d)
  have g := ExactPrice.one.low.of_abs_le ((abs_one.le).trans (zsep_val e))
  rw [shim,shim,← mul_sub]
  simpa only [add_zero] using (ExactPrice.mon (fine c)).low.mul g

structure Palette (c : Chance) extends Stencil c where
  paint : toStencil.Key → K
  portable : Lifts paint
  light (k) : Price (fee c) (paint k-1)
  sep (k l) : paint k ≠ paint l → Low (2*fee c) (paint k - paint l)

namespace Palette
variable (b : Palette c)

def shade (a) := b.paint (b.key a)

abbrev program : Program c where
  rule := b.rule
  vel := b.vel
  weight := b.weight
  size a := b.shade a + shim c a.block
  shift := b.shift

theorem u (a i) : b.program.u a i = b.note (b.role a) i + a.offset := by
  rw [Stencil.note,Stencil.pitch,map_add,add_assoc]
  rfl

theorem bounds (a i) : b.program.u a i ∈ Icc 2 4 := by
  rw [b.u]
  have h := b.note_bounds (b.role a) i
  constructor <;> karith [a.zone.1,a.zone.2,h.1,h.2]

theorem shade_exact (a) : ExactPrice 0 (b.shade a) := by
  have h : High 0 (b.shade a - 1) := (b.light _).high (by eprice [c.y.pos])
  zprice [h]

theorem close (a) : Price (0.002*c.ω) (b.program.size a - b.shade a) := by
  change Price _ (_ + _ - _)
  rw [add_sub_cancel_left]
  exact shim_price _

theorem soft (a) : High 0 (b.program.size a - 1) :=
  ((b.close a).high (by eprice [c.y.pos])).sub_trans
    ((b.light _).high (by eprice [c.y.pos]))

theorem size_gap {a d : Address c} (n : a.block ≠ d.block) (e : |a.block - d.block| < fineRange c) :
    Low (fine c) (b.program.size a - b.program.size d) := by
  change Low _ (b.shade a + _ - (b.shade d + _))
  by_cases h : b.shade a = b.shade d
  · rw [h,add_sub_add_left_eq_sub]
    exact shim_gap n e
  · have l : Low (2*fee c) (b.shade a - b.shade d) := b.sep _ _ h
    rw [add_sub_add_comm]
    have p := ((shim_price (c := c) a.block).sub (shim_price d.block)).high
      (show 2*fee c < _ by eprice [c.y.pos])
    exact (by zprice [l,p] : Low (2*fee c) _).mono (by eprice [c.y.pos])

theorem ok : b.program.Ok where
  physical := b.physical_on _
  cubic := b.cubic
  size a := by zprice [b.soft a]
  shift := b.shift_price
  span a i := Icc_subset_Icc (by norm_num) (by norm_num) (b.bounds a i)
  gap := b.gap
  split := b.split_twin
  lift_size := (b.lifts_key.post b.portable).add (Address.lifts_block.post lifts_shim)
  lift_shift := b.lifts_shift

end Palette
end

/-!
# Stencil geometry

Analysis of collisions in one snapshot: sparsity, slope
separation, classification into near scenes and far scenes,
and block bounds in near scenes.
-/

open ZoomCalc Set RoadRates
open J hiding Plane
open Pencil (Plane)
open Geo (MeridianTheory Short)
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]

structure Scene extends Site where
  b : Palette c
  d : toSite.Txn → Address c
  fit : toSite.Fit b.program d
  p : toSite.Print
  tight : p.Tight

namespace Scene
variable (z : Scene)

abbrev Hit := z.p.Hit
abbrev V := z.p.velocity
abbrev U (l : z.Leaf) := z.u l.1 l.2
abbrev X (l : z.Leaf) := z.p.X (z.stop l.1)
abbrev role (l : z.Leaf) := z.b.role (z.d l.1)
abbrev block (l : z.Leaf) := (z.d l.1).block
abbrev note (l : z.Leaf) := z.b.note (z.role l) l.2
abbrev lock (l : z.Leaf) := z.b.key (z.d l.1)

variable {l j : z.Leaf}

theorem at_least (l) : 2 ≤ z.note l := (z.b.note_bounds _ _).1
theorem at_most (l) : z.note l ≤ 5/2 := (z.b.note_bounds _ _).2

theorem note_spread (l j) : |z.note l - z.note j| ≤ 1/2 := by
  rw [abs_le]
  constructor <;> karith [z.at_least l,z.at_least j,z.at_most l,z.at_most j]

theorem U_eq (l) : z.U l = z.note l + (z.d l.1).offset :=
  (z.fit.u _ _).trans (z.b.u ..)

theorem bounds (l) : z.U l ∈ Icc 2 4 := by
  rw [U,z.fit.u]
  exact z.b.bounds _ _

theorem intercept (l) :
    z.V l + (z.block l).val - z.note l =
      (z.p.angle l.1 + (z.d l.1).2.val * step z.c) / z.c.dSlope := by
  change z.U l + _ + _ - _ = _
  rw [z.U_eq,add_div,(z.d _).coord]
  unfold block; abel

theorem line (p : z.Hit l) (q : z.Hit j) :
    z.V l + (z.block l).val - z.note l = z.V j + (z.block j).val - z.note j := by
  rw [z.intercept,z.intercept,(z.fit.pairing z.p p q).seat]

theorem depth_same (p : z.Hit l) (q : z.Hit j)
    (e : (z.role l).1.1 = (z.role j).1.1) : z.X l = z.X j :=
  congrArg z.p.X ((z.fit.pairing z.p p q).stop e)

theorem txn_same (p : z.Hit l) (q : z.Hit j) : z.d l.1 = z.d j.1 → l.1 = j.1 :=
  (z.fit.pairing z.p p q).inj

theorem residual (p : z.Hit l) : |z.X l + (z.V l)^2 - (z.U l)^2| ≤ z.margin := p.error

def ink := K.real (z.rule.width z.c.wall)

theorem margin_eq : z.margin = 12 * z.ink * grain z.c := rfl

theorem ink_pos : 0 < z.ink := by
  have p : 0 < z.rule.width z.c.wall :=
    (by norm_num : (0:ℝ)<10000).trans_le (z.rule.width_lower _)
  simpa only [ink,map_zero] using K.real_strictMono p

theorem margin_pos : 0 < z.margin :=
  mul_pos (mul_pos (by norm_num) z.ink_pos) (mon_pos _)

theorem margin_exact : ExactPrice (raster z.c) z.margin := by
  have e : ExactPrice 0 z.ink :=
    ExactPrice.real ((map_ne_zero_iff _ K.real_strictMono.injective).mp z.ink_pos.ne')
  rw [z.margin_eq]
  zprice [e]

theorem slim : z.margin < 1 := by
  have e := (z.margin_exact.price.high (raster_pos _)).abs_lt ExactPrice.one.low
  rwa [abs_of_pos z.margin_pos,abs_one] at e

theorem color : 8 * z.margin * N z.c < z.b.colors := by
  have b : 1000 * z.ink ≤ z.b.colors := by
    rw [ink,z.fit.rule]
    simpa only [map_mul,map_ofNat,map_natCast] using K.real_strictMono.monotone z.b.many
  have e : z.ink * (N z.c * grain z.c) ≤ z.ink * 2 :=
    mul_le_mul_of_nonneg_left (height_le (raster_pos _)) z.ink_pos.le
  rw [z.margin_eq]
  karith [b,e,z.ink_pos]

omit [Request] [Design] [Forecast] in
theorem tug {x y : K} (a : 0 ≤ x) (b : 1 ≤ y) : |x-y| ≤ |x^2-y^2| := by
  rw [sq_sub_sq,abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _)
    ((by karith [a,b] : 1 ≤ x+y).trans (le_abs_self _))

theorem unique (p : z.Hit l) (q : z.Hit j) (r : z.role l = z.role j)
    (i : l.2 = j.2) (k : z.block l = z.block j) : l = j := by
  have n : z.note l = z.note j := by rw [note,r,i]
  have v := z.line p q
  rw [k,n] at v
  have w : z.V l = z.V j := add_right_cancel (sub_left_inj.mp v)
  have d := z.depth_same p q (by rw [r])
  have e : |z.U l - z.U j| ≤ 2*z.margin := by
    apply (tug (zero_lt_two.le.trans (z.bounds l).1)
      (one_le_two.trans (z.bounds j).1)).trans
    have a := abs_le.mp (z.residual p)
    rw [d,w] at a
    rw [abs_le]
    constructor <;> karith [a,abs_le.mp (z.residual q)]
  have a : 0 < N z.c := height_pos _
  rw [z.U_eq,z.U_eq,n,add_sub_add_left_eq_sub,Address.offset,Address.offset,
    ← sub_div,abs_div,abs_of_pos a,div_le_iff₀ a] at e
  refine Prod.ext (z.txn_same p q (z.b.color_inj r k (e.trans_lt ?_))) i
  karith [z.color,mul_pos z.margin_pos a]

theorem separate (p : z.Hit l) (q : z.Hit j) (n : l ≠ j) :
    1 ≤ z.b.M * |z.V l - z.V j| := by
  have e := z.line p q
  by_cases h : z.block l = z.block j
  · rw [h] at e
    rw [show z.V l - z.V j = z.note l - z.note j by karith [e]]
    exact z.b.apart (fun a => n (z.unique p q (congrArg Prod.fst a) (Prod.mk.inj a).2 h))
  · have d : 1/2 ≤ |z.V l - z.V j| := by
      have a := abs_le.mp (z.note_spread l j)
      rw [le_abs]
      rcases le_abs.mp (zsep_val h) with b|b
      · right; karith [a,b,e]
      · left; karith [a,b,e]
    exact (show (1:K) ≤ 2*(1/2) by norm_num).trans
      (mul_le_mul_of_nonneg z.b.rank d zero_le_two (by norm_num))

theorem velocity_gap (p : z.Hit l) (q : z.Hit j) (n : l ≠ j) :
    Low 0 (z.V l - z.V j) := by
  have a : (0 : K) < z.b.M := zero_lt_two.trans_le z.b.rank
  have d := (div_le_iff₀' a).mpr (z.separate p q n)
  rw [← sub_zero (0 : ℝ)]
  refine (ExactPrice.one.low.div (Price.natCast _) a.ne').of_abs_le ?_
  rw [abs_of_pos (div_pos zero_lt_one a)]
  exact d

theorem dist (p : z.Hit l) : z.X l + (z.V l)^2 ∈ Icc 0 17 := by
  have a : (2 : K)^2 ≤ (z.U l)^2 := pow_le_pow_left₀ zero_le_two (z.bounds l).1 _
  have b := pow_le_pow_left₀ (zero_le_two.trans (z.bounds l).1) (z.bounds l).2 2
  constructor <;> karith [a,b,z.slim,abs_le.mp (z.residual p)]

theorem pair (p : z.Hit l) (q : z.Hit j) (n : l ≠ j) :
    |z.V l + z.V j| ≤ 20*z.b.M := by
  have e := abs_le.mp (show |z.X l - z.X j| ≤ 1 from z.tight ..)
  have a := z.dist p
  have b := z.dist q
  have k : |(z.V l)^2-(z.V j)^2| ≤ 20 := by
    rw [abs_le]
    constructor <;> karith [e,a.1,a.2,b.1,b.2]
  rw [sq_sub_sq,abs_mul] at k
  calc
    _ ≤ |z.V l + z.V j| * (z.b.M * |z.V l - z.V j|) :=
      le_mul_of_one_le_right (abs_nonneg _) (z.separate p q n)
    _ ≤ _ := by
      rw [mul_comm (z.b.M : K),← mul_assoc]
      exact mul_le_mul_of_nonneg_right k (Nat.cast_nonneg _)

/-- Scene with all hits far from turning. -/
def Far := ∀ l, z.Hit l → (z.b.cut : K) < |z.V l|

/-- Scene with at least one hit near turning. -/
def Near := ∃ l, z.Hit l ∧ |z.V l| ≤ (z.b.cut : K)

theorem dichotomy : z.Far ∨ z.Near := by
  by_cases h : z.Far
  · left; exact h
  right
  unfold Far at h
  push Not at h
  exact h

theorem cut : (z.b.cut : K) = 100*z.b.M := by simp [Stencil.cut]

/-- All scenes: travel bounds whole spread more softly. -/
theorem velocity_price (p : z.Hit l) : High (-(0.066*z.c.ω)) (z.V l) := by
  have u := z.bounds l
  have a : Price 0 (z.U l) := (Price.ofNat 4).of_le (zero_le_two.trans u.1) u.2
  exact (a.high (by eprice [z.c.y.pos])).add
    ((p.travel.div (ExactPrice.mon _).low).high (by eprice [z.c.y.pos]))

theorem fine (p : z.Hit l) (q : z.Hit j) :
    |z.block l - z.block j| < fineRange z.c := by
  have e := z.line p q
  have d : Price 0 (z.note l - z.note j) := Price.one.of_abs_le
    ((z.note_spread l j).trans (by norm_num))
  have a := ((z.velocity_price q).sub (z.velocity_price p)).add
    (d.high (by eprice [z.c.y.pos]))
  rw [show z.V j - z.V l + (z.note l - z.note j)
      = (z.block l).val - (z.block j).val by karith [e]] at a
  have b := a.abs_lt fine_range_exact.low
  rw [abs_of_pos (show 0 < (fineRange z.c).val from tall_pos _)] at b
  exact Zed.val_lt.mp (by rwa [Zed.val_abs,Zed.val_sub])

namespace Far
variable {z} (h : z.Far)
include h

theorem sign (p : z.Hit l) (q : z.Hit j) (n : l ≠ j) :
    (0 < z.V l ∧ z.V j ≤ 0) ∨ (z.V l ≤ 0 ∧ 0 < z.V j) := by
  have a := abs_le.mp (z.pair p q n)
  rcases lt_abs.mp (h l p) with d|d
  · left; constructor <;> karith [a,d,z.cut,z.b.rank]
  · right; constructor <;> karith [a,d,z.cut,z.b.rank]

theorem injective : InjOn (fun l => 0 < z.V l) {l | z.Hit l} :=
  fun _ p _ q e => of_not_not fun n =>
    (h.sign p q n).elim (fun d => not_lt_of_ge d.2 (e.mp d.1))
      (fun d => not_lt_of_ge d.1 (e.mpr d.2))

theorem block_ne (p : z.Hit l) (q : z.Hit j) (n : l ≠ j) : z.block l ≠ z.block j := by
  intro e
  have w := z.line p q
  rw [e] at w
  rcases lt_abs.mp (h l p) with d|d <;>
    karith [w,d,z.cut,z.b.rank,abs_le.mp (z.note_spread l j),abs_le.mp (z.pair p q n)]

theorem size_gap (p : z.Hit l) (q : z.Hit j) (n : l ≠ j) :
    Low (Layout.fine z.c) (z.size l.1 - z.size j.1) := by
  rw [z.fit.size,z.fit.size]
  exact z.b.size_gap (h.block_ne p q n) (z.fine p q)

theorem finite : {l | z.Hit l}.Finite :=
  (finite_univ.subset (subset_univ _)).of_finite_image h.injective

end Far

namespace Near
variable {z} (h : z.Near)
include h

theorem speed (p : z.Hit l) : |z.V l| ≤ 2*z.b.cut := by
  obtain ⟨j,q,d⟩ := h
  by_cases n : l = j
  · rw [n]; karith [d,z.cut,z.b.rank]
  rw [abs_le]
  constructor <;> karith [abs_le.mp (z.pair p q n),abs_le.mp d,z.cut,z.b.rank]

theorem velocity_price (p : z.Hit l) : Price 0 (z.V l) :=
  (by zprice [] : Price 0 (2*(z.b.cut:K))).of_abs_le
    ((h.speed p).trans (le_abs_self _))

theorem depth_price (p : z.Hit l) : Price 0 (z.X l) := by
  have a := z.dist p
  zprice [(Price.ofNat 17).of_le a.1 a.2,h.velocity_price p]

theorem blocks (p : z.Hit l) (q : z.Hit j) :
    |z.block l - z.block j| ≤ z.b.span := by
  apply Zed.val_le.mp
  rw [Zed.val_abs,Zed.val_sub,Zed.val_natCast,Stencil.span,Nat.cast_mul,Nat.cast_ofNat,abs_le]
  constructor <;> karith [abs_le.mp (h.speed p),abs_le.mp (h.speed q),
    z.line p q,abs_le.mp (z.note_spread l j),z.cut,z.b.rank]

theorem locked (p : z.Hit l) (q : z.Hit j) (e : z.lock l = z.lock j) :
    l.1 = j.1 :=
  z.txn_same p q (z.b.key_inj e (h.blocks p q))

end Near
end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout
