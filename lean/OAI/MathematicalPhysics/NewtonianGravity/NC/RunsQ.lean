module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.RawQ
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridges
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Field
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int
import OAI.MathematicalPhysics.NewtonianGravity.NC.Runs.RawQRuns

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open Filter

attribute [nc_pred] RunsQ

universe u v

variable {α : Type u} {β : Type v} {m : Mode} {C : Ctx α} {D : Ctx β}
variable {x y : α → ℝ}

namespace RunsQ

/-! ### Transport -/

theorem congr (hx : RunsQ m C x) (e : ∀ᶠ a in C.l, x a = y a) : RunsQ m C y := by
  obtain ⟨q, hq, he⟩ := hx
  exact ⟨q, hq, (EventuallyEq.symm e).trans he⟩

theorem pull (hx : RunsQ m C x) (p : β → α) :
    RunsQ m (C.pull p) (fun b => x (p b)) := by
  obtain ⟨q, hq, he⟩ := hx
  exact ⟨_, hq.pull p, tendsto_comap.eventually he⟩

theorem on (hx : RunsQ m C x) (s : Set α) : RunsQ m (C.on s) x := by
  obtain ⟨q, hq, he⟩ := hx
  exact ⟨q, hq.on s, he.filter_mono inf_le_left⟩

@[nc_forward] theorem lift {p : β → α} (hx : RunsQ m C x) (e : Ext C D p) :
    RunsQ m D (fun b => x (p b)) := by
  obtain ⟨q, hq, he⟩ := hx
  exact ⟨_, hq.lift e, e.tendsto.eventually he⟩

@[nc_via] theorem up (hx : RunsQ .nc C x) : RunsQ m C x := by
  obtain ⟨q, hq, he⟩ := hx
  exact ⟨_, hq.up, he⟩

theorem rate_mono {r s : ℝ} (hx : RunsQ (.rate r) C x) (hrs : r ≤ s) :
    RunsQ (.rate s) C x := by
  obtain ⟨q, hq, he⟩ := hx
  exact ⟨q, hq.rate_mono hrs, he⟩

theorem cases {p : α → Prop} (hp : Runs m C p)
    (h₁ : RunsQ m (C.on {a | p a}) x)
    (h₂ : RunsQ m (C.on {a | ¬p a}) x) :
    RunsQ m C x := by
  classical
  obtain ⟨q₁, hq₁, he₁⟩ := h₁
  obtain ⟨q₂, hq₂, he₂⟩ := h₂
  refine ⟨_, hp.ite_on hq₁ hq₂, ?_⟩
  filter_upwards [C.eventually_on.mp he₁, C.eventually_on.mp he₂] with a ha hb
  split
  · exact ha ‹_›
  · exact hb ‹_›

@[nc] theorem ite {p : α → Prop} [DecidablePred p] (hp : Runs m C p)
    (hx : RunsQ m C x) (hy : RunsQ m C y) :
    RunsQ m C (fun a => if p a then x a else y a) := by
  refine cases hp ((hx.on _).congr ?_) ((hy.on _).congr ?_)
  · exact C.mem_on.mono fun _ h => (ite_eq_left h).symm
  · exact C.mem_on.mono fun _ h => (ite_eq_right h).symm

theorem of_subtype {s : Set α} (hs : ∀ᶠ a in C.l, a ∈ s)
    (h : RunsQ m (C.pull (Subtype.val : s → α)) (fun a => x a.val)) :
    RunsQ m C x := by
  classical
  obtain ⟨q, hq, he⟩ := h
  refine ⟨fun a => if ha : a ∈ s then q ⟨a, ha⟩ else 0, Runs.of_subtype hs ?_, ?_⟩
  · exact hq.congr (Eventually.of_forall fun a => by rw [dite_eq_left a.property])
  · filter_upwards [hs, eventually_comap.mp he] with a ha hb
    rw [dite_eq_left ha]
    exact hb ⟨a, ha⟩ rfl

theorem of_subtype_on {s : Set α}
    (h : RunsQ m (C.pull (Subtype.val : s → α)) (fun a => x a.val)) :
    RunsQ m (C.on s) x :=
  of_subtype C.mem_on (h.lift
    (Ext.of_pull ((Ext.on C s).trans (Ext.pull _ Subtype.val))))

@[nc] theorem dite {p : α → Prop} [DecidablePred p] (hp : Runs m C p)
    {x : ∀ a, p a → ℝ} {y : ∀ a, ¬ p a → ℝ}
    (hx : RunsQ m (C.pull (Subtype.val : {a // p a} → α)) (fun a => x a.val a.property))
    (hy : RunsQ m (C.pull (Subtype.val : {a // ¬ p a} → α)) (fun a => y a.val a.property)) :
    RunsQ m C (fun a => if h : p a then x a h else y a h) :=
  cases hp
    (of_subtype_on (hx.congr (Eventually.of_forall fun a => (dite_eq_left a.property).symm)))
    (of_subtype_on (hy.congr (Eventually.of_forall fun a => (dite_eq_right a.property).symm)))

/-! ### Coercions -/

@[nc] theorem of_raw {q : α → RawQ} (hq : Runs m C q) :
    RunsQ m C (fun a => ((q a).toRat : ℝ)) :=
  ⟨q, hq, Eventually.of_forall fun _ => rfl⟩

@[nc] theorem ratCast (q : ℚ) : RunsQ m C (fun _ => (q : ℝ)) := by
  rw [← RawQ.toRat_ofRat q]
  exact of_raw (Runs.const _)

@[nc] theorem zero : RunsQ m C (fun _ => 0) := by
  rw [← Rat.cast_zero]; exact ratCast _

@[nc] theorem one : RunsQ m C (fun _ => 1) := by
  rw [← Rat.cast_one]; exact ratCast _

@[nc] theorem ofNat (n : ℕ) [n.AtLeastTwo] : RunsQ m C (fun _ => ofNat(n)) := by
  rw [← Rat.cast_ofNat]; exact ratCast _

@[nc] theorem intCast {z : α → ℤ} (hz : Runs m C z) :
    RunsQ m C (fun a => (z a : ℝ)) := by
  refine ⟨fun a => ↑(z a), by nc, Eventually.of_forall fun a => ?_⟩
  simp only [RawQ.toRat_intCast, Rat.cast_intCast]

@[nc] theorem natCast {n : α → ℕ} (hn : Runs m C n) :
    RunsQ m C (fun a => (n a : ℝ)) := by
  refine ⟨fun a => ↑(n a), by nc, Eventually.of_forall fun a => ?_⟩
  simp only [RawQ.toRat_natCast, Rat.cast_natCast]

/-! ### Arithmetic and comparisons -/

@[nc] theorem neg (hx : RunsQ m C x) : RunsQ m C (fun a => -x a) := by
  obtain ⟨q, hq, he⟩ := hx
  refine ⟨fun a => -q a, by nc, he.mono fun a ha => ?_⟩
  simp only [ha, RawQ.toRat_neg, Rat.cast_neg]

@[nc] theorem inv (hx : RunsQ m C x) : RunsQ m C (fun a => (x a)⁻¹) := by
  obtain ⟨q, hq, he⟩ := hx
  refine ⟨fun a => (q a)⁻¹, by nc, he.mono fun a ha => ?_⟩
  simp only [ha, RawQ.toRat_inv, Rat.cast_inv]

@[nc] theorem add (hx : RunsQ m C x) (hy : RunsQ m C y) :
    RunsQ m C (fun a => x a + y a) := by
  obtain ⟨p, hp, ep⟩ := hx
  obtain ⟨q, hq, eq⟩ := hy
  refine ⟨fun a => p a + q a, by nc, (ep.and eq).mono fun a ha => ?_⟩
  simp only [ha.1, ha.2, RawQ.toRat_add, Rat.cast_add]

@[nc] theorem mul (hx : RunsQ m C x) (hy : RunsQ m C y) :
    RunsQ m C (fun a => x a * y a) := by
  obtain ⟨p, hp, ep⟩ := hx
  obtain ⟨q, hq, eq⟩ := hy
  refine ⟨fun a => p a * q a, by nc, (ep.and eq).mono fun a ha => ?_⟩
  simp only [ha.1, ha.2, RawQ.toRat_mul, Rat.cast_mul]

@[nc] theorem sub (hx : RunsQ m C x) (hy : RunsQ m C y) :
    RunsQ m C (fun a => x a - y a) := by
  simp only [sub_eq_add_neg]
  exact hx.add hy.neg

@[nc] theorem div (hx : RunsQ m C x) (hy : RunsQ m C y) :
    RunsQ m C (fun a => x a / y a) := by
  simp only [div_eq_mul_inv]
  exact hx.mul hy.inv

@[nc] theorem pow (hx : RunsQ m C x) {k : α → ℕ} (hk : Runs m C k) (pk : C.Poly k) :
    RunsQ m C (fun a => x a ^ k a) := by
  obtain ⟨q, hq, he⟩ := hx
  refine ⟨fun a => q a ^ k a, by nc, he.mono fun a ha => ?_⟩
  simp only [ha, RawQ.toRat_pow, Rat.cast_pow]

@[nc] theorem le (hx : RunsQ m C x) (hy : RunsQ m C y) :
    Runs m C (fun a => x a ≤ y a) := by
  obtain ⟨p, hp, ep⟩ := hx
  obtain ⟨q, hq, eq⟩ := hy
  have h : Runs m C (fun a => (p a).toRat ≤ (q a).toRat) := by nc
  exact h.congr ((ep.and eq).mono fun _ ha => by simp only [ha.1, ha.2, Rat.cast_le])

@[nc] theorem lt (hx : RunsQ m C x) (hy : RunsQ m C y) :
    Runs m C (fun a => x a < y a) := by
  simp only [← not_le]
  nc

@[nc] theorem ge (hx : RunsQ m C x) (hy : RunsQ m C y) :
    Runs m C (fun a => x a ≥ y a) :=
  hy.le hx

@[nc] theorem gt (hx : RunsQ m C x) (hy : RunsQ m C y) :
    Runs m C (fun a => x a > y a) :=
  hy.lt hx

@[nc] theorem eq (hx : RunsQ m C x) (hy : RunsQ m C y) :
    Runs m C (fun a => x a = y a) := by
  simp only [le_antisymm_iff]
  nc

@[nc] theorem ne (hx : RunsQ m C x) (hy : RunsQ m C y) :
    Runs m C (fun a => x a ≠ y a) := by
  simp only [Ne]
  nc

@[nc] theorem min (hx : RunsQ m C x) (hy : RunsQ m C y) :
    RunsQ m C (fun a => min (x a) (y a)) := by
  simp only [min_def]
  exact ite (hx.le hy) hx hy

@[nc] theorem max (hx : RunsQ m C x) (hy : RunsQ m C y) :
    RunsQ m C (fun a => max (x a) (y a)) := by
  simp only [max_def]
  exact ite (hx.le hy) hy hx

@[nc] theorem abs (hx : RunsQ m C x) : RunsQ m C (fun a => |x a|) :=
  hx.max hx.neg

@[nc] theorem zpow (hx : RunsQ m C x) {k : α → ℤ} (hk : Runs m C k)
    (pk : C.Poly (fun a => (k a).natAbs)) :
    RunsQ m C (fun a => x a ^ k a) := by
  have h := hx.pow (by nc) pk
  have hn : Runs m C (fun a => 0 ≤ k a) := by nc
  refine (ite hn h h.inv).congr (Eventually.of_forall fun a => ?_)
  split
  · rename_i h'
    rw [← zpow_natCast, Int.natAbs_of_nonneg h']
  · rename_i h'
    rw [← zpow_natCast, ← zpow_neg]
    congr 1
    omega

/-! ### Floor -/

@[nc] theorem floor (hx : RunsQ m C x) : Runs m C (fun a => ⌊x a⌋) := by
  obtain ⟨q, hq, he⟩ := hx
  have h : Runs m C (fun a => (q a).num / (q a).den) := by nc
  refine h.congr (he.mono fun _ ha => ?_)
  simp only [ha, RawQ.toRat, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
    Int.floor_div_natCast, Int.floor_intCast]

@[nc] theorem ceil (hx : RunsQ m C x) : Runs m C (fun a => ⌈x a⌉) := by
  have e (x : ℝ) : ⌈x⌉ = -⌊-x⌋ := by rw [Int.floor_neg, neg_neg]
  simp only [e]
  nc

@[nc] theorem floor_nat (hx : RunsQ m C x) : Runs m C (fun a => ⌊x a⌋₊) := by
  simp only [← Int.floor_toNat]
  nc

@[nc] theorem ceil_nat (hx : RunsQ m C x) : Runs m C (fun a => ⌈x a⌉₊) := by
  simp only [← Int.ceil_toNat]
  nc

/-! ### Fixed finite operations -/

section
variable {s : Finset β} {f : α → β → ℝ}

@[nc high] theorem sum (hf : ∀ i ∈ s, RunsQ m C (fun a => f a i)) :
    RunsQ m C (fun a => ∑ i ∈ s, f a i) :=
  (Finset.sum_induction (fun i a => f a i) (RunsQ m C) (fun _ _ => add) zero hf).congr
    (Eventually.of_forall fun _ => Finset.sum_apply ..)

@[nc high] theorem prod (hf : ∀ i ∈ s, RunsQ m C (fun a => f a i)) :
    RunsQ m C (fun a => ∏ i ∈ s, f a i) :=
  (Finset.prod_induction (fun i a => f a i) (RunsQ m C) (fun _ _ => mul) one hf).congr
    (Eventually.of_forall fun _ => Finset.prod_apply ..)

@[nc high] theorem sup' (hne : s.Nonempty) (hf : ∀ i ∈ s, RunsQ m C (fun a => f a i)) :
    RunsQ m C (fun a => s.sup' hne (f a)) :=
  (Finset.sup'_induction hne _ (p := RunsQ m C) (fun _ h _ => max h) hf).congr
    (Eventually.of_forall fun _ => Finset.sup'_apply ..)

@[nc high] theorem inf' (hne : s.Nonempty) (hf : ∀ i ∈ s, RunsQ m C (fun a => f a i)) :
    RunsQ m C (fun a => s.inf' hne (f a)) :=
  (Finset.inf'_induction hne _ (p := RunsQ m C) (fun _ h _ => min h) hf).congr
    (Eventually.of_forall fun _ => Finset.inf'_apply ..)

end

theorem eval_finite [Fintype β] [Encode β] {f : α → β → ℝ} {i : α → β}
    (hf : ∀ j, RunsQ m C (fun a => f a j)) (hi : Runs m C i) :
    RunsQ m C (fun a => f a (i a)) := by
  classical
  have : RunsQ m C (fun a => ∑ j, if j = i a then f a j else 0) :=
    sum (fun j _ => ite (by nc) (hf j) zero)
  exact this.congr (Eventually.of_forall fun a => by simp)

end RunsQ

/-! ### Uniform families -/

/-- Random access as for `Each`, with rational results. -/
@[expose, nc_pred 0 2 intro] def EachQ (m : Mode) (C : Ctx α) (len : α → ℕ) (f : α → ℕ → ℝ) : Prop :=
  ∀ ⦃δ : Type u⦄ ⦃D : Ctx δ⦄ ⦃p⦄, Ext C D p →
    ∀ ⦃i⦄, Runs .nc D i → (∀ᶠ a in D.l, i a < len (p a)) →
      RunsQ m D (fun a => f (p a) (i a))

variable {len : α → ℕ} {f : α → ℕ → ℝ}

namespace EachQ

theorem up (hf : EachQ .nc C len f) : EachQ m C len f :=
  fun _ _ _ e _ hi hb => (hf e hi hb).up

theorem lift {δ : Type u} {D : Ctx δ} {p : δ → α} (hf : EachQ m C len f)
    (e : Ext C D p) : EachQ m D (fun b => len (p b)) (fun b => f (p b)) := by
  intro _ _ _ d
  exact fun _ hi hb => hf (e.trans d) hi hb

/-- Choose uniform representations. -/
theorem reps (hf : EachQ m C len f) (hl : C.Small len) :
    ∃ q : α → ℕ → RawQ,
      Each m C len q ∧ ∀ᶠ a in C.l, ∀ i < len a, f a i = (q a i).toRat := by
  obtain ⟨q, hq, he⟩ := hf (Ext.over hl) (Runs.index hl)
    (C.eventually_over.mpr (Eventually.of_forall fun _ _ => id))
  exact ⟨fun a i => q (a, i), Each.of_over (f := fun a i => q (a, i)) hq, C.eventually_over.mp he⟩

/-- Read even at indices computed in the given mode (for polynomial length). -/
theorem get (hf : EachQ m C len f) (hl : Runs m C len) (pl : C.Poly len)
    {i : α → ℕ} (hi : Runs m C i) (hb : ∀ᶠ a in C.l, i a < len a) :
    RunsQ m C (fun a => f a (i a)) := by
  obtain ⟨q, hq, he⟩ := hf.reps hl.small
  exact ⟨_, hq.get pl hi hb, (he.and hb).mono fun _ h => h.1 _ h.2⟩

end EachQ

namespace RunsQ

/-! ### Families of polynomial length -/

@[nc] theorem prod_range (hl : Runs m C len) (pl : C.Poly len) (hf : EachQ m C len f) :
    RunsQ m C (fun a => ∏ i ∈ Finset.range (len a), f a i) := by
  obtain ⟨q, hq, he⟩ := hf.reps hl.small
  have hn : Runs m C (fun a => ∏ i ∈ Finset.range (len a), (q a i).num) := by nc
  have hd : Runs m C (fun a => ∏ i ∈ Finset.range (len a), (q a i).den) := by nc
  refine ((intCast hn).div (natCast hd)).congr (he.mono fun a ha => ?_)
  rw [Int.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [ha i (Finset.mem_range.mp hi), RawQ.toRat, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast]

@[nc] theorem sum_range (hl : Runs m C len) (pl : C.Poly len) (hf : EachQ m C len f) :
    RunsQ m C (fun a => ∑ i ∈ Finset.range (len a), f a i) := by
  obtain ⟨q, hq, he⟩ := hf.reps hl.small
  -- Clear denominators; no gcd reduction needed.
  let d a := ∏ i ∈ Finset.range (len a), (q a i).den
  have hd : Runs m C d := by unfold d; nc
  have hn : Runs m C (fun a =>
      ∑ i ∈ Finset.range (len a), (q a i).num * (d a / (q a i).den : ℕ)) := by nc
  refine ((intCast hn).div (natCast hd)).congr (he.mono fun a ha => ?_)
  have hne : (d a : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => (RawQ.pos _).ne')
  rw [div_eq_iff hne, Finset.sum_mul, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have dvd : (q a i).den ∣ d a := Finset.dvd_prod_of_mem _ hi
  rw [ha i (Finset.mem_range.mp hi), RawQ.toRat, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast, Int.cast_mul, Int.cast_natCast, Nat.cast_div_charZero dvd,
    mul_div_assoc', div_mul_eq_mul_div]

@[nc] theorem sup'_range (hl : Runs m C len) (pl : C.Poly len) (hf : EachQ m C len f)
    (hne : ∀ a, (Finset.range (len a)).Nonempty) :
    RunsQ m C (fun a => (Finset.range (len a)).sup' (hne a) (f a)) := by
  have hp : Each m C len (fun a i => ∀ j < len a, f a j ≤ f a i) := by nc
  obtain ⟨i, hi, hmax⟩ := hl.witness pl hp (Eventually.of_forall fun a => by
    simpa only [Finset.mem_range] using Finset.exists_max_image _ (f a) (hne a))
  refine (hf.get hl pl hi (hmax.mono fun _ => And.left)).congr ?_
  exact hmax.mono fun _ h => le_antisymm (Finset.le_sup' _ (Finset.mem_range.mpr h.1))
    (Finset.sup'_le _ _ fun j hj => h.2 j (Finset.mem_range.mp hj))

@[nc] theorem inf'_range (hl : Runs m C len) (pl : C.Poly len) (hf : EachQ m C len f)
    (hne : ∀ a, (Finset.range (len a)).Nonempty) :
    RunsQ m C (fun a => (Finset.range (len a)).inf' (hne a) (f a)) := by
  have hn : EachQ m C len (fun a i => -f a i) := by
    intro _ _ _ e _ hi h
    exact (hf e hi h).neg
  refine (sup'_range hl pl hn hne).neg.congr (Eventually.of_forall fun a => ?_)
  apply le_antisymm
  · exact Finset.le_inf' _ _ (fun _ hi => neg_le.mp (Finset.le_sup' (fun i => -f a i) hi))
  · exact le_neg.mp (Finset.sup'_le _ _ (fun _ hi =>
      neg_le_neg (Finset.inf'_le _ hi)))

end RunsQ

end OAI.MathematicalPhysics.NewtonianGravity.NC
