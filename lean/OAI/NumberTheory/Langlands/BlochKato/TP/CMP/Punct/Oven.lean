module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Frost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Invoice
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Warm

/-!
# Context for warmed forests

A single fabric, its bed and the hypotheses on it,
a place, an axis block (including a designated permanent axis)
and a sufficiently large transfer.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Studio Filter Function
open scoped Classical

structure Oven (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] where
  I : Finset ℕ
  z : ℕ
  perm : z ∈ I
  v : Place ℚ
  v' : Place ℚ
  other : v' ≠ v
  E : Point
  F : Fabric E.R (Paint K)
  p : Packets K
  b : ℕ → ℝ
  pos : ∀ i, 0 < b i
  k : Finset ℕ → ℝ
  loom : F.Loom (p.bed b) (shortRoad K)
  boost : F.Boost (p.bed b) (shortRoad K)
  polished : F.Polished
  invoice : F.Invoice (p.bed b) (shortRoad K) k
  u : Ultrafilter ℕ
  late : (u : Filter ℕ) ≤ atTop
  size : Cardinal.{0}
  big : Cardinal.mk F.A ≤ size
  T : Point.Transfer (fun _ => E) u (fun _ => 1) (fun _ => size)

namespace Oven

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : Paint K} {a b : ℝ}

abbrev t := F.p.bed F.b
abbrev w := F.t.w
abbrev lateFilter := (F.u : Filter ℕ)

def drop (v : Place ℚ) (a : ℝ) : Pin := a • Pin.base v

variable (K) in
def needle (v : Place ℚ) (i : ℕ) : ℝ →+ Paint K where
  toFun a := tack K i (drop v a)
  map_zero' := by simp [drop]
  map_add' _ _ := by simp [drop, add_smul]

abbrev pin := needle (K := K) F.v
abbrev off := needle (K := K) F.v'

variable {p : Pin}

section
variable (v : Place ℚ)

@[simp] theorem drop_apply (a : ℝ) (x : PinPoint) :
    drop v a x = if x.rational = v then a else 0 := by
  change a * Pin.base v x = _
  simp

theorem drop_nonneg (ha : 0 ≤ a) : 0 ≤ drop v a := by
  intro x
  change 0 ≤ drop v a x
  rw [drop_apply]; split <;> [exact ha; exact le_rfl]

@[simp] theorem drop_width (a : ℝ) : Pin.width (drop v a) = a := by simp [drop]

theorem needle_nonneg (ha : 0 ≤ a) : 0 ≤ needle K v i a :=
  (tack_nonneg K i).mpr (drop_nonneg _ ha)

theorem needle_mono : Monotone (needle K v i) :=
  fun _ _ h => sub_nonneg.mp ((map_sub (needle K v i) _ _) ▸
    needle_nonneg (i := i) (K := K) v (sub_nonneg.mpr h))

theorem tack_axes (p) (hi : i ∈ A) : (tack K i p).axes ⊆ A := by
  rw [tack_eq]
  by_cases h : Pole.pin K p = 0
  · simp [h]
  rw [Twist.axes_mark i h]
  simpa using hi

theorem needle_axes (a) (hi : i ∈ A) : (needle K v i a).axes ⊆ A :=
  tack_axes _ hi

@[simp] theorem needle_shift (i a) :
    F.t.shift (needle K v i a) = Finsupp.single i a := by
  change F.t.shift (mark i (Pole.pin K (drop v a))) = _
  rw [Bed.shift_mark, Packets.bed_pole, Pole.width_pin, drop_width]

end

theorem pin_nonneg (ha : 0 ≤ a) : 0 ≤ F.pin i a := needle_nonneg _ ha
theorem off_nonneg (ha : 0 ≤ a) : 0 ≤ F.off i a := needle_nonneg _ ha

def Quiet (A : Finset ℕ) (d : Paint K) : Prop :=
  ∀ r : Pair, r.i ∉ A → r.j ∉ A → d.2 r = 0

theorem Quiet.widen (h : Quiet A d) (p : A ⊆ B) : Quiet B d :=
  fun r i j => h r (fun x => i (p x)) (fun x => j (p x))

theorem Quiet.add (h : Quiet A d) (k : Quiet A c) : Quiet A (d+c) := by
  intro r i j
  change d.2 r + c.2 r = _
  rw [h r i j, k r i j, add_zero]

theorem Quiet.neg (h : Quiet A d) : Quiet A (-d) := by
  intro r i j
  change -(d.2 r) = _
  rw [h r i j, neg_zero]

theorem Quiet.sub (h : Quiet A d) (k : Quiet A c) : Quiet A (d-c) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem quiet_of_axes (h : d.axes ⊆ A) : Quiet A d :=
  fun r i _ => (Twist.axes_subset.mp h).2 r fun hr => i (Pair.mem_within.mp hr).1

theorem shift_void (h : c.axes ⊆ A) (hi : i ∉ A) : F.t.shift c i = 0 :=
  F.t.shift_of_notMem (fun x => hi (h x))

structure Ready (A : Finset ℕ) (d : Paint K) : Prop where
  sub : A ⊆ F.I
  axes : d.axes ⊆ F.I
  quiet : Quiet A d
  pos (i : ℕ) : i ∉ A → 0 < F.w d i

theorem ready_zero (h : A ⊆ F.I) : F.Ready A 0 where
  sub := h
  axes := by simp
  quiet _ _ _ := rfl
  pos i _ := by simpa [w, t] using F.pos i

namespace Ready
variable {F} (hd : F.Ready A d)
include hd

theorem activate (h : A ⊆ B) (h' : B ⊆ F.I) : F.Ready B d :=
  ⟨h', hd.axes, hd.quiet.widen h, fun i hi => hd.pos i (fun x => hi (h x))⟩

theorem step (hi : i ∈ F.I) : F.Ready (insert i A) d :=
  hd.activate (Finset.subset_insert _ _) (Finset.insert_subset hi hd.sub)

theorem plus (h : c.axes ⊆ A) : F.Ready A (d+c) where
  sub := hd.sub
  axes := Twist.axes_add_subset hd.axes (h.trans hd.sub)
  quiet := hd.quiet.add (quiet_of_axes h)
  pos i hi := by
    rw [w, Bed.w_add, F.shift_void h hi, add_zero]
    exact hd.pos i hi

theorem less (h : c.axes ⊆ A) : F.Ready A (d-c) := by
  rw [sub_eq_add_neg]
  exact hd.plus (by simpa)

end Ready

structure Abroad (p : Pin) : Prop where
  nonneg : 0 ≤ p
  dry : ∀ x : PinPoint, x.rational = F.v → p x = 0

theorem abroad (ha : 0 ≤ a) : F.Abroad (drop F.v' a) where
  nonneg := drop_nonneg _ ha
  dry x h := by simp [h,Ne.symm F.other]

inductive Away (A : Finset ℕ) : Paint K → Prop
| zero : Away A 0
| tack {i : ℕ} {p : Pin} : i ∈ A → F.Abroad p → Away A (tack K i p)
| add {c d : Paint K} : Away A c → Away A d → Away A (c+d)

namespace Away
variable {F} (h : F.Away A d)
include h

theorem nonneg : 0 ≤ d := by
  induction h with
  | zero => exact le_rfl
  | tack _ p => exact (tack_nonneg K _).mpr p.nonneg
  | add _ _ h k => exact add_nonneg h k

theorem axes : d.axes ⊆ A := by
  induction h with
  | zero => simp
  | tack i _ => exact tack_axes _ i
  | add _ _ h k => exact Twist.axes_add_subset h k

theorem snd : d.2 = 0 := by
  induction h with
  | zero => rfl
  | tack => rfl
  | @add c d _ _ h k => change c.2 + d.2 = 0; rw [h,k,add_zero]

theorem widen (p : A ⊆ B) : F.Away B d := by
  induction h with
  | zero => exact .zero
  | tack i q => exact .tack (p i) q
  | add _ _ h k => exact h.add k

end Away

theorem away_off (hi : i ∈ A) (ha : 0 ≤ a) : F.Away A (F.off i a) :=
  .tack hi (F.abroad ha)

def heat (A : Finset ℕ) : Fuel (Paint K) where
  has := F.Away A
  zero := .zero
  add := Away.add
  nonneg := Away.nonneg

theorem heat_mono (p : A ⊆ B) : ∀ u, (F.heat A).has u → (F.heat B).has u :=
  fun _ h => Away.widen h p

abbrev V (A : Finset ℕ) := (F.heat A).V F.F

theorem V_mono (p : A ⊆ B) (h : d ≤ e) : F.V A d ≤ F.V B e :=
  Fuel.spread _ _ _ (F.heat_mono p) h

theorem V_sub (h : d ≤ e) : F.V A d ≤ F.V A e := F.V_mono (by rfl) h
theorem V_widen (p : A ⊆ B) : F.V A d ≤ F.V B d := F.V_mono p le_rfl

theorem V_plus (h : F.Away A c) : F.V A (d+c) = F.V A d :=
  (F.heat A).refuel F.F h d

theorem V_less (h : F.Away A c) : F.V A (d-c) = F.V A d := by
  rw [← F.V_plus (d := d-c) h, sub_add_cancel]

theorem V_off (hi : i ∈ A) (a) : F.V A (d+F.off i a) = F.V A d := by
  rcases le_total 0 a with h | h
  · exact F.V_plus (F.away_off hi h)
  simpa using F.V_less (d := d) (F.away_off hi (neg_nonneg.mpr h))

private theorem alone (h : F.Away ∅ d) : d = 0 := by
  induction h with
  | zero => rfl
  | tack hi => simp at hi
  | add _ _ h k => rw [h,k,add_zero]

theorem V_empty (d) : F.V ∅ d = F.F.W d := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a,ha,xa⟩ := (F.heat ∅).pick F.F hx
    rwa [alone F ha, add_zero] at xa
  simpa using (F.heat ∅).birth F.F (F.heat ∅).zero d

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
