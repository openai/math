module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Tile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

namespace P2.Seam

/-- Time support (times with some positive thickness). -/
def times (p : Seam) : Set ℝ := {t | ∃ c, 0 < p ⟨t,c⟩}

variable {p q : Seam}

lemma mem_times {z : TimeAxis} (h : 0 < p z) : z.t ∈ p.times := ⟨_,h⟩

lemma times_mono (h : p ≤ q) : p.times ⊆ q.times :=
  fun _ ⟨c,hc⟩ => ⟨c,hc.trans_le (h _)⟩

@[simp] lemma times_zero : times 0 = ∅ := by
  ext
  simp [times]

lemma times_add (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p+q).times = p.times ∪ q.times := by
  refine le_antisymm ?_ (Set.union_subset
    (times_mono (le_add_of_nonneg_right hq))
    (times_mono (le_add_of_nonneg_left hp)))
  rintro t ⟨c,hc⟩
  rcases lt_or_ge 0 (p ⟨t,c⟩) with h|h
  · exact Or.inl ⟨_,h⟩
  · exact Or.inr ⟨_,hc.trans_le (add_le_of_nonpos_left h)⟩

lemma times_sub (hq : 0 ≤ q) : (p-q).times ⊆ p.times :=
  times_mono (sub_le_self _ hq)

lemma transpose_times {t} :
    t ∈ p.transpose.times ↔ -t ∈ p.times := by
  simp only [times, _root_.Set.mem_ofPred_eq, toProfile_transpose,
    Profile.transpose_apply, mul_pos_iff_of_pos_left
      (inv_pos.mpr ((show ∀ z : TimeAxis, 0 < z.R from fun _ => Real.exp_pos _) _))]
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c⁻¹,h⟩
  · rintro ⟨c,h⟩
    refine ⟨c⁻¹,?_⟩
    change 0 < p ⟨-t,c⁻¹⁻¹⟩
    rwa [inv_inv]

/-- `times` bounded by `L` in absolute value. -/
def Radius (p : Seam) (L : ℝ) : Prop := ∀ ⦃t⦄, t ∈ p.times → |t| ≤ L

lemma exists_radius (hc : p.Compact) :
    ∃ L, p.Radius L := by
  obtain ⟨L,h⟩ := hc
  exact ⟨L,fun _ ⟨_,m⟩ => h _ m.ne'⟩

namespace Radius
variable {L : ℝ}

lemma mono (h : p.Radius L) (hqp : q ≤ p) :
    q.Radius L := fun _ m => h (times_mono hqp m)

lemma weaken (h : p.Radius L) {L'} (l : L ≤ L') :
    p.Radius L' := fun _ m => (h m).trans l

lemma transpose (h : p.Radius L) : p.transpose.Radius L :=
  fun _ m => by simpa using h (transpose_times.mp m)

lemma bound (h : p.Radius L) (hp : 0 ≤ p) {z} (m : p z ≠ 0) :
    |z.t| ≤ L := h (mem_times ((hp z).lt_of_ne' m))

lemma compact (h : p.Radius L) (hp : 0 ≤ p) : p.Compact :=
  ⟨_,fun _ => h.bound hp⟩

end Radius

lemma subcompact (h : p.Compact) (hq : 0 ≤ q) (qp : q ≤ p) : q.Compact := by
  obtain ⟨_,b⟩ := exists_radius h
  exact (b.mono qp).compact hq

end P2.Seam

namespace P4.Time
open P2

structure GapOK (g : Ticks) (r : ℝ) (p v : Seam) : Prop where
  compact : p.Compact
  nonneg : 0 ≤ v
  le : v ≤ p
  safe ⦃t⦄ : t ∈ (p-v).times → g.Safe r t
  level {F} : p.AtLevel F → v.AtLevel F

namespace GapOK

variable {g : Ticks} {r : ℝ} {p v : Seam}

lemma base (h : GapOK g r p v) : 0 ≤ p := h.nonneg.trans h.le
lemma tail (h : GapOK g r p v) : 0 ≤ p-v := sub_nonneg.mpr h.le
lemma gap_compact (h : GapOK g r p v) : v.Compact :=
  Seam.subcompact h.compact h.nonneg h.le
lemma tail_compact (h : GapOK g r p v) : (p-v).Compact :=
  Seam.subcompact h.compact h.tail (sub_le_self _ h.nonneg)

open Classical

private def raw (g : Ticks) (q : Seam) (s : Set ℤ) (z : TimeAxis) : ℝ :=
  if g.bin z.t ∈ s then q z else 0

private lemma raw_ne {q : Seam} {s z} (e : raw g q s z ≠ 0) : q z ≠ 0 :=
  fun k => e (by simp [raw,k])

private lemma raw_level {q : Seam} {F : Level} (h : q.AtLevel F) (s) :
    Function.FactorsThrough (raw g q s) F.resTime := by
  intro x y e
  have : x.t = y.t := by simpa using congrArg TimeType.t e
  rw [raw,raw,h e,this]

open scoped ContDiff Topology

private lemma raw_smooth (h : GapOK g r p v) (s c) :
    ContDiff ℝ ∞ (fun t => raw g (p-v) s ⟨t,c⟩) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have ok : ContDiff ℝ ∞ (fun x => if g.bin t ∈ s then (p-v) ⟨x,c⟩ else 0) := by
    by_cases m : g.bin t ∈ s
    · simpa only [_root_.ite_eq_left m] using (p-v).smooth.contDiff c
    · simp [m]; exact contDiff_const
  refine ok.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds t (g.d_pos r)] with x hx
  by_cases z : (p-v) ⟨x,c⟩ = 0
  · simp only [raw,z,ite_self]
  · have e := h.safe (Seam.mem_times ((h.tail _).lt_of_ne' z))
    have : g.bin t = g.bin x := g.bin_same e (by
      simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hx)
    simp only [raw,this]

/-- Trimmed part corresponding to a set of bins. -/
@[no_expose] def part (h : GapOK g r p v) (s : Set ℤ) : Seam :=
  Seam.ofCompact (raw g (p-v) s)
    (by obtain ⟨F,e⟩ := (p-v).level; exact ⟨F,raw_level e s⟩)
    (raw_smooth h s)
    (by obtain ⟨L,k⟩ := h.tail_compact; exact ⟨L, fun z m => k z (raw_ne m)⟩)

variable (h : GapOK g r p v) (s : Set ℤ)

lemma part_apply (z) :
    h.part s z = if g.bin z.t ∈ s then (p-v) z else 0 := by rfl

lemma part_level {F} (l : p.AtLevel F) : (h.part s).AtLevel F :=
  raw_level (l.sub (h.level l)) s

lemma part_nonneg : 0 ≤ h.part s := by
  rw [Seam.nonneg_def]
  intro z
  rw [part_apply]
  exact ite_nonneg (h.tail z) le_rfl

lemma parts_eq : h.part s + h.part sᶜ = p-v := by
  ext z
  by_cases m : g.bin z.t ∈ s <;> simp [part_apply,m]

lemma part_le : h.part s ≤ p-v := by
  rw [←h.parts_eq s]
  exact le_add_of_nonneg_right (h.part_nonneg _)

lemma part_le_base : h.part s ≤ p :=
  (h.part_le s).trans (sub_le_self _ h.nonneg)

lemma part_compact : (h.part s).Compact :=
  Seam.subcompact h.compact (h.part_nonneg s) (h.part_le_base s)

variable {s} {x y : ℝ}

lemma part_times (m : x ∈ (h.part s).times) : x ∈ p.times :=
  Seam.times_mono (h.part_le_base s) m

lemma part_safe (m : x ∈ (h.part s).times) : g.Safe r x :=
  h.safe (Seam.times_mono (h.part_le s) m)

lemma bin_mem (m : x ∈ (h.part s).times) : g.bin x ∈ s := by
  obtain ⟨_,e⟩ := m
  rw [part_apply] at e
  by_contra k
  rw [_root_.ite_eq_right k] at e
  exact (lt_irrefl _ e)

lemma dist (m : x ∈ (h.part s).times) (n : y ∈ (h.part sᶜ).times) :
    g.d r ≤ |x-y| :=
  le_of_not_gt fun e => h.bin_mem n (g.bin_same (h.part_safe n) e ▸ h.bin_mem m)

/-- Any subedge confined to the chosen bins is covered by
the corresponding part plus the gap. -/
lemma cover {q : Seam} (qp : q ≤ p) (c : ∀ t ∈ q.times, g.bin t ∈ s) :
    q ≤ v + h.part s := by
  intro z
  change q z ≤ v z + _
  rcases le_or_gt (q z) 0 with k|k
  · exact k.trans (add_nonneg (h.nonneg z) (h.part_nonneg s z))
  rw [part_apply, _root_.ite_eq_left (c _ (Seam.mem_times k))]
  simpa using qp z

end GapOK

variable {g : Ticks} {r : ℝ} {p v : Seam}

/-- A time pattern that only depends on the bin number on seam times. -/
def Printed {α : Sort*} (g : Ticks) (p : Seam) (φ : ℝ → α) : Prop :=
  ∀ x ∈ p.times, ∀ y ∈ p.times, g.bin x = g.bin y → φ x = φ y

lemma Printed.bins {α : Sort*} {φ : ℝ → α} (h : Printed g p φ) (b : α) :
    ∃ s : Set ℤ, ∀ t ∈ p.times, (g.bin t ∈ s ↔ φ t = b) := by
  refine ⟨g.bin '' {t | t ∈ p.times ∧ φ t = b},fun t m => ⟨?_,fun e => ⟨t,⟨m,e⟩,rfl⟩⟩⟩
  rintro ⟨u,⟨n,e⟩,k⟩
  exact (h _ m _ n k.symm).trans e

/-- With enough colors, a printed prescription takes one value on each bright tile. -/
lemma Printed.read {α : Sort*} {φ : ℝ → α} (h : Printed g p φ) (hc : p.Compact)
    (z : ℝ) :
    ∃ a : Tile, a.g = g ∧ a.r = z ∧ ∃ read : a.Cell → α,
      ∀ x y, x-y ∈ p.times → a.cell x y ∈ a.bright → read (a.cell x y) = φ (x-y) := by
  obtain ⟨L,b⟩ := Seam.exists_radius hc
  obtain ⟨k,hk,sep⟩ := g.separates L
  let a : Tile := ⟨g,z,k,hk⟩
  have val (c : a.Cell) : ∃ u, ∀ x y, a.cell x y = c → x-y ∈ p.times → c ∈ a.bright →
      u = φ (x-y) := by
    by_cases g : ∃ x y, a.cell x y = c ∧ x-y ∈ p.times
    · obtain ⟨x,y,rfl,m⟩ := g
      exact ⟨_,fun _ _ eq n hb => h _ m _ n (sep _ _ (b m) (b n) (a.bright_eq eq.symm hb))⟩
    · exact ⟨φ 0, fun x y e m => (g ⟨x,y,e,m⟩).elim⟩
  choose v hv using val
  exact ⟨a,rfl,rfl,v,fun _ _ => hv _ _ _ rfl⟩

/-- Cell grouping matching a chosen bin grouping. -/
def Tile.Flash (a : Tile) (p : Seam) (s : Set ℤ) (u : Set a.Cell) : Prop :=
  ∀ x y, x-y ∈ p.times → a.cell x y ∈ a.bright →
    (a.cell x y ∈ u ↔ a.g.bin (x-y) ∈ s)

lemma Ticks.lit_flash (g : Ticks) (r : ℝ) (p : Seam) :
    (g.two r).Flash p {n | Odd n} (g.two r).lit :=
  fun _ _ _ => g.two_lit r

namespace Tile.Flash
variable {a : Tile} {s : Set ℤ} {u : Set a.Cell}

lemma compl (h : a.Flash p s u) : a.Flash p sᶜ uᶜ :=
  fun _ _ m b => not_congr (h _ _ m b)

lemma part (h : a.Flash p s u) (k : GapOK a.g a.r p v)
    {x y} (m : x-y ∈ (k.part s).times) :
    a.cell x y ∈ u :=
  (h _ _ (k.part_times m) (a.mem_bright (k.part_safe m))).mpr (k.bin_mem m)

end Tile.Flash
end P4.Time
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
