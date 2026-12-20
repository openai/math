module

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Mesh
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.ModularLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Staircases

A finitary sandwich for oblique barriers on two flags. In primal kernel
orientation, vanishing on a rectangle means being below a join. A barrier
at threshold t is an *upper bound* for certain meets (the intended quotient
lies in the triangle).

We construct finite universal staircases. Their kernels satisfy a barrier
and are below any cut satisfying a slightly tighter barrier. No ambient
completeness assumption.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Set
universe u

section Barrier

variable {L : Type*} [Lattice L]

/-- Barrier at threshold t on age interval [0,h], with prefix flag f and
packet flag p. -/
def Barrier (f p : ℝ → L) (h t : ℝ) (X : L) : Prop :=
  ∀ a ∈ Icc 0 h, f a ⊓ p (t - a) ≤ X

variable {f p : ℝ → L} {h t : ℝ} {X Y : L}

theorem Barrier.up (hX : Barrier f p h t X) (hXY : X ≤ Y) :
    Barrier f p h t Y := fun a ha => (hX a ha).trans hXY

theorem Barrier.mono (hX : Barrier f p h t X) (hp : Antitone p) {t'} (ht : t ≤ t') :
    Barrier f p h t' X :=
  fun _ ha => le_trans (inf_le_inf le_rfl (hp (sub_le_sub ht le_rfl))) (hX _ ha)

theorem Barrier.inf (hX : Barrier f p h t X) (hY : Barrier f p h t Y) :
    Barrier f p h t (X ⊓ Y) := fun a ha => le_inf (hX a ha) (hY a ha)

theorem Barrier.inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (g : ι → L)
    (hX : ∀ i ∈ s, Barrier f p h t (g i)) :
    Barrier f p h t (s.inf' hs g) :=
  fun _ ha => Finset.le_inf' hs _ (fun i hi => hX i hi _ ha)

theorem Barrier.rect (hf : AntitoneOn f (Icc 0 h)) (hp : Antitone p)
    {a y : ℝ} (ha : a ∈ Icc 0 h) (ht : a + y ≤ t) :
    Barrier f p h t (f a ⊔ p y) := by
  intro b hb
  rcases le_total a b with hab | hba
  · exact inf_le_left.trans ((hf ha hb hab).trans le_sup_left)
  · exact inf_le_right.trans ((hp (by linarith : y ≤ t - b)).trans le_sup_right)

end Barrier

/-- The finite data of a staircase; all pairs (a,y) give rectangles. -/
structure Stair where
  steps : Finset (ℝ × ℝ)
  nonempty : steps.Nonempty

namespace Stair

variable {L : Type u} [Lattice L]

def cut (s : Stair) (f p : ℝ → L) : L :=
  s.steps.inf' s.nonempty (fun z => f z.1 ⊔ p z.2)

/-- Universal absorption of barriers. -/
def Absorbs (s : Stair) (h t : ℝ) : Prop :=
  ∀ {L : Type u} [Lattice L] [IsModularLattice L] {f p : ℝ → L} {X : L},
    AntitoneOn f (Icc 0 h) → Antitone p → (∀ y, p y ≤ f 0) → f h ≤ X →
    Barrier f p h t X → s.cut f p ≤ X

structure Good (s : Stair) (h t ε : ℝ) : Prop where
  times : ∀ z ∈ s.steps, z.1 ∈ Icc 0 h
  bounds : ∀ z ∈ s.steps, z.1 + z.2 ≤ t + ε
  absorbs : s.Absorbs.{u} h t

variable {s : Stair} {h t ε : ℝ} {f p : ℝ → L}

theorem cut_le {z} (hz : z ∈ s.steps) : s.cut f p ≤ f z.1 ⊔ p z.2 :=
  Finset.inf'_le _ hz

theorem le_cut {X} (h : ∀ z ∈ s.steps, X ≤ f z.1 ⊔ p z.2) : X ≤ s.cut f p :=
  Finset.le_inf' _ _ h

theorem Good.barrier (hs : s.Good.{u} h t ε)
    (hf : AntitoneOn f (Icc 0 h)) (hp : Antitone p) :
    Barrier f p h (t + ε) (s.cut f p) :=
  Barrier.inf' _ _ (fun _ hz => Barrier.rect hf hp (hs.times _ hz) (hs.bounds _ hz))

private def addStep (s : Stair) (b y : ℝ) : Stair :=
  ⟨insert (b,y) s.steps, Finset.insert_nonempty _ _⟩

private theorem step {a b y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hs : s.Absorbs.{u} a t) (hy : t - a ≤ y) : (s.addStep b y).Absorbs.{u} b t := by
  intro L _ _ f p X hf hp hpf hfb hX
  let R := f b ⊔ p (t - a)
  have hab' : a ∈ Icc 0 b := ⟨ha, hab⟩
  have hmeet : f a ⊓ R ≤ X := by
    dsimp only [R]
    rw [sup_comm, ← inf_sup_assoc_of_le _ (hf hab' ⟨ha.trans hab, le_rfl⟩ hab)]
    exact sup_le (hX a hab') hfb
  have hold : s.cut f p ≤ X ⊓ R ⊔ f a := by
    apply hs (hf.mono (Icc_subset_Icc_right hab)) hp hpf le_sup_right
    intro x hx
    have hR : p (t - x) ≤ R := (hp (sub_le_sub le_rfl hx.2)).trans le_sup_right
    exact (le_inf (hX x ⟨hx.1, hx.2.trans hab⟩) (inf_le_right.trans hR)).trans le_sup_left
  have h1 : (s.addStep b y).cut f p ≤ s.cut f p :=
    le_cut (fun _ hz => cut_le (Finset.mem_insert_of_mem hz))
  have h2 : (s.addStep b y).cut f p ≤ R :=
    (cut_le (z := (b,y)) (Finset.mem_insert_self _ _)).trans (sup_le_sup le_rfl (hp hy))
  refine (le_inf (h1.trans hold) h2).trans ?_
  rw [sup_inf_assoc_of_le _ inf_le_right]
  exact sup_le inf_le_left hmeet

/-- Staircase with arbitrarily small slack and optional rounding of depths. -/
theorem exists_rounded (hh : 0 ≤ h) (t : ℝ) (he : 0 < ε) (P : ℝ → Prop)
    (dense : ∀ x : ℝ, ∃ y ∈ Icc x (x + ε/2), P y) :
    ∃ s : Stair, s.Good.{u} h t ε ∧ ∀ z ∈ s.steps, P z.2 := by
  apply march (half_pos he) hh (fun b =>
    ∃ s : Stair, s.Good.{u} b t ε ∧ ∀ z ∈ s.steps, P z.2)
  · obtain ⟨y, ⟨_, hy⟩, hpy⟩ := dense t
    let s : Stair := ⟨{(0,y)}, Finset.singleton_nonempty _⟩
    refine ⟨s, ⟨by simp [s], ?_, ?_⟩, by simpa [s]⟩
    · suffices y ≤ t + ε from by simpa [s]
      linarith
    intro L _ _ f p X _ _ hpf hfb _
    exact (cut_le (z := (0,y)) (by simp [s])).trans (sup_le hfb ((hpf _).trans hfb))
  rintro a b ha hab _ hgap ⟨s, hs, hps⟩
  obtain ⟨y, ⟨hy, hy'⟩, hpy⟩ := dense (t-a)
  refine ⟨s.addStep b y, ⟨?_, ?_, step ha hab hs.absorbs hy⟩, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨ha.trans hab, le_rfl⟩
    exact Icc_subset_Icc_right hab (hs.times z hz)
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · show b + y ≤ _
      linarith
    exact hs.bounds z hz
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hpy
    exact hps z hz

theorem exists_good (hh : 0 ≤ h) (t : ℝ) (he : 0 < ε) :
    ∃ s : Stair, s.Good.{u} h t ε := by
  obtain ⟨s, hs, -⟩ := exists_rounded.{u} hh t he (fun _ => True)
    (fun x => ⟨x, ⟨le_rfl, by linarith⟩, trivial⟩)
  exact ⟨s, hs⟩

end Stair

section Growth

variable {L : Type u} [Lattice L]

/-- Cumulative quotient length along a flag `f`, relative to base `base`. -/
def growth (v : L → ℝ) (f : ℝ → L) (base X : L) (x : ℝ) : ℝ :=
  v (f x ⊔ base) - v (f x ⊔ X)

/-- Length and flag assumptions. -/
structure Line (v : L → ℝ) (f : ℝ → L) (base : L) (h : ℝ) : Prop where
  val (x y) : v (x ⊓ y) + v (x ⊔ y) = v x + v y
  mono {x y} : x ≤ y → y ≤ f 0 → v x ≤ v y
  anti : AntitoneOn f (Icc 0 h)
  base_le : base ≤ f 0

namespace Line

variable {v : L → ℝ} {f : ℝ → L} {base : L} {h : ℝ}
variable (l : Line v f base h)
include l

theorem zero {X : L} (hX : X ≤ f 0) : growth v f base X 0 = 0 := by
  rw [growth, sup_of_le_left l.base_le, sup_of_le_left hX, sub_self]

variable [IsModularLattice L]

theorem compare {X Y : L} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ h)
    (hle : f a ⊓ Y ≤ f b ⊔ X) :
    growth v f base X b - growth v f base X a ≤
      growth v f base Y b - growth v f base Y a := by
  have ha' : a ∈ Icc 0 h := ⟨ha, hab.trans hb⟩
  have hba := l.anti ha' ⟨ha.trans hab, hb⟩ hab
  have hle' : (f b ⊔ Y) ⊓ f a ≤ (f b ⊔ X) ⊓ f a := by
    apply le_inf _ inf_le_right
    rw [sup_inf_assoc_of_le _ hba, inf_comm]
    exact sup_le le_sup_left hle
  have hv := l.mono hle' (inf_le_right.trans (l.anti
    ⟨le_rfl, ha.trans ha'.2⟩ ha' ha))
  have hvX := l.val (f b ⊔ X) (f a)
  have hvY := l.val (f b ⊔ Y) (f a)
  rw [sup_comm _ (f a), ← sup_assoc, sup_of_le_left hba] at hvX hvY
  unfold growth
  linear_combination hvX - hvY + hv

/-- Triangle area bound on a suffix of the flag. -/
theorem upper {p : ℝ → L} {X : L} {u t R : ℝ} (hb : Barrier f p h t X)
    (hR : 0 ≤ R)
    (hp : ∀ y a b, 0 ≤ a → a ≤ b → b ≤ h →
      growth v f base (p y) b - growth v f base (p y) a ≤
        R * ((b - a) * max y 0))
    (hu : u ∈ Icc 0 h) :
    growth v f base X h - growth v f base X u ≤
      R * (((max (t-u) 0)^2 - (max (t-h) 0)^2) / 2) := by
  apply triangle_upper _ hu.2 _ _ hR
  intro a b hua hab hbh
  have ha := hu.1.trans hua
  exact (l.compare ha hab hbh ((hb a ⟨ha, hab.trans hbh⟩).trans
    le_sup_right)).trans (hp _ _ _ ha hab hbh)

end Line
end Growth
end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
