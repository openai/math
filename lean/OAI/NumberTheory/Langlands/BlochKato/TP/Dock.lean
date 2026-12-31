module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Twin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Mask
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Cross
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Rect
import OAI.NumberTheory.Langlands.TensorSbBasic
import Mathlib.Tactic.LinearCombination

/-!
# One axis: category and Room setup

The Room (`mask.grid`) has two independent pins. Its quotient
cells fit *monically* due to disjointness of hooks from pin increments.
This greatly simplifies the swap.
-/

/-!
### One hook on a cross

A slot tests in one tensor of quotients; pulls strictly.
Also some tools on cell ranges in an intersection grid.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join

open Script
open scoped Ac

section

variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
  {X Y X' Y' : C}

/-- The killed part for one test. -/
def bar (x : Sb X) (y : Sb Y) : Sb (X ⊗ₒ Y) :=
  x.tensor ⊤ ⊔ Sb.tensor ⊤ y

theorem ker_tensor (f : Mor X X') (g : Mor Y Y') :
    (f ⊗ₐ g).ker = bar f.ker g.ker := by
  symm
  apply eq_of_le_of_rk_ge
  · rw [← (f ⊗ₐ g).pull_bot, ← Mor.push_le_iff]
    simp [bar, Mor.push_sup, Sb.push_tensor]
  · have e : ∀ {A B : C} (i : Mor A B),
        rk i.range = len C A - rk i.ker :=
      fun i => eq_sub_of_add_eq' ((len C).ker_add_rk i)
    have k := e (f ⊗ₐ g)
    rw [Mor.range_tensor, rk_tensor, e, e, TensorMeasured.len_tObj] at k
    unfold bar
    apply le_of_eq
    rw [eq_sub_iff_add_eq.mpr (rk_sup_add_rk_inf _ _),
      ← tensor_inf, inf_top_eq, top_inf_eq]
    simp only [rk_tensor, Sb.rk_top]
    linear_combination k

theorem proj_bar (x : Sb X) (y : Sb Y) :
    (x.proj ⊗ₐ y.proj).ker = bar x y := by
  rw [ker_tensor, Sb.ker_proj, Sb.ker_proj]

theorem pull_bar (f : Mor X X') (g : Mor Y Y') (x : Sb X') (y : Sb Y') :
    (f ⊗ₐ g).pull (bar x y) = bar (f.pull x) (g.pull y) := by
  rw [← proj_bar, ← Mor.ker_seq, tMap_seq_tMap, ker_tensor, Mor.ker_seq, Mor.ker_seq,
    Sb.ker_proj, Sb.ker_proj]

omit [Measured C] [TensorMeasured C] in
theorem bar_mono {x x' : Sb X} {y y' : Sb Y} (hx : x ≤ x') (hy : y ≤ y') :
    bar x y ≤ bar x' y' :=
  sup_le_sup (Sb.tensor_mono hx le_rfl) (Sb.tensor_mono le_rfl hy)

theorem sends_bar {f : Mor X X'} {g : Mor Y Y'} {x x' y y'}
    (h : f.Sends x x') (k : g.Sends y y') :
    (f ⊗ₐ g).Sends (bar x y) (bar x' y') := by
  rw [Mor.sends_iff_pull, pull_bar]
  exact bar_mono h k

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Join

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid

variable {C : Ac.{0}} [Abel C]
  {Q : Type} [Lattice Q] [Nonempty Q]
  (g : Grid C Q)
  {p q r s t : Q}

/-- Part of cell q coming from p ≤ q. -/
def inlet (h : p ≤ q) := (g.inc h).range

theorem mem_inlet (h : p ≤ q) (x) :
    x ∈ g.inlet h ↔ g.incl q x ∈ g.wire p :=
  (g.incl_mem_iff h x).symm

theorem inlet_self : g.inlet (le_refl p) = ⊤ := by
  simp [inlet]

theorem inlet_bot [Measured C] (h : p ≤ q) (e : len C (g.obj p) = 0) :
    g.inlet h = ⊥ :=
  (len_faithful C).sb_eq_zero.mp ((g.sb_range_inc h).trans e)

variable {g}

theorem Actor.Plays.sends_inlet {a : g.Actor} {f : Mor (g.obj q) (g.obj s)}
    (h : a.Plays f) (k : a.Sends p r) (i : p ≤ q) (j : r ≤ s) :
    f.Sends (g.inlet i) (g.inlet j) := by
  intro x hx
  rw [mem_inlet, h]
  exact k ((g.mem_inlet i _).mp hx)

namespace Meet

variable (m : g.Meet)
include m

theorem inlet_inf (h : p ≤ r) (k : q ≤ r) :
    g.inlet h ⊓ g.inlet k = g.inlet (inf_le_left (b := q) |>.trans h) :=
  m.range_inf h k

theorem pull_inlet (h : p ≤ q) (i : r ≤ p) (j : s ≤ q) (e : p ⊓ s = r) :
    (g.inc h).pull (g.inlet j) = g.inlet i := by
  ext x
  change g.inc h x ∈ g.inlet j ↔ _
  rw [mem_inlet, mem_inlet, incl_inc, ← e, m]
  exact (and_iff_right (incl_mem ..)).symm


/-- Test against cells indexed by an inf-family. -/
theorem inlet_test [Measured C]
    {ι : Type} {S : Finset ι} (ne : S.Nonempty)
    {J : Type} [SemilatticeInf J] (i : ι → J)
    (f : J → Q) (meet : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    {z : Sb (g.obj p)}
    (test : ∀ j ∈ S, ∃ le : f (i j) ≤ p, z ≤ g.inlet le)
    (vanish : len C (g.obj (f (S.inf' ne i))) = 0) :
    z = ⊥ := by
  obtain ⟨le, hz⟩ := Finset.inf'_induction (p := fun a => ∃ le : f a ≤ p, z ≤ g.inlet le)
    ne i (by
      rintro a ⟨i, h⟩ b ⟨j, k⟩
      rw [meet]
      refine ⟨inf_le_left.trans i, ?_⟩
      rw [← m.inlet_inf i j]
      exact le_inf h k) test
  exact bot_unique (hz.trans_eq (g.inlet_bot le vanish))

end Meet
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid

end

/-! ### Dock -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join

noncomputable section
open Script Twist
open scoped Ac

/-- Slice in the active axis. -/
@[instance_reducible] def slice {P J : Type} [Nonempty P] [Nonempty J]
    [SemilatticeSup P] [SemilatticeSup J]
    {C : Ac.{0}} [Abel C] (g : Grid C (P × J)) (j : J) :
    Grid C P :=
  g.reindex (fun p => (p, j)) (fun _ _ h => ⟨h, le_rfl⟩)

/-- One-axis join input, with marker grid `M` already rescaled. -/
structure Dock
    (C : Ac.{0}) [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    {A : Anch} (b : Piers P) (k : Beacon P A)
    (J μ : Type) [AddCommGroup J] [Lattice J] [IsOrderedAddMonoid J] where
  valid : k.Valid b
  wt : J → ℝ
  W : Grid C (P × J)
  meet : W.Meet
  lenW (p) : len C (W.obj p) = b.size p.1 * wt p.2
  move (p : P) : b.mass p = 0 →
    ∃ a c : W.Actor, a*c = 1 ∧ c*a = 1 ∧ a.Shifts (p, 0) ∧ c.Shifts (-(p, 0))
  M : k.I → Grid C (Context A μ)
  rect (n) : Rect (M n) (k.δ n)⁻¹
  twin (n j I) : Twin b k (slice W j) (window (M n) I)

namespace Dock

/-- Room context. -/
abbrev Cell (J μ : Type) := (Pin × J) × Base μ

section
variable {P J : Type} [AddCommGroup P] [Lattice P] [AddCommGroup J]
    (b : Piers P)

/-- Pin embeddings, with passive coordinates. -/
def atPin : Pin × J →+ P × J :=
  b.pin.prodMap (AddMonoidHom.id J)

theorem mono_atPin [Lattice J] : Monotone (atPin (J := J) b) :=
  fun _ _ h => ⟨b.mono_pin h.1, h.2⟩

variable {A : Anch} {μ : Type}

@[instance_reducible] def amb (p : Cell J μ) : (P × J) × Context A μ :=
  (atPin b p.1, p.2.full)

theorem mono_amb [Lattice J] : Monotone (amb (J := J) (μ := μ) (A := A) b) :=
  fun _ _ h => ⟨mono_atPin _ h.1, Base.full_mono h.2⟩

def cut (p : Pin × J) (x : P) : P × J :=
  (b.pin p.1 - x, p.2)


theorem cut_add (p q : Pin × J) (x) :
    cut b (p+q) x = cut b p x + atPin b q := by
  refine Prod.ext ?_ rfl
  change b.pin (p.1+q.1) - x = b.pin p.1 - x + b.pin q.1
  rw [map_add]
  abel

end

variable {A : Anch} {μ : Type} in
theorem attach_le (p : Base μ) (a : A) :
    p.attach a ≤ p.full := Base.attach_le le_rfl le_top

variable {A : Anch} {μ : Type} in
theorem inf_attach {p q : Base μ} (h : p ≤ q) (a : A) :
    p.full ⊓ q.attach a = p.attach a :=
  Prod.ext (Prod.ext (inf_eq_left.mpr h.1) (top_inf_eq _)) (inf_eq_left.mpr h.2)

variable {P J μ : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup J] [Lattice J] [IsOrderedAddMonoid J]
  {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
  {A : Anch} {b : Piers P} {k : Beacon P A}
  (d : Dock C b k J μ)
  (n : k.I)

include d in
theorem cut_le (p : Pin × J) (i : k.Hook n) :
    cut b p i.val.1 ≤ atPin b p :=
  ⟨sub_le_self _ (d.valid.nonneg n i), le_rfl⟩

include d in
theorem inf_cut {p q : Pin × J} (h : p ≤ q) (i : k.Hook n) :
    atPin b p ⊓ cut b q i.val.1 = cut b p i.val.1 := by
  apply Prod.ext _ (inf_eq_left.mpr h.2)
  change b.pin p.1 ⊓ (b.pin q.1 - i.val.1) = b.pin p.1 - i.val.1
  rw [← sub_eq_zero, inf_sub]
  convert d.valid.disjoint n i (q.1-p.1) (sub_nonneg.mpr h.1) using 1
  rw [map_sub]
  congr 1 <;> abel

@[instance_reducible] def inletW (p : Pin × J) (i : k.Hook n) :=
  d.W.inlet (d.cut_le n p i)


@[instance_reducible] def inletM (p : Base μ) (i : k.Hook n) :=
  (d.M n).inlet (attach_le p i.val.2)

theorem pullW {p q : Pin × J} (h : p ≤ q) (i) :
    (d.W.inc (mono_atPin b h)).pull (d.inletW n q i) = d.inletW n p i :=
  d.meet.pull_inlet _ _ _ (d.inf_cut n h i)

theorem meetM : (d.M n).Meet := (d.rect n).inf

theorem pullM {p q : Base μ} (h : p ≤ q) (i) :
    ((d.M n).inc (Base.full_mono h)).pull (d.inletM n q i) = d.inletM n p i :=
  (d.meetM n).pull_inlet _ _ _ (inf_attach h _)

@[instance_reducible] def board := cross d.W (d.M n)

theorem meet_board : (d.board n).Meet := cross_meet _ _ d.meet (d.meetM n)

def slot (p : Cell J μ) (i : k.Hook n) : Sb ((d.board n).obj (amb b p)) :=
  bar (d.inletW n p.1 i) (d.inletM n p.2 i)

theorem pull_slot {p q : Cell J μ} (h : p ≤ q) (i) :
    ((d.board n).inc (mono_amb b h)).pull (d.slot n q i) = d.slot n p i := by
  change (d.W.inc (mono_atPin b h.1) ⊗ₐ (d.M n).inc (Base.full_mono h.2)).pull
    (bar (d.inletW n q.1 i) (d.inletM n q.2 i)) = _
  rw [pull_bar, d.pullW n h.1, d.pullM n h.2]
  rfl


def mask : Mask (d.board n) (amb (A := A) (J := J) (μ := μ) b) where
  mono := mono_amb b
  N p := Finset.univ.inf (d.slot n p)
  pull h := by
    apply eq_of_forall_le_iff
    intro z
    rw [← Mor.push_le_iff, Finset.le_inf_iff, Finset.le_inf_iff]
    simp only [Mor.push_le_iff, d.pull_slot n h]

theorem mask_le (p i) :
    (d.mask n).N p ≤ d.slot n p i :=
  Finset.inf_le (Finset.mem_univ _)

theorem sends_mask {p q : Cell J μ}
    {f : Mor ((d.board n).obj (amb b p)) ((d.board n).obj (amb b q))}
    (s : ∀ i, f.Sends (d.slot n p i) (d.slot n q i)) :
    f.Sends ((d.mask n).N p) ((d.mask n).N q) := by
  rw [Mor.sends_iff_push]
  exact Finset.le_inf fun i _ => Mor.push_le_iff.mpr ((d.mask_le n p i).trans (s i))

/-- The finite-stage Room. -/
@[instance_reducible] def room : Grid C (Cell J μ) := (d.mask n).grid

end Dock
end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join
