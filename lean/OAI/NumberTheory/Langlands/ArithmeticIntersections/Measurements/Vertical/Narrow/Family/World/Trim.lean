module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Certificate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Wide
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stripe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Bridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Place
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Lift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic

/-!
# Supplement: raw brackets, including center costs

To aid comparison with the MS canonicity method in X, proof of Apartment spectrum.
On any stripes one needs, get the explicit raw cuts, readings, and costs.
In particular use this both on strips avoiding horizontal frequency (where
the MS uses ray readings for canonicity) and on stripes centered around
horizontal (to implement vanishing-center costs).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow.Family.World

open Assembly Model Filter
open scoped RealInnerProductSpace Topology

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {A : Family p N κ} {w : A.World} {l r : ℝ}

/-- Raw cuts for the stripe part. Moreover, this stripe signal:
reads at prices ≤ d on the intersection
(in particular reads on the rays corresponding to the walls);
admits upgrades at cost estimated on the intersection if noncentral. -/
def Trim (w : A.World) (t d : ℝ) (a : Apt N) (X : Raw p Ls)
    (C : Cell Plane) (hl : l ≠ 0) (hr : r ≠ 0) : Prop :=
  let D := C ⊓ stripe hl hr
  ∃ Y Z, w.Cut t d l X Y ∧ w.Cut t d r (X-Y) Z ∧
    (∀ v b, (∀ q ∈ D, ⟪v, q⟫ + b ≤ d) → w.Read (a.atTime t v) Z b) ∧
    (¬D.IsCentral → ∀ b,
      w.Afford (A.full (0,t) Z b) (max (b-d) 0 * (Λ Plane).real D))

variable [Sound A]
variable {U : Model A.data} [Good U]
variable {X : Raw p Ls} {C : Cell Plane} {t d : ℝ} {a : Apt N}

variable {x : U.A w t}

private lemma price (h : Word X x) (hd : Grade x d) (ho : (U.cuts w t a).On C x)
    (hn : ¬C.IsCentral) (b : ℝ) :
    w.Afford (A.full (0,t) X b) (max (b-d) 0 * (Λ Plane).real C) := by
  intro z hz
  have cont : Continuous fun y => max (y-d) 0 * (Λ Plane).real C := by fun_prop
  obtain ⟨y, hy, hz⟩ := ((eventually_mem_nhdsWithin).and
    ((cont.continuousWithinAt (x := b) (s := Set.Ioi b)).eventually (gt_mem_nhds hz))).exists
  obtain ⟨_, hu, huz⟩ := exists_between hz
  obtain ⟨v, g, k⟩ := Good.upgrade x hn ho hd y hu
  have h' := h.extend (BaseLaw.cost_le g)
  have has := (Sound.val_iff h'.live.1 y).mp (h'.grade.mp k) b hy
  exact Afford.reflect g (LiveAt.isOpen h.live.1).full has z (by simpa using huz)

private lemma reaches (h : Word X x) (cp : A.data.Compact w X)
    (hd : Grade x d) (ho : (U.cuts w t a).On C x)
    (v : Plane) (b : ℝ) (hb : ∀ q ∈ C, ⟪v, q⟫ + b ≤ d) :
    w.Read (a.atTime t v) X b := by
  apply (Good.read_iff (M := U) cp t a v b).mpr
  rw [h.eq]
  intro c r hr
  by_cases le : r ≤ d
  · exact (Parapet.grade_proj a c hd).mono le
  · have dj : Disjoint C c :=
      fun _ i j q hq => (le ((hr q (j hq)).trans (hb q (i hq)))).elim
    simp [ho.disjoint dj]

variable [Engine] [Nontrivial N] [WideAPI A]

private lemma future_trim (h : Word X x) (hd : Grade x d) (ho : (U.cuts w t a).On C x)
    (hl : l ≠ 0) (hr : r ≠ 0) (lr : l ≤ r) :
    ∀ᶠ v in w.future, v.Trim t d a X C hl hr := by
  refine future_iff.mpr fun _ g => ?_
  obtain ⟨_, i, _, p⟩ := cut_free
    ((h.extend g.le).grade.mp (Parapet.grade_map _ hd)) hl
  obtain ⟨_, j, Z, q⟩ := cut_free p.high.val hr
  refine ⟨_, i.trans j, fun v k => ?_⟩
  have p := p.extend (j.trans k).le
  have q := q.extend k.le
  have e := (((g.trans i).trans j).trans k).le
  let I := stripe hl hr
  let z := (U.cuts v t a).proj I (U.map e x)
  have hz : Word Z z := by
    unfold z I stripe
    rw [inf_comm, ← CellCuts.proj_proj]
    exact (((h.extend e).half p.low p.high a hl).2.half q.low q.high a hr).1
  have cp : A.data.Compact v Z := by
    refine ⟨_, _, l, _, ?_, q.low⟩
    simpa using p.high.sub (q.high.mono le_rfl lr)
  have gd : Grade z d := Parapet.grade_proj _ _ (Parapet.grade_map _ hd)
  have o : (U.cuts v t a).On (C ⊓ I) z :=
    ((Parapet.on_map e ho).proj I).inf (CellCuts.on_proj ..)
  exact ⟨_, _, p, q, reaches hz cp gd o, price hz gd o⟩

/-- Attain trims for countably many tasks, including upgrade costs on every
center stripe in a sequence. -/
theorem trims {I : Type} [Countable I] {t d l r : I → ℝ}
    {a : I → Apt N} {C : I → Cell Plane} {X : I → Raw p Ls}
    (hx : ∀ i, w.Val (t i) (X i) (d i))
    (ho : ∀ i, (U.cuts w _ (a i)).On (C i) (U.val w (t i) (X i)))
    (hl : ∀ i, l i ≠ 0) (hr : ∀ i, r i ≠ 0) (lr : ∀ i, l i ≤ r i) :
    ∃ v, w.Free v ∧ ∀ i, v.Trim (t i) (d i) (a i) (X i) (C i) (hl i) (hr i) :=
  attained (eventually_countable_forall.mpr fun i =>
    future_trim ⟨(hx i).1, rfl⟩ ((Good.grade_val (hx i).1 _).mpr (hx i).2) (ho i) _ _ (lr i))

end Narrow.Family.World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
