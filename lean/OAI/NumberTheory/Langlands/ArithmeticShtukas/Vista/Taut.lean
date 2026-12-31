module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista.Depot
public import OAI.NumberTheory.Langlands.AcProjectors

/-!
# Tautness

To check narrowing fixation with a scalar wash, *only* an agreement at the
wide width is necessary. Indeed if the wide ceiling is a summand in
a test air, intersection with reduction kernel is given by scalar action.
Then the diamond survives because that action is one of the arrows
compatible with wash.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista
open Filter LatticeModifications
open scoped Ac

section

variable {C D : Ac} [Abel C] [Abel D]
  {X Y : C} {u : Mor X X} {v : Mor Y Y}

/-- Absence of scalar image defect at one operator u. -/
def Taut (u : Mor X X) (q : Sb X) := q ⊓ u.range ≤ u.push q

theorem taut_projector {p : Mor X X} (h : p.Idem) (e : u ≫ₐ p = p ≫ₐ u) :
    Taut u p.range := by
  intro x hx
  obtain ⟨hx, y, rfl⟩ := Sb.mem_inf.mp hx
  refine Mor.mem_push.mpr ⟨p y, ⟨_,rfl⟩, ?_⟩
  rw [← Mor.seq_apply, ← e, Mor.seq_apply, h.mem_range.mp hx]

theorem taut_of_map {F : AF C D} (ex : F.Exact) (fa : F.Faithful)
    {p : Sb X} (h : Taut (F.map u) (F.sub p)) : Taut u p := by
  refine fa.sub_le_sub.mp ?_
  rw [ex.sub_inf, ex.sub_range, ex.sub_push]
  exact h

theorem taut_of_monic {f : Mor X Y} (m : f.Monic) (e : u ≫ₐ f = f ≫ₐ v)
    {p : Sb X} (h : Taut v (f.push p)) : Taut u p := by
  refine m.push_le_push.mp ?_
  rw [← Mor.seq_push, e, Mor.seq_push]
  apply le_trans _ h
  refine le_inf (f.push_mono inf_le_left) ((f.push_mono inf_le_right).trans ?_)
  rw [← Mor.range_seq, e]
  exact Mor.range_seq_le ..

end

theorem Pad.Fits.pad_idem {C : Ac.{0}} [Abel C] {X Y : C} {p : Pad X Y} {q}
    (h : p.Fits q) : p.pad.Idem :=
  Mor.ext fun x => by rw [Mor.seq_apply]; exact h.fix (h.reads x)

open High

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}]
variable {I : Type} {U : UFrame I}
  {A B : I → Cloud} [∀ i, QLinear (A i).C] [∀ i, QLinear (B i).C]
  {W w : I → Width}

theorem Depot.idem (p : Depot A) (m : Sky A U W)
    (h : ∀ᶠ i in U.f, (p.here (W := W) i).pad.Idem) :
    (p.trace m).pad.Idem := by
  dsimp only [Mor.Idem, Depot.trace, raw, edge]
  rw [← ULPlan.map_seq]
  exact m.plan.map_congr_ae _ _ h

variable [∀ i, (A i).Central] [∀ i, (B i).Central]

/-- Scalar on air, at any sequence of times. -/
def time (m : Sky A U W) (r : I → ℝ) (X : m.plan.cat) : Mor X X :=
  m.plan.map X X (fun i => ((A i).scalar (W i) (r i)).app _)

theorem time_nat (m : Sky A U W) (r : I → ℝ) {X Y : m.plan.cat} (f : Mor X Y) :
    time m r _ ≫ₐ f = f ≫ₐ time m r _ := by
  symm
  refine m.plan.natural (AF.id _) (AF.id _) _ ?_ f
  intro X Y g
  change m.plan.map X Y g ≫ₐ time m r Y = time m r X ≫ₐ m.plan.map X Y g
  rw [time, time, ← ULPlan.map_seq, ← ULPlan.map_seq]
  exact m.plan.map_congr _ _ fun i => ((A i).scalar (W i) (r i)).natural (g i)

theorem time_push_le (m : Sky A U W) (r : I → ℝ) {X : m.plan.cat} (p : Sb X) :
    (time m r X).push p ≤ p := by
  have : (p.incl ≫ₐ time m r X).range ≤ p.incl.range := by
    rw [← time_nat]
    exact Mor.range_seq_le ..
  rwa [Mor.range_seq, Sb.range_incl] at this

theorem Depot.taut_top (p : Depot A) {m : Sky A U W}
    (h : (p.trace m).pad.Idem) (r) : Taut (time m r _) (p.top m) :=
  taut_projector h (time_nat ..)

variable {m : Sky A U W} {m' : Sky B U W}

theorem High.kernel {n : Sky A U w} (h : High m n) (X) :
    (h.reduction X).ker = (time m (fun i => (w i).1) _).range := by
  rw [reduction, time, ← ULPlan.sub_range, ← ULPlan.sub_ker]
  exact m.plan.sub_congr _ fun i => Cloud.ker_reduce ..

variable {F : ∀ i, AF (A i).N (B i).N}
  (s : ∀ i, (A i).Spree (B i) (F i))
  (b : m.Rises m' (fun i => (s i).scale))

theorem flush_tracks_time (hs : ∀ᶠ i in U.f, (s i).Scalar)
    (X) (r) :
    (flush s b X).Tracks (flush s b X) (time m r _) (time m' r _) :=
  Bulk.Rinse.tracks _ _ _ _ <| hs.mono fun i e =>
    Cloud.Spree.follows_tintWash (e _ (r i) _)

theorem flush_time_range (X) (h : w ≤ W) :
    (flush s b X).down (time m (fun i => (w i).1) _).range =
      (time m' (fun i => (w i).1) _).range := by
  erw [time, time, ← ULPlan.sub_range, ← ULPlan.sub_range, Bulk.Rinse.down_sub]
  apply m'.plan.sub_congr
  intro i
  have e := tint_reach (h i) (s i) (X i) ⊥
  erw [((s i).tintWash (w i) (X i)).map_bot, AF.sub_bot, AF.sub_bot, Mor.pull_bot, Mor.pull_bot,
    Cloud.ker_reduce, Cloud.ker_reduce] at e
  exact e

/-- Indeed to establish the diamond we need
`wash q ∩ range(τ) ≤ wash (q ∩ range(τ))` for the designated scalar.
The left side is bounded by `τ (wash q)` by tautness. And specialization
of τ gives `τ (wash q) ≤ wash (τ q)`, which suffices. -/
theorem diamond_time_range
    (hs : ∀ᶠ i in U.f, (s i).Scalar)
    (h : w ≤ W) (X) (q)
    (ht : Taut (time m' (fun i => (w i).1) _) ((flush s b X).down q)) :
    (flush s b X).Diamond q (time m (fun i => (w i).1) _).range := by
  rw [Bulk.Rinse.diamond_iff_inf]
  apply le_antisymm
  · exact le_inf ((flush s b X).mono inf_le_left) ((flush s b X).mono inf_le_right)
  erw [flush_time_range s b X h]
  refine ht.trans ((flush_tracks_time s b hs X _).inc ?_)
  exact le_inf (time_push_le ..) (Mor.push_le_range ..)

/-- Fixation from taut specialization of the ceiling. -/
theorem Depot.fixed {n : Sky A U w} (h : High m n)
    (p : Depot A)
    (hs : ∀ᶠ i in U.f, (s i).Scalar)
    (ht : Taut (time m' (fun i => (w i).1) _) (p.ceiling s b)) :
    p.Fixed h s b := by
  rw [Fixed, h.kernel]
  exact diamond_time_range s b hs h.wide p.wall (p.top m) ht

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista
