module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Bill
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymCompare
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafeExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatCompact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSupported

-- internal

/-!
# Smooth composition on split bounds ([V] M3)

To put coefficients computed from a background into the algebra of
germs, work first with vector-valued profiles and actual
representatives (see `Ink`). Here we handle smooth composition, also
for entries whose regular extensions might leave the domain of
smoothness.

* `Line.smooth`: on entries with bounded splits, composition with
  functions smooth near the standard-part values preserves the
  splitting order.
* `Wisp.compare` and `Line.compare`: if two such entries differ by
  a pure-tail entry (resp., split entry) with a gain in the carrier,
  the same holds of the outputs.

Notice that for these comparisons, composing with a cutoff is
merely a device to get convenient regular parts. We don't have to
know anything about how those regular parts mutate if for example we
repeat the operation with a different cutoff.

This file is also an entry point for working out coefficients:
it imports the bill calculus, smooth comparison and ordinary convergence.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Ink

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Set

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {B : Book} {p m n : ℝ} {f g : ℋ (Point → E)}

lemma Edge.zero_sym {y : ℋ Point} (h : Edge B f 0 0) (hy : Ev (y.1 ∈ B.tail)) :
    ordinary.Sym ⊤ f y (B.cost y) 1 := /-impl-/ by
  simpa only [size₀, Book.ε_zero] using h _ hy

variable [FiniteDimensional ℝ E]

/-- Nearstandard values in an open set. -/
def Lands (B : Book) (f : ℋ (Point → E)) (S : Set E) :=
  ∀ y : ℋ Point, Ev (y ∈ B.page.area) → ∃ a ∈ S, Cv (f y) a

variable {S : Set E} {φ : E → F}

-- begin internal

private lemma Lands.cut (l : Lands B f S) (m : Lands B g S) (o : IsOpen S)
    (hφ : COn ⊤ φ S) :
    ∃ ψ : E → F, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      Same B (φ ∘ f) (ψ ∘ f) ∧ Same B (φ ∘ g) (ψ ∘ g) := by
  have sat := Sat.ev (fun y => y ∈ B.page.area)
  obtain ⟨K, k, ks, hk⟩ := sat.uniform_compact (f := f) o l
  obtain ⟨T, t, ts, ht⟩ := sat.uniform_compact (f := g) o m
  obtain ⟨χ, c, hs, one, -⟩ :=
    cutoff_closed (k.union t).isClosed o (union_subset ks ts)
  let ψ x := χ x • φ x
  have eq : EqOn φ ψ (K ∪ T) :=
    fun x hx => by simp [ψ, (one x hx).self_of_nhds]
  exact ⟨ψ, contDiff_smul_of_tsupport c (fun x hx => hφ x (hs hx)),
    Ev.forall_imp.mpr fun y hy => (hk y hy).mono fun h => eq (.inl h),
    Ev.forall_imp.mpr fun y hy => (ht y hy).mono fun h => eq (.inr h)⟩

-- end internal

lemma Back.smooth (b : Back B f 0) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Back B (φ ∘ f) 0 := /-impl-/ by
  refine ⟨fun y hy => ?_, b.fixed.map _⟩
  have h := b.sym y hy
  simp only [Book.ε_zero] at h ⊢
  exact h.smooth (fun _ _ => hφ.contDiffAt) h.val.safe_univ_ord

variable [CompleteSpace F]

lemma Wisp.compare_all (d : Wisp B (f-g) p m)
    (hf : Edge B f 0 0) (hg : Edge B g 0 0)
    (u : Firm B.page f) (v : Firm B.page g) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Wisp B (φ ∘ f - φ ∘ g) p m := /-impl-/ by
  refine ⟨fun y hy => ?_, d.low.mono (fun h y hy t =>
    sub_eq_zero.mpr (congrArg φ (sub_eq_zero.mp (h y hy t)))),
    u.op v (fun x y => φ x - φ y)⟩
  have h := hf.zero_sym hy
  have k := hg.zero_sym hy
  exact Gauge.Sym.compare_smooth (d.edge y hy) h k isOpen_univ (φ := φ)
    (fun _ _ => by simpa using hφ.contDiffAt) h.val.safe_univ_ord k.val.safe_univ_ord

lemma Line.smooth_all (h : Line B f 0 m) (hm : 0 ≤ m)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : Line B (φ ∘ f) 0 m := /-impl-/ by
  obtain ⟨a, b, w⟩ := id h
  exact ⟨_, b.smooth hφ, w.compare_all (h.edge hm) b.edge h.firm b.firm hφ⟩

lemma Line.smooth (h : Line B f 0 m) (hm : 0 ≤ m) (l : Lands B f S) (o : IsOpen S)
    (hφ : COn ⊤ φ S) : Line B (φ ∘ f) 0 m := /-impl-/ by
  obtain ⟨ψ, c, e, _⟩ := l.cut l o hφ
  exact (h.smooth_all hm c).congr e

lemma Wisp.compare (d : Wisp B (f-g) p n)
    (hf : Line B f 0 m) (hg : Line B g 0 m) (hm : 0 ≤ m)
    (x : Lands B f S) (y : Lands B g S) (o : IsOpen S) (hφ : COn ⊤ φ S) :
    Wisp B (φ ∘ f - φ ∘ g) p n := /-impl-/ by
  obtain ⟨ψ, c, e, z⟩ := x.cut y o hφ
  exact (d.compare_all (hf.edge hm) (hg.edge hm) hf.firm hg.firm c).congr (e.sub z)

lemma Line.compare (d : Line B (f-g) p m)
    (hf : Line B f 0 m) (hg : Line B g 0 m) (hm : 0 ≤ m)
    (x : Lands B f S) (y : Lands B g S) (o : IsOpen S) (hφ : COn ⊤ φ S) :
    Line B (φ ∘ f - φ ∘ g) p m := /-impl-/ by
  obtain ⟨ψ, c, e, z⟩ := x.cut y o hφ
  have t := (hg.prodMk (hf.sub hg)).smooth_all hm (contDiff_slopeMap (by simpa using c))
  -- Here the differences need not be pure-tail, so we also have
  -- to save the gain for the regular extension. The multiplier `t`
  -- is admissible for split entries by `smooth_all`.
  have r := t.op (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) d hm
  rw [zero_add] at r
  refine Line.congr ?_ (e.sub z)
  refine r.congr (Ev.all fun _ => ?_)
  simp only [Function.comp_apply, Pi.sub_apply, ContinuousLinearMap.id_apply]
  rw [slopeMap_apply, add_sub_cancel]
  exact fun _ _ => (c.of_le (by simp)).contDiffAt

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Ink
