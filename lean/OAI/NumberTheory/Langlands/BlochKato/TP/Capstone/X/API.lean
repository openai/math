module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Orchestra
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidTools
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Rank
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Iso
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.White

/-!
# X: analytic reconstruction outcomes

Our version of the analytic-equalizer recovery results, in one
venue ("orchestra"). `Recovery` is the predicate at this station.

* `classic`: activate ≥2 vertices; test *all* smooth all-color seam edges of
  positive open interval support and small span (`Recovery.all_color`, `profile`),
  both orientations, all valid labels. Score balls at stretched-exponential
  level or a special slow level.
* The actual slow standard system `auditorium` also tests color-dependent edges.
* All these systems have the same answers as scores and are finite-rank
  Banach objects in our model (ACloud with finite rank). Indeed `Ready` says
  the gauge construction works: balls intersect the equation predicates;
  similarly on tame vectors (`Concerto.Solution`).
* Restriction keeping any ≥2 of those vertices is a bijection.
* For the slow or slightly stretched levels (`Level.tiny`) also the single-edge
  laws: equation linearity (more precisely, `Ready` even for the singleton test),
  shrinking and reversing edges, uniqueness by one anchoring edge.
* `Program`: a flexibility strengthening, allowing e.g. choosing one
  optimal-lag label per directed white seam, rather than testing all labels.

Analogues, not identifications with manuscript objects; rather than
operators on common targets we use a horizontal equation predicate on
compatible streams.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Concerto Gait Studio
open scoped NNReal ENNReal

namespace Capstone
namespace X

variable {K : Type} [Group K] [TopologicalSpace K]

def Span (η : ℝ) : Prop := 0 < η ∧ η ≤ 0.08

/-- Orientations both ways; all labels on one such seam are tested. -/
def edges (η : ℝ) (x y : ℕ) : Set (Label K) :=
  {l | x ≠ y ∧ l.Valid ∧ White η l.e}

/-- Acceptable recipe for tests at span η. Valid labels only.
Test at least one label per white seam (in one orientation or
the other). Use a label of lag 0 if available. -/
structure Program (η : ℝ) (t : ℕ → ℕ → Set (Label K)) : Prop where
  legal (x y) : ∀ l ∈ t x y, x ≠ y ∧ l.Valid
  both (x y) : ∀ l ∈ edges η x y (K := K),
    (∃ s ∈ t x y, l.e = s.e) ∨ ∃ s ∈ t y x, l.e = s.e.flip
  now (x y) : ∀ l ∈ edges η x y (K := K), l.lag = 0 → ∃ s ∈ t x y, l.e = s.e ∧ s.lag = 0

theorem Program.edges (η) : Program η (edges η (K := K)) where
  legal _ _ _ m := ⟨m.1,m.2.1⟩
  both _ _ l m := .inl ⟨l,m,rfl⟩
  now _ _ l m z := ⟨l,m,rfl,z⟩

/-- Slow, or stretched exponential in depth. -/
inductive Level where
  | slow
  | growth (ρ s : ℝ) (lo : 0 < ρ) (hi : ρ < 1) (rate : 0 < s)

/-- Levels with the additional *single-equation* guarantees below. -/
def Level.tiny : Level → Prop
  | .slow => True
  | .growth ρ _ _ _ _ => ρ ≤ 0.00005

def Level.w : Level → ℕ → ℝ≥0
  | .slow => Amp.w
  | .growth ρ s _ _ _ => fun k => (Real.exp (s * ((2^(k:ℕ))^10:ℝ)^ρ)).toNNReal

theorem Level.pos (v : Level) (k) : 0 < v.w k := by
  cases v
  · exact Amp.w_pos k
  · exact Real.toNNReal_pos.mpr (Real.exp_pos _)

variable {E : Point}

abbrev music (O : Orchestra K E) (v : Level) :=
  O.rate v.w v.pos

/-- Equalizer gauge at level v. -/
abbrev classic (O : Orchestra K E) (v : Level) (η : ℝ) (A : Finset ℕ) :
    ACloud E O.standard.Score :=
  (music O v).hall A (edges η)

/-- Recovery and regularity. -/
structure Recovery (O : Orchestra K E) : Prop where
  eligible {η} {e : Seam K} : Span η → White η e → ∃ l : Label K, l.Valid ∧ l.e = e
  shrink {x y : ℕ} (ne : x ≠ y) {l s : Label K}
      (l' : l.Valid) (s' : s.Valid)
      (w : Level) (tiny : w.tiny) {u v}
      (hu : u ∈ ((music O w).tune x).tame) (hv : v ∈ ((music O w).tune y).tame) :
    s.e ≤ l.e → O.Eqn x y l u v → O.Eqn x y s u v
  reverse {x y : ℕ} (ne : x ≠ y) {l s : Label K}
      (l' : l.Valid) (s' : s.Valid)
      (w : Level) (tiny : w.tiny) {u v}
      (hu : u ∈ ((music O w).tune x).tame) (hv : v ∈ ((music O w).tune y).tame) :
    s.e = l.e.flip → O.Eqn x y l u v → O.Eqn y x s v u
  anchor {x y : ℕ} (ne : x ≠ y) {η} (hη : Span η) :
    ∃ l ∈ edges η x y, l.lag = 0 ∧
      ∀ w : Level, w.tiny → ∀ u ∈ ((music O w).tune x).tame, ∀ u' ∈ ((music O w).tune x).tame,
        ∀ v ∈ ((music O w).tune y).tame, O.Eqn x y l u v → O.Eqn x y l u' v → u = u'
  regular (A : Finset ℕ) (v : Level) (tiny : v.tiny)
      (t : ℕ → ℕ → Set (Label K))
      (legal : ∀ x y, ∀ l ∈ t x y, x ≠ y ∧ l.Valid) :
    (music O v).Ready A t
  ready (A) : O.standard.Ready A (tests 0.06)
  chronicle {η} (hη : Span η) {A : Finset ℕ} (many : 2 ≤ A.card)
      {t} (p : Program η t) (v : Level) :
    (music O v).Ready A t ∧ ∀ z, (music O v).Solution A t z ↔ O.solved A z
  recover {A A' : Finset ℕ} (sub : A' ⊆ A) (many : 2 ≤ A'.card) :
    O.standard.Recovers A A' (tests 0.06)
  finite {A : Finset ℕ} (many : 2 ≤ A.card) :
    (O.auditorium A).rank ≠ ∞

namespace Recovery

variable {O : Orchestra K E} (h : Recovery O) {η η' : ℝ} {A A' : Finset ℕ}
include h

theorem ready_classic (n : Span η) (many : 2 ≤ A.card) (v : Level) :
    (music O v).Ready A (edges η) :=
  (h.chronicle n many (.edges _) v).1

theorem white (n : Span η) (many : 2 ≤ A.card) (v : Level) (z : O.standard.Score) :
    (music O v).Solution A (edges η) z ↔ O.solved A z :=
  (h.chronicle n many (.edges _) v).2 z

theorem tame_classic (n : Span η) (many : 2 ≤ A.card) (v : Level) (z : O.standard.Score) :
    z ∈ (classic O v η A).tame ↔ O.solved A z :=
  (h.ready_classic n many v).tame.trans (h.white n many v z)

/-- The same scores are singled out by any recipe and any level. -/
theorem change_level (n : Span η) (many : 2 ≤ A.card) {t} (p : Program η t) (v : Level) :
    ((music O v).hall A t).tame = (O.auditorium A).tame :=
  Submodule.ext fun z =>
    (h.chronicle n many p v).1.tame.trans
      (((h.chronicle n many p v).2 z).trans (h.ready A).tame.symm)

theorem rescale {η} (hη : Span η) {A : Finset ℕ} (many : 2 ≤ A.card) (v : Level) :
    (classic O v η A).rank = (O.auditorium A).rank :=
  ACloud.rank_congr _ _ (LinearEquiv.ofEq _ _ (h.change_level hη many (.edges _) v))

theorem bijOn (sub : A' ⊆ A) (many : 2 ≤ A'.card) :
    Set.BijOn (O.standard.keep A') (O.auditorium A).tame (O.auditorium A').tame := by
  have eq (A) : ((O.auditorium A).tame : Set _) = {z | O.solved A z} :=
    Set.ext fun _ => (h.ready A).tame
  rw [eq,eq]
  exact h.recover sub many

/-- The restriction is an isomorphism on analytic equalizers,
even across levels and allowed spans. -/
theorem restrict (n : Span η) (n' : Span η') (sub : A' ⊆ A) (many : 2 ≤ A'.card) (v v' : Level) :
    ∃ e : (classic O v η A).tame ≃ₗ[E.R] (classic O v' η' A').tame,
      ∀ z, (e z).val = O.standard.keep A' z := by
  have b : Set.BijOn (O.standard.keep A') (classic O v η A).tame (classic O v' η' A').tame := by
    unfold classic
    rw [h.change_level n (many.trans (Finset.card_le_card sub)) (.edges _),
      h.change_level n' many (.edges _)]
    exact h.bijOn sub many
  exact ⟨LinearEquiv.ofBijective ((O.standard.keep A').restrict b.mapsTo) b.bijective,
    fun _ => rfl⟩

open scoped ContDiff in
/-- Every smooth nonnegative seam profile positive exactly on an
eligible open interval is tested. -/
theorem all_color {x y} (ne : x ≠ y) (span : Span η)
    (f : ℝ → ℝ) (smooth : ContDiff ℝ (⊤:ℕ∞) f) (nn : ∀ t, 0 ≤ f t)
    (a b : ℝ) (ab : a < b) (size : b - a < η)
    (pos : ∀ t, 0 < f t ↔ t ∈ Ioo a b) :
    ∃ l ∈ edges η x y (K := K), ∀ z, l.e z = f z.1.toAdd := by
  have pos' (t) : f t ≠ 0 ↔ t ∈ Ioo a b :=
    (lt_iff_le_and_ne'.trans (and_iff_right (nn t))).symm.trans (pos _)
  have r : Rapid (cone 4) (fun t => Real.exp (t/2) * f t) := by
    refine Rapid.compact (by fun_prop) (cone_cont _) ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := a) (b := b)) ?_
    exact fun t ht => Ioo_subset_Icc_self ((pos' t).mp
      (fun h => ht (by change Real.exp _ * _ = _; rw [h,mul_zero])))
  have fe : (fun z : TimeGroup K => f z.1.toAdd) ∈ seamSpace K := by
    refine ⟨⟨coarse K,fun _ _ _ _ => rfl⟩, fun j => ?_⟩
    obtain ⟨C,hC⟩ := r j
    exact ⟨C,fun _ => hC⟩
  let e : Seam K := ⟨_,fe⟩
  have w : White η e :=
    ⟨a,b,ab,size,fun z => nn _,fun z => pos' _,fun _ _ => rfl⟩
  obtain ⟨l,v,el⟩ := h.eligible span w
  refine ⟨l,⟨ne,v,el.symm ▸ w⟩,fun z => ?_⟩
  rw [el]; rfl

end Recovery

/-- Conversely, every edge in the white recipe has such a profile. -/
theorem profile {x y : ℕ} {l : Label K} {η} (m : l ∈ edges η x y) :
    ∃ f : ℝ → ℝ, ContDiff ℝ (⊤:ℕ∞) f ∧ (∀ t, 0 ≤ f t) ∧
      (∀ z, l.e z = f z.1.toAdd) ∧
      ∃ a b : ℝ, a < b ∧ b - a < η ∧ ∀ t, 0 < f t ↔ t ∈ Ioo a b := by
  obtain ⟨a,b,ab,len,nn,pos,bare⟩ := m.2.2
  refine ⟨fun t => l.e (Multiplicative.ofAdd t,1), ?_, fun _ => nn _,
    fun z => bare _ _, a,b,ab,len, fun t => ?_⟩
  · have e : ContDiff ℝ (⊤:ℕ∞) (fun t : ℝ => Real.exp (-(t/2))) := by fun_prop
    exact (congrArg (ContDiff ℝ (⊤:ℕ∞)) (funext fun t => l.e.via_bal _)).mpr
      (e.mul (l.e.rapid 1).smooth)
  · exact lt_iff_le_and_ne'.trans ((and_iff_right (nn _)).trans (pos _))
