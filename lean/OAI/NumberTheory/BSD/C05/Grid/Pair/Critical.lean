module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Eff
import OAI.NumberTheory.BSD.C04.Herm.Det
import OAI.NumberTheory.BSD.C04.ColRat
import Mathlib.Algebra.Order.Star.Real

/-!
# Critical point completions

A critical completion of `f` at `W` is a point face `p` extending `f` (by
appends, no thinning) with `W` equal on the tangent to the cost of `p`.
Here we prove existence when `W` is rational and positive definite on
the tangent. The capacity equality and largeness are proved separately.
-/

public section

namespace OAI.NumberTheory.BSD

section Single

open Matrix
variable {ι : Type*} [Finite ι]

theorem Herm.outer_cast_rat_wall {v : ι → ℚ} (h : v ≠ 0) :
    ∃ (w : Wall ι) (t : ℝ), 0 < t ∧ (Herm.outer v).cast ℝ = t • w.sq ℝ := by
  obtain ⟨c, hc⟩ := Col.exists_col v h
  refine ⟨c.wall 0, algebraMap ℚ ℝ (Col.content v ^ 2),
    by rw [map_pow]; exact pow_pos (by simpa using Col.content_pos h) 2, ?_⟩
  conv => lhs; rw [← hc, outer_smul, ← Col.sq_eq, cast_smul_algebraMap, Col.cast_sq]
  rw [Wall.sq_wall]

namespace Face

/-- If at most dim-many positive wall costs give a PD sum, then equality
is necessary, and we can append them all for a critical completion. -/
theorem exists_point_of_cost_sum_pd {F : Face ι ℝ} {α : Type*} (X : α → Herm ι ℝ)
    (hx : ∀ i, X i = 0 ∨ ∃ (w : Wall ι) (t : ℝ), 0 < t ∧ X i = t • w.sq ℝ)
    (s : Finset α) (hc : s.card ≤ F.dim) (h : F.PD (∑ i ∈ s, X i)) :
    s.card = F.dim ∧
      ∃ P, F.Subset P ∧ P.dim = 0 ∧ P.cost = F.cost + ∑ i ∈ s, X i := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty =>
    rw [PD, Finset.sum_empty, eff_zero] at h
    have : F.dim = 0 := by
      by_contra hn
      exact lt_irrefl _ (h.diag_pos ⟨0, Nat.pos_of_ne_zero hn⟩)
    exact ⟨this.symm, F, fun _ _ => rfl, this, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hc ⊢
    rw [Finset.sum_insert hi] at h ⊢
    have hn : F.eff (X i) ≠ 0 := by
      intro he
      rw [PD, eff_add, he, zero_add] at h
      exact (ih (by omega) h).1.not_lt hc
    obtain ⟨w, t, ht, he⟩ := (hx i).resolve_left (fun h0 => hn (by rw [h0, eff_zero]))
    have hw : F.Free w := by
      by_contra hn'
      exact hn (by rw [he, eff_smul, eff_wall_zero hn', smul_zero])
    have h' := h.of_subset (F.subset_add w t).support
    rw [PD, eff_add, he, eff_smul, eff_support ((hw.mem_support_add ht).mpr (.inl rfl)),
      smul_zero, zero_add] at h'
    have hd := hw.dim_add ht
    obtain ⟨hc', P, hs, hP, e⟩ := ih (by omega) h'
    refine ⟨by omega, P, (F.subset_add w t).trans hs, hP, ?_⟩
    rw [e, hw.cost_add ht.le, he, add_assoc]

/-- A rational PD effective width admits a critical completion. -/
theorem exists_critical_of_eff {F : Face ι ℝ} (D : Herm (Fin F.dim) ℝ)
    (h : D.PD) (hr : D.Rational) :
    ∃ P, F.Subset P ∧ P.dim = 0 ∧ D = F.eff P.cost := by
  let := Fintype.ofFinite ι
  obtain ⟨D, rfl⟩ := hr
  obtain ⟨d, v, hd, hdv⟩ := Herm.exists_eq_sum_outer (Herm.cast_nonneg_iff.mp h.nonneg)
  choose u hu using fun i => (F.isTangent_tangent ℚ).surjective (v i)
  let X (i : Fin F.dim) := (d i • Herm.outer (u i)).cast ℝ
  have e : F.eff (∑ i, X i) = D.cast ℝ := by
    rw [eff_sum, hdv, Herm.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by
      dsimp only [X]
      rw [← cast_eff, eff_smul, eff_outer, hu]
  have hx (i) : X i = 0 ∨ ∃ (w : Wall ι) (t : ℝ), 0 < t ∧ X i = t • w.sq ℝ := by
    rcases (hd i).eq_or_lt with hi | hi
    · left; simp [X, Herm.cast_zero, ← hi]
    by_cases hz : u i = 0
    · left; simp [X, Herm.cast_zero, hz, Herm.outer_zero]
    obtain ⟨w, t, ht, he⟩ := Herm.outer_cast_rat_wall hz
    exact .inr ⟨w, algebraMap ℚ ℝ (d i) * t, mul_pos (by simpa) ht, by
      dsimp only [X]
      rw [Herm.cast_smul_algebraMap, he, mul_smul]⟩
  have hp : F.PD (∑ i, X i) := by rw [PD, e]; exact h
  obtain ⟨_, P, hs, hP, he⟩ := exists_point_of_cost_sum_pd X hx _ (by simp) hp
  exact ⟨P, hs, hP, by rw [he, eff_add, e, eff_cost, zero_add]⟩

theorem rational_eff (F : Face ι ℝ) {A : Herm ι ℝ} (hr : A.Rational) :
    (F.eff A).Rational := by
  obtain ⟨B, rfl⟩ := hr
  exact ⟨_, F.cast_eff ℝ B⟩

theorem exists_critical {F : Face ι ℝ} {A : Herm ι ℝ} (h : F.PD A) (hr : A.Rational) :
    ∃ P, F.Subset P ∧ P.dim = 0 ∧ F.eff A = F.eff P.cost :=
  exists_critical_of_eff _ h (F.rational_eff hr)

end Face
end Single

namespace C05.DFace

variable {ι κ σ : Bool → Type}
variable [∀ i, Finite (ι i)] [∀ i, Finite (κ i)] [∀ i, Finite (σ i)]

/-- Critical completion of `f` at width `W`. -/
structure Critical (f : DFace ι) (W : DWidth ι) (p : DFace ι) : Prop where
  subset : f.Subset p
  point : p.Point
  eff : f.eff W = f.eff p.cost

variable {f g p : DFace ι} {U W : DWidth ι}

namespace Critical

theorem le (h : f.Critical W p) : f ≤ p := h.subset.le

theorem mono (h : f.Critical W p) (hfg : f.support ⊆ g.support) (hs : g.Subset p) :
    g.Critical W p :=
  ⟨hs, h.point, eff_eq_mono hfg h.eff⟩

theorem congr (h : f.Critical W p) (he : f.eff U = f.eff W) :
    f.Critical U p :=
  ⟨h.subset, h.point, he.trans h.eff⟩

theorem lift (h : f.Critical W p) (e : DIso ι κ) :
    (f.lift e.toEmb).Critical (W.lift e.toEmb) (p.lift e.toEmb) :=
  ⟨h.subset.lift _, by simpa [Point] using h.point, by
    rw [cost_lift]
    exact eff_eq_lift h.eff _⟩

theorem join {g q : DFace κ} {V : DWidth κ}
    (hf : f.Critical U p) (hg : g.Critical V q) (s : DIso (DSum ι κ) σ) :
    (s.joinFace f g).Critical (s.joinWidth U V) (s.joinFace p q) :=
  ⟨s.joinFace_subset hf.subset hg.subset, s.point_joinFace.mpr ⟨hf.point, hg.point⟩, by
    rw [DIso.cost_joinFace]
    exact s.eff_eq_join hf.eff hg.eff⟩

theorem block {g q : DFace κ} {V : DWidth κ}
    (hf : f.Critical U p) (hg : g.Critical V q) :
    (f.block g).Critical (U.block V) (p.block q) := by
  rw [← DIso.id_joinFace, ← DIso.id_joinFace, ← DIso.id_joinWidth]
  exact hf.join hg _

end Critical

theorem Subset.critical (h : f.Subset p) (hp : p.Point) : f.Critical p.cost p :=
  ⟨h, hp, rfl⟩

theorem Point.critical (hp : p.Point) : Critical ⊥ p.cost p :=
  (bottom_subset p).critical hp

theorem critical_bot : Critical ⊥ W p ↔ p.Point ∧ p.cost = W :=
  ⟨fun h => ⟨h.point, (bot_eff_injective h.eff).symm⟩, by
    rintro ⟨hp, rfl⟩
    exact hp.critical⟩

theorem _root_.OAI.NumberTheory.BSD.Face.eff_eq_dim_zero {ι : Type*} [Finite ι] {F : Face ι ℝ}
    (h : F.dim = 0) (A B : Herm ι ℝ) :
    F.eff A = F.eff B := by
  ext i
  exact False.elim (by have := i.isLt; omega)

theorem Point.eff_eq (hp : p.Point) (U W) : p.eff U = p.eff W :=
  funext fun i => Face.eff_eq_dim_zero (point_iff.mp hp i) _ _

theorem Critical.refl (hp : p.Point) (W) : p.Critical W p :=
  ⟨.refl _, hp, hp.eff_eq ..⟩

theorem rational_eff (f : DFace ι) (hr : W.Rational) : (f.eff W).Rational :=
  fun i => (f i).rational_eff (hr i)

theorem PD.exists_critical_of_eff (h : f.PD W) (hr : (f.eff W).Rational) :
    ∃ p, f.Critical W p := by
  choose p hs hp he using fun i => Face.exists_critical_of_eff _ (h i) (hr i)
  exact ⟨p, subset_iff.mpr hs, point_iff.mpr hp, funext he⟩

theorem PD.exists_critical (h : f.PD W) (hr : W.Rational) : ∃ p, f.Critical W p :=
  h.exists_critical_of_eff (f.rational_eff hr)

end C05.DFace
end OAI.NumberTheory.BSD
