module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Scope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.HighAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.Shape

/-!
# Widening a scope
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Filter

variable {p : ℕ} [Fact p.Prime] {F : GField}

abbrev Tests (r : Request F) (ι : F →+* Cp p) (b : Scope) :=
  r.Comparing ι (r.rate p) b.δ b.H

/-- A widened scope has enough actual samples to estimate errors uniformly
on the smaller scope. -/
structure Widen (r : Request F) (ι : F →+* Cp p) (a b : Scope) : Prop where
  le : a ≤ b
  sample : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∃ S : Finset (Request.Sample p F),
    (∀ s ∈ S, b.Touch r ι s.k s.color s.y s.t) ∧
    ∀ {f}, Tests r ι b f → (∀ s ∈ S, |f s.y s.t| ≤ δ) →
      ∀ {y t}, Thick a.δ y → t ∈ a.J → |f y t| ≤ ε

variable {r : Request F} {ι : F →+* Cp p} {a b : Scope}

theorem exists_widen [HighAPI] {w} (hr : r.Fits p w) (hl : r.Local ι) (a : Scope) :
    ∃ b, Widen r ι a b := by
  obtain ⟨h⟩ := HighAPI.high r hl hr.rate_pos a.pos a.high
  let b : Scope :=
    ⟨h.δ', h.pos, h.h', a.high.trans h.higher,
      a.ks ∪ h.samples.image Request.Sample.k⟩
  exact ⟨b, ⟨h.thinner.le, h.higher.le, Finset.subset_union_left⟩, by
    intro ε hε
    let δ := min ε (ε/h.K)
    refine ⟨δ, lt_min hε (div_pos hε h.K_pos), h.samples, ?_, ?_⟩
    · intro s hs
      obtain ⟨d,hd⟩ := exists_rat_gt (s.t / r.rate p)
      exact ⟨h.thick hs,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs), h.mem hs,
        d, h.hits hs d, (div_le_iff₀' hr.rate_pos).mp hd.le⟩
    · intro f hf hf' y t hy ht
      have e : h.K * δ ≤ ε := (le_div_iff₀' h.K_pos).mp (min_le_right _ _)
      exact abs_le.mpr
        ⟨(neg_le_neg e).trans (h.lower hf hf' hy t ht),
          (h.upper hf (fun s hs => (le_abs_self _).trans (hf' s hs)) hy t ht).trans
            (min_le_left _ _)⟩⟩

namespace Widen

variable (hab : Widen r ι a b)
include hab

theorem zero {f} (hf : Tests r ι b f)
    (hz : ∀ {k h y t}, b.Touch r ι k h y t → f y t = 0)
    {y t} (hy : Thick a.δ y) (ht : t ∈ a.J) :
    f y t = 0 := by
  apply abs_nonpos_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ,hδ,S,hS,hest⟩ := hab.sample ε hε
  rw [zero_add]
  exact hest hf (fun s hs => by rw [hz (hS s hs), abs_zero]; exact hδ.le) hy ht

theorem small {I : Type*} {U : Filter I} (f : I → AinfC p → ℝ → ℝ)
    (hf : ∀ᶠ i in U, Tests r ι b (f i))
    (hz : ∀ {k h y t}, b.Touch r ι k h y t →
      Tendsto (fun i => f i y t) U (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in U, ∀ y t, Thick a.δ y → t ∈ a.J → |f i y t| ≤ ε := by
  obtain ⟨δ,hδ,S,hS,hest⟩ := hab.sample ε hε
  have : ∀ᶠ i in U, ∀ s ∈ S, |f i s.y s.t| ≤ δ := by
    rw [eventually_all_finset]
    intro s hs
    filter_upwards [(hz (hS s hs)).eventually (Metric.ball_mem_nhds _ hδ)] with i hi
    rw [Real.dist_eq, sub_zero] at hi
    exact hi.le
  filter_upwards [hf,this] with i hi hiz
  exact fun _ _ => hest hi hiz

/-- If pair contact holds everywhere, actual contact and rank laws at
actual hits, and the rank defect passes the analytic test, then full
contact on the smaller scope. -/
theorem contact {X : Type*} [Lattice X] [Ranked X] {c : Schedule F X}
    (Y : AinfC p → ℝ → X)
    (hc : ∀ {y y' d t}, Thick a.δ y → Thick a.δ y' → r.Close ι y y' d →
      t ∈ a.J → t ≤ r.rate p * d → Y y t = Y y' t)
    (htest : Tests r ι b (fun y t => rk (Y y t) - t*c.mass))
    (hh : ∀ {k h y t}, b.Touch r ι k h y t →
      rk (Y y t) = t*c.mass ∧ ∀ s ∈ Set.Ioc (0:ℝ) 1, c.strip k h s (s*t) ≤ Y y t) :
    Contact r ι a 0 c Y :=
  Contact.of_exact hc
    (fun hy ht => sub_eq_zero.mp (hab.zero htest (fun hi => sub_eq_zero.mpr (hh hi).1) hy ht))
    (fun hi => (hh (hi.mono hab.le)).2 _)

end Widen

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
