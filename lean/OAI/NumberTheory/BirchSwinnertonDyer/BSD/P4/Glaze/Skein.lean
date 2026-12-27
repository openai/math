module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Wedge.Canvas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings.Drift
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# From global sections

Global entry from cutoff-zero open section, compactness by
testing after arch enrichment of the vertical complex.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze

open _root_.CategoryTheory CategoryTheory Limits Category Subobject
open Common P2 P3.Paired Shore Soundings Splice

set_option maxHeartbeats 30000

variable {R : Realization} {Ω : Finset Nat.Primes}
  (X : Pair (Restrict R Ω) ℤ) (p : Nat.Primes)

local notation "L" => zone X p
local notation "Z" => Lines.plumb L

/-- Enter G from cutoff zero and depth zero (new lane). -/
def strand : (X.R 1).floe p 0 0 ⟶ (Z).G.X 0 :=
  (X.R 1).cable (S := Ω) p 0 (fun _ _ => rfl) ≫ biprod.inr

abbrev hem : (X.R 1).floe p 0 0 ⟶ (zone X p).B.R 1 :=
  (surfaced R p).map ((X.R 1).β 0 0)

lemma strand_arch : strand X p ≫ (Z).arch.f 0 = hem X p ≫ biprod.inr := by
  change strand X p ≫ ((air _).map (L).arch).f 0 = _
  rw [strand, air_map, assoc]
  erw [BinSum.inr_map (airFrame (L).G 0), ← assoc]
  exact congrArg (· ≫ _) ((X.R 1).cable_arch p _)

lemma strand_loc (S : Finset Nat.Primes) (q : Ω) :
    strand X p ≫ ((Z).fin q).f 0 =
      launch S (unfurl X) p q.val ≫
        ((basin (unfurl X) p q.val).totals (dune S _ _ _) 1).arrow := by
  rw [launch_arrow]
  change strand X p ≫ ((air _).map ((L).fin q)).f 0 = _
  rw [strand, air_map, assoc]
  erw [BinSum.inr_map (airFrame (L).G 0), ← assoc]
  exact congrArg (· ≫ _) ((X.R 1).cable_loc p q.val _)

variable (s : Soundings) {S : Finset Nat.Primes} (h : S ⊆ Ω) (u : ℝ)
local notation "F" => floes (unfurl X) p (s.pin S) u

include h in
lemma fits_pin (i : ℤ) : Wide.Supported (Splaces ℚ Ω) (s.pin S i) := by
  rintro (q|v) e
  · exact s.pin_off (fun hq => e ((finite_mem_Splaces _).mpr (h hq))) i
  · exact s.pin_infinite ..

/-- Enter G at compact depths. -/
def thread (h : S ⊆ Ω) (u : ℝ) (i : ℤ) :
    (floes (unfurl X) p (s.pin S) u (i+1)).pt ⟶ (Z).G.X i :=
  (floes (unfurl X) p (s.pin S) u (i+1)).map (airFrame (L).G i)
    ((X.R _).cable p u (fits_pin s h _)) ((X.R _).cable p u (fits_pin s h _))

lemma thread_arch (i : ℤ) :
    thread X p s h u i ≫ (Z).arch.f i =
      emblem (unfurl X) p (s.pin S) u (i+1) := by
  have e (j : ℤ) : (X.R j).cable p u (fits_pin s h j) ≫ (L).arch.f j =
      (surfaced R p).map ((X.R j).β u (s.pin S j)) :=
    (X.R j).cable_arch ..
  change _ ≫ ((air _).map (L).arch).f _ = _
  erw [thread, air_map, BinSum.map_map, e, e]
  rfl

lemma thread_loc (i : ℤ) (q : Ω) :
    (((L).L q).totals (s.shallows S (unfurl X) p q.val) (i+1)).Factors
      (thread X p s h u i ≫ ((Z).fin q).f i) := by
  have m (j : ℤ) :
      MapsTo ((X.R j).cable p u (fits_pin s h j) ≫ ((L).fin q).f j) ⊤
        (s.shallows S (unfurl X) p q.val j) := by
    rw [MapsTo, push_top]
    refine le_trans ?_ ((X.R j).beach_le_coast p q.val u (s.depth S j q.val))
    rw [image_le_iff]
    erw [cable_loc]
    simpa only [pin_finite, neg_neg] using (X.R j).flare_depth p q.val u (s.pin S j)
  rw [← image_le_iff, ← push_top, ← (F (i+1)).subobj_top]
  change MapsTo (_ ≫ ((air _).map ((L).fin q)).f _) _ _
  erw [thread, air_map, BinSum.map_map]
  exact ((F _).mapsTo_map _).mpr ⟨m _,m _⟩

variable {v : Ω} (E : Wedge v (zone X p))
open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

lemma thread_corner (i : ℤ) (q : Ω)
    (hq : (E.c q).lan = s.shallows S (unfurl X) p q.val) :
    thread X p s h u i ≫ (E.corner q).f i = 0 := by
  have h := thread_loc X p s h u i q
  rw [← hq] at h
  let D := ((L).L q).totals (E.c q).lan (i+1)
  have f : D.arrow ≫ (E.width q).f i = 0 :=
    ((E.strip_ses q).f i).zero
  erw [Wedge.corner, comp_f, ← assoc, ← factorThru_arrow D _ h, assoc, f, comp_zero]

variable {V : Type*} [Category* V] [Abelian V] (Q : R.sat.RAb ⥤ V)
  [Q.Additive] [PreservesFiniteLimits Q] {W : V}

include h
/-- Compactness detection by the enriched arch target. -/
lemma pulled_short
    (x : W ⟶ Q.obj ((Z).G.X 0)) (z : W ⟶ Q.obj (F (1+1)).pt)
    (hz : z ≫ Q.map (emblem (unfurl X) p (s.pin S) u (1+1)) =
      x ≫ Q.map ((Z).arch.f 0) ≫ Q.map ((Z).B.d 0 1))
    (q : Ω) (hq : (E.c q).lan = s.shallows S (unfurl X) p q.val) :
    x ≫ Q.map ((Z).G.d 0 1) ≫ Q.map ((E.corner q).f 1) = 0 := by
  have : Mono (Z).arch := inferInstanceAs (Mono ((air _).map (L).arch))
  have eq : z ≫ Q.map (thread X p s h u 1) = x ≫ Q.map ((Z).G.d 0 1) := by
    erw [← cancel_mono (Q.map ((Z).arch.f 1)), assoc, assoc, ← Q.map_comp,
      thread_arch, hz, ← Q.map_comp, (Z).arch.comm, Q.map_comp]
  rw [← assoc, ← eq, assoc, ← Q.map_comp, thread_corner _ _ _ _ _ _ _ _ hq, Q.map_zero, comp_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze
