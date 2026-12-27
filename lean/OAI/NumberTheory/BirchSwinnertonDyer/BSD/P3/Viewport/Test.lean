module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Viewport.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Viewport.RedGraph

/-!
# The test criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open Vol Probe SharedCat _root_.CategoryTheory CategoryTheory Limits Opposite Adic

namespace Viewport

variable (z : Viewport) (p : Nat.Primes)
variable {P : Probe} [P.Saturated] {X Y : Lat P}

open Filter
open scoped ENNReal Topology ERankMetric RankMetric

section

variable (V : Bool → Lat P) (f : V false ⟶ V true)

lemma rep_redGraph :
    (Transport.Rep.biproduct (fun b => z.rep (V b))).Sub
      (fun i => redGraph V f (z.m i))
      (photo (fun b => (z.eval P).obj (V b)) ((z.eval P).map f)) := by
  rw [← (leg_eq_photo (fun b => (z.eval P).obj (V b))
    ((z.eval P).map f.domLeft) ((z.eval P).map f.domRight)
    ((z.eval P).map f)).mpr
      ⟨inferInstance, by rw [← Functor.map_comp, f.domLeft_comp]⟩]
  exact (rep_leg (fun b => z.rep (V b)) (z.rep_left f) (z.rep_right f)).image

variable (β : towerOf p (V false) ⟶ towerOf p (V true))

lemma test_gap (h : Test z p f β) :
    Tendsto (fun i =>
      edist (redGraph V f (p.val ^ z.m i))
        (photo (fiber V (p.val ^ z.m i)) (level p (z.m i) β))
      / (z.power p).unit i)
    z.φ (𝓝 0) := by
  have r := (z.power p).rep_redGraph V f
  unfold Test at h
  rw [h] at r
  have t := (z.power p).tendsto_gap r (rep_photo _ (z.rep_asArrow p β))
  rw [edist_self] at t
  exact t

lemma test_redGraph (h : Test z p f β) (n : ℕ) :
    redGraph V f (p.val ^ n) =
      photo (fiber V (p.val ^ n)) (level p n β) := by
  let S (n : ℕ) := photo (fiber V (p.val ^ n)) (level p n β)
  change _ = S n
  suffices redGraph V f (p.val ^ n) ∈ closure {S n} by simpa using this
  refine closure_blocks (S := fun n => {S n}) (redGraph_pure V f p)
    (photo_pure (levels V p) (levels_flat V p) β) ?_ n
  intro δ hδ N
  obtain ⟨i, hi, t⟩ := ((z.high.eventually (eventually_ge_atTop N)).and
    (z.eventually_lt_depth p (z.test_gap p V f β h) δ hδ)).exists
  exact ⟨z.m i, hi, S (z.m i), rfl, t⟩

lemma chart_iff_redGraph :
    Chart p f β ↔ ∀ n,
      redGraph V f (p.val ^ n) = photo (fiber V (p.val ^ n)) (level p n β) := by
  constructor
  · intro h
    exact standard.test_redGraph p V f β (h.test _)
  · intro h
    apply (chart_iff_reflect ..).mpr
    intro n
    exact ((leg_eq_photo (fiber V _) _ _ _).mp (h n)).2

private lemma test_iff_internal :
    Test z p f β ↔ Chart p f β :=
  ⟨fun h => (chart_iff_redGraph p V f β).mpr (z.test_redGraph p V f β h),
    Chart.test _⟩

end

/-- One length ultralimit suffices to recognize *all* depths. -/
theorem test_iff_chart (f : X ⟶ Y) (β : towerOf p X ⟶ towerOf p Y) :
    Test z p f β ↔ Chart p f β :=
  z.test_iff_internal p (fun b => cond b Y X) f β

end Viewport
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
