module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Snowfall

/-!
# Sailed grants give uniformly eligible traces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Filter Measurements Lantern
open scoped Topology

namespace Grant

variable {E : Finset Nat.Primes} {U : UFrame ℕ} {p : Nat.Primes}
    {s : ChainShelf} {g : Grant s} {v : ℝ}

lemma Sailed.glint (hs : Sailed E U.f g v) (hp : p ∈ E) {t : ℝ} (ht : 0 ≤ t) :
    (∀ᶠ j in sky U p, Snow (j.base _) (g.glimpse p t j)) ∧
    Tendsto (fun j => dist (j.base _) (g.glimpse p t j)^2) (sky U p)
      (𝓝 (v * t^2)) := by
  obtain ⟨k,hk,w,hw,ha⟩ := hs
  have h : ∀ᶠ j in sky U p, Snow (j.base _) (g.glimpse p t j) ∧
      dist (j.base _) (g.glimpse p t j)^2 = w j.n * t^2 := by
    filter_upwards [sky_shines U p, (sky_n U p).eventually ha,
      (sky_M U p).eventually (eventually_ge_atTop (t*k))] with j hj hr hm
    have hm0 : 0 * k ≤ (j.m : ℝ) := by simp
    specialize hr j.ear.listener hp
    refine ⟨hj.snow (hr.white ht hm), ?_⟩
    unfold Lantern.base glimpse
    rw [← hr.zero]
    refine Eq.trans (hj.scans.dist_sq (j.L.sensorRow (s j.n)) (hr.tame le_rfl hm0)
      (hr.tame ht hm) (hr.travel le_rfl ht hm0 hm)) ?_
    rw [zero_sub, neg_sq]
  exact ⟨h.mono (fun _ hj => hj.1),
    ((hw.comp (sky_n U p)).mul_const _).congr' (h.mono fun _ hj => hj.2.symm)⟩


lemma Sailed.affordable [VerticalSystem] (hs : Sailed E U.f g v)
    (hl : g.Listed) (hp : p ∈ E) {t : ℝ} (ht : 0 ≤ t) :
    Affordable U (g.glimpse p t) where
  snow := (hs.glint hp ht).1
  bound := ⟨_, (hs.glint hp ht).2.eventually
    (ge_mem_nhds (lt_add_one _))⟩
  listed := by
    obtain ⟨c,rfl⟩ := hl.named
    exact ⟨fun m n => c n p m t, .of_forall fun _ => rfl⟩

end Grant
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
