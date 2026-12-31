module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.RayPass

/-! Shaving exactly splits in dawn-band view. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP Filter Function
open scoped NNReal DC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

namespace Bench

variable (Q : Bench A p I)

def ReadsBand (n : ℕ) (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t') : Prop :=
  ∀ v, v ∈ Q.band w t t' le n ↔
    ∃ z, Q.address n (Q.pole t) z = v ∧ Q.Suffix n (Q.reach le) z

namespace Cool
variable {Q} {ok : Holes → Holes → Prop} (g : Q.Cool ok) (n : ℕ)
include g

lemma longer_address {i j : Q.Reach} (h : j ≤ i) (z) :
    Q.address n j (Q.longer n h z) = Q.address n i z := by
  funext x
  have k := (Q.stretch_maps n h (Q.vx x)).send_pass
    (g.Vsound n i x) (g.Vsound n j x) (z x)

  rw [DC.id_H] at k
  exact k

lemma unique_address : Injective (Q.address n Q.dawn) := by
  intro _ _ e
  funext x
  apply (g.Vsound n Q.dawn x).injective ((g.held.vx x).Γzero (g.day.vx x) n)
  exact congrFun e x

lemma bare_address : Exact (Q.address n Q.dawn) (Q.shave n) := by
  intro v
  constructor
  · intro e
    have a (x) := ((g.Vsound n Q.dawn x).exactH (v x)).mp (congrFun e x)
    choose z hz using a
    exact ⟨z, funext hz⟩
  · rintro ⟨z,rfl⟩
    funext x
    have k := ((g.Vsound n Q.dawn x).exactH _).mpr ⟨z x,rfl⟩
    exact k

lemma incidence_zero {i j : Q.Reach} {h : j ≤ i}
    (fee : ok i.val j.val) {z} (hz : Q.Suffix n h z) (e) :
    Q.incidence n e (Q.address n i z) = 0 := by
  rw [← g.send_gap n h fee]
  apply ((g.Esound n j e).exact _).mpr
  obtain ⟨_,_,a⟩ := hz e
  exact ⟨_,a.symm⟩


lemma manifest {w : VPlace} {t t' : ℝ≥0} (le : t ≤ t')
    (fee : ok (Q.hot t) (Q.hot t'))
    {h : ℝ≥0} (early : ok Q.day (Q.hot h))
    (low : Q.Color (Q.hot h) 1) (small : h ≤ t')
    (hot : Q.Hot w t) (hot' : Q.Hot w t')
    (read : Q.ReadsBand n w t t' le) :
    Q.Manifest n w t t' le where
  infinity := g.infinity
  vertices x := (g.Vsound n _ x).front ((g.held.vx x).Γzero (g.frost.vx x) n)
    (hot.hot.vx x n 1 (by decide))
  edges e := (g.Esound n _ e).front ((g.held.y e).Γzero (g.frost.y e) n)
    (hot'.hot.y e n 1 (by decide))
  rays := g.rays n (Q.reach le) fee
  witness := read
  dawn_sound := g.Vsound n Q.dawn
  longer := g.longer_address n Q.pole_le
  unique := g.unique_address n
  bare := g.bare_address n
  split v := by
    rw [read v,g.bare_address n v]
    constructor
    · rintro ⟨⟨y,hy,sy⟩,z,rfl⟩
      refine ⟨z,rfl,fun e => ?_⟩
      have zero := g.incidence_zero n fee sy e
      have hle : Q.pole h ≤ Q.dawn := Q.pole_le
      have cost : ok Q.dawn.val (Q.pole h).val := early
      rw [hy,← g.send_gap n hle cost] at zero

      have ref := (g.Esound n (Q.pole h) e).injective ((g.held.y e).Γzero (low.y e) n)
      have van := ref (zero.trans (map_zero _).symm)
      rw [g.longer_gap n Q.pole_le (Q.reach small) hle cost (Q.reach le) fee,van,map_zero]
    · rintro ⟨z,rfl,gap⟩
      refine ⟨⟨_,g.longer_address n Q.pole_le z,fun e => ?_⟩,z,rfl⟩
      refine ⟨0,0,?_⟩
      rw [gap,map_zero,map_zero,add_zero,map_zero]

end Cool
end Bench

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
