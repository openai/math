module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Shade

/-!
# Locality criterion

A depth on a sector of the root-place fiber pushes to a depth
on another sector on changing root, given a slot gain.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Spine

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} (J : Spine S)
variable {M N O : Coef} {X Y T : Test}

variable {v : VPlace} {U V : Set PinPoint} {p q : Pin}

/-- Paid restriction of a Laurent element satisfying a global depth
and a (possibly deeper) depth on the sector U. -/
theorem ship_bay (l : X ≤ Y) (c : Checkers v U p) (k : Checkers v V q)
    {d e : Holes} (g : (J.port M X).Gain (drip K Y.root d - drip K X.root e))
    {t u : ℝ} (h : (J.port M X).Gain (tack K Y.root (t • p) - tack K X.root (u • q)))
    {y} (base : y ∈ (J.fil M Y).tail v (d v)) (extra : y ∈ J.bay M Y v U (d v + t)) :
    (J.thin M l).loc v y ∈ J.bay M X v V (e v + u) := by
  obtain ⟨b,m⟩ := J.safe_plain M l v (e v + u)
  obtain ⟨x,-,a⟩ := (J.on M Y).approximate ⟨y,base⟩ (max b (d v + t))
  let z := ((J.port M Y).emb _).f x
  obtain ⟨r,hr,n⟩ := (Port.bay_iff (J.on ..) (a.mono (le_max_right ..))).mp extra
  have full : z ∈ (J.port M Y).lot (jet d + t • p) := by
    refine (J.port M Y).lot_anti ?_ ((J.tight M Y).lot_meet (jet d) r ⟨⟨x,rfl⟩,hr⟩)
    intro i
    by_cases f : i.rational = v ∧ i ∈ U
    · exact le_max_of_le_right (by simpa [c i,f] using n i f.1 f.2)
    · exact le_max_of_le_left (by simp [c i,f])
  refine ⟨(J.plain M l).f z, ⟨jet e + u • q,?_, fun i f m' => by simp [k i,f,m']⟩,
    (J.sync_plain M l).matched (J.on ..) (J.on ..) m (a.mono (le_max_left ..))⟩
  exact (J.fare_plain M l).sends (Pegs.tack Y.rooted _).neg
    (by simpa [drip,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using g.add h) full

theorem ship_dark (l : X ≤ Y) (c : Checkers v U p) (k : Checkers v V q)
    (h : ∀ u : ℝ, 0 ≤ u → ∃ t : ℝ,
      (J.port M X).Gain (tack K Y.root (t • p) - tack K X.root (u • q))) :
    J.dark M Y v U ≤ (J.dark M X v V).comap ((J.thin M l).loc v) := by
  intro y hy
  obtain ⟨b,n⟩ := (J.on M Y).good.exhaust v y
  let d := Finsupp.single v b
  obtain ⟨a,g⟩ := (J.root M X).reach (Pegs.drip (l.1.1 Y.rooted) (-d))
  have gain : (J.port M X).Gain (drip K Y.root d - drip K X.root (-a)) := by
    simpa [add_comm] using g
  rw [Submodule.mem_comap, dark, Port.dark,Submodule.mem_iInf]
  intro s
  let u := max (s - (-a) v) 0
  obtain ⟨t,r⟩ := h u (le_max_right ..)
  exact (J.port M X).bay_anti _ _ (sub_le_iff_le_add'.mp (le_max_left ..))
    (J.ship_bay l c k gain r (by simpa [d]) (J.bay_dark _ _ _ _ _ hy))

end Spine
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
