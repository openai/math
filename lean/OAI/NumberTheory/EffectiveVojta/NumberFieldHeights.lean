module

public import OAI.NumberTheory.EffectiveVojta.HeightTest
import OAI.NumberTheory.EffectiveVojta.InterpretingHeights
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import OAI.NumberTheory.Transcendence.Arith.Place.Budget

/-!
# Existence of height readings on number field points
-/

public section

namespace OAI.NumberTheory.EffectiveVojta

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.Arith

variable {F : Type} [Field F] [NumberField F]

private lemma test_of_coordHeight {r : Recipe} {β : F} {xs vs : List F}
    (hvs : vs ∈ r.eval β xs) (hn : ∃ z ∈ vs, z ≠ 0) :
    r.HeightTest β xs (coordHeight vs) := by
  have hr := Set.finite_range vs.get
  obtain ⟨z, hz, hn⟩ := hn
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hz
  have : Nonempty (Fin vs.length) := ⟨i⟩
  refine ⟨vs, hvs, Finsupp.ofSupportFinite _ (Place.hasFiniteSupport_log_abvMax hr),
    (projectiveHeight_eq hr).trans (Place.logHeight_eq _ hr), fun v => ⟨?_, ?_⟩⟩
  · intro z hz h
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hz
    exact Real.log_le_log (v.abv.pos h) (v.le_abvMax hr j)
  · obtain ⟨j, hj⟩ := v.exists_eq_abvMax hr
    refine ⟨_, List.get_mem vs j, ?_, congrArg Real.log hj⟩
    have h := (v.abv.pos hn).trans_le (v.le_abvMax hr i)
    rintro he
    rw [← hj, he, map_zero] at h
    exact lt_irrefl _ h

variable {X Y : Scheme.{0}} {K : Type} [Field K] [Algebra K F] {π : X ⟶ Sp K}
variable {f : Y ⟶ X} {a : Patch π} {α : K}

private lemma test_of_realizes {G : Generator Y} {r : Recipe} (h : G.Realizes f a α r)
    (y : Y.pt F) (hy : π.pt (f.pt y) = Sp.pt (algebraMap K F))
    (hx : (f.pt y).support ∈ a.U) :
    r.HeightTest (algebraMap K F α) (a.coord (f.pt y)) (G.height y) := by
  obtain ⟨⟨vs, hvs⟩, hval⟩ := h y hy hx
  rw [← G.coordHeight_eq y (hval hvs)]
  exact test_of_coordHeight hvs (G.exists_ne_zero_mem y (hval hvs))

/-- Reading the actual presentation height from source patch coordinates is possible. -/
theorem Presentation.Realizes.reading {L : Y.Modules} {P : Presentation L} {c : HeightCode}
    (h : P.Realizes f a α c) (y : Y.pt F) (hy : π.pt (f.pt y) = Sp.pt (algebraMap K F))
    (hx : (f.pt y).support ∈ a.U) :
    HeightReading c (algebraMap K F α) (a.coord (f.pt y)) (P.height y) :=
  ⟨_, _, test_of_realizes h.1 y hy hx, test_of_realizes h.2 y hy hx, rfl⟩

end OAI.NumberTheory.EffectiveVojta
