module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Locate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Tour
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Tour.Return
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme.Principal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme.Proof

/-!
# Detection itinerary from tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Filter

section

variable {I J A : Type} [Fintype A] [LinearOrder A] {U : Filter I} {V : Filter J} {f : I → J}

private lemma rising_comp {k : J → A → ℤ} (h : Extreme.Rising V k)
    (hf : Tendsto f U V) : Extreme.Rising U (k ∘ f) where
  echo i := ⟨fun d hd => hf.eventually ((h.echo i).dvd d hd),
    fun d hd _ _ _ _ _ g => ((h.echo i).power_div d hd g).comp hf⟩
  tall hw := (h.tall hw).comp hf

private lemma returns_comp {p q} {s : J → Extreme.Station A}
    (h : Extreme.Returns p q V s) (hf : Tendsto f U V) :
    Extreme.Returns p q U (s ∘ f) :=
  ⟨h.lt_p, h.lt_q, rising_comp (f := f) h.k hf, rising_comp (f := f) h.l hf, fun i => (h.gap i).comp hf⟩

private lemma correct [V.NeBot] {P : J → Prop} (h : ∀ᶠ j in V, P j)
    (hf : Tendsto f U V) : ∃ g, Tendsto g U V ∧ ∀ i, P (g i) := by
  classical
  obtain ⟨j,hj⟩ := h.exists
  refine ⟨(fun i => if P (f i) then f i else j), hf.congr' ?_, fun i => ?_⟩
  · filter_upwards [hf.eventually h] with i hi
    exact (ite_eq_left hi).symm
  · dsimp
    split
    · assumption
    · exact hj

end

/-- Radar response. Uniform budget for the fixed-pole test state.
One common frame for all varying poles, with a returning wave for
each, having a signal and budget certificate at every sample. -/
theorem Ready.response [HasDonors g K] {Y X : Galaxy g K}
    {wy : Budget Y} {wx : Budget X} {b : Spark g} {d : Dial}
    (h : Ready wy wx b d) (q : Pole g K) :
    ∃ L : ℝ, 0 < L ∧ ∃ (I : Type) (U : UFrame I), U.CI ∧
      ∀ p : Pole g K, q.d.p ≠ p.d.p →
        ∃ w : Tour q p I, w.Good U b ∧ ∀ i, Radar wy wx b d (w.pilot i) L := by
  have : Nonempty g.d.High := ⟨g.pos 0⟩
  obtain ⟨L,hL,find⟩ := h.locate Extreme.detection q
  let P (p : Pole g K) :=
    (Extreme.principal_exists g.d.High p.d.p.property.one_lt q.d.p.property.one_lt).some
  let V := Filter.pi (fun p => (P p).u.f)
  let U : UFrame _ := ⟨Ultrafilter.of V⟩
  have t : Tendsto id U.f V := tendsto_id'.mpr (Ultrafilter.of_le V)
  let rq : U.Reindex (P q).u := ⟨_,tendsto_pi.mp t q⟩
  refine ⟨L,hL,_,U,rq.ci,fun p ne => ?_⟩
  obtain ⟨f,hf,hf'⟩ := correct (find ne (P p)) (tendsto_pi.mp t p)
  choose a ha ra using hf'
  refine ⟨Tour.make a, Tour.good ?_ ?_, ?_⟩
  · simp only [Tour.Returns, Tour.pilot_make, ha]
    exact returns_comp (P p).returns hf
  · rw [Tour.pilot_make]
    exact fun i => (ra i).valid
  · rw [Tour.pilot_make]
    exact ra

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
