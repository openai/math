module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare.Climb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare.Cheb

/-!
# Completing the choices at one scale

* Choose the zone late enough for frequency jumps by the
  Chebotarev lemma and late enough to make the launch costs tiny
  in band currency.
* Also reserve room for the later loss from pruning.
* Climb for contact lists, again reserving room.
* Collect all primes needed and pick saturated matrices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
open Finset Filter Real
open scoped Classical Topology

variable {ι : Type} [Fintype ι]

open Showcase

/-- Paying for discarded places, per left frequency. -/
def Agenda.risk {p : Problem ι} (A : Agenda p) (N : ℕ) :=
  (4 / tiny ι N ^ 2) * (2 * (p.W + A.r none * aspect p.W N))

/-- Factor minorizing a band target divided by exp(zone),
given a nonempty bucket on L. -/
def floorWind (N : ℕ) (L : Level) :=
  notch N * (1 / (Fintype.card L.G : ℝ)) * (exp (-1) * notch N)

variable [LinearOrder ι] {p : Problem ι} {A : Agenda p} {N : ℕ}

structure Stage (s : Stock A N) where
  F : Level
  B : Level
  lb : A.L ≤ B
  bf : B ≤ F
  base : s.First B
  R : ℝ
  point : A.risk N ≤ s.fine * (notch N * R)
  Y : Tuple p
  based : s.At F Y
  E : ι → Level
  ef (i) : E i ≤ F
  step (i) : s.Step R i (E i) Y

  S : Finset Nat.Primes
  zone : ℝ
  late : 3 ≤ zone
  launch (X) (hx : ∀ i, X i ∈ s.page i) :
    exp (Showcase.range ι N) * A.rough N X ≤ exp zone * p.W * tiny ι N
  band : exp (Showcase.range ι N) * A.risk N ≤ s.fine * (exp zone * floorWind N B)
  wind : Wind B Set.univ s.fine (notch N) (Showcase.range ι N) zone S
  echo (i x) (hx : x ∈ s.page i) :
    ∃ b : (p.P i).Broadcast x (Y i) Set.univ s.fine (E i), ∀ v ∈ b.T, v.p ∈ S
  μ : Mux p A.C F S

omit [LinearOrder ι] in
lemma Agenda.risk_nn (A : Agenda p) (N : ℕ) : 0 ≤ A.risk N := by
  have r : 0 ≤ A.r none := A.tariff _
  have w := p.W_pos
  unfold risk aspect
  positivity

lemma Stock.stage (s : Stock A N) : Nonempty (Stage s) := by
  have un : 0 < notch N := s.unit_pos
  obtain ⟨B,lb,start⟩ := ((eventually_ge_atTop A.L).and s.first).exists
  have floor_pos : 0 < floorWind N B := by unfold floorWind; positivity
  have band : ∀ᶠ Z in atTop,
      exp (Showcase.range ι N) * A.risk N ≤ s.fine * (exp Z * floorWind N B) :=
    ((tendsto_exp_atTop.atTop_mul_const floor_pos).const_mul_atTop s.fine_pos).eventually
      (eventually_ge_atTop _)
  have launch : ∀ᶠ Z in atTop, ∀ X, (∀ i, X i ∈ s.page i) →
      exp (Showcase.range ι N) * A.rough N X ≤ exp Z * p.W * tiny ι N :=
    (Set.Finite.pi' (fun i ↦ (s.page i).finite_toSet)).eventually_all.mpr fun _ _ ↦
      ((tendsto_exp_atTop.atTop_mul_const p.W_pos).atTop_mul_const (tinypos ι N)).eventually
        (eventually_ge_atTop _)
  obtain ⟨Z,l,band',go,J,w⟩ := Eventually.exists ((eventually_ge_atTop 3).and (band.and
    (launch.and (windy B univ_mem s.fine_pos un (Showcase.range ι N)))))
  obtain ⟨R,point⟩ := Eventually.exists <|
    ((tendsto_id.const_mul_atTop un).const_mul_atTop s.fine_pos).eventually
      (eventually_ge_atTop (A.risk N))
  obtain ⟨F,E,Y,bf,based,ef,step⟩ := s.climb lb start R
  have caught : ∀ᶠ S : Finset Nat.Primes in atTop, ∀ i, ∀ x ∈ s.page i,
      ∃ b : (p.P i).Broadcast x (Y i) Set.univ s.fine (E i), ∀ v ∈ b.T, v.p ∈ S := by
    refine eventually_all.mpr fun i ↦ (s.page i).eventually_all.mpr fun x hx ↦ ?_
    obtain ⟨b⟩ := (step i).emit x hx
    filter_upwards [eventually_ge_atTop (b.T.image FPlace.p)] with S hS
    exact ⟨b,fun v hv ↦ hS (mem_image_of_mem _ hv)⟩
  obtain ⟨S,bs,echo⟩ := ((eventually_ge_atTop J).and caught).exists
  obtain ⟨μ⟩ := A.mux F (lb.trans bf) S
  refine ⟨⟨F,B,lb,bf,start,R,point,Y,based,E,ef,step,S,Z,l,go,band',?_,echo,μ⟩⟩
  intro x a b hx ha hb hab C target
  obtain ⟨T,g,h⟩ := w x a b hx ha hb hab C
  exact ⟨T,fun v hv ↦ ⟨bs (g v hv).1,(g v hv).2⟩,h⟩

namespace Stage

variable {s : Stock A N} (D : Stage s)

lemma le : A.L ≤ D.F := D.lb.trans D.bf

abbrev ink := D.μ.loom.ink D.F

lemma wide_ratio {a : Blob D.ink} (h : a.Wide p.W N) :
    a.B.h / a.B.len ≤ aspect p.W N := by
  have m := a.B.len_pos
  have n : 0 < notch N := s.unit_pos
  have eq : a.B.h / a.B.len = a.B.μ / a.B.len^2 := by unfold FreqBox.μ; field_simp
  rw [eq]
  have w := p.W_pos
  refine div_le_div₀ w.le h.usable (pow_pos n _) ?_
  exact pow_le_pow_left₀ n.le h.length _

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
