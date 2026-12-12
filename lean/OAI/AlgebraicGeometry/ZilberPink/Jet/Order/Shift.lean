module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Order.Slot

/-!
# Optical measurement in motion
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet.OrderBound

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Nonstandard Availability Grid ValuedLattice Matrix
variable [M : World] [Arith M] [BandRules M]

variable {T W E Q : Type}
    [Fintype T] [DecidableEq T] [FrameIx T]
    [Fintype W] [DecidableEq W] [FrameIx W]
    [Fintype E] [DecidableEq E] [FrameIx E]
    [Fintype Q] [DecidableEq Q] [FrameIx Q]

variable {k θ : ★ ℝ} {J K : Band}

/-- Valve and inclusion are arithmetic intertwiners for g and h,
via an intermediate sum movement. -/
def Shifts (valve : Matrix (W ⊕ E) T (★ ℤ)) (g : GL T (★ ℤ_[2]))
    (h : GL W (★ ℤ_[2])) : Prop :=
  ∃ f : GL (W ⊕ E) (★ ℤ_[2]),
    f.val * valve.map stone = valve.map stone * g.val ∧
    f.val * matInl W E (★ ℤ_[2]) = matInl W E (★ ℤ_[2]) * h.val

/-- Orbit request, per packet. A already transported to local coordinates.
One packet to read each pin i. -/
structure Hit (k : ★ ℝ) (m : ★ ℤ) (J K : Band)
    (A : Matrix W Q (★ ℤ_[2])) (p : Matrix W Unit (★ ℤ))
    {P : Type} (pin : Q → P) (label : P) : Prop where
  minor : Minor k J K A
  column (i : Q) (e : label = pin i) :
    ∃ D : Matrix Q Unit (★ ℤ_[2]), A * D = p.map stone ∧
      ∀ B : Band, B.hi - B.lo ≤ m → B.pMap D = B.send i

theorem Shifts.vision {ρ : ★ ℝ} {b : ValuedLattice ρ}
    {valve : Matrix (W ⊕ E) T (★ ℤ)} {g h} (s : Shifts valve g h)
    (x : b.Obj (J.line T)) :
    OrderBound.vision valve (pull (J.pMap g.val) x) =
      pull (J.pMap h.val) (OrderBound.vision valve x) := by
  obtain ⟨f,e,i⟩ := s
  have s : push (J.zMap valve) (pull (J.pMap g.val) x) =
      pull (J.pMap f.val) (push (J.zMap valve) x) := by
    nth_rw 1 [← pull_push (J.pMap_GL f).inj (push _ _)]
    rw [← Band.pMap_int, ← push_comp, ← Band.pMap_mul]
    rw [e, Band.pMap_mul, push_comp,push_pull (J.pMap_GL g).surj]
  rw [OrderBound.vision,s,OrderBound.vision, ← pull_comp, ← pull_comp,
    ← Band.pMap_int _ (matInl W E (★ ℤ)), ← Band.pMap_mul, map_matInl, i,
    Band.pMap_mul]

/-- Array inequality. One synchronized template measurement.
In local coordinates, it observes a point high and fits a visibility bound r. -/
theorem focus {P : Type} [Nonempty P] {U : SynchronizedLattices.{1} (sLog k) P}
    {field : ObjectFamily U.board (J.line T)} (sync : U.Sync field)
    (valid : Valid k J) {m : ★ ℤ} (life : 0 < level (sLog k) m)
    (R : Type) [Fintype R] [FrameIx R] {L n r : ℕ}
    (valve : Matrix (W ⊕ E) T (★ ℤ)) (p : Matrix W Unit (★ ℤ))
    (A : Matrix W Q (★ ℤ_[2])) (pin : Q → P)
    (slots : ∀ s : U.Spot,
      ∃ β v N, ∃ (d : Measure k β v N (U.board s)) (X : Case T), ∃ g h,
        Slot L n r θ R J K d X valve p ∧ Shifts valve g h ∧
        field s = pull (J.pMap g.val) (d.run J X) ∧
        Hit k m J K (h.val * A) p pin s.2) :
    (θ * n - 6*(L : ★ ℝ)) * Fintype.card Q ≤ n * r := by
  let Y : ObjectFamily U.board (J.line Q) := fun s =>
    pull (J.pMap A) (vision valve (field s))
  have sy : U.Sync Y :=
    ((sync.push _ (lineSmall _ valid _)).pull _ (lineSmall _ valid _)).pull _ (lineSmall _ valid _)
  have low (t : U.Desk) (i : Q) :
      ∃ D : Matrix Q Unit (★ ℤ_[2]),
        (∀ B : Band, B.hi - B.lo ≤ m → B.pMap D = B.send i) ∧
        2*(J.right (sLog k) - 3*L + θ*n) ≤ size (pull (J.pMap D) (Y (t,pin i))) := by
    obtain ⟨_, _, _, d, X, g, h, sl, shift, e, hit⟩ := slots (t,pin i)
    obtain ⟨D,eq,ok⟩ := hit.column i rfl
    refine ⟨D,ok,?_⟩
    unfold Y
    rw [e,shift.vision, ← pull_comp (J.pMap h.val), ← Band.pMap_mul,
      ← pull_comp, ← Band.pMap_mul,eq,Band.pMap_int]
    exact sl.lower
  choose D ok low using low
  obtain ⟨t,e⟩ := (etude life pin D (fun B b t i => ok t i B b) valid sy).exists
  let p₀ : P := Classical.ofNonempty
  have up : size (Y (t,p₀)) ≤
      2*((J.right (sLog k) + 3*L)*Fintype.card Q + n*r) := by
    obtain ⟨_, _, _, d, X, g, h, sl, shift, e, hit⟩ := slots (t,p₀)
    unfold Y
    rw [e,shift.vision, ← pull_comp, ← Band.pMap_mul]
    exact sl.upper hit.minor
  have c := (Finset.sum_le_sum (fun i _ => low t i)).trans ((e p₀).trans up)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at c
  linarith only [c]

end OAI.AlgebraicGeometry.ZilberPink.Jet.OrderBound
