module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.LatitudeReserve
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face

/-!
# Call sign for dealer claims at both axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude

open LatticeModifications Supply Iris Clearance Mandate

private theorem white {f : Face} {x : f → ℚ} (h : ∀ j, 0 < x j) :
    f.White (f.extend x) where
  supports := Face.supports_extend _ _
  nonneg := Face.extend_nonneg fun j => (h j).le
  positive r hr := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hr
    refine ⟨z.2, ?_⟩
    have hp := h ⟨z,hz⟩
    rw [← Face.extend_val f x] at hp
    exact hp

private theorem cast_extend {f : Face} (x : f → ℚ) :
    (fun i : f => ((f.extend x i : ℚ) : ℝ)) = (fun i => (x i : ℝ)) :=
  funext fun _ => congrArg _ (Face.extend_val ..)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {P : Site l y} {L : Layout P} {d : Dealer S} {D : Domain S.clock}

theorem Sunny.callSign (s : Sunny D L) (domain : D.Good)
    (cov : d.Coverage) (g : P.Good) :
    CallSign P d (d.bid p D) (P.X.extend L.hx) (P.Y.extend L.hy)
      (P.t.sched.paint P.X L.wx) where
  left := white (s.red.left.width_pos domain.pos)
  right := white (s.red.right.width_pos domain.pos)
  here := congrArg _ (cast_extend _)
  there := (congrArg (P.t.sched.paint P.Y) (cast_extend _)).trans s.pigment.symm
  good := d.bid_good _ _
  wins := (cov.contract domain p).wins g L s

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude
