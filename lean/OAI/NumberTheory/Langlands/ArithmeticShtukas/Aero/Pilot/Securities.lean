module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Stall
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Trim
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.MatchesRange

/-!
# Moving unary quotes match payment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission

variable {q p : Pole g K} {a : Pilot q p} {b : Spark g}


namespace Pilot

variable (a b)

/-- Exact shifted colors used by the service receiving the second visit. -/
abbrev harbor :=
  (a.y.foldRamp (a.both b)).colors mainU.nonempty.some

lemma harbor_eq (z : Col) :
    a.harbor b z = a.fold ((a.box b).colors z) :=
  a.y.foldRamp_colors _ _ _

lemma view : FoldView p.d a.s.k (a.xPal b) (a.harbor b) :=
  fun _ z _ => (a.harbor_eq b z).symm

lemma viewXY : FoldView p.d a.s.k (a.xy b) (a.harbor b) :=
  fun _ z _ => (a.harbor_eq b z).symm

variable {a b}

lemma Trim.harbor (t : a.Trim b) (z) :
    g.d.Range g.clock p.d.P (a.harbor b z) := by
  rw [a.harbor_eq]
  exact t.range z

lemma Ok.shows (h : a.Ok) : a.host.Shows p.d a.s.k :=
  ⟨.inr a.right_mem, h.right.safe, h.right.nonneg, h.right.mono, p.fixes _⟩

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {D : Depot L} {R : RGov g K L}
variable {X : Galaxy g K} {o : Payroll D R X}
variable {Q : Service g.setup L p.d.p} {r : Q.RHitch R} {d : Q.film.Tariff D}

abbrev low (a : Pilot q p) (b : Spark g) (r : Q.RHitch R) (d : Q.film.Tariff D)
    (c : Multiplier) (j : R.Pad mainU) :=
  Q.toll r d (fun _ => c) b.face (a.xPal b).toRamp a.y j

lemma pay_eq (h : a.Valid b) (t : a.Trim b)
    (mr : Q.MatchesRange p.d r d o) (c : Multiplier)
    {j} (paid : R.Salaried a.host b.slot (a.xPal b) j) :
    o.pay a.v c (a.xPal b) j p.d p.good (p.z X a.s.k) =
      a.gain • a.low b r d c j := by
  rw [p.z_eq]
  have landing : Q.landing a.y (a.xPal b).toRamp =
      fun _ => g.plainLag Q.scope a.s.k (a.harbor b) := rfl
  unfold low Service.toll
  rw [landing]
  have u := mr h.shows paid c p.good (a.view b) (fun z _ => t.harbor z)
  exact u

end Pilot
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
