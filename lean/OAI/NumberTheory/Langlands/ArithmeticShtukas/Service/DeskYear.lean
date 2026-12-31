module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Desk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ExpeditionYear

/-!
# Sky at primary campaign
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

variable {H : Type} {X : UFrame H} {M : Manifest V X}
    {x y z : Lander g K s H} {v : H → Vista g K}
    {p : Spark g}

variable {δ : g.d.Leg → ℝ} {d : H → g.d.Leg → ℝ}
variable {q : Fuel} {t : Tempo V} {i j : R.Pad V}

namespace Service

variable {Q : Service g.setup L x.d.p} {r : Q.RHitch R} {a : Q.film.Tariff D}
variable (σ : M.Sojourn v x δ p d)

abbrev sky (X : UFrame H) (x : Lander g K s H) (Q : Service g.setup L x.d.p)
    (p : Spark g) (d) (k) :=
  g.plainLag Q.scope (x.turns k) (x.halo X p d k)

omit [Serre.Available] in
lemma landing_year (M : Manifest V X) (p : Spark g) (d) (k) :
    Q.landing (.constant x.d (x.turns k)) (M.vane p d k).toRamp =
      fun _ => Q.sky X x p d k := by
  funext l
  have e : ((LongVisit.constant x.d (x.turns k)).foldRamp (M.vane p d k).toRamp).colors l =
      x.halo X p d k := by
    funext a
    rw [LongVisit.foldRamp_colors]
    exact M.halo x p d k l a
  unfold landing
  rw [e]

abbrev glare (X : UFrame H) (x : Lander g K s H) (Q : Service g.setup L x.d.p)
    (r : Q.RHitch R) (a : Q.film.Tariff D) (c : H → Multiplier)
    (p : Spark g) (d) (k) :=
  Q.rClaim (U := mainU) r a (fun _ => c k) p.face p.face (fun _ => Q.sky X x p d k)


variable (hi : (M.solo v x).Banner R t p.slot (M.flag p d) i) (c : H → Multiplier)
include σ hi

lemma Desk.years (o : Q.Desk x.d r a) :
    ∀ᶠ k in X.f,
      Q.RSlip o.ok.guide a (fun _ => c k) p.face p.face (fun _ => Q.sky X x p d k)
        (M.post R i k) (g.clock.vol (x.distance v k)) := by
  filter_upwards [σ.secure.salary hi, σ.shows, σ.range] with k s hs hr
  have g' := hs.lit s.eligible (M.view x p d k) hr
  rw [← landing_year M]
  have e := o.ticket g' rfl (z := M.vane p d k) s.toAt (fun _ => c k)
  exact e

lemma Desk.upper (o : Q.Desk x.d r a) :
    Q.RSlip o.ok.guide a (c ∘ M.row) p.face p.face ((Q.sky X x p d) ∘ M.row)
      i (g.clock.vol δ) :=
  o.ticket σ.lit rfl hi.toAt _

lemma years_mark {Ξ : Galaxy g K} {o : Payroll D R Ξ}
    (cash : Q.MatchesRange x.d r a o) (hd) :
    ∀ᶠ k in X.f,
      o.pay (v k) (c k) (M.vane p d k) (M.post R i k) x.d hd
        (Ξ.refund x.d hd (x.turns k)) =
      g.amp (x.distance v k) • Q.glare X x r a c p d k (M.post R i k) := by
  filter_upwards [σ.secure.salary hi, σ.shows, σ.range] with k s hs hr
  have e := cash hs s (c k) hd (M.view x p d k) hr
  exact e

end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
