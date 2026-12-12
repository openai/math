module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.PeriodEstimates
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Covering by parties

On a placement, pick available tickets. The space of all such
is semialgebraic; cover by parties.
-/
open scoped unitInterval
open _root_.Topology Filter Matrix
open OAI.NumberTheory.Transcendence Geo PeriodBounds MarkedSystems
open Transport
open OAI.NumberTheory.Transcendence.Groups (FI)
open HodgeMetric GrowthBounds

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B}
open scoped Matrix.Norms.Elementwise

namespace FamilyBounds
variable {n : ℕ → FI} {L : ∀ m, Line G (n m)} {M : G.Choice}
  (h : FamilyBounds M L) {C : Cart G}

def OK (b : B.U.Mark) (u : GrowthTerm) : Prop :=
  ∀ m, ‖((h.rise m).P b).val‖ ≤ charge B (stop B b) ^ u.eval m

lemma widen {b s t} (p : h.OK b s) (w : s.eval ≤ t.eval) : h.OK b t :=
  fun m => (p m).trans (pow_le_pow_right₀ (one_le_two.trans (charge_bound _ _)) (w m))

lemma OK_loopFamily (P : LoopFamily C) : BoundExists fun u => ∀ x, h.OK ((P.r x).point M) u := by
  let a := h.fare P
  refine ⟨a.bill, fun x m => ?_⟩
  rw [(P.r x).stop_point (h.pages m).choice]
  exact (Matrix.norm_le_iff (pow_nonneg (P.loopScale x).nonneg _)).mpr
    (fun i j => ((a.pay m x).entry i j).norm_le)

def AdmissibleTemplate (C : Cart G) (N : ℕ) (b : B.U.Mark) (v : G.Arena) : Prop :=
  stop B b = v.1 ∧ C.AdmissibleLoops v ∧ C.BoundedLoops v (charge B v.1 ^ N)

variable {N : ℕ}
section
variable {X : Type} [SACoord X] [TopologicalSpace X] [SASpace Set.univ X]

lemma piece [ContractibleSpace X] {b : X → B.U.Mark} {v : X → G.Arena}
    (d : Continuous b) (c : Continuous v) (s : SA Set.univ v)
    (k : ∀ x, AdmissibleTemplate C N (b x) (v x)) : BoundExists fun u => ∀ x, h.OK (b x) u := by
  obtain ⟨R,e,t,a⟩ := Cart.alongside (h.pages 0).choice h.geom c
    (fun x => (k x).2.1.lot) d (fun x => (k x).1)
  let A : LoopFamily C := {
    X := X
    r := R
    travels := t
    sa := by rw [funext e]; exact s
    controlledGateLaws := fun x => by rw [e]; exact (k x).2.1
    N := N
    modest := fun x => by rw [tip,e]; exact (k x).2.2 }
  rw [← funext a]; exact h.OK_loopFamily A

lemma blanket {b : X → B.U.Mark} {v : X → G.Arena}
    (d : Continuous b) (c : Continuous v) (s : SA Set.univ v)
    (k : ∀ x, AdmissibleTemplate C N (b x) (v x)) : BoundExists fun u => ∀ x, h.OK (b x) u := by
  have := Cart.semialgebraicQE
  have := SATopology.assemblyStep
  obtain ⟨_,W,g⟩ := SATopology.exists_good_cover Set.univ X
  have p (i) : BoundExists fun u => ∀ x : W i, h.OK (b x) u := by
    by_cases n : (W i).Nonempty
    · have := (g.contractible i n).space
      have := SASpace.subtype (g.sa i)
      exact h.piece (d.comp continuous_subtype_val) (c.comp continuous_subtype_val)
        (s.comp (by sadef)) (fun x => k x)
    · exact ⟨.base,fun x => (n ⟨_,x.prop⟩).elim⟩
  refine ⟨GrowthTerm.gather (fun i => (p i).bill), fun x => ?_⟩
  obtain ⟨i,m⟩ := g.cover x
  exact h.widen ((p i).pay ⟨x,m⟩) (GrowthTerm.le_gather (fun i => (p i).bill) i)

end

lemma moderate : Moderate (n := fun m => .of (G.Index (n m))) h.rise := by
  obtain ⟨C⟩ := (h.pages 0).cart
  obtain ⟨N,t⟩ := C.tickets
  intro p
  let Q (y : p.X × G.Arena) := AdmissibleTemplate C N (p.f y.1) y.2
  have : SASpace Set.univ (Subtype Q) := by
    apply SASpace.subtype
    unfold Q AdmissibleTemplate
    have s : SA Set.univ (fun y : p.X × G.Arena => stop B (p.f y.1)) :=
      ((mark_coord _ _).mp p.sa).comp (by sadef)
    have r := C.admissibleLoops_sa
    have w := charge_sa B
    exact (s.eq (by sadef)).and ((r.comp (by sadef)).and
      (C.sa_BoundedLoops (by sadef) (by sadef)))
  obtain ⟨u,m⟩ := h.blanket (b := fun y : Subtype Q => p.f y.val.1)
    (v := fun y => y.val.2) (p.cont.comp (by fun_prop)) (by fun_prop) (by sadef)
    (C := C) (N := N) (fun y => y.prop)
  refine ⟨u,fun j x => ?_⟩
  obtain ⟨a,r,g⟩ := t (stop B (p.f x)) (B.open.good_coord _)
  exact m ⟨(x,stop B (p.f x),a),rfl,r,g⟩ j
