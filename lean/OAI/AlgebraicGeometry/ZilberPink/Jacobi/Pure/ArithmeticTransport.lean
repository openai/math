module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure.Spreading
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.Approximation

/-!
# Arithmetic transport

Putting together the finite criterion, forks, and field shrinking.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure

open OAI.NumberTheory.Transcendence PurePeriod OAI.NumberTheory.Transcendence.Curves.Paths AG Curves Route Trace Filter

variable {s : PureDomain} {D : Type} [Group D] [TopologicalSpace D]
variable (V : PeriodQuotient s) [QForm V.X] (i : s.H →* D) (K : Subgroup D)

/-- Arithmetic transport at a model. -/
structure Shell where
  knots : HeckeSpread V
  full : Full (i.comp (deck V))
  k : Fieldlet
  M : Hull V k
  r : (loopMarking V M).A →* D
  continuous : Continuous r
  gap (g) : r ((vessel V M).gap g).val = i (deck V g)
  mem (a) : r a ∈ K

lemma shell (h : HeckeSpread V) (c : DyadicCriterion V i K) : Nonempty (Shell V i K) := by
  obtain ⟨j,⟨M⟩⟩ := (eventually_model (qmodel V.X)).exists
  obtain ⟨S,sub,fin,test⟩ := c.test
  obtain ⟨l,fl,jl⟩ := ((forks V M h S sub fin).and (eventually_ge_atTop j)).exists
  obtain ⟨N,hn,p⟩ := test _ (fl jl)
  obtain ⟨k,small,lk⟩ := ((shrink_color hn).and (eventually_ge_atTop l)).exists
  obtain ⟨r,hr,g,m⟩ := p _ (shrink V (M.raise jl) lk) (fun _ => rfl)
    (fun a => by obtain ⟨_,e⟩ := factors_color _ _ a; rw [← e]; exact small _)
  exact ⟨⟨h,c.full,_,_,r,hr,g,m⟩⟩

namespace Shell
variable {V i K} (S : Shell V i K)

abbrev mark := (loopMarking V S.M).mark
abbrev R (x y) := ComplexEtalePath (S.mark x) (S.mark y)

def tr (x y) (r : S.R x y) : D := S.r ((loopMarking V S.M).read x y r)

variable {x y z : s.D}

lemma continuous_tr (x y) : Continuous (S.tr x y) :=
  S.continuous.comp (LoopMarking.continuous_read ..)

lemma tr_mem (r : S.R x y) : S.tr x y r ∈ K := S.mem _

lemma tr_trans (r : S.R x y) (p : S.R y z) :
    S.tr x z (r.trans p) = S.tr y z p * S.tr x y r := by
  rw [tr,LoopMarking.read_trans,map_mul]; rfl

attribute [local instance] PeriodBounds.MarkedSystems.etaleAnFacts

lemma tr_arch (p : πpath x y) : S.tr x y (Arch.path S.mark p) = 1 := by
  rw [tr, ← LoopMarking.trail_eq _ p,LoopMarking.read_trail,map_one]

lemma tr_one (x) : S.tr x x 1 = 1 := by
  have := S.tr_arch (.refl x); rw [Arch.path_refl] at this; exact this

lemma tr_shift (g : V.Γ) (hx : g • x = y) (e : S.mark x = S.mark y) :
    S.tr x y (Route.id e) = i (deck V g) := by
  rw [tr, ← GeometricSystem.gap_read _ g hx,S.gap]

end Shell

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure
