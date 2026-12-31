module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slides

/-!
# Applying a move in each row
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink

open ED Y Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d] {A : Aura K} {R : Rates K} {χ : Chime K d}
variable (r : A.Rink R χ)
variable (I : Batch) (x : ℕ) (p : d → GaussRat) (v : Place ℚ)
variable (a : RowSeq I ℝ)
variable (f : RowSeq I (Paint K))

structure Lane : Prop where
  qp : RowQP a
  ok : ∀ᶠ n in uf.f, ∀ i, 1 ≤ a n i ∧ (f n i).1 = ((r.round n).crit x v (a n i)).1

/-- Apply a move row by row and regard as an etching. -/
def kick (n : ℕ) : A.volley I n →ₗ[A.E.R] A.etch f n := by
  classical
  refine LinearMap.pi fun i => ?_
  let g := r.hit n x p v (a n i)
  exact if h : ∀ t, g t ∈ A.D.X (dark n) (f n i).1 then
    g.codRestrict _ h ∘ₗ LinearMap.proj i
  else 0

def throwMap : A.T.Obj (A.volley I) →ₗ[A.Z.R] A.T.Obj (A.etch f) :=
  A.T.lin (r.kick I x p v a f)

variable {r I x p v a f}

variable (hx : r.active x) (hp : OnPitch χ p) (lane : r.Lane I x v a f)

include hx hp lane

lemma kick_ae :
    ∀ᶠ n in uf.f, ∀ t i, (r.kick I x p v a f n t i).val =
      r.hit n x p v (a n i) (t i) := by
  filter_upwards [lane.ok] with n hn t i
  have hg (t) : r.hit n x p v (a n i) t ∈ A.D.X (dark n) (f n i).1 := by
    rw [(hn i).2]
    exact (r.laws n).plays.mem hx hp (flash_pos n) v (hn i).1 t
  simp [kick, hg]

lemma throwMap_ae (t) :
    ∀ᶠ ω in A.T.env, ∀ i, (A.T.rep (r.throwMap I x p v a f t) ω i).val =
      r.hit _ x p v (a _ i) (A.T.rep t ω i) := by
  filter_upwards [A.T.eventually (kick_ae hx hp lane), A.T.rep_lin (r.kick I x p v a f) t]
    with ω h e
  rw [throwMap, e]
  apply h

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink
