module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Stage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Beacon

/-!
# Caching marker stages and swap fee tests
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join

open Script Twist Filter

variable {I : Type} (U : Filter I)
  {P : Type} [AddCommGroup P] [Lattice P] (b : Piers P)
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, Tensor (C i)]
  (y : ∀ i, Raw (C i) P)

structure Working {A} (k : Beacon P A) (μ : Type) [Finite μ]
    (N : I → ℕ) (z : ∀ i, Raw (C i) (WPin A)) : Prop where
  pos : ∀ i, 0 < N i
  wide : Tendsto N U atTop
  stage : StageLooks U N μ A (fun _ => rk) (fun i => (z i).w)
  test (n : k.I) (g : Pin) : 0 < Pin.width g → ∀ᶠ i in U, k.Test b (y i) (z i) n g

/-- Charge tests against a marker stage of each size. -/
def Cached :=
  ∃ (A : Anch) (k : Beacon P A), k.Valid b ∧
    ∀ (μ : Type) [Finite μ] [Nonempty μ], ∃ N z, Working U b y k μ N z

variable {U b y}

theorem Cached.comp {J : Type} {v : Filter J} {f : J → I}
    (h : Cached U b y) (t : Tendsto f v U) :
    Cached v b (C := fun j => C (f j)) (fun j => y (f j)) := by
  obtain ⟨A,k,h,e⟩ := h
  refine ⟨A,k,h,fun μ _ _ => ?_⟩
  obtain ⟨N,z,w⟩ := e μ
  exact ⟨N ∘ f, fun j => z (f j), {
    pos j := w.pos _
    wide := w.wide.comp t
    stage := w.stage.comp t
    test n g hg := t.eventually (w.test n g hg)
  }⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Join

