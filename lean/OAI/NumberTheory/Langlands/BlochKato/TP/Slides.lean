module

public import OAI.NumberTheory.Langlands.BlochKato.TP.GoalieDeck
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink

/-!
# Loading scalar slides

Batch of scalar shots, transferred along the same window/gauge procedure
as Lamp. Allows the horizontal markers to take many scalar inputs at
once (rowwise before transfer), illustrated particularly in `Studio.Aura.Rink.Flight`.
Rather than requiring all output tails supported on the first batch
row for these inputs, we'll require that of outputs on
**inserted** slides: blanks except for a scalar shot on the first row.
Insertion will also be used in charged independence tests.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Filter

namespace Scale

variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}} (T : Transfer src κ)
variable {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (src i).R (V i)]
variable {W : ℕ → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (src i).R (W i)]
variable {P : ∀ i, ℝ → Set (V i)} {P' : ∀ i, ℝ → Set (W i)}

lemma Gauge.nonexpanding (h : Gauge src P) (h' : Gauge src P')
    (f : ∀ i, V i →ₗ[(src i).R] W i)
    (hf : ∀ i s, 1 ≤ s → Set.MapsTo (f i) (P i s) (P' i s)) :
    (h.ball T).Map (h'.ball T) 1 (T.lin f) := by
  refine Gauge.ball_map T h h' (l := fun _ => 1) (by simp) ?_ Den.one qp_one (by growth)
  obtain ⟨_, _, _, h⟩ := h
  filter_upwards [h] with i hi s hs
  rw [one_mul, (hi.stable hs).h_subset]
  · exact zero_le_one
  · exact hf i s hs

lemma Ball.Map.scaled_surjective_of_inverse {R V W X Y : Type} [Ring R]
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup X] [AddCommGroup Y]
    [Module R V] [Module R W] [Module R X] [Module R Y]
    {B : Ball R V} {C : Ball R W}
    {f : V →ₗ[R] W} {g : W →ₗ[R] V}
    (h : B.Map C 1 f) (k : C.Map B 1 g)
    (e : ∀ w, f (g w) = w)
    (x : Window B X) (y : Window C Y) :
    Function.Surjective (h.scaled x y) := by
  intro z
  obtain ⟨w, hw⟩ := y.exists_rep 1 z
  have t := h.scaled_one y (k.scaled_one x hw)
  rw [e] at t
  exact ⟨_, t.unique hw Den.one⟩

end Scale

namespace Studio.Aura

open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable [MeasurableSpace K] [BorelSpace K]
variable (A : Aura K) (I : Batch)

abbrev volley (n : ℕ) := I n → A.shot n

def solo : A.T.Obj A.shot →ₗ[A.Z.R] A.T.Obj (A.volley I) :=
  A.T.lin fun n => LinearMap.single A.E.R (fun _ => A.shot n) (I.first n)

lemma solo_ae (t) :
    ∀ᶠ ω in A.T.env, ∀ i, A.T.rep (A.solo I t) ω i =
      if i = I.first _ then A.T.rep t ω else 0 := by
  filter_upwards [A.T.rep_lin (fun n => LinearMap.single A.E.R (fun _ => A.shot n) (I.first n)) t]
    with ω h i
  rw [solo, h]
  by_cases e : i = I.first _
  · simp [e]
  · simp [e]

namespace Lamp

variable {A} (l : A.Lamp)

abbrev Slides := ((l.good.deck I).ball A.T).canopy.X

def drum : Window ((l.good.deck I).ball A.T) (l.Slides I) :=
  ((l.good.deck I).ball A.T).canopy.window

lemma solo_ball : (l.good.gauge.ball A.T).Map ((l.good.deck I).ball A.T) 1 (A.solo I) := by
  apply Gauge.nonexpanding
  intro n s hs t ht i
  obtain ⟨_, h⟩ := l.good
  by_cases e : i = I.first _
  · simpa [e]
  · simpa [e] using (h (mg n)).mono le_rfl hs (h _).zero

/-- Slide with this scalar shot on the first row, blank elsewhere. -/
def insert : l.X →ₗ[A.Z.R] l.Slides I :=
  (l.solo_ball I).scaled l.scope (l.drum I)

lemma insert_rep {t x} (ht : l.scope.Rep 1 t x) :
    (l.drum I).Rep 1 (A.solo I t) (l.insert I x) :=
  (l.solo_ball I).scaled_one _ ht

lemma insert_surjective [∀ n, Subsingleton (I n)] : Function.Surjective (l.insert I) := by
  let f (n) : A.volley I n →ₗ[A.E.R] A.shot n := LinearMap.proj (I.first n)
  have m := Gauge.nonexpanding A.T (l.good.deck I) l.good.gauge f
    (fun n _ _ _ h => h (I.first n))
  refine (l.solo_ball I).scaled_surjective_of_inverse m ?_ l.scope (l.drum I)
  intro t
  apply A.T.ext
  filter_upwards [A.T.rep_lin f t, A.solo_ae I (A.T.lin f t)] with ω h k
  funext i
  rw [k, Subsingleton.elim i (I.first _), ite_eq_left rfl, h]
  rfl

end Lamp
end Studio.Aura
end OAI.NumberTheory.Langlands.BlochKato.TP
