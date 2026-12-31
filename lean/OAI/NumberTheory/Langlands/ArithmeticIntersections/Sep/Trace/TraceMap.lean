module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.BlendAPI
public import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.LMS.Generation

/-!
# Functoriality of traces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Trace
open LMS Filter Topology

variable {C : Ac.{0}} [Tensor C] [Rows C]
  {S : Step → LMS C} {G H : LMS C} (T : Trace S G)
  {A : Row C}

lemma unique {x} {p q : G A} (hp : T.gives x p) (hq : T.gives x q) : p = q := by
  refine dist_eq_zero.mp (tendsto_nhds_unique (T.metric hp hq) ?_)
  simp

/-- Pull target along a subspace embedding. -/
def restrict (e : Embedding H G) : Trace S H where
  gives x p := T.gives x (e p)
  zero A := by rw [e.map_zero]; exact T.zero A
  act h i := by rw [e.map_act]; exact T.act h i
  shift h r := by rw [e.map_shift]; exact T.shift h r
  sum h k s := by rw [e.map_sum]; exact T.sum h k s
  mul h k := by rw [e.map_mul]; exact T.mul h k
  sup h k := by rw [e.map_sup]; exact T.sup h k
  inf h k := by rw [e.map_inf]; exact T.inf h k
  proj s _ _ h := by rw [Embedding.map_proj]; exact T.proj s h
  lim := T.lim
  small := T.small
  metric h k := by simpa only [e.dist_map] using T.metric h k

/-- Push target forward along an embedding. -/
def map (e : Embedding G H) : Trace S H where
  gives x q := ∃ p, T.gives x p ∧ e p = q
  zero A := ⟨0, T.zero _, e.map_zero _⟩
  act := by
    rintro _ _ _ _ ⟨_, h, rfl⟩ i
    exact ⟨_, T.act h i, e.map_act _ _⟩
  shift := by
    rintro _ _ _ ⟨_, h, rfl⟩ r
    exact ⟨_, T.shift h r, e.map_shift _ _⟩
  sum := by
    rintro _ _ _ _ _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩ s
    exact ⟨_, T.sum h k s, e.map_sum _ _ _⟩
  mul := by
    rintro _ _ _ _ _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩
    exact ⟨_, T.mul h k, e.map_mul _ _⟩
  sup := by
    rintro _ _ _ _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩
    exact ⟨_, T.sup h k, e.map_sup _ _⟩
  inf := by
    rintro _ _ _ _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩
    exact ⟨_, T.inf h k, e.map_inf _ _⟩
  proj := by
    rintro _ _ s _ _ ⟨_, h, rfl⟩
    exact ⟨_, T.proj s h, Embedding.map_proj e _ _⟩
  lim := T.lim
  small := T.small
  metric := by
    rintro _ _ _ _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩
    rw [e.dist_map]
    exact T.metric h k

/-- Restrict the varying sources along embeddings. -/
def pre {U : Step → LMS C} (e : ∀ j, Embedding (U j) (S j)) : Trace U G where
  gives x p := T.gives (fun j t => e j (x j t)) p
  zero A := by simpa only [Embedding.map_zero] using T.zero A
  act h i := by simpa only [Embedding.map_act] using T.act h i
  shift h r := by simpa only [Embedding.map_shift] using T.shift h r
  sum h k s := by simpa only [Embedding.map_sum] using T.sum h k s
  mul h k := by simpa only [Embedding.map_mul] using T.mul h k
  sup h k := by simpa only [Pi.sup_apply, Embedding.map_sup] using! T.sup h k
  inf h k := by simpa only [Pi.inf_apply, Embedding.map_inf] using! T.inf h k
  proj s _ _ h := by simpa only [Embedding.map_proj] using T.proj s h
  lim := T.lim
  small := T.small
  metric h k := by simpa only [Embedding.dist_map] using T.metric h k

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Trace
