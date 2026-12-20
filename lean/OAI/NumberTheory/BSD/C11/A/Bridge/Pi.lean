module

public import OAI.NumberTheory.BSD.C11.A.Bridge.Escort
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Degree

/-! Escorts under finite products. -/

@[expose] public section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD

variable {ι : Type*} [Fintype ι]
variable {L M : ι → Type*} [∀ i, RankLat (L i)] [∀ i, RankLat (M i)]
  {D : ∀ i, Degree (L i)} {E : ∀ i, Degree (M i)} {f : ∀ i, L i → M i}

lemma Penalty.cost_pi (p : Penalty (LatPi L)) (x) :
    p.cost x = ∑ i, (p.push (· i)).cost (x i) := by
  induction p using Penalty.induction with
  | zero => simp
  | cons a ha y p ih =>
    simp only [add_cost, ih, add_push, one_push, one_cost, Finset.sum_add_distrib]
    rw [← Finset.mul_sum]
    simp [gap, WProd.len_eq, Finset.sum_sub_distrib]

lemma Degree.penalize_pi (D : ∀ i, Degree (L i)) (p : Penalty (LatPi L)) :
    (pi D).penalize p = pi fun i => (D i).penalize (p.push (· i)) := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) (fun x hx => ?_)
  rw [(pi D).d_penalize hx, d_pi D hx, d_pi (x:=x) _ (by exact hx), p.cost_pi, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => ((D i).d_penalize (hx i) _).symm

lemma Degree.pressure_pi (D : ∀ i, Degree (L i)) (t) (p : Penalty (LatPi L)) :
    (pi D).pressure t p = ∑ i, (D i).pressure t (p.push (· i)) := by
  simp only [pressure, penalize_pi, call_pi]

namespace C11

noncomputable abbrev stackCuts (f : ∀ i, L i → M i) (x : LatPi L) : LatPi M :=
  WProd.mk fun i => f i (x i)

lemma embed_stackCuts (h : ∀ i, Embed 1 (f i)) : Embed 1 (stackCuts f) where
  nonneg := zero_le_one
  top := by ext i; exact (h i).top
  mono _ _ e i := (h i).mono (e i)
  len_eq x := by simp [stackCuts, WProd.len_eq, fun i => (h i).len_eq]
  inf x y := by ext i; exact (h i).inf _ _

lemma Matches.pi (h : ∀ i, Matches (f i) (D i) (E i)) :
    Matches (stackCuts f) (Degree.pi D) (Degree.pi E) := by
  intro x hx
  have hy : (Degree.pi E).reg (stackCuts f x) := fun i => (h i _ (hx i)).1
  refine ⟨hy,?_⟩
  rw [Degree.d_pi _ hy, Degree.d_pi _ hx]
  exact Finset.sum_congr rfl fun i _ => (h i _ (hx i)).2

lemma Escort.pi (h : ∀ i, Escort (f i) (D i) (E i)) :
    Escort (stackCuts f) (Degree.pi D) (Degree.pi E) where
  embed := embed_stackCuts fun i => (h i).embed
  agree := Matches.pi fun i => (h i).agree
  pressure t p := by
    rw [Degree.pressure_pi, Degree.pressure_pi]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (h i).pressure, Penalty.push_push, Penalty.push_push]
    rfl

end C11

open C11 in
lemma Degree.FullEmbedding.pi (h : ∀ i, (D i).FullEmbedding (E i) (f i)) :
    (Degree.pi D).FullEmbedding (Degree.pi E) (stackCuts f) := by
  refine mk' (embed_stackCuts fun i => (h i).embed)
    (Matches.pi fun i => (h i).agree) fun y hy => ?_
  choose x hx using fun i => (h i).surj (hy i)
  refine ⟨WProd.mk x, fun i => ((h i).reg (x i)).mp ?_, ?_⟩
  · rw [hx]
    exact hy i
  · ext i
    exact hx i

end OAI.NumberTheory.BSD
