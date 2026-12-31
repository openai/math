module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Paired

/-!
# Naturality on paired rays, including evaluated diagrams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open CategoryTheory.Langlands

open ED ED.Torsion
open scoped Ac

variable {d e : Type} [Fintype d] [Fintype e] [Division] [TorsionData]
  {C : Ac.{0}} [SemTensor C]
  {I J : Type} {u : I → Width d} {v : J → Width e} {X : I → C} {Y : J → C}
  {a : Ray u X} {b : Ray v Y} {c : PairRay u v X Y}
  [Division.Laws] [TorsionLaws]
  {T : Target C} {A : Diagram d C} {B : Diagram e C} {H : Diagram (d ⊕ e) C}

/-- Evaluations intertwine action of sections. -/
def Reads (a : Ray u X) (A : Diagram d C) (F : ∀ i, Mor (X i) (A (u i))) : Prop :=
  ∀ i j f, f ∈ gamma (u j - u i) →
    a.go i j f ≫ₐ F j = F i ≫ₐ A.map (emit _ _ f)

omit [Division.Laws] [SemTensor C] in
lemma beam_reads {D} {X : Diagram d C}
    (ha : IsPencil T D X)
    {F} (hf : X.Natural A D F) :
    Reads (beam ha) A (fun i => F i.val) := by
  intro i j f _
  exact hf i.property j.property (emit _ _ f)

lemma Paired.square (hp : Paired a b c)
    (ha : IsPencil T Set.univ A) (hb : IsPencil T Set.univ B)
    (hk : IsBox T (tensorBi C) Set.univ Set.univ A B H)
    {F G} (hf : Reads a A F) (hg : Reads b B G)
    (p q : I × J) {k} (h : k ∈ gamma (blocks u v q - blocks u v p)) :
    c.go p q k ≫ₐ F q.1 ⊗ₐ G q.2 =
      F p.1 ⊗ₐ G p.2 ≫ₐ hk.splitting.inv _ _ ≫ₐ
      H.map (emit _ _ k) ≫ₐ hk.splitting.hom _ _ := by
  let lift : I × J → ↑(Set.univ : Set (Width d)) × ↑(Set.univ : Set (Width e)) := fun p : I × J =>
    (⟨u p.1, Set.mem_univ _⟩, ⟨v p.2, Set.mem_univ _⟩)
  change _ = F p.1 ⊗ₐ G p.2 ≫ₐ (duo hk).go (lift p) (lift q) k
  obtain ⟨K,hK,f,g,hf',hg',rfl,e⟩ := hp.expand p q h
  rw [e, map_sum, Mor.seq_sum, Mor.sum_seq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tMap_seq, hf _ _ _ (hf' i), hg _ _ _ (hg' i), tMap_seq,
    duo_paired hk ha hb (lift p) (lift q) (hf' i) (hg' i)]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
