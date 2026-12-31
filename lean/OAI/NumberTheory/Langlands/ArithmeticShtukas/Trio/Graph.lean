module

public import OAI.NumberTheory.Langlands.MapWire
public import OAI.NumberTheory.Langlands.RawPP.PPOps
public import OAI.NumberTheory.Langlands.AF.AFProdSb
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.ClimbDirected

/-!
# Graph shortcuts
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
open scoped Ac Topology
open bip

attribute [local simp] AF.map_lift_apply

variable {C D : Ac.{0}} [Abel D] (F : AF C D) {X Y Z : C}
  (f : Mor (F X) (F Y))

lemma morph_graph (α : Mor X Y) :
    (F.pp.graph α : Sb _) = F.graphSb (F.map α) := by
  change (F.map (lift _ _)).push ⊤ = _
  apply le_antisymm
  · rintro _ ⟨x,-,rfl⟩
    simp
  · intro x hx
    refine ⟨F.map fst x,trivial,?_⟩
    rw [F.mem_graphSb] at hx
    simp [hx]

lemma image_graph (x : Sb (F X)) :
    (F.pp.image (F.graphSb f) x : Sb _) = f.push x :=
  (F.push_via_graph ..).symm

lemma ran_graph :
    (F.pp.ran (F.graphSb f) : Sb _) = f.range := by
  rw [← f.push_top, F.push_via_graph, Mor.pull_top, inf_top_eq]
  rfl

lemma dom_graph :
    (F.map fst).push (F.graphSb f) = ⊤ := by
  exact top_unique fun x _ => ⟨F.pair x (f x), by simp, by simp⟩

lemma ker_graph :
    (F.pp.ker (F.graphSb f) : Sb _) = f.ker := by
  change (F.map inl).pull _ = _
  ext x
  simp [← Mor.seq_apply, ← AF.map_seq]

lemma seq_graph (g : Mor (F Y) (F Z)) :
    (F.pp.seq (F.graphSb f) (F.graphSb g) : Sb _) = F.graphSb (f ≫ₐ g) := by
  change (F.map (lift (fst ≫ₐ fst) snd)).push
    ((F.map fst).pull (F.graphSb f) ⊓ (F.map (lift (fst ≫ₐ snd) snd)).pull (F.graphSb g)) = _
  apply le_antisymm
  · rintro _ ⟨x,⟨hf,hg⟩,rfl⟩
    simp at hf hg
    simp [hf,hg]
  · intro x hx
    simp at hx
    exact ⟨F.pair (F.pair (F.map fst x) (f (F.map fst x))) (F.map snd x), by simp [hx], by simp⟩

lemma graph_of_len [Measured D] (p : Sb (F (bip X Y)))
    (h : rk p ≤ len D (F X)) (d : (F.map fst).push p = ⊤) :
    ∃ f, F.graphSb f = p := by
  have hg : ((F.bipIso X Y).hom.push p).IsGraph := by
    apply Sb.isGraph_of_rk
    · exact le_trans ((len D).sb_push_le ..) h
    · rwa [← Mor.seq_push, AF.bipIso_hom_fst]
  obtain ⟨f,e⟩ := hg.exists_graph
  exact ⟨f,by rw [F.graphSb_eq, e, ← Mor.seq_push]; simp⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
