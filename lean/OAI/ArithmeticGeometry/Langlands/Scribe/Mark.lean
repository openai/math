module

public import OAI.NumberTheory.Langlands.RawPP.Closed.PPClosedBasic

public import OAI.ArithmeticGeometry.Langlands.Scribe.Surface
import OAI.NumberTheory.Langlands.PP.Prod

/-!
# Marked predicates are closed
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Scribe

open NumberTheory.Langlands

open scoped Ac
open bip

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {C E : Ac.{0}} [Abel E] (H : AF C E)
variable {U W V : C} {X Y Z : E}

variable (W V)

lemma top_mark : (⊤ : (surface H).pred X) = mark H W (0 : Mor X (H W)).graph :=
  le_antisymm (fun b _ _ => ⟨0, fun i => by simp⟩) le_top

lemma bot_mark : (⊥ : (surface H).pred X) = mark H W ⊥ := by
  refine le_antisymm bot_le ?_
  rintro b x ⟨f,hf⟩
  exact funext fun i => (pair_eq_zero.mp (hf i)).1

lemma map_mark (f : Mor X Y) (P : Sb (bip X (H W))) :
    (surface H).map f (mark H W P) = mark H W ((map f (aid _)).push P) := by
  apply le_antisymm
  · rintro b _ ⟨x, ⟨g,hg⟩,rfl⟩
    refine ⟨g, fun i => ⟨_,hg i,?_⟩⟩
    change _ = pair (f (x i)) _
    simp
  · rintro b y ⟨g,hg⟩
    simp only [Mor.mem_push, map_apply, Mor.aid_apply, pair_inj] at hg
    choose v hv e d using hg
    exact ⟨fun i => fst.act (v i), ⟨g, fun i => by rw [← d, pair_eta]; exact hv i⟩, funext e⟩

lemma pre_mark (f : Mor X Y) (P : Sb (bip Y (H W))) :
    (surface H).pre f (mark H W P) = mark H W ((map f (aid _)).pull P) := by
  funext b
  refine AddSubgroup.ext fun x => exists_congr fun g => forall_congr' fun i => ?_
  change (pair (f (x i)) _ ∈ _) ↔ _
  simp

lemma ker_mark (f : Mor X Y) (P : Sb (bip X (H W))) :
    mark H W P ⊓ (surface H).pre f ⊥ = mark H W (P ⊓ fst.pull f.ker) := by
  apply le_antisymm
  · rintro b x ⟨⟨g,hg⟩,e⟩
    have a (i) : f (x i) = 0 := congrFun e i
    exact ⟨g,fun i => ⟨hg i, by simp [a]⟩⟩
  · rintro b x ⟨g,hg⟩
    refine ⟨⟨g, fun i => (hg i).1⟩,funext fun i => ?_⟩
    change f (x i) = 0
    simpa using (hg i).2

lemma diagonal_mark (f : Mor W V) :
    mark H W (aid _).graph ≤ (surface H).pre (H.map f) (mark H V (aid _).graph) := by
  rintro b x ⟨g,hg⟩
  have a (i) : x i = H.map g (b.col i) := by simpa using hg i
  exact ⟨g ≫ₐ f, fun i => by change pair (H.map f (x i)) _ ∈ _; simp [a]⟩

lemma inf_mark (P : Sb (bip X (H W))) (Q : Sb (bip X (H V))) :
    mark H W P ⊓ mark H V Q = mark H (bip W V)
      ((map (aid _) (H.map fst)).pull P ⊓ (map (aid _) (H.map snd)).pull Q) := by
  apply le_antisymm
  · rintro b x ⟨⟨f,hf⟩,⟨g,hg⟩⟩
    refine ⟨lift f g, fun i => ?_⟩
    simpa [← Mor.seq_apply, ← H.map_seq] using And.intro (hf i) (hg i)
  · rintro b x ⟨f,hf⟩
    exact ⟨⟨f ≫ₐ fst,fun i => by simpa using (hf i).1⟩, ⟨f ≫ₐ snd,fun i => by simpa using (hf i).2⟩⟩

def marked : (surface H).Closed where
  mem p := ∃ W P, p = mark H W P
  top := ⟨0,_,top_mark H 0⟩
  bot := ⟨0,_,bot_mark H 0⟩
  map := by rintro _ _ f _ ⟨_,_,rfl⟩; exact ⟨_,_,map_mark ..⟩
  pre := by rintro _ _ f _ ⟨_,_,rfl⟩; exact ⟨_,_,pre_mark ..⟩
  inf := by rintro _ _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩; exact ⟨_,_,inf_mark ..⟩
  sup := by
    rintro X _ _ ⟨W,P,rfl⟩ ⟨V,Q,rfl⟩
    have h := (surface H).map_desc_prod (aid X) (aid X) (mark H W P) (mark H V Q)
    rw [PP.map_aid, PP.map_aid, PP.prod_eq_inf, pre_mark, pre_mark, inf_mark, map_mark] at h
    exact ⟨_,_,h.symm⟩

end OAI.ArithmeticGeometry.Langlands.Scribe
