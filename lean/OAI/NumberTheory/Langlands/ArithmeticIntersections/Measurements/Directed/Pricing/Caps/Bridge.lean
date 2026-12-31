module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Power
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Batch
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Splitting at a time

For the finiteness step of Paper 1 D pricing. Triangular
arrows here are the two-step processes: in addition to
the late input the late step also takes the memory. We will
only use existence of memory at small scale (no efficiency).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open scoped Ac

namespace Caps

variable {C : Ac.{0}} [Tensor C] {A B D A' B' X Y Z X' Y' M N : C}

abbrev stage (p : Mor A (B ⊗ₒ M)) (q : Mor (M ⊗ₒ X) Y) : Mor (A ⊗ₒ X) (B ⊗ₒ Y) :=
  p ▷ₐ X ≫ₐ (tAssoc ..).hom ≫ₐ B ◁ₐ q

def Bridge (M : C) (f : Mor (A ⊗ₒ X) (B ⊗ₒ Y)) : Prop :=
  ∃ (p : Mor A (B ⊗ₒ M)) (q : Mor (M ⊗ₒ X) Y), f = stage p q

def Triangular (f : Mor (A ⊗ₒ X) (B ⊗ₒ Y)) : Prop :=
  ∃ M, Bridge M f

variable {f : Mor (A ⊗ₒ X) (B ⊗ₒ Y)}

namespace Bridge

lemma pre (a : Bridge M f) (r : Mor A' A) (s : Mor X' X) :
    Bridge M (r ⊗ₐ s ≫ₐ f) := by
  obtain ⟨p,q,rfl⟩ := a
  exact ⟨r ≫ₐ p,M ◁ₐ s ≫ₐ q,by unfold stage; strings⟩

lemma post (a : Bridge M f) (r : Mor B B') (s : Mor Y Y') :
    Bridge M (f ≫ₐ r ⊗ₐ s) := by
  obtain ⟨p,q,rfl⟩ := a
  exact ⟨p ≫ₐ r ▷ₐ M,q ≫ₐ s,by unfold stage; strings⟩

lemma seq {g : Mor (B ⊗ₒ Y) (D ⊗ₒ Z)}
    (a : Bridge M f) (b : Bridge N g) :
    Bridge (N ⊗ₒ M) (f ≫ₐ g) := by
  obtain ⟨p,q,rfl⟩ := a
  obtain ⟨r,s,rfl⟩ := b
  exact ⟨p ≫ₐ r ▷ₐ M ≫ₐ (tAssoc ..).hom,
    (tAssoc ..).hom ≫ₐ N ◁ₐ q ≫ₐ s,by unfold stage; strings⟩

lemma tensor {g : Mor (A' ⊗ₒ X') (B' ⊗ₒ Y')}
    (a : Bridge M f) (b : Bridge N g) :
    Bridge (M ⊗ₒ N) ((tInterchange ..).inv ≫ₐ f ⊗ₐ g ≫ₐ (tInterchange ..).hom) := by
  obtain ⟨p,q,rfl⟩ := a
  obtain ⟨r,s,rfl⟩ := b
  exact ⟨p ⊗ₐ r ≫ₐ (tInterchange ..).hom,(tInterchange ..).inv ≫ₐ q ⊗ₐ s,by
    unfold stage tInterchange; strings⟩

lemma pure (f : Mor A B) (g : Mor X Y) :
    Bridge (tUnit C) (f ⊗ₐ g) :=
  ⟨f ≫ₐ (tRUnit _).inv,(tLUnit _).hom ≫ₐ g,by unfold stage; strings⟩

lemma slide (p : Mor A (B ⊗ₒ M)) (r : Mor M N) (q : Mor (N ⊗ₒ X) Y) :
    stage (p ≫ₐ B ◁ₐ r) q = stage p (r ▷ₐ X ≫ₐ q) := by unfold stage; strings

private lemma plus (p r : Mor A (B ⊗ₒ M)) (q : Mor (M ⊗ₒ X) Y) :
    stage (p+r) q = stage p q + stage r q := by
  rw [stage,add_tMap,Mor.add_seq]

lemma add {g : Mor (A ⊗ₒ X) (B ⊗ₒ Y)} (a : Bridge M f) (b : Bridge N g) :
    Bridge (bip M N) (f+g) := by
  obtain ⟨p,q,rfl⟩ := a
  obtain ⟨r,s,rfl⟩ := b
  refine ⟨(p ≫ₐ B ◁ₐ bip.inl) + (r ≫ₐ B ◁ₐ bip.inr),
    (bip.fst ▷ₐ X ≫ₐ q) + (bip.snd ▷ₐ X ≫ₐ s),?_⟩
  rw [plus,slide,slide]
  simp [Mor.seq_add, ← Mor.seq_assoc, ← tMap_seq]

end Bridge

namespace Triangular

lemma pure (f : Mor A B) (g : Mor X Y) : Triangular (f ⊗ₐ g) :=
  ⟨_,Bridge.pure f g⟩

lemma seq {g : Mor (B ⊗ₒ Y) (D ⊗ₒ Z)} (a : Triangular f) (b : Triangular g) :
    Triangular (f ≫ₐ g) :=
  let ⟨_,a⟩ := a
  let ⟨_,b⟩ := b
  ⟨_,a.seq b⟩

lemma tensor {g : Mor (A' ⊗ₒ X') (B' ⊗ₒ Y')} (a : Triangular f) (b : Triangular g) :
    Triangular ((tInterchange ..).inv ≫ₐ f ⊗ₐ g ≫ₐ (tInterchange ..).hom) :=
  let ⟨_,a⟩ := a
  let ⟨_,b⟩ := b
  ⟨_,a.tensor b⟩

lemma zero : Triangular (0 : Mor (A ⊗ₒ X) (B ⊗ₒ Y)) := by
  simpa using pure (0 : Mor A B) (0 : Mor X Y)

lemma add {g : Mor (A ⊗ₒ X) (B ⊗ₒ Y)} (a : Triangular f) (b : Triangular g) :
    Triangular (f+g) :=
  let ⟨_,a⟩ := a
  let ⟨_,b⟩ := b
  ⟨_,a.add b⟩

private lemma no_late (f : Mor (A ⊗ₒ tUnit C) (B ⊗ₒ Y)) : Triangular f :=
  ⟨Y,(tRUnit _).inv ≫ₐ f,(tRUnit _).hom,by unfold stage; strings⟩

private lemma no_early (f : Mor (A ⊗ₒ X) (tUnit C ⊗ₒ Y)) : Triangular f :=
  ⟨A,(tLUnit _).inv,f ≫ₐ (tLUnit _).hom,by unfold stage; strings⟩

lemma early (e : IsoA X (tUnit C)) : Triangular f := by
  have h := (pure (aid A) e.hom).seq (no_late (A ◁ₐ e.inv ≫ₐ f))
  rwa [← Mor.seq_assoc,← tMap_seq,e.hom_inv,Mor.seq_aid,tMap_aid,Mor.aid_seq] at h

lemma late (e : IsoA B (tUnit C)) : Triangular f := by
  have h := (no_early (f ≫ₐ e.hom ▷ₐ Y)).seq (pure e.inv (aid Y))
  rwa [Mor.seq_assoc,← tMap_seq,e.hom_inv,Mor.seq_aid,tMap_aid,Mor.seq_aid] at h

end Triangular

namespace Bridge

private lemma flip (A B X Y : C) :
    (tInterchange A B X Y).hom = (tInterchange A X B Y).inv := by
  unfold tInterchange
  strings

private lemma tensor' {g : Mor (A' ⊗ₒ X') (B' ⊗ₒ Y')}
    (a : Bridge M f) (b : Bridge N g) :
    Bridge (M ⊗ₒ N) ((tInterchange ..).hom ≫ₐ f ⊗ₐ g ≫ₐ (tInterchange ..).inv) := by
  rw [← flip B Y B' Y',flip A A' X X']
  exact a.tensor b

/-- Bridge power; heterogeneous memories at the letters. -/
lemma batch (A B X Y : Ports C) (s : Shape)
    {f : s.pos → Mor (A.obj ⊗ₒ X.obj) (B.obj ⊗ₒ Y.obj)}
    {M : s.pos → C} (h : ∀ i, Bridge (M i) (f i)) :
    Bridge (s.eval M) (batch (A ⊗ₚ X) (B ⊗ₚ Y) s f) := by
  induction s with
  | one =>
    rw [batch_empty,Ports.zipEmpty_pair,Ports.zipEmpty_pair]
    simp only [IsoA.trans_inv,IsoA.trans_hom,Mor.seq_assoc,IsoA.inv_hom_seq,
      IsoA.tensor_hom,IsoA.tensor_inv,← tMap_seq]
    exact pure ..
  | leaf =>
    rw [batch_single,Ports.zipLeaf_pair,Ports.zipLeaf_pair]
    exact ((h ()).post _ _).pre _ _
  | pair s t a b =>
    have g := (a fun i => h (.inl i)).tensor' (b fun i => h (.inr i))
    have p := (g.post (B.zip s t).hom (Y.zip s t).hom).pre (A.zip s t).inv (X.zip s t).inv
    simp only [Mor.seq_assoc] at p
    rw [batch_pair,Ports.zip_pair,Ports.zip_pair,IsoA.trans_inv,IsoA.trans_hom,Mor.seq_assoc]
    exact p

end Bridge

end Caps

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
