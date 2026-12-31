module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Recipe
public import OAI.NumberTheory.Langlands.RankAPI
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Comparing measured maps using recipe arrows

Tag a pair of objects in two categories by a common presentation.
Related arrows on tagged pairs compose, add etc., preserving ranks.
If AFs `F`, `G` interpret an additive category in these categories with
equal ranks, `exists_thread` produces tags relating the two interpretations.
Then by `Thread.mate` recipes produce related arrows by existence on one side.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

variable {D E : Ac.{0}} [Abel D] [Measured D] [Abel E] [Measured E]

structure Loom (D E : Ac.{0}) [Abel D] [Measured D] [Abel E] [Measured E] where
  mid : Ac.{0}
  [ab : Abel mid]
  [meas : Measured mid]
  fst : AF mid D
  snd : AF mid E
  fst_scales : fst.Scales 1
  snd_scales : snd.Scales 1

attribute [instance] Loom.ab Loom.meas

namespace Loom

structure Tag (L : Loom D E) (X : D) (Y : E) where
  obj : L.mid
  fst : IsoA (L.fst obj) X
  snd : IsoA (L.snd obj) Y

variable {L : Loom D E} {X X' X'' : D} {Y Y' Y'' : E}
    {t : L.Tag X Y} {u : L.Tag X' Y'} {v : L.Tag X'' Y''}
    {f : Mor X X'} {g : Mor Y Y'}

@[expose] def Edge (t : L.Tag X Y) (u : L.Tag X' Y') (f : Mor X X') (g : Mor Y Y') : Prop :=
  ∃ a : Mor t.obj u.obj,
    L.fst.map a ≫ₐ u.fst.hom = t.fst.hom ≫ₐ f ∧
    L.snd.map a ≫ₐ u.snd.hom = t.snd.hom ≫ₐ g

@[expose] def Tag.retag (t : L.Tag X Y) (i : IsoA X X') (j : IsoA Y Y') : L.Tag X' Y' :=
  ⟨t.obj, t.fst.trans i, t.snd.trans j⟩

namespace Edge

theorem retag_hom (t : L.Tag X Y) (i : IsoA X X') (j : IsoA Y Y') :
    Edge t (t.retag i j) i.hom j.hom := ⟨aid _, by simp [Tag.retag], by simp [Tag.retag]⟩

theorem retag_inv (t : L.Tag X Y) (i : IsoA X X') (j : IsoA Y Y') :
    Edge (t.retag i j) t i.inv j.inv := ⟨aid _, by simp [Tag.retag], by simp [Tag.retag]⟩

theorem id (t : L.Tag X Y) : Edge t t (aid _) (aid _) := ⟨aid _, by simp, by simp⟩

theorem zero (t : L.Tag X Y) (u : L.Tag X' Y') : Edge t u 0 0 := ⟨0, by simp, by simp⟩

theorem seq (h : Edge t u f g) {f' g'} (k : Edge u v f' g') :
    Edge t v (f ≫ₐ f') (g ≫ₐ g') := by
  obtain ⟨a,h₁,h₂⟩ := h
  obtain ⟨b,k₁,k₂⟩ := k
  refine ⟨a ≫ₐ b, ?_, ?_⟩
  · rw [AF.map_seq, Mor.seq_assoc, k₁, ← Mor.seq_assoc, h₁, Mor.seq_assoc]
  · rw [AF.map_seq, Mor.seq_assoc, k₂, ← Mor.seq_assoc, h₂, Mor.seq_assoc]

theorem add (h : Edge t u f g) {f' g'} (k : Edge t u f' g') : Edge t u (f + f') (g + g') := by
  obtain ⟨a,h₁,h₂⟩ := h
  obtain ⟨b,k₁,k₂⟩ := k
  exact ⟨a+b, by simp [Mor.add_seq,Mor.seq_add,h₁,k₁], by simp [Mor.add_seq,Mor.seq_add,h₂,k₂]⟩

theorem neg (h : Edge t u f g) : Edge t u (-f) (-g) := by
  obtain ⟨a,h₁,h₂⟩ := h
  exact ⟨-a, by simp [h₁], by simp [h₂]⟩

theorem sub (h : Edge t u f g) {f' g'} (k : Edge t u f' g') : Edge t u (f-f') (g-g') := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {ι : Type} {a : ι → Mor X X'} {b : ι → Mor Y Y'} (s : Finset ι)
    (h : ∀ i, Edge t u (a i) (b i)) :
    Edge t u (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Edge.zero t u
  | @insert i _ hi ih => simpa [hi] using (h i).add ih

theorem rk (h : Edge t u f g) : (len D).rk f = (len E).rk g := by
  obtain ⟨a,h₁,h₂⟩ := h
  rw [← (len D).rk_epic_seq t.fst.hom_epic, ← h₁, Length.rk_seq_monic _ _ u.fst.hom_monic,
      ← (len E).rk_epic_seq t.snd.hom_epic, ← h₂, Length.rk_seq_monic _ _ u.snd.hom_monic,
      L.fst_scales.rk_eq, L.snd_scales.rk_eq]

theorem eq_iff (h : Edge t u f g) {f' g'} (k : Edge t u f' g') : f = f' ↔ g = g' := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := g), ← (len_faithful D).rk_eq_zero,
      ← (len_faithful E).rk_eq_zero, (h.sub k).rk]

end Edge

theorem Tag.len_eq (t : L.Tag X Y) : len D X = len E Y := by simpa using (Edge.id t).rk

def Tag.pair (t : L.Tag X Y) (u : L.Tag X' Y') : L.Tag (bip X X') (bip Y Y') :=
  ⟨bip t.obj u.obj, (L.fst.bipIso _ _).trans (bip.iso t.fst u.fst),
    (L.snd.bipIso _ _).trans (bip.iso t.snd u.snd)⟩

theorem Edge.fst (t : L.Tag X Y) (u : L.Tag X' Y') : Edge (t.pair u) t bip.fst bip.fst :=
  ⟨bip.fst, by simp [Tag.pair, bip.iso], by simp [Tag.pair, bip.iso]⟩

theorem Edge.snd (t : L.Tag X Y) (u : L.Tag X' Y') : Edge (t.pair u) u bip.snd bip.snd :=
  ⟨bip.snd, by simp [Tag.pair, bip.iso], by simp [Tag.pair, bip.iso]⟩

theorem Edge.desc (h : Edge t u f g) {f' g'} (k : Edge v u f' g') :
    Edge (t.pair v) u (bip.desc f f') (bip.desc g g') :=
  ((Edge.fst ..).seq h).add ((Edge.snd ..).seq k)

end Loom

variable {C : Ac.{0}} {F : AF C D} {G : AF C E}

structure Thread (L : Loom D E) (F : AF C D) (G : AF C E) where
  via : AF C L.mid
  fst : AI (via.seq L.fst) F
  snd : AI (via.seq L.snd) G
  capture (X : C) (q : Sb (F X)) : F.Approximable q →
    ∃ r, (fst.app X).hom.push (L.fst.sub r) = q

@[expose] def RankMatch (F : AF C D) (G : AF C E) : Prop :=
  ∀ ⦃X Y : C⦄ (f : Mor X Y), (len D).rk (F.map f) = (len E).rk (G.map f)

namespace RankMatch

theorem exists_thread [CaptureAPI] [RankGenerationAPI] [LengthComplete E]
    (h : RankMatch F G) : ∃ L, Nonempty (Thread L F G) := by
  obtain ⟨M,_,_,j,F',x,g,hF',cap⟩ := CaptureAPI.factor F
  have h : ∀ ⦃X Y : C⦄ (f : Mor X Y), (len E).rk (G.map f) = (len M).rk (j.map f) := by
    intro X Y f
    rw [← h, ← (len D).rk_epic_seq (x.app X).hom_epic, ← x.natural,
        Length.rk_seq_monic _ _ (x.app Y).hom_monic]
    exact hF'.rk_eq _
  obtain ⟨G',hG',⟨y⟩⟩ := g.lift_one G h
  exact ⟨{ mid := M, fst := F', snd := G', fst_scales := hF', snd_scales := hG' },
    ⟨⟨j,x,y,cap⟩⟩⟩

end RankMatch

namespace Thread


open Loom

variable {L : Loom D E} (t : Thread L F G) {X Y : C}
  {r : Recipe X Y} {f : Mor (F X) (F Y)} {g : Mor (G X) (G Y)}

@[expose] def pre {C' : Ac.{0}} (i : AF C' C) : Thread L (i.seq F) (i.seq G) where
  via := i.seq t.via
  fst := t.fst.pre i
  snd := t.snd.pre i
  capture _ _ h := t.capture _ _ h.of_comp

@[expose] def tag (X : C) : L.Tag (F X) (G X) :=
  ⟨t.via X, t.fst.app X, t.snd.app X⟩

theorem map (a : Mor X Y) : Edge (t.tag X) (t.tag Y) (F.map a) (G.map a) :=
  ⟨t.via.map a,t.fst.natural a,t.snd.natural a⟩

theorem mate (hf : r.Takes F f) :
    ∃ g, Edge (t.tag X) (t.tag Y) f g ∧ r.Takes G g := by
  obtain ⟨p,hp⟩ := t.capture _ _ hf.approx
  obtain ⟨a,ha⟩ := AF.Approximable.lift_of_graph L.fst_scales t.fst p hp
  let g := (t.snd.app X).inv ≫ₐ L.snd.map a ≫ₐ (t.snd.app Y).hom
  have hg : L.snd.map a ≫ₐ (t.snd.app Y).hom = (t.snd.app X).hom ≫ₐ g := by simp [g]
  exact ⟨g, ⟨a,ha,hg⟩, (hf.reflect L.fst_scales t.fst ha).forward L.snd_scales t.snd hg⟩


theorem edge (hf : r.Takes F f) (hg : r.Takes G g) :
    Edge (t.tag X) (t.tag Y) f g := by
  obtain ⟨_,h,k⟩ := t.mate hf
  rwa [hg.unique k]

end Thread
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
