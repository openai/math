module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Shimmer
public import OAI.NumberTheory.Langlands.Bounds
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Trial
import OAI.NumberTheory.Langlands.BUP.Issue
import OAI.NumberTheory.Langlands.Price.Regular

/-!
# A shimmer is indistinguishable by cone cost
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open LatticeModifications BUP Filter

variable {A B : DGCat.{0}} [Stable A] [Stable B]
variable {G : Graph} {J : Type} {m : Seal.Mode} {p : J → Price A.triCat}
  {q : J → Price B.triCat} {v : G.Rep A.Obj} {k l : ℝ}
variable {F H : Enh A B}
variable {I : Type} {U : UFrame I}

set_option backward.isDefEq.lazyProjDelta false
variable {K : BUP U (fun _ => B)}

private lemma diagonal [U.CI] [BUP.Law] {u w : G.Rep B.Obj} {Q : Price B.triCat}
    (C : K.Mirror Q) (s : Shimmer U.f u w) :
    Nonempty (u.post K.diagonal.h ≅ w.post K.diagonal.h) := by
  apply (C.exec_diagonal.issues u).glimmers (C.exec_diagonal.issues w) C.valid C.thin
  obtain ⟨e,t⟩ := s.post (DMap.h (𝟙 B))
  exact ⟨⟨fun i j => (e i j).hom, fun _ => .of_forall fun _ => inferInstance, fun a => t a⟩⟩

variable [U.CI] [BUP.Law]

private lemma room (C : ∀ j, K.Mirror (q j)) (b : Basis m p v)
    (c : ∀ j, (q j).Complete) (f : Speed p q k F) (h : Speed p q l H)
    (s : Shimmer U.f (v.post F.h) (v.post H.h)) (j : J) (X) :
    Nonempty (K.diagonal.obj (F.ob X) ≅ K.diagonal.obj (H.ob X)) := by

  let D := K.diagonal.rep
  let r j := (C j).fare
  have d : Speed q r 1 D := fun i => Pace.of_rep_shows ((C i).diagonal_shows (c i).regular)
  have e : Rich m r := fun i => ⟨fun _ => (C i).complete.direct, fun _ => (C i).complete.inverse⟩
  obtain ⟨w⟩ := diagonal (C j) s
  obtain ⟨_,z,_⟩ := b.compare e ⟨f.post d, .ofIso (eqToIso (nest v F D) ≪≫ w)⟩
      ⟨h.post d, .ofIso (eqToIso (nest v H D))⟩
  exact ⟨(z.vertex X).iso⟩


lemma Basis.bridge {L : Filter I} [L.NeBot] (b : Basis m p v)
    (c : ∀ j, (q j).Complete) (conn : ∀ j i, ∃ k, (q j).Close (q i) k)
    (f : Speed p q k F) (h : Speed p q l H)
    (s : Shimmer L (v.post F.h) (v.post H.h))
    (j : J) (X) {ε : ℝ} (hε : 0 < ε) :
    (q j).Bridge ε (F.ob X) (H.ob X) := by
  let L' : Filter (I × ℕ) := L ×ˢ atTop
  let U : UFrame (I × ℕ) := ⟨Ultrafilter.of L'⟩
  have uf : U.f ≤ L' := Ultrafilter.of_le _
  have : U.CI := ⟨Prod.snd, tendsto_snd.mono_left uf⟩
  let K := now U (fun _ => B) (fun _ => q j)
  have M : K.Mirror (q j) := matches_now ..
  have all (i) : K.Mirror (q i) := by
    obtain ⟨_,e⟩ := conn j i
    exact M.close (Eventually.of_forall fun _ => e)
  obtain ⟨w⟩ := room all b c f h (s.reindex (tendsto_fst.mono_left uf)) j X
  exact (M.bridge ((M.flat_iso _).some.symm ≪≫ w ≪≫ (M.flat_iso _).some) hε).exists.choose_spec


lemma Basis.dew {L : Filter I} [L.NeBot] (b : Basis m p v)
    (c : ∀ j, (q j).Complete) (conn : ∀ j i, ∃ k, (q j).Close (q i) k)
    (f : Speed p q k F) (h : Speed p q l H)
    (s : Shimmer L (v.post F.h) (v.post H.h))
    {j : J} {w : B.triCat → ℝ} {a : ℝ} (g : IsCharge w) (d : ∀ X, |w X| ≤ a * (q j).mass X)
    (X) : w (F.ob X) = w (H.ob X) := by
  obtain ⟨ε,_,e,t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  exact tendsto_nhds_unique ((g.lipCost d).tendsto (fun i => b.bridge c conn f h s j X (e i)) t)
    tendsto_const_nhds

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
