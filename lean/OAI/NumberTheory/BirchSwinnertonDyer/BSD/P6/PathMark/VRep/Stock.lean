module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CharacterSamples
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.BundleSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BundleIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells

/-!
Splitting principle and character laws.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P6.PathMark
open BSD.Plate Dia Character

universe u v u' v'
variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J]
variable {X Y Z : C ⥤ QP ℚ}


namespace VRep

variable {G H : VRep X} {r s : ℕ}

theorem affine_step (D : Dia C) (u : Y ⟶ X) {n : ℕ}
    (h : ∀ i, QP.LocallyProd (u.app i) (QP.affine ℚ (Fin n))) :
    (D.mStep u).IsIso :=
  (M.iso_m_iff _).mpr (D.ev_nat_bijective u ((Sing ℚ).pre (QP.ptFunctor archQ))
    (fun _ => (h _).bijective_affine archQ ℚ))

theorem Rank.open_step (g : G.Rank (r+1)) (D : Dia C) :
    ∃ (Y : C ⥤ QP ℚ) (u : Y ⟶ X) (A L : VRep Y),
      (D.mStep u).Epi ∧ A.Rank r ∧ L.Rank 1 ∧ Nonempty (G.pull u ≅ A.prod L) := by
  obtain ⟨Y,v,h,A,a,⟨e⟩⟩ := G.classifies.surj.split_cover
    (g.pull G.π) G.hyper_rank
  refine ⟨Y,v ≫ G.π,A,_,?_,a,G.hyper_rank.pull v,⟨(compPull _ _ _).symm ≪≫ e⟩⟩
  rw [step_comp]
  exact (affine_step D v h).epi.comp (g.epi_balcony (Nat.succ_pos _) D)


private def split_zero (g : G.Rank 0) : Split G 0 :=
  ⟨Empty,Empty.elim,by simp,
    (isZero_iff.mpr g).iso (isZero_sum _)⟩

theorem Rank.splits (g : G.Rank r) (D : Dia C) :
    ∃ (Y : C ⥤ QP ℚ) (u : Y ⟶ X),
      (D.mStep u).Epi ∧ Nonempty (Split (G.pull u) r) := by
  induction r generalizing X with
  | zero => exact ⟨X,𝟙 _,(step_iso ..).epi,⟨split_zero (g.pull _)⟩⟩
  | succ r ih =>
    obtain ⟨_,u,A,L,p,a,l,⟨e⟩⟩ := g.open_step D
    obtain ⟨_,v,q,⟨k⟩⟩ := ih a
    exact ⟨_,v ≫ u, by rw [step_comp]; exact q.comp p,
      ⟨Split.ofIso ((compPull _ _ _).symm ≪≫ pullIso e v)
        (k.prod (Split.line (l.pull v)))⟩⟩


namespace Rank

variable (g : G.Rank r) (h : H.Rank s) (D : Dia C)

include g h in
theorem splits₂ :
    ∃ (Y : C ⥤ QP ℚ) (u : Y ⟶ X),
      (D.mStep u).Epi ∧ Nonempty (Split (G.pull u) r) ∧ Nonempty (Split (H.pull u) s) := by
  obtain ⟨_,u,e,⟨p⟩⟩ := g.splits D
  obtain ⟨_,v,f,⟨q⟩⟩ := (h.pull u).splits D
  exact ⟨_,v ≫ u, by rw [step_comp]; exact f.comp e,⟨p.pull v⟩,⟨q⟩⟩

theorem chi_prod :
    (g.prod h).chi D = g.chi D + h.chi D := by
  obtain ⟨_,u,e,⟨p⟩,⟨q⟩⟩ := g.splits₂ h D
  exact ((g.prod h).chi_pull u D).left e
    ((g.chi_pull u D).add (h.chi_pull u D)) (p.chi_prod q (g.pull u) (h.pull u) D)


theorem chi_tensor :
    (g.tensor h).chi D = g.chi D * h.chi D := by
  obtain ⟨_,u,e,⟨p⟩,⟨q⟩⟩ := g.splits₂ h D
  exact ((g.tensor h).chi_pull u D).left e
    ((g.chi_pull u D).mul (h.chi_pull u D)) (p.chi_tensor q (g.pull u) (h.pull u) D)

theorem segre_prod :
    (g.prod h).segre D = g.segre D * h.segre D := by
  obtain ⟨_,u,e,⟨p⟩,⟨q⟩⟩ := g.splits₂ h D
  exact ((g.prod h).segre_pull u D).left e
    ((g.segre_pull u D).mul (h.segre_pull u D)) (p.segre_prod q (g.pull u) (h.pull u) D)

theorem chi_over {S : QP ℚ} (t : X ⟶ (Functor.const C).obj S) :
    (D.land t).OverM (D.land t) (g.chi D) := by
  obtain ⟨_,u,e,⟨p⟩⟩ := g.splits D
  exact over_epi (g.chi_pull u D) e (p.chi_over (g.pull u) D _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep.Rank
