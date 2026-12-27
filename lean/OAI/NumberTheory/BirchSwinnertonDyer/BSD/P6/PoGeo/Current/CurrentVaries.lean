module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Current.CurrentPure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Variation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GM

/-!
# Griffiths transversality for current flag
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common.TruncPath Plate Plate.Sing Ad.Door VHS Filter _root_.Topology Topology Matrix

open CategoryTheory

noncomputable section

namespace Current

variable {L : Latch} {n : ℕ} {t : Tip L.U} {X : QP L.R} {d : X ⟶ X}
  (J : Current n t d)

open scoped Common.Analytic

private theorem image {z : L.U} (q : Arc t.base z) (p v) :
    v ∈ J.F ⟨_,q⟩ p ↔
      v ∈ (J.basis ℂ q).coord '' ((X.scene (L.param z)).step (n+p)) := by
  rw [J.mem_F]
  constructor
  · rintro ⟨u,hu,e⟩
    exact ⟨_,⟨u,hu,rfl⟩,e⟩
  · rintro ⟨_,⟨u,hu,rfl⟩,e⟩
    exact ⟨u,hu,e⟩

theorem varies : Varies (fun x ↦ (x.proj:ℂ)) (extendMat ℂ J.B) J.F := by
  refine Varies.of_gm L.minus.isOpen_U (fun x ↦ J.pure x.q) ?_
  intro D hD i hi q hq z p v hv
  let σ := L.param.pull i i.continuous
  have hs : σ.OnLine :=
    σ.onLine L.minus.p L.minus.σ (fun w ↦ L.minus.atPoint_C (i w))
      (fun w ↦ (L.minus.atPoint_z _).trans (hi w))
  let f (w : D) := (J.basis ℂ (q w)).coord
  have hp (a b : D) (s : Path a b) x :
      f b (X.motion σ ℂ s x) = f a x := by
    unfold f
    rw [← hq a b (.mk s)]
    exact J.coord_motion ℂ _ _ _
  obtain ⟨g,e,ha,hg,hd⟩ := J.proj.gm hD hs f hp z (n+p) v ((J.image ..).mp hv)
  refine ⟨g,e,ha,hg.mono (fun _ ↦ (J.image ..).mpr), (J.image ..).mpr ?_⟩
  rw [← add_sub_assoc]
  exact hd

end Current
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
