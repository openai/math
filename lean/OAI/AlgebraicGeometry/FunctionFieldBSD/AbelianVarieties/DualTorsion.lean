module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualCore
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Perfect
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Quasi

/-!
# Torsion in Pic(A)
-/

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp.IsDual

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable [RigidTheory] [DualExistence] {k : Type} [Field k] {A D : AGp (Sp k)} {P : Bi A D}

lemma kill_pic (h : IsDual A D P) {n : ℕ} (hn : n ≠ 0)
    (L : A.alg.X.Pic) (hl : n • L = 0) :
    (n • 𝟙 A).alg.hom.picMap L = 0 := by
  obtain ⟨f,hf⟩ := Bi.Rep.polar h.rep h.left L
  have bi := h.bi_core
  obtain ⟨_,_,_⟩ := h.left.mul_k n hn
  have := (n • 𝟙 A).epi_of_fpqc
  have z : f = 0 := by
    rw [← cancel_epi (n • 𝟙 A),Limits.comp_zero]
    exact Bi.Faithful.hom_ext h.faithful (fun x y => by
      rw [Sec.map_comp,Sec.map_nsmulHom,Sec.map_id,map_nsmul,Sec.map_zeroHom,bi.zero_right,
        bi.nsmul_right,hf]
      simp only [smul_sub,← map_nsmul,hl,map_zero,sub_self])
  let v : Sec A A.alg.π →+ A.alg.X.Pic :=
    .mk' (fun x => x.hom.picMap L) (fun x y => by
      have e := hf x y
      rw [z,Sec.map_zeroHom,bi.zero_right] at e
      linear_combination (norm := abel) -e)
  have e : v (Sec.map (n • 𝟙 A) (Sec.identity A)) = n • v (Sec.identity A) := by
    rw [Sec.map_nsmulHom,Sec.map_id,map_nsmul]
  simpa only [v,AddMonoidHom.mk'_apply,Sec.map_hom,Sec.identity_hom,Category.id_comp,
    Scheme.Hom.id_picMap,AddMonoidHom.id_apply,hl] using e

public lemma torsion_core (h : IsDual A D P) {n : ℕ} (hn : n ≠ 0)
    (L : A.alg.X.Pic) (hl : n • L = 0) :
    ∃ y, n • y = 0 ∧ P.row y = L := by
  obtain ⟨_,_,_⟩ := h.left.mul_k n hn
  have hi := isKernel_ι (n • 𝟙 A)
  obtain ⟨c,hc⟩ := DescChar.exists_of_pic h.left hi.comp (h.kill_pic hn L hl)
  obtain ⟨y,⟨hy,d⟩,-⟩ := h.pair_core.weil hn hi c hc.isChar
  exact ⟨y,hy,d.injective hi hc⟩

end OAI.NumberTheory.Transcendence.AGp.IsDual
