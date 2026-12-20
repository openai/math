module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Echo
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Tube
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.SmoothSpec

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

open AffineSpace

variable {X Y D K S : Scheme.{0}} {n : ℕ} {k : Type} [Field k] [IsAlgClosed k]


private lemma cyl_qiso [EtHomotopy] (m : K ⟶ Sp k) (hn : (n : k) ≠ 0)
    {i : D ⟶ Cylinder K} (hi : i.IsHypersurface (axis K)) :
    (Et.pull (ZMod n) i).Qiso := by
  have := hi.closed
  obtain ⟨z,hz,he⟩ := Cylinder.lift (𝟙 K) (LineBundle.reg_zero _)
  obtain ⟨a,w⟩ := hi.lift z he
  have l : a ≫ i ≫ run K = 𝟙 _ := by rw [← Category.assoc,w,hz]
  have r : (i ≫ run K) ≫ a = 𝟙 _ := by
    rw [← cancel_mono i,Category.id_comp,Category.assoc,w]
    exact Cylinder.ext (by rw [Category.assoc,hz,Category.comp_id])
      (by rw [raw_comp,he,map_zero,hi.eq_zero])
  apply (EtHomotopy.qiso m hn).cancel_right
  rw [← Et.pull_comp]
  exact fun t => Function.bijective_iff_has_inverse.mpr ⟨(Et.pull (ZMod n) a).H t,
    fun x => by rw [← AddMonoidHom.comp_apply,← Cx.Hom.comp_H,← Et.pull_comp,l]; simp,
    fun x => by rw [← AddMonoidHom.comp_apply,← Cx.Hom.comp_H,← Et.pull_comp,r]; simp⟩

lemma Cylinder.echo [EtHomotopy] (m : K ⟶ Sp k) (hn : (n : k) ≠ 0)
    {i : D ⟶ Cylinder K} (hi : i.IsHypersurface (axis K)) {C : Set K} (h : IsClosed C) :
    Echo n i (run K ⁻¹' C) := by
  let U : K.Opens := ⟨Cᶜ,h.isOpen_compl⟩
  have sq := isPullback_map (n := Unit) U.ι
  have := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  have t := IsPullback.of_hasPullback i (map Unit U.ι)
  refine (Echo.iff_cart t (by rw [Echo.pb_range sq,U.range_ι]; rfl)).mpr
    (.of_vert (by rw [← Et.pull_comp,← Et.pull_comp,t.w]) (cyl_qiso m hn hi)
      (cyl_qiso (U.ι ≫ m) hn ?_))
  rw [axis, ← rawMap_map U.ι]; exact hi.pull t

lemma Single.echo_iff {j : X ⟶ Y} [Etale j] {b : Y ⟶ S} {L : S.Line} {p}
    (h : Single (b.rawMap p) j) (hp : L.Reg p) {E : Scheme} {i : D ⟶ Y}
    {e : E ⟶ X} {a : E ⟶ D} (sq : IsPullback a e i j) :
    Echo n i (b ⁻¹' (S.unitOpen p : Set S)ᶜ) ↔
    Echo n e ((j ≫ b) ⁻¹' (S.unitOpen p : Set S)ᶜ) := by
  obtain ⟨_,d,hd⟩ := (hp.pull b).exists_isHypersurface
  have := hd.closed
  have cov : b ⁻¹' (S.unitOpen p : Set S)ᶜ ⊆ Set.range d := fun y hy =>
    (hd.mem_range_iff _).mpr (by
      rw [Scheme.Hom.rawMap_apply,isUnit_map_iff,← hp.mem_unitOpen]; exact hy)
  apply Echo.excise_iff sq ((S.unitOpen p).isOpen.isClosed_compl.preimage b.continuous)
  · obtain ⟨u,e,_⟩ := h d hd.eq_zero
    exact cov.trans (by rw [← e]; rintro _ ⟨z,rfl⟩; exact ⟨u z,rfl⟩)
  · intro x hx
    obtain ⟨g,w⟩ := IsClosedImmersion.exists_lift_of_reduced x.hom d (by
      rintro _ ⟨z,rfl⟩; rw [Subsingleton.elim z default]; exact cov hx)
    exact ⟨fun u v => OverPoint.Lift.ext ((h x.hom
      (by rw [← w,raw_comp,hd.eq_zero,map_zero])).unique u.fac v.fac)⟩

lemma pre_comp {A B C : Scheme} (f : A ⟶ B) (g : B ⟶ C) (s : Set C) :
    (f ≫ g) ⁻¹' s = f ⁻¹' (g ⁻¹' s) := rfl

lemma Tube.echo [EtHomotopy] (m : S ⟶ Sp k) (hn : (n : k) ≠ 0)
    {b : Y ⟶ S} {L : S.Line} {p} (hp : L.Reg p) {i : D ⟶ Y} {y}
    (hi : i.IsHypersurface y) (t : Tube p b y) :
    Echo n i (b ⁻¹' (S.unitOpen p : Set S)ᶜ) := by
  obtain ⟨K,Z,k,u,j,w,h,hu,hj,_,_⟩ := t
  obtain ⟨_,a,ha⟩ := (Cylinder.reg K).exists_isHypersurface
  have sq := IsPullback.of_hasPullback i u
  obtain ⟨v,hv⟩ := h.symm
  obtain ⟨_,sq'⟩ := ha.exists_pullback ((hi.pull sq).of_mul_unit (v.isUnit.apply) hv.symm)
  rw [hu.echo_iff hp sq, w, ← hj.echo_iff hp sq']
  rw [pre_comp]
  exact Cylinder.echo (k ≫ m) hn ha ((S.unitOpen p).isOpen.isClosed_compl.preimage k.continuous)

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
