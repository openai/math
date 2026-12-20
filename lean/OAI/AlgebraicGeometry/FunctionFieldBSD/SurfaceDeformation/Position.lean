module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.IntegralD
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Adjust
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.TripleCover
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Separate
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Sheet

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

open Plane Filter

variable {k : Type} [Field k] [IsAlgClosed k] [PicCore.Bertini]

theorem Surface.position (S : Surface k) :
    ∀ᶠ d : ℕ in atTop, ∃ (U : Sheet k d) (f : U.X ⟶ S.X),
      f ≫ S.s = U.s ∧ (∃ V : S.X.Opens, V ≠ ⊥ ∧ IsIso (f ∣_ V)) ∧
      Smooth U.s ∧ Smooth (U.i ≫ U.s) := by
  obtain ⟨H,va⟩ := IsProjective.exists_isVeryAmple S.s
  have pos : 0 < H.inter S.s H := by
    obtain ⟨_,pos,e,_⟩ := projection va
    rw [e]; positivity
  filter_upwards [adjust va pos, eventually_ge_atTop 2] with d h two
  obtain ⟨T,f,hf,L,v,eq⟩ := h
  obtain ⟨r,_,eq',p,e,c,w,sd,et⟩ := projection v
  obtain rfl : d = r := by omega
  rw [← e] at w sd et
  have sm : Smooth (p ≫ π _) := by rw [e]; infer_instance
  obtain ⟨u,reg,a,inj,roots⟩ := c.separating w et
  refine ⟨⟨T.X,p,c,two,T.integral,c.integral_D two sm sd,u,reg,a,inj,roots⟩, f,
    hf.over.trans e.symm, ?_, sm, sd⟩
  obtain ⟨V,ne,i⟩ := hf.iso
  exact ⟨V,by rintro rfl; exact ne.ne_empty rfl,i⟩

theorem position (Y : SchFT k) [IsProjective Y.π] [Smooth Y.π] [IsIntegral Y.X]
    (dim : Order.krullDim Y.X = 2) (p : ℕ) (hp : 2 ≤ p) :
    ∃ e : ℕ, 0 < e ∧ ∃ (U : Sheet k (p^e+1)) (f : U.X ⟶ Y.X),
      f ≫ Y.π = U.s ∧ (∃ V : Y.X.Opens, V ≠ ⊥ ∧ IsIso (f ∣_ V)) ∧
      Smooth U.s ∧ Smooth (U.i ≫ U.s) := by
  have sm : SmoothOfRelativeDimension 2 Y.π := by
    refine Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, fun x => ?_⟩
    have := Y.π.rdim_eq_dim x
    rw [Scheme.topologicalKrullDim_eq, dim] at this
    exact_mod_cast this
  let S : Surface k := ⟨Y.X,Y.π,inferInstance,inferInstance,sm⟩
  obtain ⟨m,h⟩ := eventually_atTop.1 S.position
  refine ⟨m+1, Nat.succ_pos _, h _ ?_⟩
  calc
    m ≤ 2^(m+1) := le_trans (Nat.le_succ _) (Nat.lt_two_pow_self).le
    _ ≤ p^(m+1) := Nat.pow_le_pow_left hp _
    _ ≤ _ := Nat.le_succ _

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
