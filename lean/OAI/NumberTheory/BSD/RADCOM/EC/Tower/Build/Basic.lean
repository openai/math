module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Coords
import OAI.LinearAlgebra.TensorProduct.Induction
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Kunneth

/-!
# Künneth and assembly of basic laws
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tower.Construction

open AG Filter
open scoped TensorProduct

variable {T : Tower} [T.CoreBridge] [T.Levels]
  {W V : HMat ℕ} {D : ℕ} {I J : Finset ℕ}

private def incl (T : Tower) [T.CoreBridge] [T.Levels] (h : Valid D W) :
    (T.levelLine D W).sects →ₗ[KB] T.H W :=
  ((T.ofLevel D W).comp ((T.levelLine D W).sects.restrictScalars KB).subtype).codRestrict _
    (fun _ => T.level_le D W (T.ofLevel_mem h.1 h.2 _))

private lemma in_range (h : Valid D W) (s : T.H W) (hs : s.val ∈ T.level D W) :
    s ∈ (incl T h).range :=
  ⟨⟨_,T.levelSection_mem D W s.val⟩,Subtype.ext (T.ofLevel_levelSection hs)⟩

private lemma tensor_in_range (x : T.H W ⊗[KB] T.H V) :
    ∀ᶠ D in divFilter, ∀ (h : Valid D W) (k : Valid D V),
      x ∈ (TensorProduct.map (incl T h) (incl T k)).range := by
  induction x using TensorProduct.inductionWithZero with
  | zero => exact Eventually.of_forall fun _ _ _ => Submodule.zero_mem _
  | add _ _ hx hy => exact (hx.and hy).mono fun _ ha h k =>
      Submodule.add_mem _ (ha.1 h k) (ha.2 h k)
  | tmul s t =>
    filter_upwards [T.eventually_level s.property, T.eventually_level t.property]
      with D hs ht h k
    obtain ⟨u,rfl⟩ := in_range h s hs
    obtain ⟨v,rfl⟩ := in_range k t ht
    exact ⟨u ⊗ₜ v, TensorProduct.map_tmul ..⟩

private lemma diagram (h : Valid D W) (k : Valid D V)
    (x : (T.levelLine D W).sects ⊗[KB] (T.levelLine D V).sects) :
    T.tensorMul W V (TensorProduct.map (incl T h) (incl T k) x) =
      T.ofSection D (T.levelLine D W + T.levelLine D V)
        (TensorProduct.lift ((T.levelLine D W).Γmul (T.levelLine D V)) x).val := by
  induction x using TensorProduct.inductionWithZero with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  | tmul s t =>
    rw [TensorProduct.map_tmul, tensorMul_tmul, TensorProduct.lift.tmul]
    exact (T.ofSection_mul h.1 (T.levelLine_strict h.2) (T.levelLine_strict k.2)
      s.property t.property).symm

variable [Curve.WidthRank]

private lemma injective (hW : W.Width I) (hV : V.Width J) (hd : Disjoint I J) :
    Function.Injective (T.tensorMul W V) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨D,h,k,u⟩ := ((eventually_valid hW.allowed).and
    ((eventually_valid hV.allowed).and (tensor_in_range x))).exists
  obtain ⟨y,rfl⟩ := u h k
  rw [diagram] at hx
  suffices y = 0 by rw [this, map_zero]
  apply (T.E.kunneth_width kbI color (on_scale hW.on D) (on_scale hV.on D) hd).1
  rw [map_zero]
  refine Subtype.ext (T.ofSection_inj h.1 ((T.levelLine_strict h.2).add (T.levelLine_strict k.2))
    (Subtype.property _) (Subtype.property _) ?_)
  exact hx.trans (map_zero (T.ofSection D _)).symm

variable [Seeds T]

private lemma range_eq (hW : W.Width I) (hV : V.Width J) (hd : Disjoint I J) :
    (T.tensorMul W V).range = T.H (W+V) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    induction x using TensorProduct.inductionWithZero with
    | zero => simp
    | add _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
    | tmul s t => rw [tensorMul_tmul]; exact mul_mem s.property t.property
  · intro a ha
    obtain ⟨D,h,k,hl⟩ := ((eventually_valid hW.allowed).and
      ((eventually_valid hV.allowed).and (T.eventually_level ha))).exists
    have he := T.ofLevel_levelSection hl
    have hm := T.levelSection_mem D (W+V) a
    rw [ofLevel, T.levelLine_add h.2 k.2] at he
    rw [T.levelLine_add h.2 k.2] at hm
    obtain ⟨x,hx⟩ := (T.E.kunneth_width kbI color
      (on_scale hW.on D) (on_scale hV.on D) hd).2 ⟨_,hm⟩
    refine ⟨_, (diagram h k x).trans ((congrArg
      (fun v => T.ofSection D (T.levelLine D W + T.levelLine D V) (Subtype.val v))
      hx).trans he)⟩

public lemma basic [CubeLaw] : T.BasicLaws where
  pts_ext := Seeds.pts_ext
  H_zero := h_zero
  mul_mem := mul_mem
  allowed := allowed
  pull_mem := pull_mem
  pull_pts := Seeds.pull_pts
  pull_pull := Seeds.pull_pull
  pull_diagId := pull_diag
  sx_mem i := T.level_le _ _ (sx_one T i).1
  sy_mem i := T.level_le _ _ (sy_one T i).1
  sz_mem i := T.level_le _ _ (sz_one T i).1
  sx_bpf i := sx_bpf T i
  sy_bpf i := sy_bpf T i
  s_equation i := equation T i
  pull_coords := pull_coords
  tensorMul_range := range_eq
  tensorMul_injective := injective

end OAI.NumberTheory.BSD.RADCOM.Tower.Construction
