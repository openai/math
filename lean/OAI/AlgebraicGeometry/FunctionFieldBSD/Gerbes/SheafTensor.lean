module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafMap
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Tensor
public import OAI.NumberTheory.Transcendence.PeriodRelations.Ogus.Tensor

/-!
# TB and ModSh: tensor
-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open scoped TensorProduct Kronecker
open Matrix

namespace TB
variable {X : Scheme.{0}} {i j : Type} [Fintype i] [DecidableEq i] {M N : X.Mod}

def Coord.tensor (c : Coord i M) (d : Coord j N) : Coord (i × j) (M.tensor N) where
  stalk p := (tVecEquiv _).toLinearMap.comp (TensorProduct.map (c.stalk p) (d.stalk p))

lemma Coord.stalk_tensor (c : Coord i M) (d : Coord j N) (p : X.GeomPt) (s t) :
    (c.tensor d).stalk p (s ⊗ₜ[X.𝒪 p.center] t) =
      tVec (c.stalk p s) (d.stalk p t) := by
  exact (congrArg (tVecEquiv _) (TensorProduct.map_tmul (c.stalk p) (d.stalk p) s t)).trans
    (tVecEquiv_tmul ..)

variable {c : Coord i M} {d : Coord j N}

lemma Coord.IsBC.tensor (hc : c.IsBC) (hd : d.IsBC) : (c.tensor d).IsBC := by
  intro p
  let : Module (X.Os p.center) ((M.tensor N).stalk p.center) :=
    inferInstanceAs (Module (X.𝒪 p.center) ((M.tensor N).stalk p.center))
  exact (OAI.NumberTheory.Transcendence.IsBC.of_linearEquiv (tVecEquiv p.O)).comp
    (OAI.NumberTheory.Transcendence.PeriodRelations.Ogus.tensorBC (hc p) (hd p))

lemma Coord.raw_tensor (c : Coord i M) (d : Coord j N) (s t) :
    (c.tensor d).raw ((M.tmul N).rawMap s t) = tVec (c.raw s) (d.raw t) :=
  R0.vec_ext fun p ↦ by
    rw [eval_raw,comp_tVec,eval_raw,eval_raw]
    exact stalk_tensor ..

lemma Coord.vec_tensor (c : Coord i M) (d : Coord j N) (s t) :
    (c.tensor d).vec ((M.tmul N).sections s t) = tVec (c.vec s) (d.vec t) :=
  raw_tensor _ _ (fun x ↦ s x ()) (fun x ↦ t x ())

variable [Fintype j] [DecidableEq j] {A : X.TB i} {B : X.TB j}

lemma Rep.of_through (vb : M.VB) (bc : c.IsBC)
    (through : ∀ x u, ∃ s, M.RegAt x s ∧ A.RegAt x (c.raw s) ∧ s x = u) : A.Rep c :=
  .mk' vb bc fun x t ht ↦ by
    obtain ⟨s,hs,h,e⟩ := through x (t x)
    exact h.congr ((bc.near_iff ..).mpr (hs.eventuallyEq ht e))

lemma RegAt.tensor {x : X} {s t} (hs : A.RegAt x s) (ht : B.RegAt x t) :
    (A.tensor B).RegAt x (tVec s t) := by
  rw [regAt_iff_small] at *
  filter_upwards [hs,ht] with U hs ht
  rw [pull_tensor,comp_tVec]
  exact hs.tensor ht

lemma Rep.tensor (ha : A.Rep c) (hb : B.Rep d) : (A.tensor B).Rep (c.tensor d) := by
  refine .of_through (ha.vb.tensor hb.vb) (ha.bc.tensor hb.bc) ?_
  intro x u
  induction u using TensorProduct.inductionOn with
  | tmul m n =>
    obtain ⟨s,hs,rfl⟩ := M.exists_regAt m
    obtain ⟨t,ht,rfl⟩ := N.exists_regAt n
    exact ⟨(M.tmul N).rawMap s t,(M.tmul N).regAt hs ht,
      Coord.raw_tensor c d s t ▸ (ha.regAt hs).tensor (hb.regAt ht),rfl⟩
  | add u v hu hv =>
    obtain ⟨s,hs,h,rfl⟩ := hu
    obtain ⟨t,ht,k,rfl⟩ := hv
    exact ⟨s+t,hs.add ht,by rw [map_add]; exact h.add k,rfl⟩

namespace Neutral

def tensorSheaf (ha : A.Neutral) (hb : B.Neutral) :
    (A.sheaf.tensor B.sheaf).Equiv (A.tensor B).sheaf :=
  (ha.rep.tensor hb.rep).equiv

lemma coord_tensorSheaf (ha : A.Neutral) (hb : B.Neutral) (s t) :
    (A.tensor B).coord ((ha.tensorSheaf hb).toHom.rawMap
      ((A.sheaf.tmul B.sheaf).rawMap s t)) = tVec (A.coord s) (B.coord t) :=
  ((ha.rep.tensor hb.rep).coord_equiv _).trans (Coord.raw_tensor ..)

lemma stalk_tensorSheaf (ha : A.Neutral) (hb : B.Neutral) (p : X.GeomPt) (s t) :
    (A.tensor B).coords.stalk p (ha.tensorSheaf hb p.center (s ⊗ₜ[X.𝒪 p.center] t)) =
      tVec (A.coords.stalk p s) (B.coords.stalk p t) := by
  have h := (ha.rep.tensor hb.rep).hasMatrix_equiv.stalk p (s ⊗ₜ[X.𝒪 p.center] t)
  rw [rmap_one, one_mulVec, Coord.stalk_tensor] at h
  exact h

lemma vec_tensorSheaf (ha : A.Neutral) (hb : B.Neutral) (s t) :
    (A.tensor B).vec ((ha.tensorSheaf hb).toHom.sections
      ((A.sheaf.tmul B.sheaf).sections s t)) = tVec (A.vec s) (B.vec t) :=
  ha.coord_tensorSheaf hb (fun x ↦ s x ()) (fun x ↦ t x ())

end Neutral

variable {i' j' : Type} [Fintype i'] [DecidableEq i']
  {M' N' : X.Mod} {c' : Coord i' M'} {d' : Coord j' N'}
  {F : Matrix i' i X.R0} {G : Matrix j' j X.R0}

omit [DecidableEq j] in
lemma Coord.HasMatrix.tensor {u : M.Hom M'} {v : N.Hom N'}
    (h : c.HasMatrix c' u F) (k : d.HasMatrix d' v G) :
    (c.tensor d).HasMatrix (c'.tensor d') (u.tensor v) (F ⊗ₖ G) := by
  rw [hasMatrix_iff]
  intro p z
  induction z using TensorProduct.inductionOn with
  | add _ _ hz hw => rw [map_add,map_add,map_add,hz,hw,mulVec_add]
  | tmul s t =>
    rw [stalk_tensor,rmap_kronecker,kronecker_mulVec_tVec,
      ← h.stalk,← k.stalk,← stalk_tensor]
    rw [ModSh.Hom.tensor_tmul]

lemma Rep.equiv_naturality {H : Matrix j i X.R0} {u : M.Hom N}
    (ha : A.Rep c) (hb : B.Rep d) (h : A.Hom B H) (k : c.HasMatrix d u H) :
    h.sheaf.comp ha.equiv.toHom = hb.equiv.toHom.comp u := by
  have h₁ := (h.hasMatrix ha.neutral hb.neutral).comp ha.hasMatrix_equiv
  have h₂ := hb.hasMatrix_equiv.comp k
  rw [Matrix.mul_one] at h₁
  rw [Matrix.one_mul] at h₂
  exact h₁.unique_hom h₂ hb.neutral.bc

lemma Hom.sheaf_tensor [Fintype j'] [DecidableEq j'] {A' : X.TB i'} {B' : X.TB j'}
    (h : A.Hom A' F) (k : B.Hom B' G)
    (ha : A.Neutral) (hb : B.Neutral) (ha' : A'.Neutral) (hb' : B'.Neutral) :
    (h.tensor k).sheaf.comp (ha.tensorSheaf hb).toHom =
      (ha'.tensorSheaf hb').toHom.comp (h.sheaf.tensor k.sheaf) :=
  (ha.rep.tensor hb.rep).equiv_naturality (ha'.rep.tensor hb'.rep) (h.tensor k)
    ((h.hasMatrix ha ha').tensor (k.hasMatrix hb hb'))

end TB
end AlgebraicGeometry.Scheme
