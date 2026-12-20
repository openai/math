module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.HermitianSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Finite
import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.HermitianSurfaces.Digits
import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Projection
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.CurveTorsion
import OAI.NumberTheory.Transcendence.Et.RelativeFiber

/-!
# From Chern surjectivity to lattice

Using the Picard degree map on D, choose representatives mod ℓ in
Pic(X) of D-degree zero elements. Multiply so they restrict to
zero in Pic(D); gauge to make the restriction literally trivial.
These lines give the lattice by the digit lemma.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Fermat

open Plane BFlag

variable {k : Type} [Field k] {d : ℕ}

section Gauge

variable {X Y : Scheme.{0}} (i : Y ⟶ X) [IsClosedImmersion i]

private lemma lift_unit (u : Y.Rawˣ) :
    ∃ v : X.Rawˣ, i.rawMap v = u := by
  classical
  obtain ⟨w,e⟩ := i.rawMap_surjective_of_injective i.injective i.stalkMap_surjective u
  let v : X.Raw := fun x => if IsUnit (w x) then w x else 1
  have h : IsUnit v := Pi.isUnit_iff.mpr (fun x => by
    dsimp [v]
    split
    · assumption
    · exact isUnit_one)
  refine ⟨h.unit, ?_⟩
  change i.rawMap v = _
  rw [← e]
  ext y
  have uy : IsUnit (w (i y)) := by
    rw [← isUnit_map_iff (i.mapOs y), ← Scheme.Hom.rawMap_apply, e]
    exact Pi.isUnit_iff.mp u.isUnit _
  rw [Scheme.Hom.rawMap_apply,Scheme.Hom.rawMap_apply,show v (i y) = _ from ite_eq_left uy]

private lemma gauge (x : X.Pic) (h : i.picMap x = 0) :
    ∃ L, i.lineMap L = 1 ∧ X.pic L = x := by
  obtain ⟨M,rfl⟩ := X.pic_surjective x
  rw [Scheme.Hom.picMap_pic, Y.pic_eq_zero,LineBundle.isomorphic_iff] at h
  obtain ⟨u,e⟩ := h
  obtain ⟨v,hv⟩ := lift_unit i u
  refine ⟨X.principalLine v * M, ?_,?_⟩
  · rw [map_mul, Scheme.Hom.lineMap_principalLine,
      show Units.map i.rawMap.toMonoidHom v = u from Units.ext hv,e]
  · rw [X.pic_mul,X.pic_principalLine,zero_add]

end Gauge

variable (S : Sheet k d)

private lemma relative (R : Type) [Ring R] (a : S.F.pair.H R 2) :
    Et.pullH R S.i 2 (S.F.pair.π R 2 a) = 0 := by
  have e := congrArg (fun z => Cx.Hom.H z 2) (S.F.pair.pull_ι_zero R S.i rfl)
  dsimp only at e
  rw [Cx.Hom.comp_H,Cx.Hom.zero_H] at e
  exact DFunLike.congr_fun e a

private lemma pic_prod {ι : Type} (s : Finset ι) (f : ι → S.X.Line) :
    S.X.pic (∏ i ∈ s, f i) = ∑ i ∈ s, S.X.pic (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, S.X.pic_mul, ih]

variable {ℓ : ℕ} [Fact ℓ.Prime]

private lemma lines [OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FFAlg k] (fin : Mu.FiniteCoh ℓ S.X) :
    ∃ (m : ℕ) (L : Fin m → S.X.Line) (c : ℕ), (∀ i, S.i.lineMap (L i) = 1) ∧ 0 < c ∧
      ∀ t r : ℕ, r.Coprime (ℓ^t) →
      ∀ x y, ℓ^t • y = S.i.picMap x →
      ∃ (v : Fin m → Fin (ℓ^t)) (b : S.X.Pic),
        c • x = S.X.pic ((∏ i, L i ^ (v i).val)^r) + ℓ^t • b := by
  have := fin.basic 2
  have : IsProper S.s := S.cover.proper
  have : IsProper (S.i ≫ S.s) := inferInstance
  have amp := S.cover.ample.pull_affine S.i
  have : IsProjective (S.i ≫ S.s) :=
    (isProjective_iff_exists_isAmple _).mpr ⟨inferInstance, _, amp⟩
  have dim : Order.krullDim S.D = 1 := S.cover.dim_D S.pos
  let deg := Scheme.Pic.degreeHom (S.i ≫ S.s) dim.le
  have tors (b) (h : deg b = 0) : IsOfFinAddOrder b := by
    unfold deg at h
    rw [Scheme.Pic.degreeHom_apply] at h
    exact Scheme.Pic.torsion_of_degree_zero _ dim h
  have pos : 0 < deg (S.i.picMap (S.X.pic S.F.H)) := by
    unfold deg
    rw [Scheme.Hom.picMap_pic,Scheme.Pic.degreeHom_apply,
      Scheme.Pic.degree_pic]
    exact amp.degree_pos _ dim
  obtain ⟨m,A,c,h,hc,digits⟩ :=
    lattice_digits (Fact.out : ℓ.Prime).two_le (Mu.c1 fin.good)
      (fun a => (Mu.c1_zero_iff _ a).mp) S.i.picMap deg tors _ pos
  choose L hL e using fun i => gauge S.i _ (h i)
  refine ⟨m,L,c,hL,hc,fun t r hr x y hy => ?_⟩
  obtain ⟨v,b,hb⟩ := digits t r hr x y hy
  exact ⟨v,b, by simpa only [S.X.pic_pow,pic_prod,e]⟩

lemma lattice [OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FFAlg k] (fin : Mu.FiniteCoh ℓ S.X)
    (onto : ∀ (t : ℕ) (z : KummerRoot.On (ℓ^t) S.X)
        (a : Et.cohom (ZMod (ℓ^t)) S.X 2),
      ∃ b, Mu.c1 (.of_root z) b = Mu.exp z 2 a) :
    S.Lattice ℓ := by
  obtain ⟨m,L,c,triv,hc,digits⟩ := lines S fin
  refine ⟨m,L,c,triv,hc,fun t z₀ α r hr => ?_⟩
  let z := z₀.pull S.s
  let a : Et.cohom (ZMod (ℓ^t)) S.X 2 := S.F.pair.π _ _ α
  obtain ⟨x,hx⟩ := onto t z a
  have e : Mu.pull _ 2 S.i (Mu.c1 (.of_root z) x) = 0 := by
    rw [hx,Mu.pull_exp,show Et.pullH _ S.i _ a = 0 from relative S _ α,map_zero]
  rw [Mu.pull_c1, Mu.c1_zero_iff] at e
  obtain ⟨y,hy⟩ := e
  obtain ⟨v,b,hb⟩ := digits t r hr x y hy
  refine ⟨v,(Mu.exp z 2).injective ?_⟩
  change Mu.exp z 2 (c • a) = Mu.exp z 2 (z.c1 _)
  rw [map_nsmul, Mu.exp_c1, ← hx, ← map_nsmul,hb,map_add,map_nsmul,Mu.kill,add_zero]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Fermat
