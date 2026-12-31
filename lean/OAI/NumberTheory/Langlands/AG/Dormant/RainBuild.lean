module

public import OAI.NumberTheory.Langlands.AG.Dormant.Rain
public import OAI.NumberTheory.Langlands.AG.QC.FrameExtend
public import OAI.NumberTheory.Langlands.AG.WPerf.Generic
import OAI.NumberTheory.Langlands.AG.QCFlat

/-! # A basis of cohomology from lines -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open _root_.CategoryTheory Space Mesh

variable {k : Type} [Field k] {X : Space k}
variable {G : GD X} {A : CommAlgCat.{0} k}

lemma rain_basis {n : ℕ} {L : Fin n → ELine G} {N : MD G.mesh} {x : X A}
    (f : ∀ i, (L i).sheaf.md ⟶ N)
    (b : Module.Basis (Fin n) A (N.obj x)) (e : ∀ i, (L i).val.Frame x)
    (a : ∀ i, (f i).app x (e i).vec = b i) :
    MD.Rains f x := by
  let j : (∀ i, (L i).sheaf.md.obj x) ≃ₗ[A] (Fin n → A) :=
    LinearEquiv.piCongrRight (fun i => (e i).coeffL)
  unfold MD.Rains
  have h : (MD.rain f x : _ → _) = b.equivFun.symm ∘ j := by
    funext v
    rw [Function.comp_apply,Module.Basis.equivFun_symm_apply]
    change ∑ i, (f i).app _ (v i) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [← a, ← map_smul]
    exact congrArg _ ((e i).coeff_smul_vec _).symm
  rw [h]
  exact b.equivFun.symm.bijective.comp j.bijective


lemma free_edge {M N : EQC (GD.discrete X)} (f : M.val ⟶ N.val) :
    ∃ g : M ⟶ N, g.hom = f := by
  refine ⟨⟨f,?_⟩,rfl⟩
  intro A x y a b v
  have h : a = x := b.1
  have j : a = y := b.2
  subst x y
  exact (congrArg (f.app _) (M.act_id v)).trans (N.act_id _).symm

variable [ExtensionAPI] [QcqsScheme X] {c : Chart X} {L : ELine (GD.discrete X)}

lemma chart_raw (s : L.sheaf.val.Sec) (h : c.range = s.nonvanishing)
    {M : EQC (GD.discrete X)} {N : MD (GD.discrete X).mesh} (f : M.md ⟶ N)
    (a : Function.Surjective (f.app c.x)) (v : N.obj c.x) :
    ∃ (n : ℕ) (g : (L.pow n).dual.sheaf.md ⟶ N) (e : (L.pow n).dual.val.Frame c.x),
      g.app c.x e.vec = v := by
  obtain ⟨x,rfl⟩ := a v
  obtain ⟨n,j,e,t⟩ := QC.chart_extend (L := L.val) c s h (M := M.val) x
  obtain ⟨p,w⟩ := free_edge (M := (L.pow n).dual.sheaf) (N := M) j
  refine ⟨n,p.md ≫ f,e,congrArg (f.app _) ?_⟩
  change p.hom.app _ _ = _
  rw [w]
  exact t

lemma chart_rain [Nontrivial c.A] [DressAPI k] {P : WPerf X (GD.discrete X).steps}
    (d : (GD.discrete X).CanNet)
    (s : L.sheaf.val.Sec) (h : c.range = s.nonvanishing) (r : P.Regular c) (n : ℤ) :
    ∃ (m : ℕ) (w : Fin m → ℕ)
      (g : ∀ i, (L.pow (w i)).dual.sheaf.md ⟶ P.cd.H n),
    ∀ ⦃A⦄ (x : X A), Set.range (point x) ⊆ c.range → MD.Rains g x := by
  let N := P.cd.H n
  have : Module.Free c.A (N.obj c.x) := r.2 n
  have : Module.Finite c.A (N.obj c.x) := (r.1.finite_projective (P.perf _) n).finite
  let b := Module.finBasis c.A (N.obj c.x)
  obtain ⟨f,t⟩ := DressAPI.rep d P n
  choose w g e a using fun i => chart_raw s h f (t ⟨c.x,c.isChart.flat⟩).2 (b i)
  have y := rain_basis g b e a
  refine ⟨_, w, g, ?_⟩
  intro A x j
  obtain ⟨_,z⟩ := c.isChart.factor x j
  exact y.map (fun _ => EQC.cart_md _) ((GD.discrete X).step z)
    (r.1.bc (P.cart ((GD.discrete X).step z)) n)

end OAI.NumberTheory.Langlands.AG.Dormant
