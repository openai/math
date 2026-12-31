module
public import OAI.NumberTheory.Langlands.AG.TapLiftAPI
import OAI.NumberTheory.Langlands.AG.FiniteType

public import OAI.NumberTheory.Langlands.AG.Witness
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.AG.ChartBuild.Cover
import OAI.NumberTheory.Langlands.AG.Perfect
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
import OAI.NumberTheory.Langlands.AG.Space.Lift

/-! # Perfect affine coordinates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

variable {k : Type} [Field k]

structure Sky {ι : Type} (Y : Space k) (s : ι → (unit Y).Sec) : Prop where
  charted : Charted Y
  normal : NormalP Y
  dim (y : Y.Pt) : dimCl y ≤ (Nat.card ι : ℕ∞)
  origin : {y | ∀ i, y ∈ (s i).zeroSet}.Subsingleton
  map {U : Space k} (h : Charted U) (c : ι → (unit U).Sec) :
    ∃ f : U ⟶ Y, ∀ i, (s i).pull f = c i
  arc (A : ValEnv k) [IsAlgClosed A.K] (c : ι → A.R) :
    ∃ y : Y A.R, ∀ i, (s i).eval y = c i

lemma Charted.sky [AmpleAPI] [ChartedAPI k] {X : Space k} (hx : Charted X)
    (ι : Type) [Finite ι] :
    ∃ (Y : Space k) (s : ι → (unit Y).Sec), Sky Y s := by
  obtain ⟨_, _, hh, -⟩ := hx.atlas
  obtain ⟨p, _, _, _, -⟩ := hh.domain
  let Z := AffSpace (pt k) ι
  have ha : IsAffine Z := (AffSpace.affine_π _ _).isAffine .pt
  have he : AffSpace.π (pt k) ι = toPt Z := Subsingleton.elim ..
  have hm : Smooth (toPt Z) := he ▸ AffSpace.smooth_π _ _
  have ht := hm.locallyFinitePresentation.locallyFiniteType
  have := ChartBuild.affine_qp ha ht
  let Y := Z.perfection p
  let g := perfection.proj p Z
  have hg := PerfectEquiv.proj p Z
  let s (i : ι) := (AffSpace.coord (pt k) i).pull g
  refine ⟨Y, s, (this.perfection p).charted, ((NormalP.pt k).smooth hm).perfection_scheme p,
    ?_, ?_, ?_, ?_⟩
  · have d := (fibersPureDim_toPt_iff (LocallyFiniteType.locallyFiniteExpansion ht) _).mp (he ▸ AffSpace.fibersPureDim_π _ _)
    intro y
    obtain ⟨z, hz, h⟩ := pt_exists_isMin_scheme (ptMap g y)
    exact (dimCl_le_of_inducing hg.isHomeomorph.isInducing y).trans
      ((dimCl_le h).trans_eq (d z hz))
  · let o : Z (CommAlgCat.of k k) := (default, 0)
    have e (y : Y.Pt) (h : ∀ i, y ∈ (s i).zeroSet) : ptMap g y = point o ⊥ := by
      induction y using Pt.inductionField with | point K y =>
        let l : CommAlgCat.of k k ⟶ CommAlgCat.of k K := CommAlgCat.ofHom (Algebra.ofId _ _)
        have eq : g.app y = Z.map l o := Prod.ext (Subsingleton.elim ..) (funext fun i =>
          ((s i).zeroSet_field y |>.mp (h i)).trans (map_zero l.hom).symm)
        rw [ptMap_point, eq, point_map, Subsingleton.elim (primeMap l ⊥) ⊥]
    exact fun y hy y' hy' => hg.isHomeomorph.injective ((e y hy).trans (e y' hy').symm)
  · intro U hu c
    let f := AffSpace.lift (toPt U) c
    have := hu.isPerfect p
    let a := inv (perfection.proj p U) ≫ f.perfection p
    have w : a ≫ g = f := by
      unfold a g; rw [Category.assoc, Hom.perfection_proj, IsIso.inv_hom_id_assoc]
    refine ⟨a, fun i => ?_⟩
    change (AffSpace.coord _ i).pull (a ≫ g) = _
    rw [w]; rfl
  · intro A hA c
    have := A.closed_perfect p
    obtain ⟨y, e⟩ := (hg A.R).2 (default, c)
    exact ⟨y, fun i => congrFun (congrArg Prod.snd e) i⟩

variable {X : Space k}

lemma QC.Sec.value_zero {R} (s : (unit X).Sec) (x : X R) (p) :
    point x p ∈ s.zeroSet ↔ s.eval x ∈ p.asIdeal := by
  let t : Parameter (GD.discrete X) := ⟨s.eval, fun f _ => s.naturality f rfl,
    fun e => congrArg s.eval (e.src.symm.trans e.tgt)⟩
  exact t.point_zeroSet x p

lemma Charted.arc_slice [AmpleAPI] [ChartDimAPI k] [TapLiftAPI k]
    (hx : Charted X) {ι : Type} [Finite ι] (c : ι → (unit X).Sec)
    {x y : X.Pt} (h : y ≤ x) (d : (Nat.card ι : ℕ∞) ≤ dimCl y)
    (z : ∀ w, (∀ i, w ∈ (c i).zeroSet) ↔ w = x)
    (A : ValEnv k) [IsAlgClosed A.K] (u : ι → A.R) (hu : ∀ i, ¬ IsUnit (u i)) :
    ∃ r : X A.R, A.center r = x ∧ ∀ i, (c i).eval r = u i := by
  obtain ⟨Y, s, sky⟩ := hx.sky ι
  obtain ⟨f, he⟩ := sky.map hx c
  let o := ptMap f x
  have e (w) : (∀ i, ptMap f w ∈ (s i).zeroSet) ↔ w = x := by
    have e' (i) : ptMap f w ∈ (s i).zeroSet ↔ w ∈ (c i).zeroSet := by
      rw [← he]
      exact (Set.ext_iff.mp ((s i).zeroSet_pull f) w).symm
    simp_rw [e', z]
  have origin : ∀ i, o ∈ (s i).zeroSet := (e x).mpr rfl
  have hc : IsClosed ({o} : Set Y.Pt) := by
    rw [show ({o} : Set Y.Pt) = ⋂ i, (s i).zeroSet by
      ext w; rw [Set.mem_singleton_iff, Set.mem_iInter]
      exact ⟨fun h => h.symm ▸ origin, fun h => sky.origin h origin⟩]
    exact isClosed_iInter (fun _ => Sec.isClosed_zeroSet _ (unit_isLine _).isBundle)
  have single (w) (we : ptMap f w = o) : w = x := (e w).mp (we.symm ▸ origin)
  have tap : QFTap f o := ⟨hx, x, rfl, ⟨_, isOpen_univ, trivial,
    (Set.finite_singleton x).subset fun w hw => single w hw.2⟩,
    y, h, fun w _ => (sky.dim w).trans d⟩
  obtain ⟨v, hv⟩ := sky.arc A u
  have vc : A.center v = o := sky.origin (fun i =>
    ((s i).value_zero v _).mpr (by rw [hv]; exact hu i)) origin
  obtain ⟨r, rfl⟩ := tap.lift sky.charted sky.normal hc A v vc.le
  exact ⟨r, single _ ((ptMap_point ..).trans vc), fun i => by rw [← he]; exact hv i⟩

end OAI.NumberTheory.Langlands.AG
