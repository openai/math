module

public import OAI.NumberTheory.Langlands.AG.GD.Extraction
public import OAI.NumberTheory.Langlands.AG.TileClearing
import OAI.NumberTheory.Langlands.AG.Geom
import OAI.NumberTheory.Langlands.AG.Space.Lift

/-!
# Local finiteness of section actions for frame covers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set Function Filter _root_.CategoryTheory Space QC

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}

lemma Charted.has_ground_point [IsAlgClosed k] (hx : Charted X) (hne : Nonempty X.Pt) :
    Nonempty (X (baseAlg k)) := by
  obtain ⟨Y, a, ha, ho⟩ := hx.atlas
  obtain ⟨p, _, _, _, Z, _, ⟨i⟩⟩ := ha.domain
  obtain ⟨y, _⟩ := ho hne.some
  let z := ptMap (i.hom ≫ perfection.proj p Z) y
  let t := ptMap (ptIso k).hom (ptMap Z.toPt z)
  obtain ⟨q, _⟩ := (QP.finiteType Z).locallyFiniteType.exists_lift_geom
    (ptIso k).inv t (by unfold t; rw [← ptMap_comp, Iso.hom_inv_id, ptMap_id]; exact mem_range_self _)
  have : PerfectRing (baseAlg k) p := inferInstanceAs (PerfectRing k p)
  obtain ⟨u, _⟩ := (perfection.proj_bijective (X := Z) (A := baseAlg k) p).surjective
    (q.app (𝟙 (baseAlg k)))
  exact ⟨a.app (i.inv.app u)⟩

lemma Charted.ground_point_in [ChartedAPI k] [IsAlgClosed k] (hx : Charted X)
    {U : Set X.Pt} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ x : X (baseAlg k), point x ⊥ ∈ U := by
  obtain ⟨_, hy⟩ := hn
  obtain ⟨y, _⟩ := (range_ptMap_onSet _).symm.subset hy
  obtain ⟨x⟩ := (hx.openImm (openImm_onSet ho)).has_ground_point ⟨y⟩
  exact ⟨x.val, x.prop ⊥⟩

namespace OrbitAux

open scoped TensorProduct
open TopologicalSpace

variable {A B : CommAlgCat.{0} k} {T : Space k} {L : Line X}

private abbrev AB (A B : CommAlgCat.{0} k) := CommAlgCat.of k (A ⊗[k] B)

private def left : A ⟶ AB A B :=
  CommAlgCat.ofHom Algebra.TensorProduct.includeLeft

private def right : B ⟶ AB A B :=
  CommAlgCat.ofHom Algebra.TensorProduct.includeRight

private def substRight (f : B ⟶ baseAlg k) : AB A B ⟶ A :=
  CommAlgCat.ofHom (Algebra.TensorProduct.productMap (.id k A) (f ≫ fromBase A).hom)

private lemma left_subst (f : B ⟶ baseAlg k) : left ≫ substRight f = 𝟙 A := by
  ext a
  change Algebra.TensorProduct.productMap _ _ (a ⊗ₜ[k] 1) = a
  simp

private lemma right_subst (f : B ⟶ baseAlg k) :
    right ≫ substRight f = f ≫ fromBase A := by
  ext b
  change Algebra.TensorProduct.productMap _ _ (1 ⊗ₜ[k] b) = _
  rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]

private lemma small_span (z : AB A B) :
    ∃ S : Submodule k A, S.FG ∧ ∀ f, substRight f z ∈ S := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    refine ⟨_, Submodule.fg_span_singleton a, fun f => ?_⟩
    change Algebra.TensorProduct.productMap _ _ (a ⊗ₜ[k] b) ∈ _
    rw [Algebra.TensorProduct.productMap_apply_tmul, mul_comm]
    change (algebraMap k A (f b) * a) ∈ _
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  | add _ _ ih jh =>
    obtain ⟨S, hs, hm⟩ := ih
    obtain ⟨T, ht, hn⟩ := jh
    refine ⟨_, hs.sup ht, fun f => ?_⟩
    rw [map_add]
    exact Submodule.add_mem_sup (hm _) (hn _)

private def probe {x : X A} (e : L.Frame x) : L.sheaf.Sec →ₗ[k] A where
  toFun s := e.coeff (s.eval x)
  map_add' _ _ := e.coeffL.map_add ..
  map_smul' a s := by
    rw [Sec.eval_smul]
    exact (e.coeffL.map_smul _ _).trans (Algebra.smul_def a _).symm

variable {ι : Type} (s : ι → L.sheaf.Sec)
  (ht : IsAffine T)
  (u : ((pull (prod.fst (Y := T))).obj L.sheaf).Sec)
  (hs : ∀ i, ∃ t : T (baseAlg k), ∀ (A : CommAlgCat.{0} k) (x : X A),
    (s i).eval x = u.eval (x, T.map (fromBase A) t))

set_option backward.isDefEq.respectTransparency.types false in
include ht hs in
private lemma probe_fg {x : X A} (e : L.Frame x) :
    ((Submodule.span k (range s)).map (probe e)).FG := by
  obtain ⟨B, ⟨j⟩⟩ := ht
  let y : (X ×ₛ T) (AB A B) := (X.map left x, j.hom.app right)
  let E := e.map left (y := y.1) rfl
  obtain ⟨S, hf, hS⟩ := small_span (E.coeff (u.eval y))
  refine hf.of_le (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_))
  rintro _ ⟨i, rfl⟩
  change e.coeff ((s i).eval x) ∈ S
  obtain ⟨t, et⟩ := hs i
  let f : B ⟶ baseAlg k := j.inv.app t
  let a := substRight (A := A) f
  have hx : X.map a y.1 = x := by
    change X.map _ (X.map _ _) = _
    rw [← X.map_comp, left_subst, X.map_id]
  have hxy : (X ×ₛ T).map a y = (x, T.map (fromBase A) t) := by
    refine Prod.ext hx ?_
    change T.map a (j.hom.app right) = T.map _ _
    rw [← j.hom.naturality]
    change j.hom.app (right ≫ a) = _
    rw [right_subst]
    change j.hom.app ((Spec B).map _ f) = _
    have eq : j.hom.app f = t := congrArg (·.app t) j.inv_hom_id
    rw [j.hom.naturality, eq]
  have he : E.map a hx = e := by
    rw [show E = e.map left (y := y.1) rfl from rfl, Line.Frame.map_map]
    simp [a, left_subst, Line.Frame.map_id]
  have hu : L.sheaf.map a hx (u.eval y) = (s i).eval x :=
    (u.naturality a hxy).trans (et _ _).symm
  rw [← hu, ← he, Line.Frame.coeff_map]
  exact hS _

include ht hs in
lemma family_fg [ChartDimAPI k] (hx : Charted X) : (Submodule.span k (range s)).FG := by
  let W := Submodule.span k (range s)
  have := hx.t0
  have := hx.noetherian
  have := hx.quasiSober
  have := (genericPoints.finite (α := X.Pt)
    NoetherianSpace.finite_irreducibleComponents).to_subtype
  have aux (p : X.Pt) : ∃ A : CommAlgCat.{0} k, ∃ a : L.sheaf.Sec →ₗ[k] A,
      (W.map a).FG ∧ ∀ v, a v = 0 → p ∈ v.zeroSet := by
    induction p using Pt.inductionField with | point K x =>
      obtain ⟨e⟩ := Line.Frame.nonempty L x
      refine ⟨_, probe e, probe_fg s ht u hs e, fun v hv => v.mem_zeroSet ?_ _⟩
      exact e.coeff_injective (hv.trans (map_zero e.coeffL).symm)
  choose A a ha he using aux
  have (p : X.Pt) : Module.Finite k (W.map (a p)) := Module.Finite.iff_fg.mpr (ha p)
  let f : W →ₗ[k] ∀ p : genericPoints X.Pt, W.map (a p) :=
    LinearMap.pi fun _ => LinearMap.restrict _ (fun _ h => Submodule.mem_map_of_mem h)
  refine Module.Finite.iff_fg.mp (Module.Finite.of_injective f
    ((injective_iff_map_eq_zero f).mpr ?_))
  intro v hv
  refine Subtype.ext (v.val.zero_of_dense_zero L.isLine.isBundle hx.reduced
    ((dense_iff_closure_eq.mpr genericPoints.closure).mono ?_))
  intro p hp
  exact he p _ (congrArg Subtype.val (congrFun hv ⟨p,hp⟩))

end OrbitAux
end OAI.NumberTheory.Langlands.AG
