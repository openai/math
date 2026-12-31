module

public import OAI.NumberTheory.Langlands.AG.EG.EGroupCore
import OAI.NumberTheory.Langlands.AG.Zero

/-! # Euler is an isomorphism in the regular case

If every coherent module is pointwise resolvable, every good CD admits
a resolution by a weak-perfect complex. Hence the Euler map is surjective.
For injectivity we use the universal property of CD weights: construct an
additive invariant by taking WK class of the resolution. The latter is
well-defined and additive using the net criterion for triangles.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Mesh
variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {s : Set X.Pt}
namespace EG
open BComplex
variable [MeshAPI k]

theorem resolution (c : Coh G) {D : CD G.net} (d : CD.Good (Ok G s) D)
    (r : ∀ ⦃A⦄ (x : G.net.pt A), (D.obj x).Res) :
    ∃ P : WPerf X G.steps, P.Supp s ∧ CD.Resolution P.net D := by
  obtain ⟨E, p, _, i⟩ := CD.exists_resolution r
  have h := (i.good (c.wide s)).mpr d
  have cart : E.Cart := by
    apply MeshAPI.cart_cd c.can p
    intro _ _ _ x y a f
    exact MeshFlatAPI.cart_of_h f (p x) (p y) fun n => (h.2 n).wet a f
  obtain ⟨P, _, e⟩ := MeshAPI.cd_ext c.can p cart
  have t : CD.Resolution P.net E := ⟨P.perf_net, _, e.qi⟩
  exact ⟨P, supp_of_good c.can ((e.qi.good (c.wide s)).mpr h), t.trans i⟩

def Regular (G : GD X) (s : Set X.Pt) :=
  ∀ ⦃M⦄, Ok G s M → ∀ ⦃A⦄ (x : G.net.pt A), (single (M.obj x) 0).Res

omit [MeshAPI k] in
lemma Regular.single_res (r : Regular G s) {M} (m : Ok G s M) {A} (x : G.net.pt A) (i) :
    (single (M.obj x) i).Res := by
  have h j : (single (M.obj x) (j+1)).Res ↔ (single (M.obj x) j).Res :=
    res_shift.symm.trans (M.eqv_shift j x).qi.res
  induction i using Int.induction_on with
  | zero => exact r m x
  | succ _ ih => exact (h _).mpr ih
  | pred _ ih => exact (h _).mp (by rwa [sub_add_cancel])

lemma Regular.resolution (r : Regular G s) (c : Coh G) {D : CD G.net}
    (d : CD.Good (Ok G s) D) :
    ∃ P : WPerf X G.steps, P.Supp s ∧ CD.Resolution P.net D :=
  EG.resolution c d fun _ x => res_of_h fun i => r.single_res (d.2 i) x i

set_option backward.isDefEq.respectTransparency.types false in
private def nullMap (D E : CD G.net) : D ⟶ E where
  app _ := 0
  nat _ := rel_ext fun _ => by rw [comp_m,comp_m,zero_m,zero_m]; simp

lemma unique (n : G.CanNet) {P Q : WPerf X G.steps} (p : P.Supp s) (q : Q.Supp s)
    {D} (pd : CD.Resolution P.net D) (qd : CD.Resolution Q.net D) :
    WK.of P p = WK.of Q q := by
  obtain ⟨f,e⟩ := pd.eqv qd
  have t : WPerf.Triangle 0 P Q := MeshAPI.triangle n
    ⟨nullMap _ _, f, nullMap _ _, fun _ x => nil_triangle (e x)⟩
  rw [WK.of_triangle WPerf.supp_zero p q t, WK.of_zero, zero_add]

lemma Regular.weight (r : Regular G s) (c : Coh G) :
    ∃ w, CD.Additive (Ok G s) w ∧
      ∀ P : WPerf X G.steps, ∀ p : P.Supp s, w P.net = WK.of P p := by
  classical
  have (D : CD G.net) : ∃ P : WPerf X G.steps,
      P.Supp s ∧ (CD.Good (Ok G s) D → CD.Resolution P.net D) := by
    by_cases d : CD.Good (Ok G s) D
    · obtain ⟨P,p,t⟩ := r.resolution c d; exact ⟨P,p,fun _ => t⟩
    · exact ⟨0,WPerf.supp_zero, fun g => (d g).elim⟩
  choose L supp t using this
  refine ⟨fun D => WK.of (L D) (supp D), ⟨?_,?_,?_⟩, ?_⟩
  · intro D a
    refine (unique c.can _ WPerf.supp_zero (t D (a.good (c.wide s))) ?_).trans WK.of_zero
    refine ⟨WPerf.perf_net _, nullMap _ _, ?_⟩
    intro A x i
    have z : (nil A).IsZero := rel_ext fun _ => Subsingleton.elim ..
    exact ⟨fun u v _ => (z.acyclic i u).trans (z.acyclic i v).symm, fun v =>
      ⟨0,(a i x _).trans (a i x v).symm⟩⟩
  · exact fun d e f tri => WK.of_triangle _ _ _
      (MeshAPI.triangle c.can (tri.resolve (t _ d) (t _ e) (t _ f)))
  · exact fun d i => unique c.can _ _ ((t _ d).trans i) (t _ ((i.good (c.wide _)).mp d))
  · exact fun P p => unique c.can _ _ (t _ (c.good p)) (CD.resolution_self P.perf_net)

theorem Regular.bijective (r : Regular G s) (c : Coh G) :
    Function.Bijective (euler (s := s) c) := by
  constructor
  · obtain ⟨w,a,h⟩ := r.weight c
    refine Function.LeftInverse.injective (g := Groth.descent (c.wide s) a) ?_
    intro x
    induction x using WK.inductionOn with
    | of P p =>
      rw [euler_of, Groth.descent_euler _ a (c.good p), h P p]
    | _ => simp only [map_zero, map_add, map_smul, *]
  · intro y
    change y ∈ (euler c).range
    induction y using Groth.induction with
    | zero => exact Submodule.zero_mem _
    | add _ _ hi hj => exact Submodule.add_mem _ hi hj
    | smul _ _ hi => exact Submodule.smul_mem _ _ hi
    | cl M m =>
      obtain ⟨P,p,_,_,i⟩ := r.resolution c (CD.good_single (c.wide s) m 0)
      refine ⟨WK.of P p, ?_⟩
      rw [euler_of, Groth.euler_qi (c.wide s) (c.good p) i,
        Groth.euler_single replete m]

end EG
end OAI.NumberTheory.Langlands.AG

/-! # Cap action of equivariant WK on EG

Tensor with weak-perfect P preserves good complexes over the net,
by generation reducing to tensor-single. For the latter, check
coherence directly and support using contractibility of P off-support.
-/

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Mesh
variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {s : Set X.Pt}
namespace EG

lemma fp_tensor (R P Q : Type) [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q]
    [Module.FinitePresentation R P] [Module.FinitePresentation R Q] :
    Module.FinitePresentation R (TensorProduct R P Q) := by
  obtain ⟨n,f,h⟩ := Module.Finite.exists_fin' R Q
  have := Module.FinitePresentation.of_equiv (TensorProduct.piScalarRight R R P (Fin n)).symm
  refine Module.finitePresentation_of_surjective _ (LinearMap.lTensor_surjective P h) ?_
  have := Module.Finite.iff_fg.mpr (Module.FinitePresentation.fg_ker f h)
  rw [(lTensor_exact P f.exact_subtype_ker_map h).linearMap_ker_eq, ← Module.Finite.iff_fg]
  infer_instance

open BComplex

lemma wetSingle {L : Mesh k} {M : MD L} (w : M.Wet) (i) : (M.single i).Wet :=
  fun _ _ _ _ _ a f => isCart_of_isBC (w a f)

lemma wetTensor {L : Mesh k} {D E : CD L} (d : D.Wet) (e : E.Wet) :
    (D.tensor E).Wet :=
  fun _ _ _ _ _ a f => (d a f).tensor (e a f)

variable [MeshAPI k] {t u : Set X.Pt} {P : WPerf X G.steps} {M : MD G.net}

lemma off (n : G.CanNet) (p : P.Supp s) {A : CommAlgCat.{0} k} [IsLocalRing A]
    (x : G.net.pt A) (hx : point x.val (IsLocalRing.closedPoint A) ∉ s) :
    (P.net.obj x).IsZero := by
  apply null (P.perf_net x).projective
  intro i v
  exact ((MeshAPI.support n P s).mp p i x hx).elim v _

lemma Coh.tensor (c : Coh G) (p : P.Supp s) (m : Ok G t M) (h : s ∩ t ⊆ u) (j) :
    CD.Good (Ok G u) (P.net.tensor (M.single j)) := by
  refine c.good_of (wetTensor (fun _ _ _ _ _ a _ => P.cart_net a) (wetSingle m.wet _)) ?_ ?_
  · intro A x
    have := m.fp x
    have := perfFP P x
    exact fp_tensor A (P.net.obj x).M (M.obj x)
  intro i A _ x hx
  suffices z : ((P.net.obj x).tensor (single (M.obj x) j)).IsZero from
    ⟨fun v w => (z.acyclic i v).trans (z.acyclic i w).symm⟩
  apply IsZero.tensor
  by_cases g : point x.val (IsLocalRing.closedPoint A) ∈ s
  · have z := m.supp x (fun e => hx (h ⟨g,e⟩))
    exact Or.inr (rel_ext fun _ => z.elim _ _)
  · exact Or.inl (off c.can p x g)

lemma Coh.acts (c : Coh G) (p : P.Supp s) (h : s ∩ t ⊆ u) :
    CD.Acts (Ok G t) (Ok G u) P.net := by
  refine CD.acts (c.wide u) P.perf_net ?_
  intro M m i
  obtain ⟨_,e⟩ := CD.tensor_comm P.net (M.single i)
  exact (e.good (c.wide u)).mp (c.tensor p m h i)

def cap (c : Coh G) (h : s ∩ t ⊆ u) : WK s G.steps →ₗ[ℚ] EG G t →ₗ[ℚ] EG G u :=
  WK.lift (fun P p => Groth.cap (c.wide t) (c.wide u) P.perf_net (c.acts p h))
    (fun _ _ _ _ _ _ tr => Groth.cap_triangle _ _ _ _ _ _ _ _ (triangle tr))

variable (c : Coh G)

lemma cap_of (h : s ∩ t ⊆ u) (p : P.Supp s) :
    cap c h (WK.of P p) = Groth.cap (c.wide _) (c.wide _) P.perf_net (c.acts p h) := WK.lift_of ..

lemma cap_of_cl (h : s ∩ t ⊆ u) (p : P.Supp s) (m : Ok G t M) :
    cap c h (WK.of P p) (Groth.cl _ M) = Groth.euler _ (P.net.tensor (M.single 0)) := by
  rw [cap_of, Groth.cap_cl_left _ _ _ _ m]

private lemma at_eq (h : s ∩ t ⊆ u) (p : P.Supp s) (D : CD G.net) (e : P.net = D) :
    cap c h (WK.of P p) = Groth.cap (P := D) (c.wide _) (c.wide _)
      (e ▸ P.perf_net) (e ▸ c.acts p h) := by
  subst D
  exact cap_of ..

lemma cap_unit (z : EG G s) :
    cap (s := Set.univ) c Set.inter_subset_right 1 z = z := by
  have p := (WPerf.unit X G.steps).supp_univ
  rw [WK.one_eq, at_eq c _ p (CD.unit _) rfl, Groth.cap_unit, LinearMap.id_apply]

lemma cap_assoc {r v w : Set X.Pt} (a : s ∩ t ⊆ r) (b : r ∩ u ⊆ v)
    (d : t ∩ u ⊆ w) (e : s ∩ w ⊆ v)
    (x : WK s G.steps) (y : WK t G.steps) :
    cap c b (WK.mul a x y) = (cap c e x).comp (cap c d y) := by
  induction x using WK.inductionOn with
  | of P p =>
    induction y using WK.inductionOn with
    | of Q q =>
      rw [WK.mul_of, at_eq c _ (p.tensor q a) (P.net.tensor Q.net) rfl, cap_of, cap_of]
      exact Groth.cap_tensor ..
    | _ => apply LinearMap.ext; intro; simp [*]
  | _ => apply LinearMap.ext; intro; simp [*]

lemma pull_cap {H : GD Y} (d : Coh H) {f : Y ⟶ X} (a : H.Map G f) (hf : Flat f)
    {s' t' u' : Set Y.Pt} (hs : ptMap f ⁻¹' s ⊆ s') (ht : ptMap f ⁻¹' t ⊆ t')
    (hu : ptMap f ⁻¹' u ⊆ u') (h : s ∩ t ⊆ u) (h' : s' ∩ t' ⊆ u')
    (x : WK s G.steps) (z : EG G t) :
    pull a hf hu (cap c h x z) = cap d h' (WK.pullG a hs x) (pull a hf ht z) := by
  induction x using WK.inductionOn with
  | of P p =>
    rw [WK.pullG_of,cap_of, at_eq d _ (p.pullF a.steps hs) (P.net.pull (netMap a hf)) rfl]
    exact Groth.pull_cap ..
  | _ => simp [*]

lemma cap_right (x : WK s G.steps) (m : Ok G Set.univ M) (e : M.single 0 = CD.unit _) :
    cap (t := Set.univ) c Set.inter_subset_left x (Groth.cl _ M) = euler c x := by
  induction x using WK.inductionOn with
  | of P p =>
    obtain ⟨_,q⟩ := CD.tensor_lun P.net
    rw [euler_of, cap_of, Groth.cap_cl _ _ _ _ m, e,
      ← Groth.euler_qi (c.wide s) (c.good p) q]
  | _ => simp [*]

end EG
end OAI.NumberTheory.Langlands.AG
