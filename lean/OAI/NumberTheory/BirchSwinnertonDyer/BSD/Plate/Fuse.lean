module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Zip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.CacheBetti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.PtKunneth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Snake

/-!
# Compatibility of compact-support duality

For field coefficients and a good Zip, show that PD via cache
has the desired scaling.

Use the graph closed embedding of the interior U into X × U.
The PD diagonal can be calculated via the Thom class of the graph,
through maps on diagrams only from the point of view of the transporter.
So the PD diagonal scales thanks to the compatibility of purity.

If U has dimension d, apply the coefficient automorphism to the
original pairing and multiply by the d-th power of the Zip multiplier.
This gives the pairing of the transported classes.
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Zip.Good.cachePD`
proves the formula for all pairs of classes simultaneously,
eventually along the parameter filter.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.DCube

open CategoryTheory Dia ProdCat Sing Set Function Filter

variable {C : Type*} [Category* C] [ProdCat C]
variable {I : Type} [LinearOrder I] [Finite I]
variable (P : DCube C I) (Y : C) (F : C ⥤ TopCat.{0})

/-- The external cup respects cochains concentrated in component ∅. -/
theorem eval_seed_right {T U V : Theory C} (p : T.Pair U V)
    (x : T.obj (P.X ∅)) (y : U.obj Y) :
    p.eval P.dia (.of Y) (P.seed T x) y =
      (P.dia.tensorOf Y).hom.eval V
        ((P.map (right Y)).seed V (p.outer (P.X ∅) Y x y)) := by
  refine eval_ext (fun ⟨s,_⟩ => ?_)
  rw [Theory.Pair.get_eval, Hom.get_eval, tensorOf_hom, Word.run_single]
  change p.outer (P.X s) Y
      ((T.obj _).par 0 (P.cell T s (P.seed T x))) y =
    V.pull (𝟙 _) ((P.map (right Y)).cell V s ((P.map (right Y)).seed V _))
  rw [Theory.pull_id, DG.par_zero]
  change Finset I at s
  by_cases h : s = ∅
  · subst s; rw [seed_empty, seed_empty]
  · rw [seed_ne _ _ _ h, seed_ne _ _ _ h]
    simp

/-- Cube times Y models a closed union off S, via the natural comparison map. -/
abbrev Fused (S : Set (F.obj (P.X ∅) × F.obj Y)) : Prop :=
  ((P.map (right Y)).map F).ClosedCube (cmp F (P.X ∅) Y ⁻¹' S)

namespace Fused

variable {P Y F} {S : Set (F.obj (P.X ∅) × F.obj Y)}
variable (h : P.Fused Y F S)

/-- Inclusion of supported cochains for a product in a tensor diagram. -/
@[instance_reducible]
def fuse (M : Type) [AddCommGroup M] :
    (CoIn S M).Hom (((P.dia.tensor (.of Y)).map F).eval (Sing M)) :=
  (((P.dia.tensorOf Y).hom.map F).eval (Sing M)).comp
    ((h.off.includeOpen M).comp
      (kPullIn (cmp F (P.X ∅) Y).hom.continuous subset_rfl M))

theorem fuse_linear (M A : Type) [AddCommGroup M] [CommRing A] [Module A M] :
    (h.fuse M).Linear A :=
  (((P.dia.tensorOf Y).hom.map F).eval_linear (Sing M) A).comp
    ((h.off.includeOpen_linear M A).comp (kPull_linear _ _ M A))

theorem fuse_qi (p : ProdCat.Preserves F) (M : Type) [AddCommGroup M] :
    (h.fuse M).QI := by
  apply DG.Hom.QI.comp
  · exact DG.Hom.qi_of_bijective _ (((P.dia.tensorOf Y).map F).eval_bijective (Sing M))
  apply (h.qi_includeOpen M).comp
  have := p (P.X ∅) Y
  let e := TopCat.homeoOfIso (asIso (cmp F (P.X ∅) Y))
  refine DG.Hom.qi_of_bijective _ (kPull_homeomorph e _ (tendsto_outside.mpr ?_) M)
  intro x hx
  change e (e.symm x) ∈ S at hx
  rwa [e.apply_symm_apply] at hx

theorem fuse_outer {A : Type} [CommRing A]
    (x : Co (F.obj (P.X ∅)) A) (y : Co (F.obj Y) A) (z : CoIn S A)
    (e : z.1 = outer _ _ A x y) :
    h.fuse A z = ((tCup A).pre F).eval P.dia (.of Y)
      ((P.map F).seed (Sing A) x) y := by
  refine Eq.trans ?_ (P.eval_seed_right Y ((tCup A).pre F) x y).symm
  have ez : (tCup A).outer (F.obj (P.X ∅)) (F.obj Y) x y = z.1 := e.symm
  rw [Theory.Pair.outer_pre, ez]
  rfl

theorem fuse_pull {Z W : C} {j : W ⟶ Z} (a : (P.map (right Y)).Aug j)
    {q : F.obj (P.X ∅) × F.obj Y → F.obj Z} (hq : Continuous q)
    (sq : ∀ x, q (cmp F (P.X ∅) Y x) = F.map a.main x)
    {T : Set (F.obj Z)} (dj : range (F.map j).hom ⊆ Tᶜ) (sub : q ⁻¹' T ⊆ S)
    {M : Type} [AddCommGroup M] (x : BettiIn T M) :
    (h.fuse M).H ((kPullIn hq sub M).H x) =
      (((P.dia.tensorOf Y).hom ≫ᵈ a.toPair).map F).B M
        ((kRelIn (F.map j).hom.continuous dj M).H x) := by
  refine DG.Hom.H_comm (g := h.fuse M)
    (t := (((P.dia.tensorOf Y).hom ≫ᵈ a.toPair).map F).eval (Sing M)) ?_ x
  intro y
  rw [Hom.map_post, Hom.eval_post]
  refine congrArg (((P.dia.tensorOf Y).hom.map F).eval (Sing M)) ?_
  refine Eq.trans ?_ (a.toPair_eval_seed ((Sing M).pre F) y.1).symm
  refine congrArg ((P.map (right Y)).seed ((Sing M).pre F)) ?_
  refine (pull_pull (cmp F (P.X ∅) Y).hom.continuous hq y.1).trans ?_
  exact DFunLike.congr_fun (pull_congr _ (F.map a.main).hom.continuous _ sq) _

end Fused
end BSD.Plate.DCube

namespace BSD.Plate.SNC

open CategoryTheory Dia ProdCat Sing QP Function Set
open AlgebraicGeometry BSD.Common
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (s : R →+* ℂ)

abbrev diagCube := K.D.ccube.map (right K.U)
abbrev graph : K.U ⟶ K.X ×ᶜ K.U := ProdCat.fork K.j (𝟙 _)

abbrev side (t : Finset K.D.I) : K.diagCube.X t ⟶ K.X ×ᶜ K.U :=
  (K.D.cellι t).prod (𝟙 K.U)

theorem side_disjoint {k : Type} [Field k] {r : R →+* k} {t} (ht : t.Nonempty)
    (y : (K.diagCube.X t).space.pt r) :
    (K.side t).hom.app r y ∉ range (K.graph.hom.app r) := by
  rintro ⟨z,e⟩
  exact (K.D.cell_bad ht y.1) ((K.good.range _).mp ⟨z,congrArg Prod.fst e⟩)

variable {V : QP R} {j : V ⟶ K.X ×ᶜ K.U} (c : Complement K.graph j)

theorem side_lands {t} (ht : t.Nonempty) {S : Type} [CommRing S] {r : R →+* S}
    (y : (K.diagCube.X t).space.pt r) :
    letI := c.closed
    K.graph.outsideOpen.contains ((K.side t).hom.app r y) := by
  have := c.closed
  intro k _ b
  rw [← (K.side t).hom.naturality]
  exact K.side_disjoint ht _

@[instance_reducible]
def diagAug : K.diagCube.Aug j :=
  letI := c.closed
  letI := c.realizes.mono'
  .ofMono (𝟙 (K.X ×ᶜ K.U)) (fun t ht =>
    c.realizes.lift (K.side t) (K.side_lands c ht))
    (fun t _ => c.realizes.lift_comp (K.side t) _)

abbrev strip : Set (K.X.pt s × K.U.pt s) :=
  Sing.strip (K.j.pt s) _

theorem side_range (t) (x : (K.X ×ᶜ K.U).pt s) :
    x ∈ range ((K.side t).pt s) ↔ x.1 ∈ range ((K.D.cellι t).pt s) := by
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨y.1,rfl⟩
  · rcases x with ⟨x,z⟩
    change x ∈ _ → _
    rintro ⟨y,rfl⟩
    exact ⟨(y,z),rfl⟩

theorem fused : K.D.ccube.Fused K.U (ptFunctor s) (K.strip s) where
  off x := by
    exact ((K.closedCube s).off x.1).trans
      (forall_congr' fun i => not_congr (K.side_range s {i} x).symm)
  metrizable := inferInstanceAs (TopologicalSpace.MetrizableSpace ((K.X ×ᶜ K.U).pt s))
  lc t := inferInstanceAs (StronglyLocallyContractibleSpace ((K.diagCube.X t).pt s))
  closed t := by
    have : IsClosedImmersion (K.side t).hom.scheme.left :=
      Hom.prop_prod _ _ @IsClosedImmersion inferInstance (by infer_instance)
    exact (K.side t).hom.isClosedEmbedding_app s
  inter t x := (K.side_range s t x).trans (((K.closedCube s).inter t x.1).trans
    (forall_congr' fun i => forall_congr' fun _ => (K.side_range s {i} x).symm))

variable {d : ℕ} (h : K.X.Dim d) (A : Type) [CommRing A]

include h

theorem graph_codim : ClosedCodim K.graph d :=
  QP.graph_codim h K.j

theorem scene_graph : (K.U.scene s).ClosedCodim
    ((K.X.scene s).prod (K.U.scene s)) (fun x => (K.j.pt s x, x)) d :=
  Scene.ClosedCodim.graph (K.j.hol_pt s) (fun _ => h.cdim _)

omit h

variable [LinearOrder K.D.I]

/-- Diagram map from cache ⊗ U into the pair of the graph complement. -/
def diagMap : K.cache.tensor (.of K.U) ⟶ᵈ .pair j :=
  (K.cache.tensorOf K.U).hom ≫ᵈ (K.diagAug c).toPair

/-- PD diagonal in Künneth model. -/
def pdDiagonal : ((K.cache.tensor (.of K.U)).pt s).B A :=
  ((K.diagMap c).pt s).B A ((K.graph_codim h).purity c s A (bOne _ A))

include h

/-- Fusing sends the topological strip diagonal to `pdDiagonal`. -/
theorem diagonal_eq :
    K.pdDiagonal s c h A = ((K.fused s).fuse A).H
      ((K.scene_graph s h).theta A) := by
  have v := QP.graph_scene_square h K.j s
  have g := K.graph_codim h
  have e : (kPullIn v.hol.continuous v.sub A).H ((g.scene s).thom A) =
      (K.scene_graph s h).thom A := v.pull_thom A
  rw [Scene.ClosedCodim.theta, ← e, kIncl_kPull_H]
  unfold pdDiagonal
  rw [ClosedCodim.purity_eq]
  exact ((K.fused s).fuse_pull (K.diagAug c) v.hol.continuous (fun _ => rfl)
    (c.range_pt s).subset (v.sub.trans (Scene.ClosedCodim.graph_strip _)) ((g.scene s).thom A)).symm

end BSD.Plate.SNC

namespace BSD.Plate.DG.Pair

open Function

/-- Transfer the snake identity across comparison quasi-isomorphisms. -/
theorem diagonal_transfer {R : Type} [CommRing R] {A A' B C C' : DG}
    [Module R A] [Module R B] [Module R C] [Module R A'] [Module R C']
    [A.Linear R] [B.Linear R] [C.Linear R] [A'.Linear R] [C'.Linear R]
    {p : A.Pair B C} {p' : A'.Pair B C'}
    (hp : p.Bilinear R) (hp' : p'.Kunneth R)
    (f : A.Hom A') (g : C.Hom C') (hf : f.Linear R) (fq : f.QI) (gq : g.QI)
    (q : A.H →ₗ[R] B.H →ₗ[R] R) (q' : A'.H →ₗ[R] B.H →ₗ[R] R)
    (t : C.H) (t' : C'.H)
    (cup : ∀ x y, g (p x y) = p' (f x) y)
    (val : ∀ x y, q' (f.H x) y = q x y)
    (e : t' = g.H t)
    (h : p.Kunneth R → IsDiagonal q hp.H.map t) :
    IsDiagonal q' hp'.bilinear.H.map t' := by
  have sq (x y) : g.H (p.H x y) = p'.H (f.H x) y := by
    induction x using H_induction; induction y using H_induction; simp [cup]
  obtain ⟨I,i,x,y,eq,s⟩ := h (hp'.congr' hf.H.map LinearMap.id g.H hp fq bijective_id gq sq)
  exact ⟨I,i,fun a => f.H (x a),y, by simp [e,← eq,sq], fun b => by simpa [val] using s b⟩

end BSD.Plate.DG.Pair

namespace BSD.Plate.SNC

open CategoryTheory Dia Sing QP
open BSD.Common
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (s : R →+* ℂ)
variable (A : Type) [Field A]

variable [LinearOrder K.D.I] {V : QP R} {j : V ⟶ K.X ×ᶜ K.U}
variable (c : Complement K.graph j) {d : ℕ} (h : K.X.Dim d)

abbrev pdK : (K.cache.pt s).B A →ₗ[A] K.U.B s A →ₗ[A]
    ((K.cache.tensor (.of K.U)).pt s).B A :=
  (K.cache.ptCup_bilinear (.of K.U) s A).map

theorem injective_pdK : Function.Injective (TensorProduct.lift (K.pdK s A)) :=
  (K.cache.ptCup_kunneth (.of K.U) s A).bijective_tensor.injective

theorem isDiagonal :
    IsDiagonal (K.pd s A) (K.pdK s A) (K.pdDiagonal s c h A) := by
  refine DG.Pair.diagonal_transfer (extCup_bilinear (K.open_pt s) (K.U.pt s) A)
    (K.cache.ptCup_kunneth (.of K.U) s A) (K.cacheCompact s A) ((K.fused s).fuse A)
    (K.cacheCompact_linear s A A) (K.toCache_bijective s A)
    ((K.fused s).fuse_qi (preserves_ptFunctor s) A)
    ((K.U.scene s).orientation.pd A) (K.pd s A) ((K.scene_graph s h).theta A)
    (K.pdDiagonal s c h A) ?_ (K.pd_toCache s) (K.diagonal_eq s c h A)
    ((K.scene_graph s h).theta_isDiagonal
      (fun y => (K.j.hom.localIso_app y).choose_spec.toLocalIso.bijective))
  intro x y
  exact (K.fused s).fuse_outer _ y _ (coe_extCup _ x y)

end BSD.Plate.SNC

namespace BSD.Plate.QP.Zip.Good

open CategoryTheory Dia Sing Filter
open BSD.Common
open scoped BSD.Common.Analytic

variable {k : Type} [CommRing k] {I : Type*}
variable {s t : k →+* ℂ} {A : Type} [Field A] {l : Filter I} {z : Zip s t A l}
variable {m : I → A} (g : z.Good m)
include g

theorem thom_via {X Y V : QP k} {i : Y ⟶ X} {j : V ⟶ X} {d : ℕ}
    (h : ClosedCodim i d) (c : Complement i j)
    {D : Dia (QP k)} (f : D ⟶ᵈ .pair j) :
    ∀ᶠ a in l, z.move D a ((f.pt s).B A (h.purity c s A (bOne _ _))) =
      m a ^ d • (f.pt t).B A (h.purity c t A (bOne _ _)) := by
  filter_upwards [z.natural f, g.purity h c, z.move_one Y] with a n p u
  rw [n]
  specialize p (bOne _ _)
  rw [u] at p
  exact (congrArg ((f.pt t).B A) p).trans (((f.pt t).B_linear A A).map_smul _ _)

variable (K : SNC k) [LinearOrder K.D.I] {d : ℕ} (h : K.X.Dim d)
include h

theorem cachePD' {V : QP k} {j : V ⟶ K.X ×ᶜ K.U} (c : Complement K.graph j) :
    ∀ᶠ a in l, ∀ x y,
      K.pd t A (z.move K.cache a x) (z.abs K.U a y) =
        m a ^ d * z.auto a (K.pd s A x y) := by
  filter_upwards [z.semi K.cache, z.semi (.of K.U), z.bij (.of K.U),
    z.cupping K.cache (.of K.U), g.thom_via (K.graph_codim h) c (K.diagMap c)] with a f b i u e
  exact (K.isDiagonal s A c h).scale (K.pd_perfect s h A)
    (K.isDiagonal t A c h) (K.injective_pdK t A)
    (z.move K.cache a) (z.abs K.U a)
    (z.move (K.cache.tensor (.of K.U)) a).toAddMonoidHom
    (z.auto a) (m a ^ d) f b i.injective u e

/-- Transport compatibility of PD for the compact-support cube. -/
public theorem cachePD :
    ∀ᶠ a in l, ∀ x y,
      K.pd t A (z.move K.cache a x) (z.abs K.U a y) =
        m a ^ d * z.auto a (K.pd s A x y) := by
  have := (K.graph_codim h).closed
  exact g.cachePD' K h K.graph.outside_spec

end BSD.Plate.QP.Zip.Good

end OAI.NumberTheory.BirchSwinnertonDyer
