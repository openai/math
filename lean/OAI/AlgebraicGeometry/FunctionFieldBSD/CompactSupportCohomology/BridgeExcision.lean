module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.BridgeZig
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Disk
public import OAI.NumberTheory.Transcendence.Deep.Et.NearbyExcision
public import OAI.NumberTheory.Transcendence.Geo.Topos.BaseChangeMore
public import OAI.NumberTheory.Transcendence.Geo.Cx.CartSum

/-!
# Excision at the edges

Right side of the comparison zigzag is a quasi-isomorphism.
By switching iterated fibers, this is the assertion that
`fib(X → V) → ∏ fib(XD → VE)` is a quasi-isomorphism. We factor it:

* analogous assertion with (trait, puncture) replaced by
  (strict localization, open preimage), by seed nearby excision on P;
* comparison from strict localization to complete trait and
  likewise on punctures (Elle's disk comparison, finite base change).

All maps are the indicated strict restrictions. In particular,
no naturality for semilinear actions needs to be proved for nearby
excision itself.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open Sel
namespace CompactBridge
open Coast Shore Cx

variable {k : Type} [Field k] {U V : Scheme.{0}} {C : Coast k U} {g : V ⟶ U}
variable (R : Type) [AddCommGroup R]


private lemma qiso_of_joint {A B : Bank} (f : A.Hom B)
    (h : ∀ i, Function.Bijective fun x v =>
      (fiber.map _ _ (f.res v).symm).H i x) :
    f.C.Qiso := by
  suffices IsCart f.U A.diff B.diff f.allL from this.flip.qiso
  refine ⟨f.square, ?_⟩
  apply (pi.fiberCmp_qiso f.L).cancel_left
  intro i
  rw [← ((pi.HEquiv (fun v => fiber (f.L v)) i).bijective.of_comp_iff' _)]
  refine Eq.mp (congrArg Function.Bijective ?_) (h i)
  funext x v
  exact DFunLike.congr_fun
    (Hom.comp_H (pi.π (fun v => fiber (f.L v)) v)
      ((pi.fiberCmp f.L).comp (fiber.map _ _ f.square.symm)) i) x

variable (M : C.Model g) [IsAlgClosed k]

private abbrev point (C : Coast k U) (v : Bool) : C.P.GeomPt :=
  .of (C.edge v)

private lemma cluster (C : Coast k U) : Et.ClosedCluster (point C) where
  inj := C.ends
  closed := C.closed
  witness := by
    let P : Et.SchPair := ⟨C.P, (Set.range C.j)ᶜ,
      C.j.isOpenEmbedding.isOpen_range.isClosed_compl⟩
    have hp : P.boundary.Finite :=
      (Set.finite_range _).subset C.cmp.le
    exact ⟨P.B, P.inc, inferInstance, P.tuft_of_finite_boundary C.π hp,
      C.cmp.symm.trans P.range_inc.symm⟩

private abbrev world : Et.LocalSituation C.P :=
  ⟨M.X, V, M.f, g ≫ C.j, M.i, M.pb.w⟩

private lemma outside [EtLocalBC.{0}] (r : M.X.GeomPt)
    (hr : M.f r.center ∉ Set.range fun v => (point C v).center) :
    Et.AcyclicAt R M.i r := by
  have hmem : (r.push M.f).center ∈ Set.range C.j :=
    of_not_not fun h => hr (C.cmp.le h)
  obtain ⟨l⟩ := ((r.push M.f).nonempty_lift_iff C.j).mpr hmem
  let t := (OverPoint.Lift.equiv r M.pb.flip).symm l
  rw [← t.push_up]
  have sq : IsPullback (𝟙 _) (𝟙 _) M.i M.i := by
    exact .mk' rfl (fun _ _ _ h _ => by simpa using h) fun _ a b h =>
      ⟨a, Category.comp_id _, (Category.comp_id _).trans ((cancel_mono _).mp h)⟩
  apply (Et.acyclicAt_etale R sq t.up).mp
  exact (Et.acyclicAt_loc R t.up
    (show IsPullback t.up.locMap (𝟙 _) _ _ from
      .of_vert_isIso ⟨by simp⟩)).mpr
    (Et.augMap_qiso R t.up.strict_loc)

variable [EtIntegralBC.{0}]

/-- Pull the strict-to-complete comparison through a finite morphism. -/
private lemma pull_box {X P D L : Scheme.{0}} (f : X ⟶ P) [IsFinite f]
    (a : D ⟶ P) (b : L ⟶ P) (d : D ⟶ L) (hd : d ≫ b = a)
    (hc : Compares.{1} d) :
    ∃ r : pullback f a ⟶ pullback f b,
      r ≫ pullback.fst _ _ = pullback.fst _ _ ∧
      r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ d ∧
      (Et.pull R r).Qiso := by
  let pb := IsPullback.of_hasPullback f b
  let r := pb.lift (pullback.fst f a) (pullback.snd _ _ ≫ d)
    (by rw [Category.assoc, hd, pullback.condition])
  have sq : IsPullback r (pullback.snd _ _) (pullback.snd _ _) d := by
    refine IsPullback.of_right ?_ (pb.lift_snd ..) pb
    rw [show r ≫ _ = _ from pb.lift_fst .., hd]
    exact IsPullback.of_hasPullback ..
  refine ⟨r, pb.lift_fst .., pb.lift_snd .., ?_⟩
  have bd := (Et.coeff_isGE R (pullback f b)).boundedBelow
  have cm := ((EtIntegralBC.bc sq bd).compare_iff bd).mpr (hc _ (bd.Rpush _))
  exact cm.arrow _ rfl (Et.coeffArrow_isPull R r)

/-- Restriction from the world (model) to the formal disk. -/
private abbrev pond (v : Bool) : Et.LocalSituation (D k) :=
  ⟨M.XD v, VE C g v, pullback.snd .., _, inc M v, inc_snd M v⟩

private abbrev pondMap (v : Bool) : (pond M v).Hom (world M) :=
  ⟨_,_,inc_fst M v⟩

variable [EtLocalBC.{1}] [IsFinite g]

/-- Factor the disk arrow through a strict-local tail; the two
component maps from tail to disk are quasi-isomorphisms. -/
private lemma factor (v : Bool) :
    ∃ (w : (world M).Tail (point C v)) (l : (pond M v).Hom w.T),
      l.a ≫ w.c.a = (pondMap M v).a ∧
      l.b ≫ w.c.b = (pondMap M v).b ∧
      (Et.pull R l.a).Qiso ∧
      (Et.pull R l.b).Qiso := by
  have := C.dim
  obtain ⟨Y,f,c,_,hc⟩ := C.chart v
  let x := point C v
  let q : (D k).GeomPt := .of (Shore.inc k)
  obtain ⟨T,t,h,e,d,pt,hd,he,eh,cd,ce⟩ :=
    Disk.relates_disk.{1} C.π C.j x (C.closed v) (C.out v)
      (C.disk v) q (Shore.inc_center _) rfl (C.tip v) (C.sq v) f c hc
  obtain ⟨a, a₁, a₂, qa⟩ := pull_box R M.f _ _ _ hd cd
  obtain ⟨b, b₁, b₂, qb⟩ := pull_box R g _ _ _ he ce
  let w := Et.LocalSituation.Tail.ofU (world M) x
    ((IsPullback.of_hasPullback g t).paste_vert pt)
  refine ⟨w, ⟨a, b, ?_⟩, a₁, b₁, qa, qb⟩
  apply w.cut.z.hom_ext
  · rw [Category.assoc, Category.assoc, w.c.w, ← Category.assoc b]
    change inc M v ≫ a ≫ pullback.fst _ _ = (b ≫ pullback.fst _ _) ≫ M.i
    rw [a₁, inc_fst, b₁]
  · rw [Category.assoc, Category.assoc, w.T.sq]
    change inc M v ≫ a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _ ≫ h
    rw [a₂, inc_snd_assoc, ← Category.assoc b, b₂, Category.assoc, eh]

variable [EtLocalBC.{0}] [EtIntegralBC.{1}]

lemma right_qiso : (right M R).C.Qiso := by
  apply qiso_of_joint
  have : IsAffineHom M.i :=
    MorphismProperty.of_isPullback M.pb.flip inferInstance
  choose w l ha hb qa qb using factor R M
  intro i
  have h := (world M).excision R (cluster C) (outside R M) w i
  have hl (v) : ((l v).restriction R).Qiso := fiber.qiso_map _ (qa v) (qb v)
  refine Eq.mp (congrArg Function.Bijective ?_)
    ((Function.Bijective.piMap (fun v => hl v i)).comp h)
  funext x v
  change _ = ((pondMap M v).restriction R).H i x
  have eqn : ((l v).restriction R).comp ((w v).c.restriction R)
      = (pondMap M v).restriction R := by
    unfold Et.LocalSituation.Hom.restriction
    rw [fiber.map_comp]
    congr 1
    · rw [← Et.pull_comp, ha]
    · rw [← Et.pull_comp, hb]
  rw [← eqn, Hom.comp_H]
  rfl

end CompactBridge
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
