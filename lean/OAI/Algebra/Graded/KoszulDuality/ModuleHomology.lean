import OAI.Algebra.Graded.KoszulDuality.BarComparison
import OAI.Algebra.Graded.KoszulDuality.PathPresentation
import OAI.CategoryTheory.DG.Height
import OAI.CategoryTheory.DGCat.HomotopyProjectiveModules

/-!
The morphism complex between based right modules is computed on generators. Truncation and the
simple resolutions provide homogeneous bases for its homology.
-/

namespace OAI.Algebra.Graded.KoszulDuality

noncomputable section

/-! Matrix calculus for strict right-module maps. -/

open Function BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DGCat
  OAI.CategoryTheory.DGCat.RightModuleHom

variable {I : Type} {C : PositiveCategory I} {X Y Z : KoszulDuality.RightModule C} {i j : I}

namespace RightModule

def homComplex (X Y : KoszulDuality.RightModule C) := space X.modR Y.modR

def evalP (X Y : KoszulDuality.RightModule C) (i : I) :
    Pairing (homComplex X Y) (X.G i).chain (Y.G i).chain :=
  evalAt (A := C.dg.toCategory) ..

-- Evaluates on a basis vector.
def eval (i : I) (x : X.G i) : homComplex X Y →ₗ[ℂ] Coefficients (Y.G i) :=
  (X.evalP Y i).e.flip ⌜x⌝

lemma eval_eval (f : homComplex X Y) (v : Coefficients (X.G i)) :
    (X.evalP Y i).e f v = ⨍ₘ x ← v, eval i x f := by
  nth_rw 1 [←extend_id v]; exact map_extend _ _ _

lemma eval_ext {f g : homComplex X Y} (h : ∀ i x, eval i x f = eval i x g) : f = g := by
  apply evalAt_ext (A := C.dg.toCategory)
  intro i v
  change (X.evalP Y i).e f v = (X.evalP Y i).e g v
  set_option backward.isDefEq.respectTransparency false in simp only [eval_eval, h]

lemma eval_degree {w} {f : homComplex X Y} (h : f ∈ (homComplex X Y).G w) (x : X.G i) :
    (Y.G i).IsHomogeneous ((X.G i).degree x + w) (eval i x f) :=
  add_comm _ w ▸ BasedComplex.mem_grade.mp ((X.evalP Y i).deg h (BasedComplex.mem_grade.mpr
        (.basisVec rfl)))

set_option backward.isDefEq.respectTransparency false in
lemma eval_act (f : homComplex X Y) (x : X.G i) (a : C.A i j) :
    (⨍ₘ y ← X.act x a, eval j y f) =
    ⨍ₘ z ← eval i x f, Y.act z a := by
  have p : (X.evalP Y j).e f (extend₂ X.act ⌜x⌝ ⌜a⌝) =
      extend₂ Y.act ((X.evalP Y i).e f ⌜x⌝) ⌜a⌝ := by
    change space X.modR Y.modR at f
    change (evalAt (A := C.dg.toCategory) _ _ j).e f _ =
      (Y.modR.act j i).e ((evalAt (A := C.dg.toCategory) _ _ i).e f ⌜x⌝) ⌜a⌝
    induction f using RightModuleHom.induction with
    | zero => simp
    | add => simp only [map_add,LinearMap.add_apply, *]
    | letter _ v =>
      erw [evalAt_inclusion, evalAt_inclusion]
      exact v.naturality ..
  erw [extend₂_apply, extend_basisVec, extend_basisVec, eval_eval, extend₂_apply] at p
  simp only [extend_basisVec] at p
  exact p

lemma eval_d (f : homComplex X Y) (x : X.G i) :
    eval i x ((X.homComplex Y).d f) = extend (eval i x f) (Y.G i).d -
      (⨍ₘ y ← (X.G i).d x, eval i y ((X.homComplex Y).parity f)) := by
  rw [eq_sub_iff_add_eq, ←eval_eval]
  rw [←show (X.G i).chain.d ⌜x⌝ = (X.G i).d x from extend_basisVec (X.G i).d x]
  exact ((X.evalP Y i).deriv f ⌜x⌝).symm

lemma exists_homogeneous_map {w} (m : ∀ i, X.G i → Coefficients (Y.G i))
    (wt : ∀ i x, (Y.G i).IsHomogeneous ((X.G i).degree x + w) (m i x))
    (act : ∀ i j x (a : C.A i j), extend (X.act x a) (m j) = (⨍ₘ y ← m i x, Y.act y a)) :
    ∃ f : X.homComplex Y, f ∈ (X.homComplex Y).G w ∧ ∀ i x, eval i x f = m i x := by
  let v : RightModuleHom.GradedMap X.modR Y.modR w :=
    ⟨fun i => ⟨extendL (m i), fun _ _ h => by
      rw [add_comm]
      exact BasedComplex.mem_grade.mpr (.extend fun x k => BasedComplex.mem_grade.mp h x k ▸ wt i x)⟩,
      fun j i b c => by
        change extend (extend₂ X.act b c) (m j) = extend₂ Y.act (extend b (m i)) c
        set_option backward.isDefEq.respectTransparency false in simp only [extend₂_apply, extend_extend, act]
        simp_rw [swap c (m i _)]⟩
  exact ⟨RightModuleHom.inclusion w v, inclusion_degree _, fun i x =>
    (evalAt_inclusion (A := C.dg.toCategory) v i ⌜x⌝).trans (extend_basisVec ..)⟩

def compose (X Y Z : KoszulDuality.RightModule C) :
    Pairing (homComplex Y Z) (homComplex X Y) (homComplex X Z) :=
  RightModuleHom.comp _ _ _

lemma eval_compose (f : Y.homComplex Z) (g : X.homComplex Y) (x : X.G i) :
    eval i x ((RightModule.compose X Y Z).e f g) = ⨍ₘ y ← eval i x g, eval i y f :=
  (evalAt_comp (A := C.dg.toCategory) i f g ⌜x⌝).trans (eval_eval _ _)

def identity (X : KoszulDuality.RightModule C) : X.homComplex X := RightModuleHom.unit _

lemma identity_cycle : (X.homComplex X).d X.identity = 0 := ofNatTrans_closed _

lemma eval_identity (x : X.G i) : eval i x X.identity = ⌜x⌝ :=
  eval_unit (R := X.modR) _ _

def postcompose (u : Y.Map Z) (X : KoszulDuality.RightModule C) :
    Hom (X.homComplex Y) (X.homComplex Z) :=
  postcomp (A := C.dg.toCategory) _ (u.dgModule.underlying.asRight ())

def HProjective (X : KoszulDuality.RightModule C) :=
  RightModuleHom.HProjective (A := C.dg.toCategory) X.modR

lemma hProjective_quasi (b : X.HProjective) (u : Y.Map Z) (q : ∀ i, (u.g i).Quasi) :
    Bijective (Morita.CohomologyMap.ofMap (postcompose u X)) :=
  mapH_bijective _ (quasi_postcomp_of_hProjective (A := C.dg.toCategory)
      (u.dgModule.underlying.asRight ()) b
    (Y.dgModule.unital.a ()) (Z.dgModule.unital.a ()) (u.quasi q ()))

lemma eval_over (u : Y.Map Z) (f : X.homComplex Y) (x : X.G i) :
    eval i x (postcompose u X f) = extend (eval i x f) (u.g i).m :=
  evalAt_postcomp (A := C.dg.toCategory) (u.dgModule.underlying.asRight ()) f _ _

lemma compose_over (u : Y.Map Z) {W : KoszulDuality.RightModule C}
    (f : Morita.Cohomology (W.homComplex Y)) (g : Morita.Cohomology (X.homComplex W)) :
    Morita.CohomologyMap.ofMap (postcompose u X) ((RightModule.compose X W Y).H.e f g) =
    (RightModule.compose X W Z).H.e ((Morita.CohomologyMap.ofMap (postcompose u W)) f) g := by
  obtain ⟨_, _, rfl⟩ := (W.homComplex Y).surj f
  obtain ⟨_, _, rfl⟩ := (X.homComplex W).surj g
  exact Cochain.cl_congr _ RightModuleHom.assoc

end RightModule

end

end OAI.Algebra.Graded.KoszulDuality

namespace OAI.Algebra.Graded.KoszulDuality

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open BigradedComplex OAI.CategoryTheory.BigradedDG Function

def homologicalDegree : OAI.CategoryTheory.DG.Height := ⟨Prod.fst, fun _ _ => rfl, rfl⟩

abbrev truncComplex (V : Cochain) := homologicalDegree.cut 0 V

variable {X Y Z : BasedComplex} {U V W : Cochain}

def HomologyInDegreeZero (V : Cochain) :=
  ∀ g (x : Morita.Cohomology V), Morita.Homogeneous g x → g.1 ≠ 0 → x = 0

theorem truncComplex_ind (p : (truncComplex V).c → Prop)
    (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y))
    (neg : ∀ g x, x ∈ (truncComplex V).c.G g → g.1 < 0 → p x)
    (top : ∀ g x, x ∈ (truncComplex V).c.G g → g.1 = 0 → (truncComplex V).c.d x = 0 → p x)
    (x) : p x := by
  induction x using (truncComplex V).c.cx.toGrading.induction with
  | A => exact add _ _ ‹_› ‹_›
  | H g x hx =>
    rcases lt_trichotomy g.1 0 with l|l|l
    · exact neg _ _ hx l
    · exact top _ _ hx l (homologicalDegree.cut_high ((truncComplex V).c.cx.d_mem hx)
        (by change 0 < g.1 + 1; omega))
    · exact (homologicalDegree.cut_high hx l).symm ▸ zero

theorem HomologyInDegreeZero.bij (l : HomologyInDegreeZero V) :
    Bijective (Morita.CohomologyMap.ofMap (truncComplex V).inc) :=
  homologicalDegree.class_bij fun g p x hx => l g x hx p.ne'

theorem IsDegreeZero.empty (h : IsDegreeZero X) {g : KoszulDuality.Degree} {a : Coefficients X}
    (ha : X.IsHomogeneous g a)
    (p : g.1 ≠ 0) : a = 0 :=
  SupportedOn.empty fun x hx => p (ha _ hx ▸ h x)

def extendProjection (V : Cochain) : V →ₗ[ℂ] Morita.Cohomology V :=
  Classical.choose (LinearMap.exists_extend V.onto)

def homologyProjection (V : Cochain) : V →ₗ[ℂ] Morita.Cohomology V :=
  V.cx.sumMaps fun g => (V.coh.cx.proj g).comp (extendProjection V)

theorem homologyProjection_gr {g} {x : V} (hx : x ∈ V.G g) :
    Morita.Homogeneous g (homologyProjection V x) := by
  rw [homologyProjection, V.cx.sumMaps_apply hx]
  exact V.coh.cx.mem_component.mpr (V.coh.cx.proj_idempotent ..)

theorem homologyProjection_of_cycle {x : V} (c : V.d x = 0) :
    homologyProjection V x = V.cl x c := by
  suffices ∀ z : V.cycles, homologyProjection V z = V.onto z from this ⟨x, c⟩
  intro z
  induction z using V.cycleComplex.induction with
  | A => simp_all
  | H g z hz =>
    have hv : (z : V) ∈ V.G g :=
      V.cx.mem_component.mpr (congrArg Subtype.val (V.cycleComplex.mem_component.mp hz))
    rw [homologyProjection, V.cx.sumMaps_apply hv, LinearMap.comp_apply]
    have e : extendProjection V z = V.onto z := DFunLike.congr_fun
      (Classical.choose_spec (LinearMap.exists_extend V.onto)) z
    rw [e]
    exact V.coh.cx.mem_component.mp (V.cl_G z.property hv)

theorem homologyProjection_d (x : V) : homologyProjection V (V.d x) = 0 := by
  rw [homologyProjection_of_cycle (V.dd x)]
  exact (V.cl_eq0 _).mpr ⟨_, rfl⟩

theorem homologyProjection_pair (p : Pairing U V W) (u : HomologyInDegreeZero U)
    (v : HomologyInDegreeZero V) (w : HomologyInDegreeZero W)
    (x : (truncComplex U).c) (y : (truncComplex V).c) :
    homologyProjection W (p.e ((truncComplex U).inc x) ((truncComplex V).inc y)) =
      p.H.e (homologyProjection U ((truncComplex U).inc x)) (homologyProjection V
          ((truncComplex V).inc y)) := by
  have aux : ∀ g x, x ∈ (truncComplex U).c.G g → g.1 ≤ 0 →
      (g.1 = 0 → (truncComplex U).c.d x = 0) →
      homologyProjection W (p.e ((truncComplex U).inc x) ((truncComplex V).inc y)) =
      p.H.e (homologyProjection U ((truncComplex U).inc x)) (homologyProjection V ((truncComplex V).inc y)) := by
    intro g x hx hg cx
    induction y using truncComplex_ind with
    | zero => simp
    | add => simp [*]
    | neg k y hy hk =>
      erw [v _ _ (homologyProjection_gr ((truncComplex V).inc.preservesDegree hy)) hk.ne, map_zero]
      exact w _ _ (homologyProjection_gr (p.deg ((truncComplex U).inc.preservesDegree hx)
            ((truncComplex V).inc.preservesDegree hy)))
        (by dsimp; omega)
    | top k y hy hk cy =>
      rcases hg.eq_or_lt with e|l
      · rw [homologyProjection_of_cycle (map_closed (truncComplex U).inc (cx e)),
            homologyProjection_of_cycle (map_closed (truncComplex V).inc cy),
          Pairing.H_cl]
        exact homologyProjection_of_cycle _
      · erw [u _ _ (homologyProjection_gr ((truncComplex U).inc.preservesDegree hx)) l.ne, map_zero,
            LinearMap.zero_apply]
        exact w _ _ (homologyProjection_gr (p.deg ((truncComplex U).inc.preservesDegree hx)
              ((truncComplex V).inc.preservesDegree hy)))
          (by dsimp; omega)
  induction x using truncComplex_ind with
  | zero => simp
  | add => simp [*]
  | neg _ _ h l => exact aux _ _ h l.le (fun e => (l.ne e).elim)
  | top _ _ h e c => exact aux _ _ h e.le (fun _ => c)

namespace HomologyBasis
variable (r : HomologyBasis X V) (h : IsDegreeZero X)

theorem gr_inv {g} {x : Morita.Cohomology V} (hx : Morita.Homogeneous g x) :
    X.IsHomogeneous g (r.inv x) :=
  (r.gr _ g).mp (by simpa)

include h r in
theorem homologyInDegreeZero : HomologyInDegreeZero V := by
  intro g x hx p
  obtain ⟨a, rfl⟩ := r.bij.surjective x
  rw [h.empty ((r.gr _ _).mp hx) p, map_zero]

def decode : Hom V X.chain where
  map := r.inv.comp (homologyProjection V)
  preservesDegree := fun _ _ hx => BasedComplex.mem_grade.mpr (r.gr_inv (homologyProjection_gr hx))
  comm := fun x => by
    change r.inv (homologyProjection V (V.d x)) = extend _ X.d
    erw [homologyProjection_d, map_zero, h.closed]

def projection : Hom (truncComplex V).c X.chain := (r.decode h).comp (truncComplex V).inc

theorem projection_eq (x : Morita.Cohomology (truncComplex V).c) :
    Morita.CohomologyMap.ofMap (r.projection h) x = h.write
      (r.inv (Morita.CohomologyMap.ofMap (truncComplex V).inc x)) := by
  obtain ⟨x, c, rfl⟩ := (truncComplex V).c.surj x
  exact Cochain.cl_congr _ (congrArg r.inv (homologyProjection_of_cycle (map_closed _ c)))

theorem projection_bij : Bijective (Morita.CohomologyMap.ofMap (r.projection h)) := by
  rw [funext (r.projection_eq h)]
  exact h.bij.comp ((LinearEquiv.ofBijective _ r.bij).symm.bijective.comp
      (r.homologyInDegreeZero h).bij)

end HomologyBasis

theorem projection_pair
    (r : HomologyBasis X U) (s : HomologyBasis Y V) (t : HomologyBasis Z W)
    (hx : IsDegreeZero X) (hy : IsDegreeZero Y) (hz : IsDegreeZero Z)
    (p : Pairing U V W)
    (q : Coefficients X → Coefficients Y → Coefficients Z)
    (e : ∀ a b, t.coordinates (q a b) = p.H.e (r.coordinates a) (s.coordinates b))
    (x : (truncComplex U).c) (y : (truncComplex V).c) :
    t.decode hz (p.e ((truncComplex U).inc x) ((truncComplex V).inc y)) =
      q (r.projection hx x) (s.projection hy y) := by
  change t.inv (homologyProjection W _) =
    q (r.inv (homologyProjection U ((truncComplex U).inc x))) (s.inv (homologyProjection V ((truncComplex V).inc y)))
  apply t.bij.injective
  rw [homologyProjection_pair p (r.homologyInDegreeZero hx) (s.homologyInDegreeZero hy)
      (t.homologyInDegreeZero hz), e,
    HomologyBasis.coordinates_inv, HomologyBasis.coordinates_inv, HomologyBasis.coordinates_inv]

variable {I : Type} {A : Morita.IndexedCategory I} {C : PositiveCategory I}

abbrev TruncCategory (A : Morita.IndexedCategory I) := homologicalDegree.truncateCategory A

abbrev truncIncl (A : Morita.IndexedCategory I) : Morita.DGFunctor (TruncCategory A) A :=
  homologicalDegree.incl A

namespace HomologyModel
variable (g : HomologyModel C A)

def toGraded : Morita.DGFunctor (TruncCategory A) C.dg where
  obj := id
  map i j := (g.r j i).projection (C.isDegreeZero j i)
  map_comp x y := projection_pair (g.r ..) (g.r ..) (g.r ..)
    (C.isDegreeZero _ _) (C.isDegreeZero _ _) (C.isDegreeZero _ _) (A.compPair ..) (fun a b => extend₂ C.comp a b) g.mul x y
  map_unit i := by
    change (g.r i i).inv (homologyProjection _ (A.id i)) = ⌜C.one i⌝
    apply (g.r i i).bij.injective
    rw [HomologyBasis.coordinates_inv, homologyProjection_of_cycle (A.id_closed i), g.one]
    rfl

theorem toGraded_bij (i j) : Bijective (Morita.CohomologyMap.ofMap (g.toGraded.map i j)) :=
  (g.r j i).projection_bij _

include g in
theorem truncIncl_bij (i j) : Bijective (Morita.CohomologyMap.ofMap ((truncIncl A).map i j)) :=
  ((g.r j i).homologyInDegreeZero (C.isDegreeZero _ _)).bij

end HomologyModel

structure RightBasis (g : HomologyModel C A) (M : KoszulDuality.RightModule C)
    (P : Morita.RightModule A) where
  r (i : I) : HomologyBasis (M.G i) (P.c () i)
  act {i j} (x : Coefficients (M.G i)) (a : Coefficients (C.A i j)) :
    (r j).coordinates (extend₂ M.act x a) = (r i).coordinates x ◁ (g.r i j).coordinates a
  isDegreeZero (i : I) : IsDegreeZero (M.G i)

structure LeftBasis (g : HomologyModel C A) (N : KoszulDuality.LeftModule C)
    (Q : Morita.LeftModule A) where
  r (i : I) : HomologyBasis (N.G i) (Q.c i ())
  act {i j} (a : Coefficients (C.A i j)) (x : Coefficients (N.G j)) :
    (r i).coordinates (extend₂ N.act a x) = (g.r i j).coordinates a ▷ (r j).coordinates x
  isDegreeZero (i : I) : IsDegreeZero (N.G i)

abbrev barDiagram (P : Morita.RightModule A) (Q : Morita.LeftModule A) : BarData :=
  ⟨A.semicategory, P.underlying.right (), Q.underlying.left ()⟩

abbrev truncCategoryBarDiagram (P : Morita.RightModule A) (Q : Morita.LeftModule A) : BarData :=
  ⟨(TruncCategory A).semicategory, (homologicalDegree.truncateBimodule 0
        P).bimodule.underlying.right (), (homologicalDegree.truncateBimodule 0
        Q).bimodule.underlying.left ()⟩

def truncInclBarDiagram (P : Morita.RightModule A) (Q : Morita.LeftModule A) :
    CategoryTheory.BigradedDG.BarMap (truncCategoryBarDiagram P Q) (barDiagram P Q) where
  obj := id
  homComplex := (truncIncl A).map
  rhs i := (truncComplex (P.c () i)).inc
  lhs i := (truncComplex (Q.c i ())).inc
  comp _ _ := rfl
  right_natural _ _ := rfl
  left_natural _ _ := rfl

variable {g : HomologyModel C A} {M : KoszulDuality.RightModule C} {N : KoszulDuality.LeftModule C}
  {P : Morita.RightModule A} {Q : Morita.LeftModule A}
    (s : RightBasis g M P) (t : LeftBasis g N Q)

def toGradedBarDiagram :
    CategoryTheory.BigradedDG.BarMap (truncCategoryBarDiagram P Q)
      (barDiagram M.dgModule N.dgModule) where
  obj := id
  homComplex := g.toGraded.map
  rhs i := (s.r i).projection (s.isDegreeZero i)
  lhs i := (t.r i).projection (t.isDegreeZero i)
  comp := g.toGraded.map_comp
  right_natural x a := projection_pair (s.r _) (g.r ..) (s.r _)
    (s.isDegreeZero _) (C.isDegreeZero _ _) (s.isDegreeZero _) (P.pairRight ..)
    (fun x a => extend₂ M.act x a) s.act x a
  left_natural a x := projection_pair (g.r ..) (t.r _) (t.r _)
    (C.isDegreeZero _ _) (t.isDegreeZero _) (t.isDegreeZero _) (Q.pairLeft ..)
    (fun a x => extend₂ N.act a x) t.act a x

theorem barTensor_congr {L R : BarData} (f : CategoryTheory.BigradedDG.BarMap L R)
    (obj : Bijective f.obj)
    (cyl : ∀ i j, Bijective (Morita.CohomologyMap.ofMap (f.homComplex i j)))
    (rhs : ∀ i, Bijective (Morita.CohomologyMap.ofMap (f.rhs i)))
    (lhs : ∀ i, Bijective (Morita.CohomologyMap.ofMap (f.lhs i))) :
    HomologyIso L.bar R.bar := by
  have q : f.Quasi := {
    obj := obj
    homComplex := fun i j => (quasi_iff_total _).mpr (cyl i j)
    r := fun i => (quasi_iff_total _).mpr (rhs i)
    l := fun i => (quasi_iff_total _).mpr (lhs i) }
  exact ⟨Morita.CohomologyMap.ofMap f.onBar, mapH_bijective _ (f.quasi q)⟩

include s t in
theorem barTensor_homologyIso_of_basis :
    HomologyIso (barTensor P Q) (barTensor M.dgModule N.dgModule) :=
  (barTensor_congr (truncInclBarDiagram P Q) bijective_id g.truncIncl_bij
    (fun _ => ((s.r _).homologyInDegreeZero (s.isDegreeZero _)).bij)
    (fun _ => ((t.r _).homologyInDegreeZero (t.isDegreeZero _)).bij)).symm.trans
  (barTensor_congr (toGradedBarDiagram s t) bijective_id g.toGraded_bij
    (fun _ => (s.r _).projection_bij _) (fun _ => (t.r _).projection_bij _))

end

end OAI.Algebra.Graded.KoszulDuality

namespace OAI.Algebra.Graded.KoszulDuality

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open BigradedComplex OAI.CategoryTheory.BigradedDG Function RightModule SimpleResolution Path

variable {I : Type} {C : PositiveCategory I} {i j k : I}

abbrev cochainHom (C : PositiveCategory I) (i j : I) :=
  homComplex (simpleResolution C i) (simpleR C j)

def coordinates : cochainHom C i j →ₗ[ℂ] (Path C i j → ℂ) :=
  LinearMap.pi fun p =>
    (Finsupp.lapply simpleBasis).comp (eval j (gen p))

lemma coordinates_inj : Injective (coordinates (C := C) (i := i) (j := j)) := by
  intro f g h
  have a := by_gen (fun k x => eval k x f) (fun k x => eval k x g)
    (fun _ _ => eval_act ..) (fun _ _ => eval_act ..) (congrFun h)
  exact eval_ext fun k => congrFun (congrFun a k)

lemma coordinates_make {w} (t : Path C i j → ℂ) (wt : CochainDegree w t) :
    ∃ f : cochainHom C i j, f ∈ (cochainHom C i j).G w ∧ coordinates f = t := by
  obtain ⟨f, h, e⟩ := RightModule.exists_homogeneous_map (Y := simpleR C j) (evalSimple t)
    (fun _ => evalSimple_at _ _ wt) (fun _ _ => evalSimple_act t)
  refine ⟨f, h, ?_⟩
  funext p
  change eval j (gen p) f simpleBasis = _
  rw [e, evalSimple_gen]
  simp

lemma coordinates_degree {w} (f : cochainHom C i j) (h : f ∈ (cochainHom C i j).G w) :
    CochainDegree w (coordinates f) := by
  intro p ne
  have a := eval_degree h (gen p) simpleBasis ne
  rw [gen, weight, C.qone, intShift_zero, add_zero] at a
  exact eq_neg_of_add_eq_zero_left a.symm

lemma coordinates_diff (f : cochainHom C i j) (p : Path C i j) :
    coordinates ((cochainHom C i j).d f) p =
    - extend p.bd (coordinates ((cochainHom C i j).parity f)) := by
  change eval j (gen p) ((cochainHom C i j).d f) simpleBasis = _
  rw [eval_d]
  rw [show ((simpleR C j).G j).d = fun _ => 0 from rfl, extend_const_zero,
    zero_sub, Finsupp.neg_apply]
  exact congrArg Neg.neg
    (d_gen (fun k x => eval k x ((cochainHom C i j).parity f)) (fun _ _ => eval_act ..) p)

lemma coordinates_turn (f : cochainHom C i j) :
    (fun p : Path C i j => extend p.bd (coordinates f)) =
    coordinates ((cochainHom C i j).d (-(cochainHom C i j).parity f)) := by
  funext p; simp [coordinates_diff]

lemma coordinates_closed (f : cochainHom C i j) :
    IsCocycle (coordinates f) ↔ (cochainHom C i j).d f = 0 := by
  have e (X : Cochain) (z : X) : X.parity z = 0 ↔ z = 0 :=
    ⟨fun h => by rw [←X.parity_twice z, h, map_zero], by rintro rfl; exact map_zero _⟩
  rw [IsCocycle, show (∀ p : Path C i j, extend p.bd (coordinates f) = 0) ↔
      (fun p : Path C i j => extend p.bd (coordinates f)) = 0
    from ⟨fun h => funext h, fun h => congrFun h⟩, coordinates_turn, ←map_zero coordinates,
    coordinates_inj.eq_iff, map_neg, ←Cochain.parity_d, e]

abbrev resolutionHom (C : PositiveCategory I) (i j : I) :=
  homComplex (simpleResolution C i) (simpleResolution C j)

lemma exists_cochain_of_degree_one (a : C.A i j) (ha : C.q a = 1) :
    ∃ v : resolutionHom C i j, (resolutionHom C i j).d v = 0 ∧
      ∀ k (f : cochainHom C j k) (p : Path C i k),
      coordinates ((compose (simpleResolution C i) (simpleResolution C j) (simpleR C k)).e f v) p =
      extend (removeLeading a p) (coordinates f) := by
  obtain ⟨v, h, e⟩ :=
    RightModule.exists_homogeneous_map (X := simpleResolution C i) (Y := simpleResolution C j)
      (fun _ => dropFirst a)
    (fun _ => dropFirst_degree a ha) (fun _ _ => dropFirst_act a)
  refine ⟨v, ?_, ?_⟩
  · have s : BigradedComplex.sign ℂ (1, -1) = -1 := by
      change (-1 : ℂ)^(1 : ℤ) = -1
      simp
    apply eval_ext
    intro k x
    rw [eval_d, Cochain.parity_G _ h, s]
    simp -proj only [neg_smul, one_smul, map_neg, e, extend_fneg, map_zero]
    rw [dropFirst_d _ ha, neg_neg, sub_self]
  · intro k f p
    change eval k (gen p) ((compose (simpleResolution C i) (simpleResolution C j) (simpleR C k)).e f
        v) simpleBasis = _
    rw [eval_compose, e, gen, dropFirst_resolutionWord, extend_extend]
    simp only [extend_basisVec]
    exact map_extend (Finsupp.lapply simpleBasis) _ _

def BarResolution.map (M : KoszulDuality.RightModule C) : RightModule.Map (barResolution M) M where
  g := BarResolution.eps M
  act := fun _ _ => BarResolution.eps_act ..

abbrev postAugmentation (C : PositiveCategory I) (i j : I) :
    Hom (resolutionHom C i j) (cochainHom C i j) :=
  postcompose (BarResolution.map (simpleR C j)) (simpleResolution C i)

lemma identity_coordinates (C : PositiveCategory I) (i : I) :
    coordinates (postAugmentation C i i (simpleResolution C i).identity) = fun p => ⌜nil⌝ p := by
  funext p
  change eval i (gen p) (postAugmentation C i i (simpleResolution C i).identity) simpleBasis = _
  rw [postAugmentation, eval_over, eval_identity, extend_basisVec]
  change (BarResolution.eps (simpleR C i) i).m (BarResolution.sp simpleBasis p (C.one _))
    simpleBasis = _

  cases p with
  | nil => rw [BarResolution.eps_nil,RightModule.one]; simp
  | cons => rw [BarResolution.eps_cons]; simp

structure ResolutionModel (C : PositiveCategory I) (E : Morita.IndexedCategory I) where
  read {i j : I} : Morita.CohomologyMap (E.homComplex i j) (resolutionHom C i j)
  bij {i j : I} : Bijective (@read i j)
  unit (i : I) : read (E.one i) = (resolutionHom C i i).cl _ identity_cycle
  comp {i j k : I} (x : E.cohomHom i j) (y : E.cohomHom j k) :
    read (y ⋄ x) = (compose (simpleResolution C i) (simpleResolution C j) (simpleResolution C k)).H.e (read y) (read x)

namespace ResolutionModel

variable {E : Morita.IndexedCategory I} (a : ResolutionModel C E)
  (b : ∀ i, (simpleResolution C i).HProjective)

def basisArrow : Morita.CohomologyMap (E.homComplex i j) (cochainHom C i j) :=
  (Morita.CohomologyMap.ofMap (postAugmentation C i j)).comp a.read

include b in
lemma basisArrow_bij : Bijective (a.basisArrow (i := i) (j := j)) :=
  (hProjective_quasi (b i) (BarResolution.map (simpleR C j)) (BarResolution.quasi_eps _)).comp a.bij

lemma basisArrow_comp (x : E.cohomHom i j) (y : E.cohomHom j k) :
    a.basisArrow (y ⋄ x) = (compose (simpleResolution C i) (simpleResolution C j) (simpleR C k)).H.e
      (a.basisArrow y) (a.read x) :=
  (congrArg (Morita.CohomologyMap.ofMap (postAugmentation C i k)) (a.comp x y)).trans
    (compose_over (BarResolution.map (simpleR C k)) _ _)

def cochainPresentation (a : ResolutionModel C E) (b : ∀ i, (simpleResolution C i).HProjective) :
    CochainPresentation C E where
  rep {i j} x t := ∃ f h, coordinates f = t ∧ (cochainHom C i j).cl f h = a.basisArrow x
  zero := ⟨0, map_zero _, map_zero _, by rw [Cochain.cl_zero, map_zero]⟩
  add := by
    rintro i j _ _ _ _ ⟨f, h, rfl, e⟩ ⟨g, k, rfl, d⟩
    refine ⟨f+g, by rw [map_add, h, k, add_zero], map_add _ _ _, ?_⟩
    rw [Cochain.cl_add _ h k, e, d, map_add]
  scale := by
    rintro i j c _ _ ⟨f, h, rfl, e⟩
    refine ⟨c • f, by rw [map_smul, h, smul_zero], map_smul _ _ _, ?_⟩
    rw [Cochain.cl_smul _ h, e, map_smul]
  uniq := by
    rintro i j _ _ _ ⟨f, h, rfl, e⟩ ⟨g, k, hg, d⟩
    obtain rfl := coordinates_inj hg
    exact (a.basisArrow_bij b).injective (e.symm.trans d)
  exact_d := by
    rintro i j _ ⟨f, h, rfl, e⟩
    rw [map_zero, Cochain.cl_eq0] at e
    obtain ⟨g, rfl⟩ := e
    refine ⟨coordinates (-(cochainHom C i j).parity g), fun p => ?_⟩
    simp [coordinates_diff]
    exact (extend_fneg ..).symm

  coboundary := by
    intro i j _ t ht
    obtain ⟨f, _, rfl⟩ := coordinates_make t ht
    rw [coordinates_turn]
    exact ⟨_, Cochain.dd _ _, rfl, by rw [map_zero, Cochain.cl_eq0]; exact ⟨_, rfl⟩⟩
  onto := by
    intro i j _ x hx
    obtain ⟨f, w, h, e⟩ := (a.basisArrow.map_degree hx).representative
    exact ⟨_, coordinates_degree _ w, (coordinates_closed f).mpr h, f, h, rfl, e⟩
  make := by
    intro i j _ t ht c
    obtain ⟨f, _, rfl⟩ := coordinates_make t ht
    have h := (coordinates_closed f).mp c
    obtain ⟨x, e⟩ := (a.basisArrow_bij b).surjective ((cochainHom C i j).cl f h)
    exact ⟨x, f, h, rfl, e.symm⟩
  unit := by
    intro i
    exact ⟨_, map_closed (postAugmentation C i i) identity_cycle, identity_coordinates C i,
      congrArg (Morita.CohomologyMap.ofMap (postAugmentation C i i)) (a.unit i).symm⟩
  prepend_degree_one := by
    intro i j t ht
    obtain ⟨v, c, p⟩ := exists_cochain_of_degree_one t ht
    obtain ⟨x, e⟩ := a.bij.surjective ((resolutionHom C i j).cl v c)
    refine ⟨x, ?_⟩
    rintro k y _ ⟨f, h, rfl, d⟩
    refine ⟨_, (compose (simpleResolution C i) (simpleResolution C j) (simpleR C k)).deriv_closed h
        c, funext (p k f), ?_⟩
    rw [a.basisArrow_comp, ←d, e]
    exact (Pairing.H_cl ..).symm

end ResolutionModel

end

end OAI.Algebra.Graded.KoszulDuality

namespace OAI.Algebra.Graded.KoszulDuality

noncomputable section

open BigradedComplex OAI.CategoryTheory.BigradedDG Function OAI.Geometry.ExoticSphere.JetBounds

lemma IsDegreeZero.bottom {X : BasedComplex} (h : IsDegreeZero X) (x : Coefficients X) :
    x ∈ (truncComplex X.chain).sub := by
  change X.chain at x
  induction x using X.chain.cx.toGrading.induction with
  | A => exact Submodule.add_mem _ ‹_› ‹_›
  | H g x hx =>
    rcases eq_or_ne g.1 0 with e | e
    · exact homologicalDegree.mem_cut hx (h.closed _) e.le
    rw [h.empty (BasedComplex.mem_grade.mp hx) e]
    exact Submodule.zero_mem _

lemma IsDegreeZero.projection_eq_inclusion {X : BasedComplex} (h : IsDegreeZero X)
    (x : (truncComplex X.chain).c) :
    h.homologyBasis.projection h x = (truncComplex X.chain).inc x := by
  change h.homologyBasis.inv (homologyProjection _ _) = _
  erw [homologyProjection_of_cycle (show X.chain.d _ = 0 from h.closed _)]
  exact h.homologyBasis.inv_coordinates _

abbrev moduleR {I : Type} (A : Morita.IndexedCategory I) :=
  CategoryTheory.BigradedDG.RightModule A.semicategory

variable {I : Type} {C : PositiveCategory I}

def truncModule (M : moduleR C.dg) : moduleR C.dg where
  C i := (truncComplex (M.C i)).c
  act i j := (truncComplex (M.C i)).liftPair ((M.act i j).arg₁ (truncComplex _).inc)
    (fun x a => homologicalDegree.cut_pair (k := 0) (l := 0) (M.act i j)
      (Subtype.property x) ((C.isDegreeZero j i).bottom a))
  assoc' _ _ _ := Subtype.ext (M.assoc' ..)

lemma truncModule_unit (M : moduleR C.dg) (u : M.Unital C.dg.units) :
    (truncModule M).Unital C.dg.units := fun _ _ => Subtype.ext (u _ _)

structure ModuleBasis (X : KoszulDuality.RightModule C) (M : moduleR C.dg) where
  r (i : I) : HomologyBasis (X.G i) (M.C i)
  isDegreeZero (i : I) : IsDegreeZero (X.G i)
  right {i j} (x : Coefficients (X.G j)) (a : Coefficients (C.A j i)) :
    (r i).coordinates (extend₂ X.act x a) =
      (M.act i j).H.e ((r j).coordinates x) ((C.isDegreeZero j i).write a)

def truncInclusion (M : moduleR C.dg) : (truncModule M).Morphism M where
  hom i := (truncComplex (M.C i)).inc
  naturality _ _ _ _ := rfl

variable {X : KoszulDuality.RightModule C} {M : moduleR C.dg}

lemma ModuleBasis.quasi_show (l : ModuleBasis X M) : (truncInclusion M).ObjectwiseQuasi :=
  fun i => (quasi_iff_total _).mpr ((l.r i).homologyInDegreeZero (l.isDegreeZero i)).bij

def ModuleBasis.truncationMap (l : ModuleBasis X M) : (truncModule M).Morphism X.modR where
  hom i := (l.r i).projection (l.isDegreeZero i)
  naturality i j x a := by
    have e := projection_pair (l.r j) (C.isDegreeZero j i).homologyBasis (l.r i)
      (l.isDegreeZero j) (C.isDegreeZero j i) (l.isDegreeZero i)
      (M.act i j) (fun y b => extend₂ X.act y b) l.right x
      ⟨a, (C.isDegreeZero j i).bottom a⟩
    exact e.trans (congrArg (fun b => extend₂ X.act ((l.r j).projection (l.isDegreeZero j) x) b)
      ((C.isDegreeZero j i).projection_eq_inclusion ⟨a, (C.isDegreeZero j i).bottom a⟩))

lemma ModuleBasis.quasi_view (l : ModuleBasis X M) : l.truncationMap.ObjectwiseQuasi :=
  fun i => (quasi_iff_total _).mpr ((l.r i).projection_bij _)

variable {i j k : I} {V : Cochain}

def simpleMap (C : PositiveCategory I) (h : SimplePairing i k V) :
    Coefficients ((simpleR C k).G i) →ₗ[ℂ] Morita.Cohomology V :=
  extendL fun x => h.2 (by cases x; rfl) |>.choose

lemma simpleMap_grade (C : PositiveCategory I) (h : SimplePairing i k V)
    (x : Coefficients ((simpleR C k).G i)) :
    Morita.Homogeneous 0 (simpleMap C h x) :=
  extend_mem fun y _ => (h.2 (by cases y; rfl)).choose_spec.1

lemma simpleMap_inj (C : PositiveCategory I) (h : SimplePairing i k V) :
    Injective (simpleMap C h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  ext y
  cases y
  rw [SimpleResolution.coefficients_simpleBasis x, map_smul] at hx
  have e : simpleMap C h ⌜simpleBasis⌝ = (h.2 rfl).choose := extend_basisVec _ _
  rw [e] at hx
  exact (smul_eq_zero.mp hx).resolve_right (h.2 rfl).choose_spec.2.1

lemma simpleMap_surj (C : PositiveCategory I) (h : SimplePairing i k V) :
    Surjective (simpleMap C h) := by
  intro y
  rcases eq_or_ne i k with rfl | n
  · obtain ⟨c, rfl⟩ := (h.2 rfl).choose_spec.2.2 y
    exact ⟨c • ⌜simpleBasis⌝, (map_smul _ _ _).trans (congrArg _ (extend_basisVec _ _))⟩
  exact ⟨0, (h.1 n).allEq ..⟩

lemma eq_zero_of_distinct_degrees {g t} {y : Morita.Cohomology V} (hy : Morita.Homogeneous g y)
    (ty : Morita.Homogeneous t y) (n : g ≠ t) :
    y = 0 :=
  (V.coh.cx.mem_component.mp hy).symm.trans (V.coh.cx.proj_eq_zero_of_ne n ty)

def simpleMapHomologyBasis (C : PositiveCategory I) (h : SimplePairing i k V) :
    HomologyBasis ((simpleR C k).G i) V where
  coordinates := simpleMap C h
  bij := ⟨simpleMap_inj C h, simpleMap_surj C h⟩
  gr x g := by
    by_cases e : g = 0
    · subst g
      exact iff_of_true (simpleMap_grade C h x) (fun _ _ => rfl)
    constructor
    · intro hx
      rw [simpleMap_inj C h ((eq_zero_of_distinct_degrees hx (simpleMap_grade C h x) e).trans
            (map_zero (simpleMap C h)).symm)]
      exact SupportedOn.zero
    · intro hx
      have z : x = 0 := SupportedOn.empty (fun y k => e (hx y k).symm)
      rw [z, map_zero]
      exact Submodule.zero_mem _

lemma simpleMap_right (u : M.Unital C.dg.units) (h : ∀ i, SimplePairing i k (M.C i))
    (x : Coefficients ((simpleR C k).G j)) (a : C.A j i) :
    simpleMap C (h i) (extend₂ (simpleR C k).act x ⌜a⌝) =
      (M.act i j).H.e (simpleMap C (h j) x) ((C.isDegreeZero j i).write ⌜a⌝) := by
  rcases (C.nonneg a).eq_or_lt with e | p
  · obtain rfl := C.homologyIso _ e.symm
    rw [C.unique _ e.symm, extend₂_apply]
    simp -proj only [extend_basisVec, RightModule.one, extend_id]
    obtain ⟨_, _, eq⟩ := (M.C j).surj (simpleMap C (h j) x)
    rw [←eq]
    exact (Cochain.cl_congr _ (u ..)).symm
  · have z : extend₂ (simpleR C k).act x ⌜a⌝ = 0 := by
      rw [extend₂_apply]
      simp only [extend_basisVec]
      exact extend_vanish fun _ _ => simpleAction_pos _ a p
    rw [z, map_zero]
    refine Eq.symm (eq_zero_of_distinct_degrees (g := 0) ?_ ((M.act i j).H.deg
          (simpleMap_grade C (h j) x)
      (((C.isDegreeZero j i).gr_write _ (intShift (C.q a))).mpr (.basisVec rfl))) ?_)
    · obtain ⟨y, hy⟩ := simpleMap_surj C (h i)
        ((M.act i j).H.e (simpleMap C (h j) x) ((C.isDegreeZero j i).write ⌜a⌝))
      exact hy ▸ simpleMap_grade C (h i) y
    rw [zero_add]
    exact fun e => p.ne (congrArg Prod.snd e)

def simpleComplexModuleBasis (u : M.Unital C.dg.units) (h : ∀ i, SimplePairing i k (M.C i)) :
    ModuleBasis (simpleR C k) M where
  r i := simpleMapHomologyBasis C (h i)
  isDegreeZero _ _ := rfl
  right {i j} x a := by
    induction a using coefficients_ind' with
    | zero => simp; erw [map_zero]
    | add => simp only [map_add, *]; erw [map_add]
    | ket b c =>
      erw [map_smul, map_smul, map_smul, map_smul]
      exact congrArg _ (simpleMap_right u h x b)

end

end OAI.Algebra.Graded.KoszulDuality
