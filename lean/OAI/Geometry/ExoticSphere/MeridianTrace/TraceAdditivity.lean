import OAI.CategoryTheory.DG.Coend
import OAI.CategoryTheory.DG.KernelEquivalence
import OAI.CategoryTheory.DG.TotalKernel.Diagonal
import OAI.CategoryTheory.DGCat.TwistedExtension

/-!
Signed cyclicity descends to the derived trace. Compatible lifts of the projections give additivity
for split graded extensions.
-/

/-!
## Cyclicity at the derived shadow

Ordinary shadow satisfies chain-level balance (explicit sign).
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MeridianTrace
open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (chainHom)

/-- H map of a chain map. -/
abbrev cohomologyMap {X Y : Cochain} (f : X ⟶ Y) := Morita.CohomologyMap.ofMap (chainHom f)

lemma cohomologyMap_cl {X Y : Cochain} (f : X ⟶ Y) {x} (c : X.d x = 0) :
    cohomologyMap f (X.cl x c) = Y.cl (chainHom f x) (map_closed (chainHom f) c) := rfl

lemma cohomologyMap_comp {X Y Z : Cochain} (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    cohomologyMap (f ≫ g) x = cohomologyMap g (cohomologyMap f x) := by
  obtain ⟨_, _, rfl⟩ := X.surj x
  rfl

lemma cohomologyMap_id {X : Cochain} (x) :
    cohomologyMap (𝟙 X) x = x := by
  obtain ⟨_, _, rfl⟩ := X.surj x
  rfl

lemma cohomologyMap_bij {X Y : Cochain} (f : X ⟶ Y) (h : WeakEq f) :
    Function.Bijective (cohomologyMap f) :=
  (quasi_iff_total _).mp h

variable {A : DGCat} (M : Kernel A A) {a b : A.Obj} {d e : Degree}

lemma interchange_two {X Y U V W : Cochain} (p : Pairing X Y U) (q : Pairing Y X V)
    (g : U ⟶ W) (h : V ⟶ W)
    {x : X} {y : Y} (hx : x ∈ X.G d) (hy : y ∈ Y.G e)
    (comm : ∀ a b, Grassmann.map g (Grassmann.bi p a b) = Grassmann.map h (Grassmann.bi q b a)) :
    chainHom g (p.e x y) = koszulSign e d • chainHom h (q.e y x) := by
  let r := q.post (chainHom h)
  change (p.post (chainHom g)).e x y = koszulSign e d • r.e y x
  rw [← r.braided_apply hy hx]
  exact (Grassmann.bi_compare _ _).mp
    (fun _ _ => by rw [Grassmann.bi_transform, Grassmann.bi_post, Grassmann.bi_post, comm]) x y

/-- Ordinary chain-level balance. -/
lemma slide_chain {f : A.homComplex a b} {m : M.C (a, b)}
    (hf : f ∈ (A.homComplex a b).G d) (hm : m ∈ (M.C (a, b)).G e) :
    chainHom (coend.leg M b) ((M.bimodule.pairLeft a b b).e f m)
      = koszulSign e d • chainHom (coend.leg M a) ((M.bimodule.pairRight a b a).e m f) := by
  refine interchange_two _ _ _ _ hf hm ?_
  intro x y
  exact (congrArg (Grassmann.coendι M b) (Kernel.leftAct_bimodule M x y)).trans <|
    (Grassmann.coendι_balance M x y).symm.trans <|
      (congrArg (Grassmann.coendι M a) (Kernel.rightAct_bimodule M x y)).symm

lemma slide_ordinary {f : A.bundled.cohomology a b} {m : M.bimodule.cohomology a b}
    (hf : Morita.Homogeneous d f) (hm : Morita.Homogeneous e m) :
    cohomologyMap (coend.leg M b) (M.bimodule.leftAction f m)
      = koszulSign e d • cohomologyMap (coend.leg M a) (M.bimodule.rightAction m f) := by
  obtain ⟨_, ff, _, rfl⟩ := hf.representative
  obtain ⟨_, mm, _, rfl⟩ := hm.representative
  erw [Morita.Bimodule.leftAction, Morita.Bimodule.rightAction, Pairing.H_cl, Pairing.H_cl,
      cohomologyMap_cl, cohomologyMap_cl, ← Cochain.cl_smul]
  exact Cochain.cl_congr _ (slide_chain M ff mm)

abbrev resolvedModule : Kernel A A := (cofibrantReplacement _).obj M

abbrev resolutionAugmentation : Morita.BimoduleMap (resolvedModule M).bimodule M.bimodule :=
  Kernel.bimoduleMap (augment.app M)

lemma resolutionAugmentation_we : (resolutionAugmentation M).QuasiIso :=
  fun a b => weakEq_augment M (a, b)

lemma resolutionAugmentation_leg (u : (resolvedModule M).bimodule.cohomology a a) :
    derivedCoend.leg M a ((resolutionAugmentation M).mapCohomology u) =
      cohomologyMap (coend.leg (resolvedModule M) a) u :=
  derivedCoend.leg_aug M a u

/-- Cyclicity on the derived entrances. -/
lemma slide {f : A.bundled.cohomology a b} {m : M.bimodule.cohomology a b}
    (hf : Morita.Homogeneous d f) (hm : Morita.Homogeneous e m) :
    derivedCoend.leg M b (M.bimodule.leftAction f m)
      = koszulSign e d • derivedCoend.leg M a (M.bimodule.rightAction m f) := by
  obtain ⟨u, rfl⟩ := ((resolutionAugmentation M).bij (resolutionAugmentation_we _) a b).surjective m
  rw [← Morita.BimoduleMap.leftAction, ← Morita.BimoduleMap.rightAction, resolutionAugmentation_leg,
      resolutionAugmentation_leg]
  exact slide_ordinary (resolvedModule M) hf
    ((resolutionAugmentation M).mapCohomology.reflects_degree
    ((resolutionAugmentation M).bij (resolutionAugmentation_we _) a b).injective hm)

/-- Sliding at degree zero is independent of module-element degree. -/
lemma slide_zero {f : A.bundled.cohomology a b} (hf : Morita.Homogeneous 0 f)
    (m : M.bimodule.cohomology a b) :
    derivedCoend.leg M b (M.bimodule.leftAction f m)
      = derivedCoend.leg M a (M.bimodule.rightAction m f) := by
  induction m using (M.C (a, b)).coh.cx.toGrading.induction with
  | H i m hm =>
    rw [slide M hf (show Morita.Homogeneous i m from hm)]
    simp [koszulSign]
  | A => simp [*]

/-- Derived Hochschild complex. -/
abbrev HochschildChains (A : DGCat) := derivedCoend (TotalKernel.diagonal A)

namespace HochschildChains

abbrev diagonalModule (A : DGCat) : Kernel A A := TotalKernel.diagonal A

/-- Matrix-level identification of the diagonal. -/
def diagonalBimodule (A : DGCat) :
    Morita.BimoduleMap (diagonalModule A).bimodule A.bundled.underlying.diagonal :=
  Grassmann.bimoduleHom _ _ (fun a b => 𝟙 (A.homComplex b a))
    (fun _ _ => by
      erw [Grassmann.map_id, Grassmann.map_id, Kernel.leftAct_bimodule,
          TotalKernel.act_diagonal_column]
      rfl)
    (fun _ _ => by
      erw [Grassmann.map_id, Grassmann.map_id, Kernel.rightAct_bimodule,
          TotalKernel.act_diagonal_row]
      rfl)

lemma diagonalModule_id (x : (diagonalModule A).bimodule.cohomology a b) :
    (diagonalBimodule A).mapCohomology x = x :=
  cohomologyMap_id x

lemma diagonalModule_lact {c : A.Obj} (f : A.bundled.cohomology a b)
    (g : A.bundled.cohomology c a) :
    (diagonalModule A).bimodule.leftAction f g = f ⋄ g := by
  nth_rw 1 [← diagonalModule_id ((diagonalModule A).bimodule.leftAction f g), Morita.BimoduleMap.leftAction]
  rw [diagonalModule_id]; rfl

lemma diagonalModule_ract {c : A.Obj} (f : A.bundled.cohomology a b)
    (g : A.bundled.cohomology c a) :
    (diagonalModule A).bimodule.rightAction f g = f ⋄ g := by
  nth_rw 1 [← diagonalModule_id ((diagonalModule A).bimodule.rightAction f g), Morita.BimoduleMap.rightAction]
  rw [diagonalModule_id]; rfl

abbrev includeClass (A : DGCat) (a : A.Obj) :
    Morita.CohomologyMap (A.homComplex a a) (HochschildChains A) :=
  derivedCoend.leg (diagonalModule A) a

def unitClass (A : DGCat) (a : A.Obj) : Morita.Cohomology (HochschildChains A) :=
  includeClass A a (A.bundled.one a)

lemma graded : Morita.Homogeneous 0 (unitClass A a) :=
  (includeClass A a).map_degree (A.bundled.underlying.one_degree a)

lemma rotate {f : A.bundled.cohomology a b} {g : A.bundled.cohomology b a}
    (hf : Morita.Homogeneous d f) (hg : Morita.Homogeneous e g) :
    includeClass A b (f ⋄ g) = koszulSign e d • includeClass A a (g ⋄ f) := by
  rw [← diagonalModule_lact, ← diagonalModule_ract]
  exact slide (diagonalModule A) hf hg

lemma unitClass_eq_zero (h : A.bundled.one a = 0) : unitClass A a = 0 := by
  rw [unitClass, h, map_zero]

lemma koszulSign_neg_self (d : Degree) : koszulSign (-d) d = sign ℂ d := by
  unfold koszulSign sign
  rw [zpow_mul]
  have : (-1 : ℂ)^d.1 = 1 ∨ (-1 : ℂ)^d.1 = -1 :=
    sq_eq_one_iff.mp (by
      rw [sq, ← mul_zpow]
      norm_num)
  rcases this with hp|hp
  · rw [Prod.fst_neg, zpow_neg, hp, inv_one, one_zpow]
  · congr 1; rw [Prod.fst_neg, zpow_neg, hp]; simp

lemma unitClass_shift (p : A.bundled.ShiftedIso a b d) :
    unitClass A b = sign ℂ d • unitClass A a := by
  unfold unitClass Morita.BundledCategory.one
  erw [← p.cancel.1, ← p.cancel.2, rotate p.gr p.grInv, koszulSign_neg_self]

lemma same (p : A.bundled.Iso a b) :
    unitClass A a = unitClass A b := by
  rw [unitClass_shift (d := 0) (a := a) (b := b)
    ⟨p.val,p.inv,p.degree,by rw [neg_zero]; exact p.inv_degree,p.inverse_laws⟩,Algebra.BigradedComplex.sign_zero,one_smul]

end HochschildChains
end MeridianTrace

end

end OAI.Geometry.ExoticSphere

/-!
## Additivity of trace in derived shadow

Lift the three identities of a split-gradient extension to cycles of the resolving matrix.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace
open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (chainHom)

section
variable {X Y : Cochain} (p : Hom X Y)

abbrev SurjectiveQuasiIso := Function.Surjective p ∧ p.QuasiIso

/-- Right lifting property at a homogeneous generator. -/
lemma exists_homogeneous_lift (thin : SurjectiveQuasiIso p)
    {i : Degree} {x : X} (gx : x ∈ X.G (i+step)) (cx : X.d x = 0)
    {y : Y} (gy : y ∈ Y.G i) (dy : Y.d y = p x) :
    ∃ z ∈ X.G i, X.d z = x ∧ p z = y := by
  have h := cohomologyMap_bij (X := X) (Y := Y) p thin.2
  obtain ⟨z, hz⟩ := (X.cl_eq0 cx).mp (h.1 (by
    rw [cohomologyMap_cl, map_zero, Y.cl_eq0]
    exact ⟨y, dy⟩))
  have cz : Y.d (y - p z) = 0 := by
    have : Y.d (p z) = p (X.d z) := (p.comm z).symm
    rw [map_sub, this, hz, dy, sub_self]
  obtain ⟨a, ha⟩ := h.2 (Y.cl _ cz)
  obtain ⟨u, cu, rfl⟩ := X.surj a
  erw [cohomologyMap_cl] at ha
  obtain ⟨v, hv⟩ := (Y.cl_eq ..).mp ha.symm
  obtain ⟨w, rfl⟩ := thin.1 v
  let t := X.d w + u + z
  have dt : X.d t = x := by rw [_root_.map_add, _root_.map_add, X.dd, cu, hz, zero_add, zero_add]
  have pt : p t = y := by
    unfold t
    rw [CochainMap.map_add, CochainMap.map_add,
      show p (X.d w) = y - p z - p u from (p.comm _).trans hv,
      sub_add_cancel, sub_add_cancel]
  refine ⟨X.cx.proj i t, X.cx.mem_component.mpr (X.cx.proj_idempotent ..), ?_, ?_⟩
  · rw [X.proj_d, dt, X.cx.mem_component.mp gx]
  · rw [hom_proj, pt, Y.cx.mem_component.mp gy]

end

variable {I : Type} {A : Morita.IndexedCategory I} {P : Morita.Bimodule A A} {X : Cochain}
  {a b c : I}

structure TraceResolution (P : Morita.Bimodule A A) (X : Cochain) where
  aug : Morita.BimoduleMap P A.diagonal
  thin (a b : I) : SurjectiveQuasiIso (aug.app a b)
  traceMap (a : I) : Hom (P.c a a) X
  zero_cross {a b : I} {f : A.homComplex a b} {m : P.c a b} :
    f ∈ (A.homComplex a b).G 0 → m ∈ (P.c a b).G 0 →
    traceMap b ((P.pairLeft a b b).e f m) =
    traceMap a ((P.pairRight a b a).e m f)

namespace TraceResolution

local notation:70 v:71 " ⊳ " w:70 => Pairing.e (Morita.Bimodule.pairLeft P _ _ _) v w
local notation:70 v:71 " ⊲ " w:70 => Pairing.e (Morita.Bimodule.pairRight P _ _ _) v w

variable (T : TraceResolution P X)

lemma augmentation_left (f : A.homComplex a b) (m : P.c a c) :
    T.aug.app b c (f ⊳ m) = (A.compPair ..).e f (T.aug.app a c m) :=
  T.aug.underlying.left_natural ..

lemma augmentation_right (m : P.c a c) (f : A.homComplex b c) :
    T.aug.app a b (m ⊲ f) = (A.compPair ..).e (T.aug.app a c m) f :=
  T.aug.underlying.right_natural ..

structure IdentityLift (a : I) where
  cycle : P.c a a
  gr : cycle ∈ (P.c a a).G 0
  closed : (P.c a a).d cycle = 0
  unit : T.aug.app a a cycle = A.id a

theorem nonempty_identityLift (a : I) : Nonempty (T.IdentityLift a) :=
  let ⟨_, hg, hc, hi⟩ := exists_homogeneous_lift _ (T.thin a a) (Submodule.zero_mem _) (map_zero _)
    (A.id_degree a) ((A.id_closed a).trans (CochainMap.map_zero _).symm)
  ⟨⟨_, hg, hc, hi⟩⟩

variable {f : A.homComplex a b}
variable (w : CategoryTheory.DGCat.TwistedComplex.ExtensionData A.toCategory a b c f)

lemma bins :
    ∃ u : P.c a c,
      u ∈ (P.c a c).G 0 ∧ (P.c a c).d u = 0 ∧
      T.aug.app a c u = w.fst ∧ u ⊲ w.inr = 0 := by
  obtain ⟨r⟩ := T.nonempty_identityLift a
  refine ⟨r.cycle ⊲ w.fst, (P.pairRight ..).deg r.gr w.fst_degree, ?_, ?_, ?_⟩
  · exact (P.pairRight ..).deriv_closed r.closed w.d_fst
  · rw [T.augmentation_right, r.unit, A.id_comp]
  · exact (P.underlying.assocRight ..).symm.trans (by erw [w.inr_fst, map_zero])

lemma more (u : P.c a c)
    (hu : u ∈ (P.c a c).G 0) (cu : (P.c a c).d u = 0)
    (pu : T.aug.app a c u = w.fst) :
    ∃ v : P.c b c,
      v ∈ (P.c b c).G 0 ∧ (P.c b c).d v = -(f ⊳ u) ∧
      T.aug.app b c v = w.snd := by
  refine exists_homogeneous_lift _ (T.thin b c) (Submodule.neg_mem _ ?_) ?_ w.snd_degree ?_
  · rw [add_comm]
    exact (P.pairLeft ..).deg w.degree hu
  · rw [map_neg, (P.pairLeft ..).deriv_closed w.cocycle cu, neg_zero]
  · rw [CochainMap.map_neg, T.augmentation_left, pu]
    exact w.d_snd

include w in
theorem sum :
    ∃ r : T.IdentityLift a, ∃ s : T.IdentityLift b, ∃ t : T.IdentityLift c,
      T.traceMap c t.cycle = T.traceMap a r.cycle + T.traceMap b s.cycle := by
  obtain ⟨u, hu, cu, pu, zu⟩ := T.bins w
  obtain ⟨v, hv, dv, pv⟩ := T.more w u hu cu pu
  refine ⟨⟨u ⊲ w.inl, (P.pairRight ..).deg hu w.inl_degree, ?_, ?_⟩,
    ⟨v ⊲ w.inr, (P.pairRight ..).deg hv w.inr_degree, ?_, ?_⟩,
    ⟨(w.inl ⊳ u) + (w.inr ⊳ v), Submodule.add_mem _
      ((P.pairLeft ..).deg w.inl_degree hu) ((P.pairLeft ..).deg w.inr_degree hv), ?_, ?_⟩, ?_⟩
  · erw [(P.pairRight ..).diff hu, cu, map_zero, LinearMap.zero_apply, w.d_inl,
      P.underlying.assocRight, zu, map_zero, LinearMap.zero_apply, smul_zero, zero_add]
  · rw [T.augmentation_right, pu]; exact w.inl_fst
  · erw [(P.pairRight ..).diff hv, w.d_inr, map_zero, smul_zero, add_zero, dv, map_neg,
      LinearMap.neg_apply, P.underlying.assoc', zu, map_zero, neg_zero]
  · rw [T.augmentation_right, pv]; exact w.inr_snd
  · erw [_root_.map_add, (P.pairLeft ..).diff w.inl_degree, (P.pairLeft ..).diff w.inr_degree,
      Algebra.BigradedComplex.sign_zero, one_smul, one_smul, w.d_inl, w.d_inr, cu, dv, map_zero, add_zero,
      map_zero, LinearMap.zero_apply, zero_add, map_neg, P.underlying.assocLeft, add_neg_cancel]
  · rw [CochainMap.map_add, T.augmentation_left, T.augmentation_left, pu, pv]
    exact w.total
  · exact (CochainMap.map_add _ _ _).trans
      (congrArg₂ (· + ·) (T.zero_cross w.inl_degree hu) (T.zero_cross w.inr_degree hv))

end TraceResolution

namespace HochschildChains

variable {D : DGCat}

abbrev resolvedDiagonal (D : DGCat) := resolvedModule (diagonalModule D)

def diagonalResolution (D : DGCat) :
    TraceResolution (resolvedDiagonal D).bimodule (HochschildChains D) where
  aug := (resolutionAugmentation (diagonalModule D)).asHom ≫ (diagonalBimodule D).asHom
  thin a b :=
    (DGModule.trivialFib_iff _).mp (trivialFib_augment (diagonalModule D)) (a, b)
  traceMap a := chainHom (coend.leg (resolvedDiagonal D) a)
  zero_cross h k := (slide_chain (resolvedDiagonal D) h k).trans (by simp [koszulSign]; rfl)

variable {x y z : D.Obj}

lemma traceClass_eq_unitClass (r : (diagonalResolution D).IdentityLift x) :
    (HochschildChains D).cl ((diagonalResolution D).traceMap x r.cycle)
      (map_closed ((diagonalResolution D).traceMap x) r.closed) = unitClass D x := by
  let u := ((resolvedDiagonal D).bimodule.c x x).cl r.cycle r.closed
  refine (resolutionAugmentation_leg (diagonalModule D) u).symm.trans ?_
  exact congrArg (includeClass D x) (Cochain.cl_congr _ r.unit)

theorem merge {f : D.homComplex x y} (w : CategoryTheory.DGCat.TwistedComplex.ExtensionData D x y z
      f) :
    unitClass D z = unitClass D x + unitClass D y := by
  obtain ⟨r, s, t, e⟩ := (diagonalResolution D).sum w
  rw [← traceClass_eq_unitClass r, ← traceClass_eq_unitClass s, ← traceClass_eq_unitClass t, ← Cochain.cl_add]
  exact Cochain.cl_congr _ e

end HochschildChains
end MeridianTrace

end

end OAI.Geometry.ExoticSphere
