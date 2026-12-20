module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pull
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Determinant
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PushRank
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PushBC
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.TwistRank
import OAI.NumberTheory.Transcendence.Geo.ModSh.PushTop
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.AbsDegree
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Window
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Det

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.BaseChange
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Split
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Extension
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Products
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.GenerateBase
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-!
# Determinant and norm classes

For constant rank vector bundles and constant finite flat covers,
respectively (junk otherwise).
-/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Function OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y Z : Scheme.{0}} {M N : X.Mod} {r : ℕ}

/-! ## Determinant class -/

public def detPic (M : X.Mod) : X.Pic :=
  X.pic (Classical.epsilon fun L =>
    ∃ n, M.VBOfRank n ∧ Nonempty ((M.exterior n).Equiv L.toMod))

public lemma VBOfRank.detPic_eq (h : M.VBOfRank r) {L : X.Line}
    (e : (M.exterior r).Equiv L.toMod) :
    M.detPic = X.pic L := by
  let P (K : X.Line) := ∃ n, M.VBOfRank n ∧ Nonempty ((M.exterior n).Equiv K.toMod)
  obtain ⟨n, hn, ⟨a⟩⟩ := show P (Classical.epsilon P) from
    Classical.epsilon_spec (p := P) ⟨L, r, h, ⟨e⟩⟩
  apply X.pic_eq.mpr
  rcases isEmpty_or_nonempty X with hem | ⟨⟨x⟩⟩
  · exact ⟨1, by ext x; exact isEmptyElim x⟩
  · have : Nontrivial (X.𝒪 x) := inferInstanceAs (Nontrivial (X.Os x))
    obtain rfl : n = r := (hn.finrank x).symm.trans (h.finrank x)
    exact LineBundle.isomorphic_iff_equiv.mpr ⟨a.symm.trans e⟩

public lemma VBOfRank.exists_det_line (h : M.VBOfRank r) :
    ∃ L : X.Line, Nonempty ((M.exterior r).Equiv L.toMod) := by
  obtain ⟨L, ⟨e⟩⟩ := exists_lineBundle_iff.mpr fun x =>
    (h.exterior_top x).reindex (_root_.Equiv.equivPUnit _)
  exact ⟨L, ⟨e.symm⟩⟩

public lemma VBOfRank.detPic_equiv (h : M.VBOfRank r) (e : M.Equiv N) :
    M.detPic = N.detPic := by
  obtain ⟨L, ⟨a⟩⟩ := h.exists_det_line
  rw [h.detPic_eq a, (h.of_equiv e).detPic_eq ((e.symm.exterior _).trans a)]

private lemma bc_exterior (h : M.VBOfRank r) (f : Y ⟶ X) (n : ℕ) :
    ((M.unit f).exterior n).IsBC := by
  intro y
  obtain ⟨b⟩ := h.exists_basis (f y)
  apply IsBC.of_basis (Wedge.basis n b) (Wedge.basis n ((M.isBC_unit f y).basis b))
  intro j
  rw [Wedge.basis_apply, Wedge.basis_apply, Map.exterior_wedge]
  congr 1
  exact funext fun _ => (IsBC.basis_apply ..).symm

public lemma VBOfRank.detPic_pb (h : M.VBOfRank r) (f : Y ⟶ X) :
    f.picMap M.detPic = (M.pb f).detPic := by
  obtain ⟨L, ⟨e⟩⟩ := h.exists_det_line
  rw [h.detPic_eq e, f.picMap_pic]
  exact ((h.pb f).detPic_eq (((bc_exterior h f r).pbEquiv.symm.trans
    (e.pb f)).trans (pbLine f L))).symm

variable {I : Type} [Fintype I]

public lemma detPic_pi_line (L : I → X.Line) (e : M.Equiv (pi fun i => (L i).toMod)) :
    M.detPic = ∑ i, X.pic (L i) := by
  have h : M.VBOfRank (Fintype.card I) := by
    simpa using (VBOfRank.pi fun i => (L i).vbOfRank).of_equiv e.symm
  rw [h.detPic_eq ((e.exterior _).trans (detPiLine L (Fintype.equivFin I)))]
  change X.picHom (Additive.ofMul (∏ i, L i)) = _
  rw [ofMul_prod, map_sum]
  rfl

/-! ## Split pushforward -/

private lemma lift_unit_bijective (M : X.Mod) (j : Y ⟶ X) [IsOpenImmersion j] (y : Y) :
    Bijective (((M.pb j).isPush_counit j).lift (M.unit j) (j y)) := by
  let h := (M.pb j).isPush_counit j
  apply (Bijective.of_comp_iff' (h.bijective_of_isInducing j.isOpenEmbedding.isInducing y) _).mp
  convert (M.isBC_unit j y).bijective (j.bijective_mapOs y) using 1
  exact funext (h.lift_apply _ _)

public lemma nonempty_equiv_fwd_pi (M : X.Mod) (f : X ⟶ Y) (j : I → (Y ⟶ X))
    [∀ i, IsOpenImmersion (j i)]
    (hj : ∀ i, j i ≫ f = 𝟙 _) (hc : ∀ x, ∃! i, x ∈ Set.range (j i)) :
    Nonempty ((M.fwd f).Equiv (pi fun i => M.pb (j i))) := by
  let w := Hom.pi fun i =>
    ((M.pb (j i)).isPush_counit (j i)).lift (M.unit (j i))
  have hw (x : X) : Bijective (w x) := by
    obtain ⟨i, y, rfl⟩ := (hc x).exists
    have h := lift_unit_bijective M (j i) y
    refine ⟨fun _ _ e => h.injective (congrFun e i), fun b => ?_⟩
    obtain ⟨a, ha⟩ := h.surjective (b i)
    refine ⟨a, funext fun k => ?_⟩
    obtain rfl | ne := eq_or_ne i k
    · exact ha
    apply (((M.pb (j k)).isPush_counit (j k)).subsingleton ?_).allEq
    intro hx
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hx _
      (j i).isOpenEmbedding.isOpen_range ⟨y,rfl⟩
    exact ne ((hc z).unique hz hz')
  exact ⟨(((Equiv.ofBijective w hw).fwd f).trans (fwdPi _ f).symm).trans
    (Equiv.piCongrRight fun i => ((fwdComp _ (j i) f).trans
      (fwdCongr _ (hj i))).trans (fwdId _).symm)⟩

end OAI.NumberTheory.Transcendence.ModSh

namespace AlgebraicGeometry.Scheme.Hom

variable {X X' Y Y' : Scheme.{0}} {f : Y ⟶ X} {f' : Y' ⟶ X'} {t : X' ⟶ X} {q : Y' ⟶ Y}

public structure Normable (f : Y ⟶ X) : Prop where
  finite : IsFinite f
  flat : Flat f
  pres : LocallyOfFinitePresentation f
  rank : ∃ d, ∀ x, f.finrank x = d

public lemma normable_of_connected (f : Y ⟶ X) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] [ConnectedSpace X] : f.Normable where
  finite := inferInstance
  flat := inferInstance
  pres := inferInstance
  rank := ⟨f.finrank (Classical.ofNonempty), fun _ => f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ _⟩

public lemma Normable.base (h : f.Normable) (sq : IsPullback f' q t f) : f'.Normable := by
  obtain ⟨_,_,_,d,hd⟩ := h
  exact ⟨MorphismProperty.of_isPullback (P := @IsFinite) sq.flip inferInstance,
    MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) sq.flip inferInstance,
    d, fun x => (finrank_of_isPullback _ _ _ _ sq.flip x).trans (hd _)⟩

/-- Determinantal norm along finite locally free covers of constant degree.
We only need this as a function, not as an additive homomorphism. -/
public def picNorm (f : Y ⟶ X) (x : Y.Pic) : X.Pic :=
  (x.rep.toMod.fwd f).detPic - (((0 : Y.Pic).rep).toMod.fwd f).detPic

public lemma picNorm_zero (f : Y ⟶ X) : f.picNorm 0 = 0 := sub_self _

private lemma pb_det_fwd (h : f.Normable) (sq : IsPullback f' q t f) (x : Y.Pic) :
    t.picMap (x.rep.toMod.fwd f).detPic = ((q.picMap x).rep.toMod.fwd f').detPic := by
  obtain ⟨_,_,_,d,hd⟩ := h
  have v := x.rep.vbOfRank
  have w := v.fwd f hd
  rw [w.detPic_pb]
  have e : Y'.pic (q.lineMap x.rep) = Y'.pic (q.picMap x).rep := by
    rw [← picMap_pic, Y.pic_rep, Y'.pic_rep]
  obtain ⟨a⟩ := LineBundle.isomorphic_iff_equiv.mp (Y'.pic_eq.mp e)
  exact (w.pb t).detPic_equiv ((ModSh.pbFwd sq.flip v.fp.qc).trans
    (((ModSh.pbLine q x.rep).trans a).fwd f'))

public lemma Normable.picNorm_base (h : f.Normable) (sq : IsPullback f' q t f) (x : Y.Pic) :
    t.picMap (f.picNorm x) = f'.picNorm (q.picMap x) := by
  unfold picNorm
  rw [map_sub, pb_det_fwd h sq, pb_det_fwd h sq, map_zero]

public lemma picNorm_split {I : Type} [Fintype I] (j : I → (X ⟶ Y)) [∀ i, IsOpenImmersion (j i)]
    (hj : ∀ i, j i ≫ f = 𝟙 _) (hc : ∀ y, ∃! i, y ∈ Set.range (j i)) (x : Y.Pic) :
    f.picNorm x = ∑ i, (j i).picMap x := by
  have a (x : Y.Pic) : (x.rep.toMod.fwd f).detPic = ∑ i, (j i).picMap x := by
    obtain ⟨e⟩ := x.rep.toMod.nonempty_equiv_fwd_pi f j hj hc
    rw [ModSh.detPic_pi_line _ (e.trans (.piCongrRight fun _ => ModSh.pbLine ..))]
    simp [← picMap_pic]
  simp [picNorm, a]

end AlgebraicGeometry.Scheme.Hom

/-! ## Absolute degrees -/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable {B C : Base} (f : BaseCover B C)

public lemma BaseCover.normable : f.hom.Normable :=
  f.hom.normable_of_connected

public lemma Base.euler_prime (B : Base) {p : ℕ} [Fact p.Prime] (hp : p = B.p)
    (g : B.X ⟶ Sp (ZMod p)) (M : B.X.Mod) :
    M.euler g = B.deg * M.euler B.π := by
  subst p
  let : Algebra (ZMod B.p) B.k := (ZMod.castHom (dvd_refl _) _).toAlgebra
  have a : g = B.π ≫ Sp.map (algebraMap _ _) :=
    by
      apply (ΓSpec.adjunction.homEquiv _ _).symm.injective
      apply Quiver.Hom.unop_inj
      apply CommRingCat.hom_ext
      exact Subsingleton.elim (α := ZMod B.p →+* _) _ _
  have d : B.deg = Module.finrank (ZMod B.p) B.k := by
    rw [Base.deg, Base.q, Module.natCard_eq_pow_finrank (K := ZMod B.p), Nat.card_zmod,
      Nat.log_pow B.prime.one_lt]
  rw [a, M.euler_restrict, d]

include f in
public lemma BaseCover.p_eq : C.p = B.p :=
  CharP.eq B.K (charP_of_injective_ringHom f.map.injective _) inferInstance

lemma BaseCover.euler_fwd {M : B.X.Mod} (h : M.QC) :
    (C.deg : ℤ) * (M.fwd f.hom).euler C.π = B.deg * M.euler B.π := by
  rw [← C.euler_prime rfl (C.π ≫ Sp.map (ZMod.castHom (dvd_refl _) C.k)),
    ModSh.euler_fwd _ h, B.euler_prime f.p_eq]

lemma Base.deg_detPic (B : Base) {M : B.X.Mod} {d : ℕ} (h : M.VBOfRank d) :
    B.absDeg M.detPic = B.deg * (M.euler B.π - d * B.X.𝒪.self.euler B.π) := by
  obtain ⟨L, ⟨e⟩⟩ := h.exists_det_line
  rw [h.detPic_eq e, Base.absDeg, Scheme.Pic.degree_pic, h.degree_det_line _
    B.krullDim_eq_one.le (fun x => (B.π.smoothAt x).isRegularLocalRing) e]
  rfl

public theorem BaseCover.degQ_picNorm (x : B.X.Pic) :
    C.degQ (f.hom.picNorm x) = B.degQ x := by
  obtain ⟨d, hd⟩ := f.normable.rank
  let c : ℤ := B.deg * (1 : B.X.Line).euler B.π -
    C.deg * ((d * 1 : ℕ) * C.X.𝒪.self.euler C.π)
  have a (y : B.X.Pic) :
      C.degQ (y.rep.toMod.fwd f.hom).detPic = B.degQ y + c := by
    rw [← C.absDeg_rat, ← B.absDeg_rat, ← Int.cast_add]
    congr 1
    rw [C.deg_detPic (y.rep.vbOfRank.fwd f.hom hd), mul_sub, f.euler_fwd y.rep.vbOfRank.fp.qc]
    unfold Base.absDeg
    have : y.degree B.π = y.rep.degree B.π := by
      rw [← Scheme.Pic.degree_pic, B.X.pic_rep]
    rw [this, LineBundle.degree]
    change _ = _ * (y.rep.toMod.euler B.π - _) + _
    dsimp only [c]
    ring
  rw [Scheme.Hom.picNorm, map_sub, a, a, map_zero, zero_add, add_sub_cancel_right]

end OAI.AlgebraicGeometry.FunctionFieldBSD

end

/-!
# Norm of a pair line

For two Weil restrictions along the same finite locally free constant-rank map,
we norm pair classes on the original groups to pair classes on the restricted groups.
This preserves duality for abelian schemes in the étale case (over integral regular base),
as seen on geometric fibers where the classes are product pairs. Biadditivity is
detected on the geometric generic fiber.
-/

noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRes

variable {X Y T U : Scheme.{0}} {f : Y ⟶ X} {t : T ⟶ X} {u : U ⟶ Y} {g : U ⟶ T}
  {R S : AGp X} {A D : AGp Y}

@[expose] public def IsNorm (r : WeilRes f R A) (s : WeilRes f S D)
    (P : A.Bi D) (Q : R.Bi S) : Prop :=
  ∀ {T U : Scheme} {t : T ⟶ X} {u : U ⟶ Y} {g : U ⟶ T}
    (sq : IsPullback g u t f) (x : Sec R t) (y : Sec S t),
    Q.eval x y = g.picNorm (P.eval (r.proj g sq.w x) (s.proj g sq.w y))

public lemma exists_norm (r : WeilRes f R A) (s : WeilRes f S D)
    (h : f.Normable) (P : A.Bi D) :
    ∃ Q, IsNorm r s P Q := by
  let Z := R.prod S
  let c := IsPullback.of_hasPullback Z.alg.π f
  refine ⟨(pullback.fst Z.alg.π f).picNorm
    (P.eval (r.proj _ c.w (Sec.map (R.fst S) (Sec.identity _)))
      (s.proj _ c.w (Sec.map (R.snd S) (Sec.identity _)))), ?_⟩
  intro T U t u g sq x y
  let a := (x.tup y).hom
  have e : a ≫ Z.alg.π = t := (x.tup y).over
  let b := pullback.lift (g ≫ a) u (by rw [Category.assoc, e, sq.w])
  have d : b ≫ pullback.snd _ _ = u := pullback.lift_snd ..
  have l : IsPullback g b a (pullback.fst Z.alg.π f) :=
    .of_bot (by rw [d,e]; exact sq) (pullback.lift_fst ..).symm c
  rw [AGp.Bi.eval, (h.base c).picNorm_base l, P.picMap_eval _ _ _ d,
    ← r.natural c.w sq.w e d l.w, ← s.natural c.w sq.w e d l.w]
  dsimp only [a]
  rw [Sec.pull_map, Sec.pull_map, Sec.pull_identity, Sec.map_fst_tup, Sec.map_snd_tup]

variable {r : WeilRes f R A} {s : WeilRes f S D} {P : A.Bi D} {Q : R.Bi S}

public lemma IsNorm.base (h : IsNorm r s P Q)
    {R' S' : AGp T} {A' D' : AGp U}
    {r' : WeilRes g R' A'} {s' : WeilRes g S' D'}
    {c : AGp.Cart t R' R} {e : AGp.Cart t S' S}
    {a : AGp.Cart u A' A} {d : AGp.Cart u D' D}
    (hr : Compatible r' r c a) (hs : Compatible s' s e d) :
    IsNorm r' s' (P.base a d) (Q.base c e) := by
  intro _ _ _ _ _ sq x y
  rw [Q.eval_base _ _ rfl, h (sq.paste_vert hr.pb), P.eval_base _ _ rfl,
    hr.proj rfl, hs.proj rfl]

public lemma IsNorm.origin (h : IsNorm r s P Q) :
    (R.prod S).origin Q = f.picNorm ((A.prod D).origin P) := by
  rw [Q.origin_eq, P.origin_eq, h (IsPullback.of_vert_isIso
    ⟨show f ≫ 𝟙 X = 𝟙 Y ≫ f by simp⟩), map_zero, map_zero]

variable [Etale f] {I : Type} [Fintype I] {v : I → (T ⟶ Y)}

public lemma IsNorm.eval_sheets (h : IsNorm r s P Q)
    (k : Res.Sheets f t v) (w : ∀ i, 𝟙 _ ≫ t = v i ≫ f) (x : Sec R t) (y : Sec S t) :
    Q.eval x y = ∑ i, P.eval (r.proj _ (w i) x) (s.proj _ (w i) y) := by
  let p := IsPullback.of_hasPullback t f
  let j (i) := pullback.lift _ _ (w i)
  have e (i) : j i ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst ..
  have d (i) : j i ≫ pullback.snd _ _ = v i := pullback.lift_snd ..
  obtain ⟨_, m⟩ := k.disjoint_cover p j e d
  rw [h p, Scheme.Hom.picNorm_split j e m]
  exact Finset.sum_congr rfl fun i _ => by
    rw [P.picMap_eval _ _ _ (d i), r.pull_proj, s.pull_proj, r.proj_congr (e i), s.proj_congr (e i)]

public lemma IsNorm.base_sheets (h : IsNorm r s P Q) (k : Res.Sheets f t v)
    {R' S' : AGp T} {A' D' : I → AGp T}
    (c : AGp.Cart t R' R) (e : AGp.Cart t S' S)
    (a : ∀ i, AGp.Cart (v i) (A' i) A)
    (d : ∀ i, AGp.Cart (v i) (D' i) D) :
    Q.base c e = ∑ i, (P.base (a i) (d i)).pull
      (r.projection c (a i) (k.over i)) (s.projection e (d i) (k.over i)) := by
  apply AGp.Bi.ext
  intro _ b x y
  rw [Q.eval_base _ _ rfl, AGp.Bi.eval_sum,
    h.eval_sheets (k.comp b) (fun i => by rw [Category.assoc, Category.id_comp, k.over])]
  exact Finset.sum_congr rfl fun i _ => by
    rw [AGp.Bi.eval_pull, P.eval_base _ _ rfl, r.projection_map, s.projection_map]

public lemma product_sheets (r : WeilRes f R A) (k : Res.Sheets f t v)
    {R' : AGp T} {A' : I → AGp T}
    (c : AGp.Cart t R' R) (a : ∀ i, AGp.Cart (v i) (A' i) A) :
    AGp.IsProductFamily (fun i => r.projection c (a i) (k.over i)) := by
  classical
  let p : OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.ProductAV A' := ⟨_,_,r.bijective_projections k c a⟩
  exact ⟨p.ιHom, p.ιHom_π, fun _ _ => p.ιHom_π_of_ne, p.total⟩

variable [IsFinite f] [AGp.DualTheory]

public lemma IsNorm.geom (h : IsNorm r s P Q)
    (hr : R.AbVar) (hs : S.AbVar) (hp : A.DualPair D P)
    {k : Type} [Field k] [IsAlgClosed k] {b : Sp k ⟶ X} {R' S' : AGp (Sp k)}
    (c : AGp.Cart b R' R) (e : AGp.Cart b S' S) :
    R'.IsDual S' (Q.base c e) := by
  obtain ⟨ι,_,w,l⟩ := Res.sheets_geom f b
  rw [h.base_sheets l c e (fun _ => A.cart _) (fun _ => D.cart _)]
  exact AGp.DualTheory.product (hr.of_cart c) (hs.of_cart e) _
    (fun i => hp.fiber ..) _ _ (r.product_sheets l ..) (s.product_sheets l ..)

end OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRes

/-! ## Detection over fields -/

namespace AlgebraicGeometry

variable {X Y : Scheme.{0}} {k K : Type} [Field k] [Field K] {f : X ⟶ Sp k}
  {g : Y ⟶ Sp K} {p : Y ⟶ X} {b : Sp K ⟶ Sp k}

private lemma line_trivial (f : X ⟶ Sp k) [UniversallyClosed f] [IsIntegral X] (L : X.Line)
    (hl : L.GloballyGenerated) (hi : (L⁻¹).GloballyGenerated) :
    X.pic L = 0 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨s,hs,hxs⟩ := hl x
  obtain ⟨t,ht,hxt⟩ := hi x
  have e : (1 : X.Line).Reg (s*t) := by simpa using hs.mul ht
  have w : X.RegOn (⊤ : X.Opens) (s*t) := (e.regOn _).scheme
  have a : IsUnit (w.sectionOf) := by
    refine Exists.elim ((isField_of_universallyClosed k f).mul_inv_cancel ?_) IsUnit.of_mul_eq_one
    intro z
    have r := w.germOs_sectionOf x trivial
    rw [z, map_zero] at r
    exact (hxs.mul hxt).ne_zero r.symm
  have u : IsUnit s := Pi.isUnit_iff.mpr fun y => isUnit_of_mul_isUnit_left (y := t y) (by
    change IsUnit ((s*t) y)
    rw [← w.germOs_sectionOf y trivial]
    exact a.map _)
  rw [LineBundle.Reg.eq_principalLine (u := u.unit) hs, X.pic_principalLine]

/-- Pic injects into Pic of field extension on integral proper varieties. -/
public theorem Scheme.Hom.picMap_injective_field [IsProper f] [IsIntegral X]
    (sq : IsPullback p g f b) : Function.Injective p.picMap := by
  have := f.noetherian_dom
  have gen (L : X.Line) (h : p.picMap (X.pic L) = 0) : L.GloballyGenerated :=
    LineBundle.globallyGenerated_of_baseChange sq
      ((Y.pic_eq_zero.mp h).globallyGenerated_iff.mpr LineBundle.globallyGenerated_one)
  apply (injective_iff_map_eq_zero p.picMap).mpr
  intro z hz
  obtain ⟨L,rfl⟩ := X.pic_surjective z
  exact line_trivial f L (gen _ hz) (gen _ (by simp [hz]))

end AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {k K : Type} [Field k] [Field K] {b : Sp K ⟶ Sp k}
  {A D : AGp (Sp k)} {A' D' : AGp (Sp K)}

public lemma Cart.detects_field (a : Cart b A' A) (h : A.AbVar) :
    a.Detects := by
  have := h.proper
  obtain ⟨⟨_,_⟩,_⟩ := h
  have := GeometricallyConnected.connectedSpace_of_subsingleton A.alg.π
  have := A.alg.π.isIntegral_of_smooth
  exact fun _ _ e _ => Scheme.Hom.picMap_injective_field a.alg.pb e

public lemma IsDual.desc_field [DualTheory] (ha : A.AbVar) (hd : D.AbVar)
    (P : A.Bi D) (a : Cart b A' A) (d : Cart b D' D)
    (h : A'.IsDual D' (P.base a d)) :
    A.IsDual D P := by
  have := (Sp k).pic_subsingleton
  exact DualTheory.descent ha hd (IsBi.of_detects
    (Cart.detects_field _ ((ha.prod ha).prod hd)) (Cart.detects_field _ ((hd.prod hd).prod ha))
    P (Subsingleton.elim ..) h.bi) a d h

end OAI.NumberTheory.Transcendence.AGp

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {A D : AGp S}

/-- With the class normalized at zero, relative duality may be checked on
geometric fibers over a regular integral base. -/
public theorem DualPair.of_geom [DualTheory]
    [AlgebraicGeometry.IsNoetherian S] [IsIntegral S]
    (reg : ∀ x, IsRegularLocalRing (S.Os x))
    (ha : A.AbVar) (hd : D.AbVar) (P : A.Bi D) (z : (A.prod D).origin P = 0)
    (h : ∀ {k : Type} [Field k] [IsAlgClosed k] {b : Sp k ⟶ S} {A' D' : AGp (Sp k)}
      (a : Cart b A' A) (d : Cart b D' D),
      A'.IsDual D' (P.base a d)) :
    A.DualPair D P := by
  have g {k : Type} [Field k] {b : Sp k ⟶ S} {A' D' : AGp (Sp k)}
      (a : Cart b A' A) (d : Cart b D' D) :
      A'.IsDual D' (P.base a d) := by
    let l := Sp.map (algebraMap k (AlgebraicClosure k))
    apply IsDual.desc_field (ha.of_cart a) (hd.of_cart d) _ (A'.cart l) (D'.cart l)
    rw [← Bi.base_comp]
    exact h _ _
  refine ⟨ha,hd,?_,g⟩
  let u : Sp S.functionField ⟶ S := S.fromSpecStalk (genericPoint S)
  have : Flat u := inferInstanceAs (Flat (S.fromSpecStalk _))
  have : Mono u := inferInstanceAs (Mono (S.fromSpecStalk _))
  exact IsBi.vertical reg (A.cart u) (D.cart u) ha.toGood hd.toGood P z (g _ _).bi

end OAI.NumberTheory.Transcendence.AGp

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRes

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] [IsIntegral X]
  {f : Y ⟶ X} [IsFinite f] [Etale f]
  {R S : AGp X} {A D : AGp Y}
  {r : WeilRes f R A} {s : WeilRes f S D}
  {P : A.Bi D} {Q : R.Bi S}

public theorem IsNorm.dual [AGp.DualTheory] (h : IsNorm r s P Q)
    (reg : ∀ x, IsRegularLocalRing (X.Os x))
    (hr : R.AbVar) (hs : S.AbVar) (hp : A.DualPair D P) :
    R.DualPair S Q :=
  .of_geom reg hr hs Q
    (by rw [h.origin, hp.bi.origin, Scheme.Hom.picNorm_zero])
    (h.geom hr hs hp)

end OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRes
