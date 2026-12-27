module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Ribbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Patch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.LocalYoneda
import Mathlib.Algebra.QuadraticAlgebra.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent

/-!
# The affine double chart presentations

Over a base chart we show the two double charts are themselves
affine, with quadratic coördinate ring. We obtain this by giving
the isomorphism on local points.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Ribbon

open CategoryTheory BSD.Common BSD.Plate
open PathMark Fabric

variable {R S : Type} [CommRing R] [CommRing S]

section Quad

open Polynomial

variable (V : WeierstrassCurve R) (j : Bool)

private abbrev B :=
  QuadraticAlgebra R[X] (Pew.rhs (V.map C) j X) 0

private abbrev baseMap : R →+* B V j :=
  (algebraMap R[X] (B V j)).comp C

private abbrev var : B V j :=
  algebraMap R[X] _ X

private abbrev gen : B V j := QuadraticAlgebra.omega

private lemma finiteBase : (baseMap V j).FiniteType :=
  RingHom.FiniteType.comp
    (RingHom.finiteType_algebraMap.mpr inferInstance)
    (RingHom.finiteType_algebraMap.mpr inferInstance)

private lemma base_pair :
    Function.Bijective (pairing (baseMap V j) (var V j) (gen V j)) := by
  have h : eval₂RingHom (baseMap V j) (var V j) = algebraMap R[X] (B V j) := by
    apply Polynomial.ringHom_ext
    · intro x; rw [coe_eval₂RingHom,eval₂_C]; rfl
    · rw [coe_eval₂RingHom,eval₂_X]
  have k : pairing (baseMap V j) (var V j) (gen V j) = fun p => ⟨p.1,p.2⟩ := by
    ext1 p
    simp only [pairing, ← coe_eval₂RingHom, h]
    rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def,mul_comm]
  rw [k]
  exact (show R[X] × R[X] ≃ B V j from ⟨_,fun z => (z.re,z.im),fun _ => rfl,fun _ => rfl⟩).bijective

variable {V j}

private lemma gen_square (f : B V j →+* S) :
    f (gen V j)^2 = Pew.rhs (V.map (f.comp (baseMap V j))) j (f (var V j)) := by
  let i := f.comp (algebraMap R[X] (B V j))
  rw [sq, ← map_mul, QuadraticAlgebra.omega_mul_omega_eq_add, zero_smul,add_zero,
    ← Algebra.algebraMap_eq_smul_one]
  exact Pew.map_rhs _ _ _ i

private lemma exists_hom (g : R →+* S) (t e : S) (h : e^2 = Pew.rhs (V.map g) j t) :
    ∃ f : B V j →+* S, f.comp (baseMap V j) = g ∧ f (var V j) = t ∧ f (gen V j) = e := by
  let := (eval₂RingHom g t).toAlgebra
  let i := algebraMap R[X] S
  have k : i.comp C = g := RingHom.ext fun _ => eval₂_C ..
  have k' : i X = t := eval₂_X ..
  have sqr : e*e = Pew.rhs (V.map C) j X • (1:S) + (0:R[X]) • e := by
    rw [zero_smul,add_zero, ← Algebra.algebraMap_eq_smul_one,Pew.map_rhs]
    change _ = Pew.rhs (V.map (i.comp C)) j (i X)
    rw [k,k', ← sq,h]
  let f : B V j →ₐ[R[X]] S := QuadraticAlgebra.lift ⟨e,sqr⟩
  exact ⟨f.toRingHom, RingHom.ext fun r => (f.commutes (C r)).trans (DFunLike.congr_fun k r),
    (f.commutes X).trans k', congrArg Subtype.val (QuadraticAlgebra.lift.symm_apply_apply ⟨e,sqr⟩)⟩

private lemma hom_ext {f g : B V j →+* S} (h : f.comp (baseMap V j) = g.comp (baseMap V j))
    (v : f (var V j) = g (var V j)) (e : f (gen V j) = g (gen V j)) : f=g := by
  have k : f.comp (algebraMap R[X] _) = g.comp (algebraMap R[X] _) :=
    Polynomial.ringHom_ext (DFunLike.congr_fun h) v
  ext1 ⟨x,y⟩
  rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def,map_add,map_add,map_mul,map_mul]
  exact congr($(DFunLike.congr_fun k x) + $(DFunLike.congr_fun k y) * $e)

end Quad

open AlgebraicGeometry BSD.Common.Sch

variable {X Z : QP ℚ} {q : X ⟶ Z} (r : Ribbon q) (c : Z.space.AffChart) (j : Bool)

private abbrev U : X.space.OpenSub :=
  ((OpenSub.ofOpens c.opens).pull q.hom) ⊓
    ((OpenSub.ofOpens (PS.aff ℚ j).opens).pull r.line.hom)

private abbrev M := baseMap (r.W c.pt) j
private abbrev a := (M r c j).comp c.a
private abbrev t := var (r.W c.pt) j
private abbrev e := gen (r.W c.pt) j
private abbrev Y := spec (a r c j)

private lemma contains {b : ℚ →+* R} (x : X.space.pt b) :
    (U r c j).contains x ↔
      c.contains (q.hom.app b x) ∧ PS.Point.InChart (r.line.hom.app b x) j := by
  rw [← PS.aff_contains ℚ, U, OpenSub.contains_inf]
  rfl

private def Match {b : ℚ →+* R} (x : X.space.pt b) (f : (Y r c j).pt b) : Prop :=
  Z.space.map (f.val.comp (M r c j)) f.property c.pt = q.hom.app b x ∧
    r.At x j (f.val (t r c j)) (f.val (e r c j))

private lemma exists_match [IsLocalRing R] {b : ℚ →+* R} (x : (U r c j).obj.pt b) :
    ∃ f, Match r c j x.val f := by
  obtain ⟨cz,hi⟩ := (contains ..).mp x.property
  obtain ⟨u,g,h⟩ := r.exists_at hi
  have hs : g^2 = Pew.rhs ((r.W c.pt).map (c.lift cz)) j u := by
    rw [r.W_map _ (c.lift_a cz),c.map_lift cz]; exact h.square
  obtain ⟨f,k,rfl,rfl⟩ := exists_hom _ _ _ hs
  have w : f.comp (a r c j) = b := (congr($(k).comp c.a)).trans (c.lift_a cz)
  exact ⟨⟨f,w⟩,(Z.space.map_congr k c.pt).trans (c.map_lift cz),h⟩

private lemma exists_matched [IsLocalRing R] {b : ℚ →+* R} (f : (Y r c j).pt b) :
    ∃ x : (U r c j).obj.pt b, Match r c j x.val f := by
  have k := gen_square f.val
  rw [r.W_map (f.val.comp (baseMap _ j)) (show (f.val.comp _).comp c.a = b from f.property)] at k
  obtain ⟨x,hx,h⟩ := r.make _ k
  exact ⟨⟨x,(contains ..).mpr ⟨by rw [hx]; exact c.contains_map_pt ..,h.inChart⟩⟩,
    hx.symm,h⟩

variable {r c j} {b : ℚ →+* R} {x x' : X.space.pt b} {f g : (Y r c j).pt b}

private lemma Match.map (h : Match r c j x f) {d : ℚ →+* S} (i : R →+* S) (w : i.comp b = d) :
    Match r c j (X.space.map i w x) ((Y r c j).map i w f) :=
  ⟨by rw [q.hom.naturality, ← h.1,map_map]; rfl,h.2.map i w⟩

private lemma Match.unique (h : Match r c j x f) (k : Match r c j x g) : f=g :=
  Subtype.ext (hom_ext (c.map_inj (h.1.trans k.1.symm)) (h.2.unique k.2).1 (h.2.unique k.2).2)

private lemma Match.point (h : Match r c j x f) (k : Match r c j x' f) : x=x' :=
  h.2.point k.2 (h.1.symm.trans k.1)

variable (r c j)

private lemma model_iso :
    ∃ F : (U r c j).obj ≅ Y r c j, ∀ {R : Type} [CommRing R] [IsLocalRing R]
      (b : ℚ →+* R) (x : (U r c j).obj.pt b), Match r c j x.val (F.hom.app b x) := by
  have : LocallyOfFiniteType (Y r c j).scheme.hom :=
    (prop_model_iff (@LocallyOfFiniteType) (Y r c j).model (specModel _)).mpr
      (HasRingHomProperty.Spec_iff.mpr ((finiteBase _ _).comp c.finiteType))
  have : IsSeparated (Y r c j).scheme.hom :=
    (prop_model_iff (@IsSeparated) (Y r c j).model (specModel _)).mpr
      (inferInstanceAs (IsSeparated (Spec.map _)))
  have : IsSeparated (U r c j).obj.scheme.hom := by
    rw [← Over.w (U r c j).ι.scheme]
    infer_instance
  have : LocallyOfFiniteType (U r c j).obj.scheme.hom := by
    rw [← Over.w (U r c j).ι.scheme]
    infer_instance
  let s : Sketch (U r c j).obj (Y r c j) := {
    apply := fun _ x => (exists_match _ _ _ x).choose
    natural := fun i w x =>
      (exists_match _ _ _ _).choose_spec.unique ((exists_match _ _ _ x).choose_spec.map i w) }
  have hs {R} [CommRing R] [IsLocalRing R] (b : ℚ →+* R) (x) :
      Match r c j x.val (s.apply b x) :=
    (exists_match _ _ _ _).choose_spec
  obtain ⟨F,k⟩ := s.realize_iso fun b => by
    constructor
    · intro x y e'
      exact Subtype.ext ((hs b x).point (by rw [e']; exact hs ..))
    · intro f
      obtain ⟨x,h⟩ := exists_matched _ _ _ f
      exact ⟨x,(hs _ x).unique h⟩
  exact ⟨F,fun b x => by rw [k]; exact hs ..⟩

/-! ### Anti-invariant section -/

private abbrev FitsEta (x : X.space.All) (g : ℂ) : Prop :=
  ∀ {i v y}, r.At x.pt i v y → y*(u r.line i x)^2 = g

private lemma at_u (x : X.space.All) {v y} (h : r.At x.pt j v y) :
    u r.line j x ≠ 0 ∧ u r.line (!j) x = v * u r.line j x := by
  have c := coords (r.line.hom.allApp x)
  refine ⟨isUnit_iff_ne_zero.mp ((c.inChart_iff j).mp h.inChart),?_⟩
  simpa [mul_comm] using c.cross h.coords (!j) j

private lemma eta_exists (x : X.space.All) : ∃ g, FitsEta r x g := by
  obtain ⟨i,v,y,h⟩ := r.cover x.pt
  refine ⟨y*(u r.line i x)^2, ?_⟩
  intro j w z k
  by_cases a : i=j
  · subst j
    rw [(k.unique h).2]
  have b : j=(!i) := by cases i <;> cases j <;> simp_all
  subst j
  obtain ⟨p,rfl'⟩ := at_u _ _ _ h
  have s := (at_u _ _ _ k).2
  rw [Bool.not_not] at s
  have sv : v*w=1 := by
    apply mul_right_cancel₀ p
    linear_combination -s-w*rfl'
  rw [← ((h.change sv).unique k).2,s]; ring

private def eta (x : X.space.All) := (eta_exists r x).choose

private lemma exists_view : Nonempty (Fabric.View q r.line (eta r) c j) := by
  obtain ⟨F,hF⟩ := model_iso r c j
  let v := F.inv ≫ (U r c j).ι
  let d : X.space.AffChart := {
    S := _
    a := a r c j
    pt := v.app _ (specId _)
    openImmersion := by
      rw [probe_app]
      have : IsOpenImmersion v.scheme.left := by
        have := (isIso_scheme_iff F.inv).mpr inferInstance
        rw [scheme_comp,Over.comp_left]; infer_instance
      infer_instance }
  have hom : d.hom = v := ofPt_specId v
  have mv {R} [CommRing R] [IsLocalRing R] (b : ℚ →+* R) (f) :
      Match r c j (v.app b f) f := by
    have h := hF b (F.inv.app b f)
    rw [← comp_app,F.inv_hom_id] at h
    exact h
  have maps : d.MapsTo q.hom c :=
    ((contains ..).mp (F.inv.app _ (specId _)).property).1
  have map : maps.map = M r c j := by
    suffices eq : Z.space.map (M r c j) (show (M r c j).comp c.a = d.a from rfl) c.pt =
        q.hom.app d.a d.pt from
      c.map_inj (maps.app_pt.trans eq.symm)
    apply pt_ext_local
    intro R _ _ i
    rw [map_map, ← q.hom.naturality]
    have k := (mv (i.comp d.a) ((Y r c j).map i rfl (specId _))).1
    rw [v.naturality] at k
    exact k
  have rs (x : X.space.All) (hx : x ∈ d.region) :
      r.At x.pt j (d.value (t r c j) x) (d.value (e r c j) x) := by
    rw [d.value_eq hx,d.value_eq hx]
    have k := (mv x.r ⟨d.lift hx,d.lift_a hx⟩).2
    rw [← hom] at k
    rw [show d.hom.app _ _ = x.pt from d.map_lift hx] at k
    exact k
  refine ⟨⟨d, ?_, maps, t r c j, e r c j, ?_, ?_, ?_⟩⟩
  · intro x
    have a : _ ↔ u r.line j x ≠ 0 :=
      ((coords (r.line.hom.allApp x)).inChart_iff j).trans isUnit_iff_ne_zero
    rw [← a]
    change d.contains x.pt ↔ c.contains (q.hom.app _ x.pt) ∧ PS.Point.InChart (r.line.hom.app _ x.pt) j
    rw [← contains,d.contains_iff_range,hom]
    constructor
    · rintro ⟨f,h⟩
      rw [← h]; exact (F.inv.app _ f).property
    · intro h
      exact ⟨F.hom.app _ ⟨x.pt,h⟩,
        by rw [comp_app,← comp_app F.hom,F.hom_inv_id]; rfl⟩
  · intro x hx
    obtain ⟨p,k⟩ := at_u _ _ _ (rs x hx)
    exact (eq_div_iff p).mpr k.symm
  · intro x hx
    exact (eq_div_iff (pow_ne_zero _ (at_u _ _ _ (rs x hx)).1)).mpr
      ((eta_exists r x).choose_spec (rs x hx))
  · rw [map]; exact base_pair ..

public theorem has_patch {g : X ⟶ X} (h : g ≫ g = 𝟙 X) (hq : g ≫ q = q)
    (hl : g ≫ r.line = r.line)
    (hf : ∀ (a : ℚ →+* ℂ) (x), ∃ i t e, r.At x i t e ∧ r.At (g.hom.app a x) i t (-e)) :
    Nonempty (DoublePatch q r.line g) := by
  refine ⟨⟨eta r,h,hq,hl,?_,fun c i => (exists_view r c i).some⟩⟩
  intro x
  obtain ⟨i,t,e,a,b⟩ := hf _ x.pt
  rw [eta,eta, ← (eta_exists r x).choose_spec a,
    ← (eta_exists r (g.hom.allApp x)).choose_spec b]
  have k : u r.line i (g.hom.allApp x) = u r.line i x :=
    congrArg (psVal i) congr($(hl).hom.allApp x)
  rw [k,neg_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Ribbon
