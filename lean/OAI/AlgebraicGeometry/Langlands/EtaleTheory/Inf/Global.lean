module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Torsion
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.CohomPush
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Descent
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Generic
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Localization
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.ChartFin
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RingSpec

/-! # Generic isogeny: global criterion -/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space

variable {X Y : Spc} {p : ℕ}



variable {R : Type} [CommRing R] {u : Y ⟶ spec R}

lemma global_faint {F : Coeff Y} (hy : Proper u) (d : F.Descent zariski)
    (h : ∀ {A : Type} [CommRing A] (x : spec A ⟶ Y), Faint p (F.val x)) :
    Faint p F.Ob := by
  have := hy.finiteType.locallyFiniteType.representable.scheme
  have ha : IsAffine (spec R) := .spec _
  have := (hy.finiteType.quasiCompact.isQuasiCompact ha.isQuasiCompact).compact
  obtain ⟨n,c,hc⟩ := Chart.fin_cover Y
  let P : Family Y := ⟨ULift (Fin n), fun i ↦ Spec (c i.down).A, fun i ↦ (c i.down).ι⟩
  have cov : P.Cover zariski := by
    refine ⟨fun i ↦ zarChart (c i.down).openImm, ?_⟩
    intro K x
    change GeoFld at K
    change spec K ⟶ Y at x
    let t := ptSpec (.of ℤ K)
    obtain ⟨i,hi⟩ := hc (ptMap x (t.symm ⊥))
    refine ⟨⟨i⟩,(c i).openImm.exists_lift x ?_⟩
    rintro _ ⟨z,rfl⟩
    rw [(c i).range_ptMap,t.injective.subsingleton.elim z (t.symm ⊥)]
    exact hi
  have am (m : ℕ) (w : P.Word (m+1)) : IsAffine (P.meet w) := by
    induction m with
    | zero => exact (IsAffine.spec _).of_iso (asIso (P.π w 0)).symm
    | succ m ih =>
      have a : Affine (P.u (w 0)) := .of_comp ((IsAffine.spec _).affine ha _) hy.separated
      exact (a.base (P.step w)).isAffine (ih _)

  have : Finite P.I := inferInstanceAs (Finite (ULift (Fin n)))
  have fd : F.Desc P := d (𝟙 Y) cov
  apply faint_desc fd
  intro m w i
  obtain ⟨A,_,⟨e⟩⟩ := spec.aff (am m w)
  have q := Cx.Hom.qi_of_bijective _ (F.res_bijective e.hom (u:=P.base w) rfl)
  exact Dimmed.sub _ (q i).1 (h _ i)

private lemma commute (F : Coeff Y) (f : X ⟶ Y)
    {U V : Spc} {x : U ⟶ Y} {a : V ⟶ X} {b : V ⟶ U}
    (w : a ≫ f = b ≫ x) :
    ((F.pull f).pushRes f x a b w).comp ((F.intoPush f).app x) = F.res b w.symm := by
  ext i z
  exact F.res_res (pb.snd ..) (pb.lift a b w) (pb.condition f x).symm rfl i z

lemma global (F : Coeff Y) (f : X ⟶ Y)
    (hy : Proper u) (d : F.Descent zariski)
    (h : ∀ {A : Type} [CommRing A] (x : spec A ⟶ Y),
      ∃ (V : Spc) (a : V ⟶ X) (b : V ⟶ spec A), IsPullback a b f x ∧
      Isogeny p (F.r x b)) :
    Isogeny p (F.ρ f) := by
  apply (iso_post (Cx.Hom.qi_of_bijective _ ((F.pull f).pushX_bijective f))).mp
  rw [show ((F.pull f).pushX f).comp _ = (F.intoPush f).atX from Cx.Hom.ext (funext fun i ↦
    AddMonoidHom.ext fun z ↦ (F.intoPush_atX f i z).symm), isogeny_iff]
  apply global_faint hy (Coeff.descent_fiber (F.intoPush f) d ((d.pull f).push f))
  intro A _ x
  apply (isogeny_iff ((F.intoPush f).app x)).mp
  obtain ⟨V,a,b,e,hb⟩ := h x
  apply (iso_post (Cx.Hom.qi_of_bijective _ ((F.pull f).pushRes_bijective f e))).mp
  rw [commute]
  exact (show ∀ {a' : V ⟶ Y} (w : b ≫ x = a'), Isogeny p (F.res b w) from
    by rintro _ rfl; exact hb) _


section
variable {A B : Type} [CommRing A] [CommRing B]
  (s : R) (d : ℕ) (x : R →+* A) (f : A →+* B)

lemma gr_iso (h : Frac f (p:A)) : Isogeny p ((gr s d).r x f) := by
  intro i
  obtain ⟨u,v⟩ := localization s d x (f.comp x) f (fun _ ↦ rfl) (p:A) h i
  simp only [map_natCast, ← Nat.cast_pow, AddMonoid.End.natCast_apply] at u v
  exact ⟨v,u⟩

lemma zero_H : (box s 0 x).Acyclic := by
  intro i
  constructor
  intro a b
  induction a using Cx.induction
  induction b using Cx.induction
  exact Cx.cls_congr _ ((entry ..).injective (Subsingleton.elim ..))

lemma coeff_iso (h : Frac f (p:A)) : Isogeny p ((coeff s d).r x f) := by
  induction d with
  | zero =>
    intro i
    exact ⟨fun _ _ ↦ ⟨0, (zero_H s x i).elim ..⟩, fun _ ↦ ⟨0,0,(zero_H s (f.comp x) i).elim ..⟩⟩
  | succ d ih =>
    exact isogeny_ext (ses s d x) (ses s d (f.comp x))
      ((injectGr s d).natural x f) ((dropGr s d).natural x f)
      (gr_iso s d x f h) ih

lemma inj_r (D : AffCoeff R) (i z) :
    (D.inj (f.comp x)).f i ((D.r x f).f i z) =
      (D.extend.r (sp x) (sp f)).f i ((D.inj x).f i z) := by
  apply (D.ev_bijective (f.comp x) i).1
  erw [D.ev_inj, ← D.ev_r,D.ev_inj]

lemma Z_iso (H : AffineAPI) (h : Frac f (p:A)) :
    Isogeny p ((Z s d).r (sp x) (sp f)) := by
  refine iso_square ?_ (H s d x) (H s d (f.comp x)) (coeff_iso s d x f h)
  ext i z
  let r := ((coeff s d).extend.unit zariski)
  exact (congrArg ((r.app (sp (f.comp x))).f i) (inj_r x f (coeff s d) i z)).trans
    (r.natural (sp x) (sp f) i _).symm

lemma Z_iso' (H : AffineAPI) (h : Frac f (p:A)) (z : spec A ⟶ spec R) :
    Isogeny p ((Z s d).r z (sp f)) := by
  obtain ⟨y,rfl⟩ := spec.sp_surjective z
  exact Z_iso s d y f H h

end



section
variable {L : Type} [CommRing L] [Algebra R L]
    [IsLocalization.Away (p:R) L]

abbrev ca {B : Type} [CommRing B] (φ : R →+* B) :
    CommAlgCat.of ℤ R ⟶ .of ℤ B :=
  CommAlgCat.ofHom φ.toIntAlgHom

include R in
lemma away_unit : IsUnit (p : L) := by
  simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S:=L) (p:R)

include p

lemma away_epi : Epi (ca (algebraMap R L)) where
  left_cancellation {T} u v e := by
    have e' : u.hom.toRingHom = v.hom.toRingHom :=
      IsLocalization.ringHom_ext (Submonoid.powers (p:R)) (congrArg (·.hom.toRingHom) e)
    ext
    exact DFunLike.congr_fun e' _

lemma away_lift {T : CommAlgCat.{0} ℤ} (u : CommAlgCat.of ℤ R ⟶ T) (h : IsUnit (p:T)) :
    ∃ v, ca (algebraMap R L) ≫ v = u := by
  let h' : IsUnit (u.hom.toRingHom p) := by rw [map_natCast]; exact h
  let v : L →+* T := IsLocalization.Away.lift (p:R) h'
  refine ⟨CommAlgCat.ofHom { __ := v, commutes' := ?_ },?_⟩
  · intro z
    simp
  · ext x
    exact IsLocalization.Away.lift_eq (p:R) h' x

end

lemma away_pb {L A B : Type} [CommRing L] [Algebra R L] [IsLocalization.Away (p:R) L]
    [CommRing A] [CommRing B] [Algebra A B] [IsLocalization.Away (p:A) B]
    (z : spec A ⟶ spec R) :
    ∃ j, IsPullback j (sp (algebraMap A B)) (sp (algebraMap R L)) z := by
  obtain ⟨x,rfl⟩ := spec.sp_surjective z
  obtain ⟨g,e⟩ := away_lift (L:=L) (p:=p) (ca x ≫ ca (algebraMap A B))
    (away_unit (L:=B) (R:=A))
  suffices IsPushout (ca (algebraMap R L)) (ca x) g (ca (algebraMap A B)) from ⟨_,this.spec⟩
  have : Epi (ca (algebraMap A B)) := away_epi (p:=p)
  have : Epi (ca (algebraMap R L)) := away_epi (p:=p)
  apply IsPushout.mk' e (fun _ _ _ _ h ↦ (cancel_epi _).mp h)
  intro T u v h
  have ht : IsUnit (p:T) := by
    simpa only [map_natCast] using IsUnit.map u.hom.toRingHom
      (away_unit (R:=R) (L:=L) (p:=p))
  obtain ⟨w,d⟩ := away_lift (L:=B) v ht
  exact ⟨w,(cancel_epi (ca (algebraMap R L))).mp
    (by rw [← Category.assoc,e,Category.assoc,d,h]),d⟩

open Period (Inte)

public theorem genericProof (H : AffineAPI) (p : ℕ) [Fact p.Prime] : GenericIso p := by
  intro X Y u v f hp sq w d i
  let h := u ≫ sp (Period.coeff p)
  suffices s : Isogeny p (((Z 0 d).pull h).ρ f) by
    exact (show ∀ {z} (e : f ≫ h = z), Isogeny p ((Z 0 d).res f e) from
      by rintro _ rfl; exact s) w i
  exact global _ _ hp ((Coeff.descent_derived ..).pull h) (by
    intro A _ x
    have := generic_away p
    let B := Localization.Away (p:A)
    let b := sp (algebraMap A B)
    obtain ⟨j,t⟩ := away_pb (p:=p) (L:=QpBar p) (B:=B) (x ≫ u)
    have e : j ≫ sp (generic p) = (b ≫ x) ≫ u := t.w
    refine ⟨_,sq.flip.lift _ _ e,b,.of_right ?_ (sq.flip.lift_snd ..) sq.flip, ?_⟩
    · rw [sq.flip.lift_fst]
      exact t
    · exact Z_iso' 0 d _ H (Frac.away _) (x ≫ h))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf
