module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Fam
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Desc

/-!
# Descent for families

We apply the fpqc line descent theorem to normalized families.
Normalized isomorphisms are unique by `Arrow.uniq` in the seed,
yielding the cocycle condition.
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

open Limits

variable {k K : Type} [Field k] [Field K] {X Y : SchFT k} {X' : SchFT K}
  {T U V : Over (Sp k)} {Z : Scheme.{0}}
  {x : star k ⟶ X}
  {Y' : SchFT K} {T' U' : Over (Sp K)} {i : Sp K ⟶ Sp k}

attribute [local implicit_reducible] SFT.prod SFT.baseChange
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli

/-- Descent formulated using the triple product. -/
private lemma triple [FPQC] {A B P Q : Scheme.{0}}
    (f : B ⟶ A) [Flat f] [Surjective f] [QuasiCompact f]
    {p q : P ⟶ B} {u v w : Q ⟶ P}
    (hp : IsPullback p q f f) (hq : IsPullback u v q p)
    (hw : w ≫ p = u ≫ p) (hw' : w ≫ q = v ≫ q)
    (L : B.Line) (δ : P.Rawˣ)
    (he : P.principalLine δ * q.lineMap L = p.lineMap L)
    (coc : unit u δ * unit v δ = unit w δ) :
    ∃ M : A.Line, (f.lineMap M).Isomorphic L := by
  let t := hp.lift _ _ pullback.condition
  have reg : ((pullback.fst f f).lineMap L / (pullback.snd f f).lineMap L).Reg (unit t δ).val := by
    have tp : t ≫ p = _ := hp.lift_fst ..
    have tq : t ≫ q = _ := hp.lift_snd ..
    rw [← tp, ← tq, line_comp, line_comp, ← map_div,
      ← eq_div_iff_mul_eq'.mpr he, ← principal_unit]
    exact Scheme.reg_principalLine _ _
  refine Exists.imp ?_ (FPQC.line f L (unit t δ) reg ?_)
  · rintro M ⟨e,re,-⟩
    exact ⟨e, eq_div_iff_mul_eq'.mp re.eq_principal.symm⟩
  · intro C a b c h k
    have euv : ((pullback.lift a b h) ≫ t) ≫ q =
        ((pullback.lift b c k) ≫ t) ≫ p := by simp [t, pullback.lift_fst, pullback.lift_snd]
    let d := hq.lift _ _ euv
    have du : d ≫ u = _ := hq.lift_fst ..
    have dv : d ≫ v = _ := hq.lift_snd ..
    have dw : d ≫ w = (pullback.lift a c (h.trans k)) ≫ t := by
      apply hp.hom_ext
      · rw [Category.assoc, hw, ← Category.assoc, du]
        simp [t, pullback.lift_fst]
      · rw [Category.assoc, hw', ← Category.assoc, dv]
        simp [t, pullback.lift_snd]
    rw [unit_val, ← raw_comp, ← raw_comp, ← raw_comp, ← du, ← dv, ← dw,
      raw_comp, raw_comp, raw_comp, ← map_mul]
    exact congrArg d.rawMap (congrArg Units.val coc)

private lemma unframe {A B P : Scheme.{0}}
    (f : B ⟶ A) [Flat f] [Surjective f] [QuasiCompact f]
    {p q : P ⟶ B} (hp : IsPullback p q f f)
    (L M : A.Line) (δ : B.Rawˣ)
    (he : B.principalLine δ * f.lineMap L = f.lineMap M)
    (coc : unit p δ = unit q δ) :
    L.Isomorphic M := by
  have h : (f.lineMap (M / L)).Reg δ.val := by
    rw [map_div, ← eq_div_iff_mul_eq'.mpr he]
    exact Scheme.reg_principalLine _ _
  have hh := congrArg (hp.lift _ _ pullback.condition).rawMap (congrArg Units.val coc)
  rw [unit_val, unit_val, ← raw_comp, ← raw_comp, hp.lift_fst, hp.lift_snd] at hh
  obtain ⟨e,re,-⟩ := f.fpqc_frame h hh
  exact ⟨e, eq_div_iff_mul_eq'.mp re.eq_principal.symm⟩

private lemma act_prod (X : SchFT k) {W : Over (Sp k)}
    {p : W ⟶ U} {q : W ⟶ V} {f : U ⟶ T} {g : V ⟶ T} (h : IsPullback p q f g) :
    IsPullback (act X p) (act X q) (act X f) (act X g) := by
  apply IsPullback.of_bot _ _ (act_pb X g)
  · rw [act_snd, act_snd]
    exact (act_pb X p).paste_vert (h.map (Over.forget _))
  · rw [← act_comp, ← act_comp, h.w]

private local instance (f : U ⟶ T) [Flat f.left] : Flat (act X f) :=
  MorphismProperty.of_isPullback (act_pb X f).flip inferInstance

private local instance (f : U ⟶ T) [Surjective f.left] : Surjective (act X f) :=
  MorphismProperty.of_isPullback (act_pb X f).flip inferInstance

private local instance (f : U ⟶ T) [QuasiCompact f.left] : QuasiCompact (act X f) :=
  MorphismProperty.of_isPullback (act_pb X f).flip inferInstance

variable [IsProjective X.π] [Smooth X.π] [ConnectedSpace X.X]

attribute [local instance] fiber_integral

private lemma injective (z : Point X) (f : U ⟶ T)
    [Flat f.left] [Surjective f.left] [QuasiCompact f.left] :
    Function.Injective (Fam.pull (X := X) f) := by
  intro a b h
  obtain ⟨L,hL,rfl⟩ := Fam.rep_norm a z
  obtain ⟨M,hM,rfl⟩ := Fam.rep_norm b z
  rw [Fam.pull_ofLine, Fam.pull_ofLine] at h
  obtain ⟨δ,e⟩ := arrow_exists (hL.pull f) (hM.pull f) h
  refine Fam.of_iso (unframe (act X f) (act_prod X (IsPullback.of_hasPullback f f))
    L M δ e.eqn ?_)
  apply (e.pull _).uniq
  have aux := e.pull (pullback.snd f f)
  rw [← line_comp, ← line_comp, ← act_comp] at aux ⊢
  rwa [pullback.condition]

private lemma surjects [FPQC] (z : Point X) (f : U ⟶ T)
    [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    {p q : V ⟶ U} (hp : IsPullback p q f f)
    (a : Fam X U) (h : Fam.pull p a = Fam.pull q a) :
    ∃ b, Fam.pull f b = a := by
  obtain ⟨L,hL,rfl⟩ := Fam.rep_norm a z
  rw [Fam.pull_ofLine, Fam.pull_ofLine] at h
  obtain ⟨δ,e⟩ := arrow_exists (hL.pull q) (hL.pull p) h.symm
  let u := pullback.fst q p
  let v := pullback.snd q p
  have uv : u ≫ q = v ≫ p := pullback.condition
  let w := hp.lift (u ≫ p) (v ≫ q) (by
    rw [Category.assoc, hp.w, ← Category.assoc, uv,
      Category.assoc, hp.w, ← Category.assoc])
  have hw : w ≫ p = u ≫ p := hp.lift_fst ..
  have hw' : w ≫ q = v ≫ q := hp.lift_snd ..
  suffices ∃ M, ((act X f).lineMap M).Isomorphic L by
    obtain ⟨M,e⟩ := this
    exact ⟨Fam.ofLine M, by rw [Fam.pull_ofLine, Fam.of_iso e]⟩
  refine triple _ (act_prod X hp) (act_prod X (IsPullback.of_hasPullback q p))
    (w := act X w)
    (by rw [← act_comp, hw, act_comp])
    (by rw [← act_comp, hw', act_comp]) L δ e.eqn ?_
  have eu := e.pull u
  have ev := e.pull v
  have ew := e.pull w
  simp only [← line_comp, ← act_comp, uv, hw, hw'] at eu ev ew
  exact (ev.trans eu).uniq ew

lemma based_inj (f : U ⟶ T) [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    {L M : Lines X T} (hL : Based X x L) (hM : Based X x M)
    (h : specializeLine X f L = specializeLine X f M) :
    L = M := by
  apply hL.toFam_ext hM
  apply injective (toOver x) f
  rw [← toFam_specialize, ← toFam_specialize, h]

lemma based_descends [FPQC]
    (f : U ⟶ T) [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    {p q : V ⟶ U} (hp : IsPullback p q f f)
    {L : Lines X U} (hL : Based X x L)
    (h : specializeLine X p L = specializeLine X q L) :
    ∃ M : Lines X T, Based X x M ∧ specializeLine X f M = L := by
  obtain ⟨b,hb⟩ := surjects (toOver x) f hp (toFam X L) (by
    rw [← toFam_specialize, ← toFam_specialize, h])
  obtain ⟨M,rfl⟩ := toFam_surjective b
  refine ⟨normalize x M, based_normalize x M, ?_⟩
  apply ((based_normalize x M).specialize f).toFam_ext hL
  rwa [toFam_specialize, toFam_normalize]

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
