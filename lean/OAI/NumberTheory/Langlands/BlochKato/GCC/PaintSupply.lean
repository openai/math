module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Supply
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stages
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftAPI
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.BlochKato.GCC.Mirrored
import OAI.NumberTheory.Langlands.BlochKato.GCC.Response
import OAI.NumberTheory.Langlands.BlochKato.GCC.TraceTest
import OAI.NumberTheory.Langlands.Param.Semisimple
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.Param.ArchWeights
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.FRep.IsContinuous.Continuous
import OAI.NumberTheory.Langlands.ExteriorSpectra
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.Basic

/-!
# The curve supply from real-to-circle continuation

For the GCC theorem (`gc:compact-comparison`), we need a group with a
weight circle on the curve side as well. Use P8's
comparison with *unnormalized* curve coefficients (so the compact
circle will reflect the real time action).

We add the weight action simply on the spectrum, by analytically
continuing the real powers. We do not need the real-time eigenbases to be
functorial for operations; the analytic trace determines the isomorphism
class. `Rainbow` compares a curve parameter P on time × compact with
the putative coefficient R on compact × circle by such a joint spectrum.
This is additive, multiplicative and preserves duals and exterior powers.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

section
open GlobalLanglandsGroup Multiplicative

attribute [local instance] withCircle

variable
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {P Q : Param (ZF K e)} {R S : FRep ℂ (KF (K × Circle) e)}

/-- Insert a weight phase. -/
def hue (g : KF K e) (z : Circle) : KF (K × Circle) e :=
  ⟨(g,z),(mem_KF _ _ _).mpr ((mem_KF _ _ g.val).mp g.prop)⟩

namespace Rainbow

open Langlands

variable (K e)

/-- Project off the weight circle. -/
def erase : KF (K × Circle) e →ₜ* KF K e :=
  ((ContinuousMonoidHom.fst ..).comp (KF.subtype (K × Circle) e)).codRestrict _ fun g =>
    (mem_KF _ _ _).mpr ((mem_KF _ _ g.val).mp g.prop)

lemma hue_erase (g : KF (K × Circle) e) : hue (erase K e g) g.val.2 = g := rfl

end Rainbow

structure Rainbow (P : Param (ZF K e)) (R : FRep ℂ (KF (K × Circle) e)) : Prop where
  continuous : R.IsContinuous
  mirrors (g : KF K e) :
    Mirrored (fun t => P.roots (ofAdd t, g)) (fun z => R.roots (hue g z))

namespace Rainbow

lemma semisimple (h : Rainbow P R) : R.Semisimple :=
  h.continuous.unitary.semisimple

lemma iso_iff (h : Rainbow P R) (h' : Rainbow Q S) : R.Iso S ↔ P = Q := by
  rw [h.semisimple.iso_iff_char_eq h'.semisimple]
  have hm (g : KF K e) :
      (∀ t, P.char (ofAdd t, g) = Q.char (ofAdd t, g)) ↔
      (∀ z, R.char (hue g z) = S.char (hue g z)) := by
    simpa only [Param.sum_roots, FRep.sum_roots] using (h.mirrors g).transfer (h'.mirrors g)
  constructor
  · intro he
    ext ⟨t,g⟩
    exact (hm g).mpr (by rw [he]; exact fun _ => rfl) t.toAdd
  · rintro rfl
    funext u
    rw [← hue_erase K e u]
    exact (hm _).mp (fun _ => rfl) _

lemma iso (h : Rainbow P R) (h' : Rainbow P S) : R.Iso S := (h.iso_iff h').mpr rfl

lemma char_hue_one (h : Rainbow P R) (g : KF K e) :
    R.char (hue g 1) = P.char (1,g) := by
  simpa using congrArg Multiset.sum (h.mirrors g).origin.symm

lemma prod (h : Rainbow P R) (h' : Rainbow Q S) :
    Rainbow (P+Q) (R.prod S) where
  continuous := h.continuous.prod h'.continuous
  mirrors g := by
    simp only [Param.roots_add, FRep.roots_prod]
    exact (h.mirrors g).add (h'.mirrors g)

lemma tensor (h : Rainbow P R) (h' : Rainbow Q S) :
    Rainbow (P*Q) (R.tensor S) where
  continuous := h.continuous.tensor h'.continuous
  mirrors g := by
    simp only [Param.roots_mul, FRep.roots_tensor]
    exact (h.mirrors g).tensor (h'.mirrors g)

lemma dual (h : Rainbow P R) : Rainbow P.dual R.dual where
  continuous := h.continuous.dual
  mirrors g := by
    simp only [Param.roots_dual, FRep.roots_dual]
    exact (h.mirrors g).inv

lemma exterior (h : Rainbow P R) (n : ℕ)
    (he : ∀ x, Q.roots x = ((P.roots x).powersetCard n).map Multiset.prod) :
    Rainbow Q (R.exterior n) where
  continuous := h.continuous.exterior n
  mirrors g := by
    simp only [he, FRep.roots_exterior]
    exact (h.mirrors g).exterior n

end Rainbow
end

open GlobalLanglandsGroup GaloisReciprocity

variable
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {X : FRep (QpBar p) (AbsGal F)}

attribute [local instance] withCircle

variable {R : FRep ℂ (KF (K × Circle) e)} {w : ℤ}
variable {P : Param (ZF K e)}

/-! ## On pure geometric coefficients add the weight action -/

namespace Rainbow

lemma restriction (h : Rainbow (aut K e ι X) R) :
    (R.comp (fieldIn K e)).Iso (curveType K ι e X) := by
  have hc : (R.comp (fieldIn K e)).IsContinuous :=
    h.continuous.comp _ ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
  rw [hc.unitary.semisimple.iso_iff_char_eq (continuous_curveType K ι e X).unitary.semisimple]
  funext g
  rw [FRep.char_comp, char_curveType]
  exact h.char_hue_one g

variable [PeriodRings] [LiftAPI K] [Weak K]

lemma simple [GeoWeightPurity] (h : Rainbow (aut K e ι X) R) (hg : X.Geometric) (hs : X.Simple) :
    R.Simple :=
  FRep.simple_of_comp (h.restriction.simple.mpr (simple_curveType K ι e hg hs))

lemma dim (h : Rainbow (aut K e ι X) R) (hg : X.Geometric) : R.dim = X.dim := by
  calc R.dim = (curveType K ι e X).dim := h.restriction.dim
       _ = X.dim := (satake K e ι hg).dim

variable (K ι e) in
lemma exists_pure (hg : X.Geometric) (hw : X.HasWeight ι w) :
    ∃ R : FRep ℂ (KF (K × Circle) e), Rainbow (aut K e ι X) R ∧
      ∀ g z, R.char (hue g z) = (z : ℂ)^(-w) * (curveType K ι e X).char g := by
  let χ : KF (K × Circle) e →ₜ* ℂ :=
    { toFun := fun g => (g.val.2 : ℂ)^(-w)
      map_one' := by simp
      map_mul' := by simp [mul_zpow, mul_comm]
      continuous_toFun := by fun_prop (disch := simp) }
  let Y := curveType K ι e X
  let R := (Y.comp (erase K e).toMonoidHom).twist χ.toMonoidHom
  refine ⟨R, ⟨?_, fun g => Mirrored.pure w (Y.roots g) ?_ ?_⟩, ?_⟩
  · exact ((continuous_curveType K ι e X).comp _ (erase K e).continuous).twist _ χ.continuous
  · intro t
    have he : (response K ι e X).twist (-((w : ℂ)/2)) = aut K e ι X := by
      rw [response_eq_twist K ι e hg hw, Param.twist_twist, add_neg_cancel, Param.twist_zero]
    rw [← he, Param.roots_twist, response, Param.roots_comp, Param.roots_comp]
    rfl
  · intro z
    rw [FRep.roots_twist]
    rfl
  · intro g z
    rw [FRep.char_twist]
    rfl

lemma char_of_pure (h : Rainbow (aut K e ι X) R) (hg : X.Geometric) (hw : X.HasWeight ι w)
    (g : KF K e) (z : Circle) :
    R.char (hue g z) = (z : ℂ)^(-w) * (curveType K ι e X).char g := by
  obtain ⟨S,hS,hc⟩ := exists_pure K ι e hg hw
  rw [(h.iso hS).char, hc]

end Rainbow

/-! ## The weight-circle sign is already in the curve compact group -/

namespace Rainbow
open _root_.NumberField ArchBlock

variable (K e) in
def arcPoint (σ : F →+* ℂ) (z : ℂˣ) : ZF K e :=
  locInf K e (InfinitePlace.mk σ) (Param.complexIn (archExtension σ) z)

variable (K e) in
def signPoint (σ : F →+* ℂ) : KF K e := (arcPoint K e σ (-1)).2

variable (K e) in
lemma signPoint_spec (σ : F →+* ℂ) :
    (1,signPoint K e σ) = arcPoint K e σ (-1) := by
  have he : arcPoint K e σ (-1)^2 = 1 := by
    rw [arcPoint, ← map_pow, ← map_pow]
    simp
  have hc : (2:ℕ) • (arcPoint K e σ (-1)).1.toAdd = 0 :=
    congrArg (fun x : ZF K e => x.1.toAdd) he
  have hm : (arcPoint K e σ (-1)).1.toAdd = 0 := by simpa using hc
  exact Prod.ext (congrArg Multiplicative.ofAdd hm.symm) rfl

lemma sign_character (P : Param (ZF K e)) (σ : F →+* ℂ) (c : ℂ)
    (h : ∀ b ∈ P.archWeights σ, weightChar b (-1) = c) :
    P.char (1, signPoint K e σ) = c * P.dim := by
  rw [signPoint_spec]
  let Q := P.locInf (InfinitePlace.mk σ)
  change Q.char (Param.complexIn (archExtension σ) (-1)) = _
  have he : (Q.weights (archExtension σ)).map (weightChar · (-1)) =
      (Q.weights (archExtension σ)).map (fun _ => c) :=
    Multiset.map_congr rfl h
  rw [Param.char_complexIn, he, Multiset.map_const', Param.card_weights]
  simp [Q, mul_comm]

variable [PeriodRings] [LiftAPI K] [Weak K] [ArchMatch K]

lemma parity_pure (h : Rainbow (aut K e ι X) R)
    (hg : X.Geometric) (hw : X.HasWeight ι w) (σ : F →+* ℂ) :
    R.char (hue (signPoint K e σ) (-1)) = R.dim := by
  have ha := (ArchMatch.angles K e hg hw).at_embedding σ
  have hc : ∀ b ∈ (aut K e ι X).archWeights σ, weightChar b (-1) = (-1)^w := by
    rw [ha]
    intro b hb
    obtain ⟨a,-,rfl⟩ := Multiset.mem_map.mp hb
    norm_num [weightChar, zpow_add₀, zpow_mul]
  rw [h.char_of_pure hg hw, char_curveType, sign_character _ _ _ hc,
    h.dim hg, (satake K e ι hg).dim, ← mul_assoc]
  have : (-1:ℂ)^w ≠ 0 := zpow_ne_zero _ (by norm_num)
  simp [this]

end Rainbow

open Rainbow

/-! ## Labeling by analytic continuation -/

section

variable [PeriodRings] [GeoWeightPurity]
  [SatakeAPI K] [LiftAPI K] [Weak K] [ArchMatch K]

lemma exists_color (h : AutImage ι P) :
    ∃ R, Rainbow P R ∧ ∀ σ, R.char (hue (signPoint K e σ) (-1)) = R.dim := by
  induction P using Param.simple_induction with
  | zero =>
    refine ⟨0, ⟨FRep.isContinuous_zero, ?_⟩, by simp⟩
    intro
    simp only [Param.roots_zero, FRep.roots_zero]
    exact Mirrored.constant _
  | simple P hs =>
    obtain ⟨X,hg,hx,hp⟩ := h.simple hs
    obtain ⟨w,hw⟩ := GeoWeightPurity.simple_weight hg hx ι
    rw [← hp.aut_eq]
    obtain ⟨R,hR,-⟩ := exists_pure K ι e hg hw
    exact ⟨R, hR, hR.parity_pure hg hw⟩
  | add _ _ ih ih' =>
    obtain ⟨R,hR,hc⟩ := ih (h.of_le le_self_add)
    obtain ⟨S,hS,hd⟩ := ih' (h.of_le le_add_self)
    exact ⟨_, hR.prod hS, by simp [hc,hd]⟩

end

variable (K ι) in
open Classical in
def paint : Label p (K × Circle) where
  row e X := if h : ∃ R, Rainbow (aut K e ι X) R then h.choose else 0

lemma rainbow_paint_of_exists (h : ∃ R, Rainbow (aut K e ι X) R) :
    Rainbow (aut K e ι X) ((paint K ι).row e X) := by
  simpa [paint, h] using h.choose_spec

lemma Rainbow.iso_paint [SatakeAPI K] (h : Rainbow P R) (hp : Satake ι X P) :
    ((paint K ι).row e X).Iso R := by
  rw [← hp.aut_eq] at h
  exact (rainbow_paint_of_exists ⟨_,h⟩).iso h

/-! ## Operation lemmas -/

lemma coe_proj {A B : Type} [Group A] [Group B] [TopologicalSpace A]
    [TopologicalSpace B] (f : A →ₜ* B) : ⇑f.toMonoidHom = ⇑f := rfl

lemma exterior_satake (h : Satake ι X P) (n : ℕ) :
    ∃ Q : Param (ZF K e), Satake ι (X.exterior n) Q ∧
      ∀ x, Q.roots x = ((P.roots x).powersetCard n).map Multiset.prod := by
  let Q := (P.rep.exterior n).toParam (P.isContinuous_rep.exterior n)
  have hc (x) : Q.roots x = ((P.roots x).powersetCard n).map Multiset.prod := by
    rw [FRep.roots_toParam, FRep.roots_exterior]
    rfl
  refine ⟨Q, ?_, hc⟩
  unfold Satake Param.gFrobRoots FRep.gFrobRoots at *
  filter_upwards [h] with v hv
  rw [hc, hv, FRep.roots_exterior]
  exact Mirrored.exterior_map n _ ι.toMonoidHom

variable (K ι e) in
lemma rainbow_mark [SatakeAPI K] (ho : X.OpenKer) :
    Rainbow (aut K e ι X)
      ((X.map ι.toRingHom).comp (KF.gal (K × Circle) e).toMonoidHom) := by
  refine ⟨(ho.map _).isContinuous.comp _ (KF.gal (K × Circle) e).continuous, ?_⟩
  have hp := (aut K e ι X).roots_of_char
    ((X.map ι.toRingHom).comp (ZF.gal K e).toMonoidHom)
    (by funext x; rw [aut_artin K e ι ho, FRep.char_comp, FRep.char_map]; rfl)
  intro g
  have hc (z) : KF.gal (K × Circle) e (hue g z) = KF.gal K e g := by
    apply e.injective_galMap e.finite
    rw [KF.galMap_gal, KF.galMap_gal]; rfl
  simp only [hp, FRep.roots_comp, coe_proj, hc, ZF.gal_apply]
  exact Mirrored.constant _

lemma rainbow_arc
    (h : Rainbow P R) (hp : Satake ι X P)
    (hf : X.FinitelyRamified) [SatakeAPI K]
    {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E}
    (a : MotionArc (K × Circle) e e') :
    ((paint K ι).row e' (X.galRes a.f)).Iso (R.comp a.mapK.toMonoidHom) := by
  let b : MotionArc K e e' := ⟨a.f, a.k.1, a.eq⟩
  refine Rainbow.iso_paint ⟨h.continuous.comp _ a.mapK.continuous, ?_⟩ (hp.res hf b)
  intro g
  have hc (z) : a.mapK (hue g z) = hue (b.mapK g) z := by
    apply Subtype.ext
    rw [MotionArc.coe_mapK]
    apply Prod.ext
    · exact (b.coe_mapK _).symm
    · change a.k.2 * z * a.k.2⁻¹ = z
      rw [mul_comm _ z, mul_inv_cancel_right]
  simp only [Param.roots_comp, MotionArc.map_mk, FRep.roots_comp,
    coe_proj, hc]
  exact h.mirrors _

/-! ## Conclusions -/

variable (K ι e)
variable [PeriodRings] [GeoWeightPurity]
  [SatakeAPI K] [LiftAPI K] [Weak K] [ArchMatch K]

lemma rainbow_paint (hg : X.Geometric) :
    Rainbow (aut K e ι X) ((paint K ι).row e X) := by
  obtain ⟨_,h,-⟩ := exists_color (Weak.lift K e ι hg).autImage
  exact rainbow_paint_of_exists ⟨_,h⟩

variable {K ι e}

lemma Rainbow.parity (h : Rainbow (aut K e ι X) R) (hg : X.Geometric) (σ : F →+* ℂ) :
    R.char (hue (signPoint K e σ) (-1)) = R.dim := by
  obtain ⟨_,h',hc⟩ := exists_color (Weak.lift K e ι hg).autImage
  rw [(h.iso h').char, hc σ, ← (h.iso h').dim]

variable (K ι)

lemma paint_accurate : Accurate ι (paint K ι) where
  dim e _ h := (rainbow_paint K ι e h.1).dim h.1
  continuous e _ h := (rainbow_paint K ι e h.1).continuous
  simple e _ h := (rainbow_paint K ι e h.1).simple h.1
  iso_iff e _ _ h h' := by
    rw [(rainbow_paint K ι e h.1).iso_iff (rainbow_paint K ι e h'.1)]
    have a := satake K e ι h.1
    have b := satake K e ι h'.1
    constructor
    · intro he
      rw [he] at a
      exact a.left_unique b h.1.isContinuous h'.1.isContinuous h.2 h'.2
    · exact fun he => (b.of_iso he).aut_eq
  prod e _ _ h h' :=
    ((rainbow_paint K ι e h.1).prod (rainbow_paint K ι e h'.1)).iso_paint
      ((satake K e ι h.1).prod (satake K e ι h'.1))
  tensor e _ _ h h' :=
    ((rainbow_paint K ι e h.1).tensor (rainbow_paint K ι e h'.1)).iso_paint
      ((satake K e ι h.1).tensor (satake K e ι h'.1))
  dual e _ h := (rainbow_paint K ι e h.1).dual.iso_paint (satake K e ι h.1).dual
  exterior e _ h n := by
    obtain ⟨_,hq,hc⟩ := exterior_satake (satake K e ι h.1) n
    exact ((rainbow_paint K ι e h.1).exterior n hc).iso_paint hq
  mark e _ h ho := (rainbow_paint K ι e h.1).iso (rainbow_mark K ι e ho)
  arc := by
    intro _ _ _ e _ h _ _ _ _ a
    exact rainbow_arc (rainbow_paint K ι e h.1) (satake K e ι h.1) h.1.finitelyRamified a

lemma paint_weight (e : ClosureHom ℚ F) (hg : X.Geometric)
    (w : ℤ) (hw : X.HasWeight ι w) (z : Circle) :
    ((paint K ι).row e X).ρ (hue 1 z) = ((z : ℂ)^(-w)) • 1 := by
  have h := rainbow_paint K ι e hg
  apply scalar_traceTest h.continuous.unitary (by simp)
  rw [h.char_of_pure hg hw, FRep.char_one_group, ← h.restriction.dim]
  rfl

lemma paint_tate [GeoAPI] (e : ClosureHom ℚ F) (n : ℤ) (g : KF K e) :
    ((paint K ι).row e (.tateLine F p n)).ρ (hue g 1) = 1 := by
  have hg : (FRep.tateLine F p n).Geometric := FRep.geometric_tateLine n
  have hp : Satake ι (.tateLine F p n) ((1 : Param (ZF K e)).twist n) :=
    ((Satake.one K e ι).tate n).of_char (by funext; simp [FRep.tateLine, FRep.tate])
  have h := rainbow_paint K ι e hg
  apply trivial_traceTest h.continuous.unitary
  have he : HasTime.time ((1,g) : ZF K e) = 0 := rfl
  rw [h.char_hue_one, h.dim hg, ← hp.dim, hp.aut_eq]
  simp [he]

public theorem supply [GeoAPI] : Supply K ι := by
  let e := ClosureHom.id ℚ
  let σ := algebraMap ℚ ℂ
  refine ⟨paint K ι, paint_accurate K ι, ?_, ?_, ?_, signPoint K e σ, ?_⟩
  · exact fun f X h => (rainbow_paint K ι f h.1).restriction
  · exact fun X h w hw z => paint_weight K ι e h.1 w hw z
  · intro k
    have hk : k ∈ KF K e := (mem_KF _ _ _).mpr ⟨_,ClosureHom.id_galMap_apply _⟩
    exact paint_tate K ι e 1 ⟨k,hk⟩
  · intro X h
    have hc := rainbow_paint K ι e h.1
    change ((paint K ι).row e X).ρ (hue (signPoint K e σ) (-1)) = 1
    exact trivial_traceTest hc.continuous.unitary (hc.parity h.1 σ)

end OAI.NumberTheory.Langlands.BlochKato.GCC
