module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.Support
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.Frame


@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Fld

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function
open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport

namespace Gysin

variable {k k' : Type} [Field k] [IsAlgClosed k] [Field k'] [IsAlgClosed k']
  {X X' Y Y' : Scheme.{0}} {n m c : ℕ} {i j : ℤ}

variable [CycleClass.EtaleBundleFormula] [EtHomotopy]

private lemma fund_change {π : X ⟶ Sp k} [LocallyOfFiniteType π]
    {π' : X ⟶ Sp k'} [LocallyOfFiniteType π']
    {I : X.IdealSheafData} {S : Set X} (hs : (I.support : Set X) = S)
    (h : EtaleSupport.Regular c π I) (h' : EtaleSupport.Regular c π' I)
    (z : KummerRoot n k) (z' : KummerRoot m k')
    (d : m ∣ n) (a : (ZMod m)ˣ)
    (w : (z.sp.pull π).lower d = (z'.sp.pull π').twist a) :
    post (ZMod.castHom d (ZMod m)) (fundamental z π c hs) =
      ((↑a⁻¹ : ZMod m)^c) • fundamental z' π' c hs := by
  apply h'.ext z' hs
  intro x hx
  obtain ⟨U,hU,f,hf⟩ := h.equations (x := x) (hs.ge hx)
  refine ⟨_, U.ι, inferInstance, U.range_ι.ge hU, ?_⟩
  rw [map_smul, ← post_pull, h.pull_fundamental_eq_symbol z hs _ f hf,
    h'.pull_fundamental_eq_symbol z' hs _ f hf, ← symbol_lower,
    KummerRoot.pull_comp, KummerRoot.lower_pull, w,
    ← KummerRoot.twist_pull, symbol_twist, KummerRoot.pull_comp]

variable {π : X ⟶ Sp k} [LocallyOfFiniteType π]
  {π' : X' ⟶ Sp k'} [LocallyOfFiniteType π']
  {t : Y ⟶ X} {t' : Y' ⟶ X'} [IsClosedImmersion t] [IsClosedImmersion t']
  (h : EtaleSupport.Regular c π t.ker) (h' : EtaleSupport.Regular c π' t'.ker)
  (z : KummerRoot n k) (z' : KummerRoot m k')

omit [CycleClass.EtaleBundleFormula] [EtHomotopy] in
lemma ker_support (t : Y ⟶ X) [IsClosedImmersion t] :
    (t.ker.support : Set X) = Set.range t :=
  t.support_ker.trans t.isClosedEmbedding.isClosed_range.closure_eq

include h z in
lemma concentrated :
    (complex (ZMod n) (Set.range t)).Concentrated (2*c) :=
  Orientation.concentrated z h (ker_support t)

def frame : ClosedFrame (localSheaf (ZMod n) (Set.range t) (2*c)) t (ZMod n) where
  gen p := {
    toFun := Orientation.frame z (ker_support t) c π p
    map_zero' := by rw [← h.value_smul_fundamental, zero_smul, map_zero]
    map_add' a b := by simp only [← h.value_smul_fundamental, add_smul, map_add] }
  reg := Orientation.global z h _
  bij _ := Orientation.frame_bijective z h _
  outside p hp := germ_outside p hp _

lemma gen (p : X.GeomPt) (r : ZMod n) :
    (frame h z).gen p r = value p (r • fundamental z π c (ker_support t)) :=
  (h.value_smul_fundamental z _ p r).symm

include h h' in
lemma fund_pull {f : X' ⟶ X} {g : Y' ⟶ Y} (sq : IsPullback t' g f t) [Smooth f]
    (hf : f ⁻¹' Set.range t ⊆ Set.range t') (d : m ∣ n) (a : (ZMod m)ˣ)
    (w : (z.sp.pull (f ≫ π)).lower d = (z'.sp.pull π').twist a) :
    post (ZMod.castHom d (ZMod m)) (pull f hf (fundamental z π c (ker_support t))) =
      ((↑a⁻¹ : ZMod m)^c) • fundamental z' π' c (ker_support t') := by
  have ker : t.ker.comap f = t'.ker := by
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
      ← Scheme.Hom.ker_comp_of_isIso sq.isoPullback.hom, sq.isoPullback_hom_fst]
  have reg : EtaleSupport.Regular c (f ≫ π) t'.ker := ker ▸ h.comap f
  rw [h.pull_fundamental z _ f rfl ker reg (ker_support t') hf]
  exact fund_change _ reg h' z z' d a w

variable [EtIntegralBC.{0}]

/-- Canonical Gysin identification. -/
def residue (e : i+2*c=j) :
    H (ZMod n) (Set.range t) j ≃+ Et.cohom (ZMod n) Y i :=
  ((Support.equiv _ t.isClosedEmbedding.isClosed_range _).trans
    ((concentrated h z).equiv e)).trans ((frame h z).equiv i)

/-- Naturality with coefficients and twist. -/
lemma natural {f : X' ⟶ X} {g : Y' ⟶ Y} (sq : IsPullback t' g f t) [Smooth f]
    (hf : f ⁻¹' Set.range t ⊆ Set.range t') (d : m ∣ n) (a : (ZMod m)ˣ)
    (w : (z.sp.pull (f ≫ π)).lower d = (z'.sp.pull π').twist a)
    (e : i+2*c=j) (x) :
    residue h' z' e (post (ZMod.castHom d (ZMod m)) (pull f hf x)) =
      ((↑a⁻¹ : ZMod m)^c) • (Et.post Y' (ZMod.castHom d _).toAddMonoidHom).H i
        (Et.pullH _ g i (residue h z e x)) := by
  let b := ZMod.castHom d (ZMod m)
  let r := (↑a⁻¹ : ZMod m)^c
  let l := (DistribSMul.toAddMonoidHom (ZMod m) r).comp b.toAddMonoidHom
  let u := (Support.mor f hf b).H (2*c)
  have base : (EtSite.map t).comp (EtSite.map g) = u.base.comp (EtSite.map t') := by
    rw [← EtSite.map_comp, ← sq.w, EtSite.map_comp]; rfl
  have hs : ∀ p y, u.app p ((frame h z).gen _ y) = (frame h' z').gen p (l y) := by
    intro p y
    rw [gen, gen]
    change ((Support.mor f hf b).H (2*c)).app _ _ = _
    rw [← Support.value_map, map_smul, map_smulₛₗ, fund_pull h h' z z' sq hf d a w,
      smul_smul, mul_comm (b y)]
    rfl
  simp only [residue, AddEquiv.trans_apply]
  rw [Support.natural f hf _ t.isClosedEmbedding.isClosed_range,
    (concentrated h z).natural, (frame h z).natural (frame h' z') _ g base l hs]
  unfold l
  rw [Et.post_comp, Et.post_smul, Cx.Hom.comp_H, AddMonoidHom.comp_apply, Cx.smulMap_H_apply]
  rfl

omit [CycleClass.EtaleBundleFormula] [EtHomotopy] [EtIntegralBC.{0}] in
lemma post_id {R : Type} [CommRing R] {S : Set X} (x : H R S i) :
    post (RingHom.id R) x = x := by
  have e : postCx R (S := S) (RingHom.id R) = Cx.Hom.id _ := by
    apply (obj _ _).ι_cancel
    rw [ι_postCx, RingHom.toAddMonoidHom_eq_coe]
    change (Et.post X (AddMonoidHom.id R)).comp _ = _
    rw [Et.post_id]; rfl
  change (postCx R _).H i x = x
  rw [e, Cx.Hom.id_H]; rfl

omit [CycleClass.EtaleBundleFormula] [EtHomotopy] [EtIntegralBC.{0}] in
lemma twist_one {R : Type} [CommRing R] (z : KummerRoot n R) :
    z.twist 1 = z := by
  ext
  rw [KummerRoot.ζ_twist, Units.val_one, KummerRoot.exp_one]
  rfl

lemma natural_post (d : m ∣ n) (e : i+2*c=j) (x) :
    residue h (z.lower d) e (post (ZMod.castHom d (ZMod m)) x) =
      (Et.post Y (ZMod.castHom d (ZMod m)).toAddMonoidHom).H i (residue h z e x) := by
  have sq : IsPullback t (𝟙 Y) (𝟙 X) t := .of_vert_isIso ⟨by simp⟩
  simpa only [pull_id, Et.pullH_id, LinearMap.id_apply, inv_one, Units.val_one,
    one_pow, one_smul] using natural h h z (z.lower d) sq (fun _ => id) d 1
      (by rw [Category.id_comp, KummerRoot.lower_pull, KummerRoot.lower_sp, twist_one]) e x


lemma natural_pull {f : X' ⟶ X} {g : Y' ⟶ Y} (sq : IsPullback t' g f t) [Smooth f]
    (z' : KummerRoot n k')
    (hf : f ⁻¹' Set.range t ⊆ Set.range t') (a : (ZMod n)ˣ)
    (w : z.sp.pull (f ≫ π) = (z'.sp.pull π').twist a)
    (e : i+2*c=j) (x) :
    residue h' z' e (pull f hf x) =
      ((↑a⁻¹ : ZMod n)^c) • Et.pullH _ g i (residue h z e x) := by
  have H := natural h h' z z' sq hf (dvd_refl n) a (by
    rw [← w]
    ext
    rw [KummerRoot.ζ_lower, Nat.div_self z.pos, pow_one]) e x
  rw [ZMod.castHom_self, post_id, show (RingHom.id (ZMod n)).toAddMonoidHom =
    AddMonoidHom.id _ from rfl, Et.post_id, Cx.Hom.id_H] at H
  exact H

end Gysin
end OAI.AlgebraicGeometry.FunctionFieldBSD.Fld
