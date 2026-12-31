module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionReturn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
public import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Analysis.Real.Cardinality
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.AFExact

/-!
# Fixing a place under return

The decorated return filter eventually identifies the extended place
back with the original, and the comparison arrows intertwine reduction.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnFilter

open scoped Ac
open Filter Cardinal

variable {R S : Arith} {m : Map R S} {θ : Cardinal.{0}} (F : ReturnFilter m θ)

lemma bundle_square (A : R.Bundle) :
    ∀ᶠ r in F.l, (r.bundle (m.bundle A)).map A (r.backC A.obj) = r.backG A.gen := by
  filter_upwards [F.fiber A.obj, F.naturalG A.iso.hom] with r hf hg
  rw [Bundle.map_eq_iff]
  change _ = ((r.fiber.app _).hom ≫ₐ
    r.g.map ((m.fiber.app A.obj).hom ≫ₐ m.g.map A.iso.hom)) ≫ₐ _
  rw [← hf, AF.map_seq, Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc, hg]

variable {v : Place R} {w : Place S} (h : m.place v = w)

include h

private lemma map_line (a : ℝ) :
    ∀ᶠ r in F.l, (r.bundle (w.lineBundle a)).map (v.lineBundle a)
      (r.c.map (m.lineIso h a).inv ≫ₐ r.backC _) = r.tg.unit.inv := by
  filter_upwards [F.bundle_square (v.lineBundle a), F.unitG] with r hf hg
  have hm : (w.lineBundle a).map (m.bundle (v.lineBundle a)) (m.lineIso h a).inv =
      m.tg.unit.hom :=
    (m.reshape h).map_lineInvAt rfl
  erw [Bundle.map_seq _ (r.bundle (m.bundle (v.lineBundle a))), hf, r.bundle_map, hm]
  exact r.tg.unit.hom_isIso.cancel_left.mp (hg.trans r.tg.unit.hom_inv.symm)

lemma path_eq (a : ℝ) : ∀ᶠ r in F.l, (r.place w).path a = v.path a := by
  filter_upwards [F.map_line h a, F.isoC (v.line a)] with r hf hi
  rw [Map.path_place, ← w.form_lineBundle, AddMap.form_bundle, ← v.form_lineBundle]
  let e := (r.c.iso (m.lineIso h a).symm).trans hi.iso
  erw [← show (r.bundle (w.lineBundle a)).mapIso (v.lineBundle a) e =
      r.tg.unit.symm from IsoA.ext hf,
    Form.reframe_eq_iff, Bundle.integral_form, Bundle.integral_form]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

omit h in
private lemma ext_place (v v' : Place R) (h : v.path = v'.path) (h' : v.weight = v'.weight) :
    v = v' := by
  cases v; cases v'; cases h; cases h'; rfl

variable (ht : 𝔠 < θ)
include ht

lemma place_eq : ∀ᶠ r in F.l, r.place w = v := by
  have ht' : #ℝ < θ := mk_real ▸ ht
  have hp : ∀ᶠ r in F.l, ∀ a, (r.place w).path a = v.path a :=
    (eventually_cardinal_forall ht').mpr (F.path_eq h)
  exact hp.mono fun r he => ext_place _ _ (funext he) (by subst w; rfl)

lemma back_line (a : ℝ) :
    ∀ᶠ r in F.l, r.c.map (m.lineHom v w a) ≫ₐ r.lineHom w v a = r.backC _ := by
  filter_upwards [F.map_line h a, F.place_eq h ht] with r hf hr
  have eq := (r.bundle (w.lineBundle a)).map_injective (v.lineBundle a)
    ((r.map_lineHom hr a).trans hf.symm)
  rw [eq, ← Mor.seq_assoc, ← AF.map_seq, ← m.lineIso_hom h, IsoA.hom_inv,
    AF.map_aid, Mor.aid_seq]

lemma back_window (a b : ℝ) :
    ∀ᶠ r in F.l, r.c.map (m.windowHom v w a b) ≫ₐ r.windowHom w v a b = r.backC _ := by
  filter_upwards [F.back_line h ht b, F.naturalC (v.windowProj a b), F.place_eq h ht]
    with r hf hn hr
  have ep : (v.windowProj a b).Epic := (v.relation a b).proj_epic
  apply (r.exactC.map_epic (m.exactC.map_epic ep)).cancel.mp
  rw [hn, ← Mor.seq_assoc, ← AF.map_seq, ← m.windowIso_hom h, ← r.windowIso_hom hr,
    (m.carries_windowProj h a b).comm, AF.map_seq, Mor.seq_assoc,
    (r.carries_windowProj hr a b).comm, ← Mor.seq_assoc,
    m.lineIso_hom, r.lineIso_hom, hf]

omit h ht in
lemma back_right_tensor (X Y : R.C) (Y' : S.C) (f : Mor (m.c Y) Y')
    (g : ∀ r : Return m, Mor (r.c Y') Y)
    (hb : ∀ᶠ r in F.l, r.c.map f ≫ₐ g r = r.backC Y) :
    ∀ᶠ r in F.l,
      r.c.map ((m.tc.mul X Y).inv ≫ₐ m.c X ◁ₐ f) ≫ₐ
        (r.tc.mul (m.c X) Y').inv ≫ₐ
        r.c (m.c X) ◁ₐ g r ≫ₐ (r.backC X) ▷ₐ Y =
      r.backC (X ⊗ₒ Y) := by
  filter_upwards [F.mulC X Y, hb] with r hm hb
  apply (r.c.iso (m.tc.mul X Y)).hom_isIso.cancel_left.mp
  change r.c.map _ ≫ₐ _ = r.c.map _ ≫ₐ _
  apply (r.tc.mul (m.c X) (m.c Y)).hom_isIso.cancel_left.mp
  rw [hm]
  rw [← Mor.seq_assoc (r.c.map _), ← AF.map_seq, IsoA.hom_inv_seq, ← Mor.seq_assoc,
    ← r.tc.mul_nat, Mor.seq_assoc, IsoA.hom_inv_seq, wl_seq_wr, tMap_seq_tMap, hb,
    AF.map_aid, Mor.aid_seq]

lemma back_shift (a : ℝ) (X : R.C) :
    ∀ᶠ r in F.l, r.c.map (m.shiftHom v w a X) ≫ₐ
      r.shiftHom w v a (m.c X) ≫ₐ (v.shift a).map (r.backC X) =
      r.backC (v.shift a X) := by
  filter_upwards [F.back_right_tensor X _ _ _ _ (F.back_line h ht a)] with r hr
  exact Eq.trans (congrArg (_ ≫ₐ ·) (Mor.seq_assoc ..)) hr

lemma back_reduce (a b : ℝ) (X : R.C) :
    ∀ᶠ r in F.l, r.c.map (m.reduceHom v w a b X) ≫ₐ
      r.reduceHom w v a b (m.c X) ≫ₐ (v.reduce a b).map (r.backC X) =
      r.backC (v.reduce a b X) := by
  filter_upwards [F.back_right_tensor X _ _ _ _ (F.back_window h ht a b)] with r hr
  exact Eq.trans (congrArg (_ ≫ₐ ·) (Mor.seq_assoc ..)) hr

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnFilter
