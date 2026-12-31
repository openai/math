module

public import OAI.NumberTheory.Langlands.AG.ValuativeCriterion
public import OAI.NumberTheory.Langlands.AG.MorphismsFpqc
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# fpqc descent of valuative existence

For separated morphisms. A flat cover over a valuation ring V has a point
in an extension valuation ring W. A lifting over W descends by checking
compatibility over the total ring of fractions of W⊗W.
-/

public section

open CategoryTheory IsLocalRing

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Space

variable {k : Type} [CommRing k] {X Y : Space k}
  {V W A B : CommAlgCat.{0} k} {f : X ⟶ Y}

lemma ClosedImm.exists_point_of_injective (hf : ClosedImm f) {g : A ⟶ B}
    (hg : Function.Injective g) (y : Y A) (x : X B) (he : f.app x = Y.map g y) :
    ∃ z, f.app z = y := by
  obtain ⟨I, h⟩ := hf.exists_ideal
  rw [h.mem]
  have hx := (h.mem _).mp ⟨x, he⟩
  rwa [I.naturality, ideal_map_bot_iff, (RingHom.injective_iff_ker_eq_bot _).mp hg,
    le_bot_iff] at hx

lemma Separated.eq_of_injective (hf : Separated f) {g : A ⟶ B}
    (hg : Function.Injective g) {x y : X A} (he : f.app x = f.app y)
    (h : X.map g x = X.map g y) : x = y := by
  obtain ⟨z, hz⟩ := hf.diagonal.exists_point_of_injective hg ⟨(x, y), he⟩
    (X.map g x) (Subtype.ext (Prod.ext rfl h))
  have hx : z = x := congrArg (fun t => t.val.1) hz
  have hy : z = y := congrArg (fun t => t.val.2) hz
  exact hx.symm.trans hy

lemma fracAlg_ext {a b : fracAlg A ⟶ B} (h : toFrac A ≫ a = toFrac A ≫ b) : a = b :=
  CommAlgCat.hom_ext <| IsLocalization.algHom_ext (nonZeroDivisors A)
    (congrArg CommAlgCat.Hom.hom h)

lemma fracAlg_flat {g : A ⟶ B} (hg : g.hom.toRingHom.Flat) :
    ∃ i, toFrac A ≫ i = g ≫ toFrac B := by
  let := g.hom.toRingHom.toAlgebra
  have : Module.Flat A B := hg
  have h (y : nonZeroDivisors A) : IsUnit ((g ≫ toFrac B).hom y) := by
    have hy : IsLeftRegular (g y) :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) y.prop
    exact IsLocalization.map_units (fracAlg B) (M := nonZeroDivisors B)
      ⟨g y, isRegular_iff_mem_nonZeroDivisors.mp (isLeftRegular_iff_isRegular.mp hy)⟩
  refine ⟨CommAlgCat.ofHom (IsLocalization.liftAlgHom h), ?_⟩
  ext x; exact IsLocalization.lift_eq (S := fracAlg A) h x

open Limits in
lemma FpqcSheaf.desc_ff [FpqcSheaf X] {g : A ⟶ B}
    (hf : g.hom.toRingHom.Flat) (hs : Function.Surjective (primeMap g)) (x : X B)
    (h : X.map (pushout.inl g g) x = X.map (pushout.inr g g) x) :
    ∃ z, X.map g z = x := by
  let c : FlatCover A :=
    { I := Unit
      B := fun _ => B
      f := fun _ => g
      flat := fun _ => hf
      cover := fun p => ⟨(), hs p⟩ }
  refine Exists.imp ?_ ( FpqcSheaf.exists_point (A := A)
    (fun φ y => ∃ i, g ≫ i = φ ∧ X.map i x = y) (by
      rintro _ _ j _ _ ⟨i, rfl, rfl⟩
      exact ⟨i ≫ j, (Category.assoc ..).symm, X.map_comp ..⟩) ?_
    ⟨c, fun _ _ i => ⟨_, i, rfl, rfl⟩⟩)
  · exact fun z hz => hz g x ⟨𝟙 _, Category.comp_id _, X.map_id _⟩
  · rintro _ _ _ _ ⟨i, rfl, rfl⟩ ⟨j, e, rfl⟩
    have := congrArg (X.map (pushout.desc i j e.symm)) h
    rwa [← X.map_comp, ← X.map_comp, pushout.inl_desc, pushout.inr_desc] at this

/-- A rational point which extends after a faithfully flat extension of
domains already extends (separated spaces). -/
lemma Separated.extend_ff [FpqcSheaf X] (hs : Separated (toPt X))
    [IsDomain V] [IsDomain W]
    {g : V ⟶ W} (hf : g.hom.toRingHom.Flat) (h : Function.Surjective (primeMap g))
    {i : fracAlg V ⟶ fracAlg W} (e : toFrac V ≫ i = g ≫ toFrac W)
    {x : X (fracAlg V)} {w : X W} (hx : X.map i x = X.map (toFrac W) w) :
    ∃ z, X.map (toFrac V) z = x := by
  refine Exists.imp ?_ (FpqcSheaf.desc_ff hf h w ?_)
  · intro z hz
    refine hs.eq_of_injective (g := i) i.hom.injective rfl ?_
    rw [hx, ← hz, ← X.map_comp, ← X.map_comp, e]
  · suffices ∀ (B : CommAlgCat.{0} k) (a b : W ⟶ B), IsPushout g g a b →
        X.map a w = X.map b w from this _ _ _ (.of_hasPushout ..)
    intro B a b sq
    obtain ⟨a', ea⟩ := fracAlg_flat (sq.flip.ring_flat hf)
    obtain ⟨b', eb⟩ := fracAlg_flat (sq.ring_flat hf)
    have h' : i ≫ a' = i ≫ b' := by
      apply fracAlg_ext
      rw [← Category.assoc, ← Category.assoc, e, Category.assoc, Category.assoc,
        ea, eb, sq.w_assoc]
    refine hs.eq_of_injective (g := toFrac B) (IsFractionRing.injective B _) rfl ?_
    rw [← X.map_comp, ← X.map_comp, ← ea, ← eb, X.map_comp, X.map_comp, ← hx,
      ← X.map_comp, ← X.map_comp, h']

lemma FLocal.exists_valuation [IsDomain V] [ValuationRing V]
    {P : ∀ {B}, (V ⟶ B) → Prop} (h : FLocal V P) :
    ∃ (W : CommAlgCat.{0} k) (_ : IsDomain W) (_ : ValuationRing W)
      (_ : IsAlgClosed (FractionRing W)) (g : V ⟶ W),
      g.hom.toRingHom.Flat ∧ Function.Surjective (primeMap g) ∧ P g := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨i, q, hq⟩ := c.cover (closedPoint _)
  obtain ⟨r, hr, hr'⟩ := (c.flat i).generalizingMap_comap
    ((PrimeSpectrum.le_iff_specializes ⊥ (primeMap (c.f i) q)).mp bot_le)
  let e := ptSpec (c.B i)
  obtain ⟨W, _, _, _, b, hr'', hq'⟩ := AG.exists_valuation
    (hr.map e.symm.continuous)
  let g := c.f i ≫ b
  have hbot : primeMap g ⊥ = ⊥ := by
    unfold g; erw [primeMap_comp, ← ptSpec_point b, hr'', e.apply_symm_apply]; exact hr'
  have hcl : primeMap g (closedPoint _) = closedPoint _ := by
    unfold g; erw [primeMap_comp, ← ptSpec_point b, hq', e.apply_symm_apply]; exact hq
  have hf : g.hom.toRingHom.Flat := by
    let := g.hom.toRingHom.toAlgebra
    change Module.Flat V W
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
      ← Submodule.isTorsionFree_iff_torsion_eq_bot, Module.isTorsionFree_iff_algebraMap_injective]
    exact (RingHom.injective_iff_ker_eq_bot _).mpr (congrArg PrimeSpectrum.asIdeal hbot)
  refine ⟨W, inferInstance, inferInstance, inferInstance, g, hf, fun p => ?_, hc i b⟩
  obtain ⟨s, _, hs⟩ := hf.generalizingMap_comap
    ((PrimeSpectrum.le_iff_specializes p (primeMap g (closedPoint _))).mp
      (by rw [hcl]; exact le_top))
  exact ⟨s, hs⟩

lemma Separated.lift_ff (hs : Separated f) (hf : RelFpqc f)
    [IsDomain V] [IsDomain W]
    {g : V ⟶ W} (hflat : g.hom.toRingHom.Flat) (h : Function.Surjective (primeMap g))
    {i : fracAlg V ⟶ fracAlg W} (e : toFrac V ≫ i = g ≫ toFrac W)
    {x : X (fracAlg V)} {y : Y V} (he : f.app x = Y.map (toFrac V) y)
    {w : X W} (hx : X.map i x = X.map (toFrac W) w) (hy : f.app w = Y.map g y) :
    ∃ z, X.map (toFrac V) z = x ∧ f.app z = y := by
  have := hf (pb.isPullback f (ofPoint y))
  have hs' : Separated (toPt (pb f (ofPoint y))) :=
    (hs.pb_snd _).comp (separated (toPt _))
  obtain ⟨z, hz⟩ := hs'.extend_ff hflat h e (x := ⟨(x, toFrac V), he⟩)
    (w := ⟨(w, g), hy⟩) (Subtype.ext (Prod.ext hx e))
  refine ⟨z.1.1, congrArg (fun t => t.val.1) hz, z.2.trans ?_⟩
  have h₂ : z.1.2 ≫ toFrac V = toFrac V := congrArg (fun t => t.val.2) hz
  have : z.1.2 = (𝟙 V : V ⟶ V) := by
    change (_ : V ⟶ V) = _
    ext a
    exact IsFractionRing.injective V (fracAlg V) (congrArg (fun g => g.hom a) h₂)
  rw [this]
  exact Y.map_id _

lemma Separated.valuativeExistence_fpqc (hs : Separated f) (hf : RelFpqc f)
    (h : HoldsFpqc ValuativeExistence f) : ValuativeExistence f := by
  intro V _ _ x y he
  obtain ⟨W, _, _, _, g, hf', hs', hv⟩ := (h y).exists_valuation
  obtain ⟨i, e⟩ := fracAlg_flat hf'
  have h' : f.app (X.map i x) = Y.map (toFrac W) (Y.map g y) := by
    rw [f.naturality, he, ← Y.map_comp, ← Y.map_comp, e]
  obtain ⟨w, hw, hw'⟩ := hv ⟨(X.map i x, toFrac W), h'⟩ (𝟙 W) (Category.id_comp _).symm
  change w.1.2 = _ at hw'
  refine hs.lift_ff hf hf' hs' e he (w := w.1.1) (congrArg (fun t => t.val.1) hw.symm)
    (w.2.trans ?_)
  rw [hw']
  exact Y.map_id _

lemma UniversallyClosed.valuativeExistence_fpqc (hc : UniversallyClosed f)
    (hs : Separated f) (hf : RelFpqc f) (hr : HoldsFpqc Representable f) :
    ValuativeExistence f :=
  hs.valuativeExistence_fpqc hf (fun _ y => (hr y).mono (fun _ =>
    (hc.pb_snd _).valuativeExistence))

end OAI.NumberTheory.Langlands.AG
