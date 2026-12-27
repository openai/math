module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Roc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Flutter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI

/-!
# Calibration estimates and coordinate compatibilities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

namespace BSD.P4

open Probe SharedCat P3 Paired Vol Parity Rec Landing Graph

local notation:max "Fq" p:max => Frac.functor (some (p:ℕ))

variable {P : Probe.{0}} [P.Saturated] {I : Type} [Finite I]
variable {p : Nat.Primes} {T : P.RAb}

namespace Tilt

abbrev block (I : Type) [Finite I] (T : P.RAb) := ⨁ fun _ : I => T

/-- Calibrated augmentation columns. -/
structure Spun (p : Nat.Primes) {V : P.RAb} (w : I → (T ⟶ V)) : Prop where
  adm : Adm p (block I T)
  mono : Mono (biproduct.desc w)
  span : IsIso ((Fq p).map (biproduct.desc w))

def shoe (R : Stack P.RAb) (l : ℝ) (z : I → (T ⟶ R.J)) :
    I → (T ⟶ (R.slot l).term 0) :=
  fun j => z j ≫ (Stack.foot R l).hom

abbrev inBlock (T : P.RAb) : I → (T ⟶ block I T) := biproduct.ι _

omit [P.Saturated] in
lemma inBlock_iso : IsIso (biproduct.desc (inBlock (I:=I) T)) := by
  have : biproduct.desc (inBlock (I:=I) T) = 𝟙 _ := by
    apply biproduct.hom_ext'
    simp [inBlock]
  rw [this]
  infer_instance

private def more (T : P.RAb) : T ⊞ block I T ≅ block (Option I) T where
  hom := biprod.desc (biproduct.ι (fun _ : Option I => T) none)
    (biproduct.desc (fun i => biproduct.ι (fun _ : Option I => T) (some i)))
  inv := biproduct.desc (fun
    | none => biprod.inl
    | some i => biproduct.ι (fun _ => T) i ≫ biprod.inr)
  hom_inv_id := by
    apply biprod.hom_ext'
    · simp
    · apply biproduct.hom_ext'
      simp
  inv_hom_id := by
    apply biproduct.hom_ext'
    rintro (_|_) <;> simp

lemma adm_block (h : Adm p T) : Adm p (block I T) := by
  let := Fintype.ofFinite I
  refine Fintype.induction_empty_option (P:=fun α _ => Adm p (block α T)) ?_ ?_ ?_ I
  · intro _ _ _ e h
    let := Fintype.ofEquiv _ e.symm
    exact h.iso (biproduct.reindex e (fun _ => T))
  · refine Adm.of_isZero ((IsZero.iff_id_eq_zero _).mpr ?_)
    apply biproduct.hom_ext'
    intro i
    cases i
  · intro _ _ hi
    exact (h.biprod hi).iso (more T)

omit [P.Saturated] in
lemma desc_post {V X : P.RAb} (w : I → (T ⟶ V)) (f : V ⟶ X) :
    biproduct.desc w ≫ f = biproduct.desc (fun j => w j ≫ f) := by
  apply biproduct.hom_ext'
  simp

omit [P.Saturated] in
lemma Spun.post {V X : P.RAb} {w : I → (T ⟶ V)} (h : Spun p w) (f : V ⟶ X) [IsIso f] :
    Spun p (fun j => w j ≫ f) := by
  have := h.mono
  have := h.span
  exact ⟨h.adm, by rw [← desc_post]; infer_instance,
    by rw [← desc_post, Functor.map_comp]; infer_instance⟩

omit [P.Saturated] in
lemma Spun.shoe {R : Stack P.RAb} {z : I → (T ⟶ R.J)} (h : Spun p z) (l : ℝ) :
    Spun p (Tilt.shoe R l z) :=
  h.post _

end Tilt
end BSD.P4

namespace BSD.P4
open Probe SharedCat P3 Vol Parity Rec Landing Graph Depth Log

namespace Tilt

variable {P : Probe.{0}} [P.Saturated] {p : Nat.Primes}
  {T : P.RAb} {W : Lat P} {I : Type}

/-! ## Residue calibration -/

lemma rapid_of_light (F : Fleet P p .H) (h : W.IsControlled)
    {Y : Slots (Raw W.Λ)}
    (g : (Y.image (RCat.core W.tameΛ .H)).Potent)
    (a : Light (Y.image (RCat.core W.tameΛ .H)).lane) :
    Rapid p (fun i =>
      (F.raw h).wt (((Y.image (RCat.core W.tameΛ .H)).raiseStrong g).lane i)) := by
  have d : Bound.LaneDecay (fun i => ENNReal.ofReal (W.eval.obj (Y.lane i)).dim) := by
    have eq (i : ℤ) : ENNReal.ofReal (W.eval.obj (Y.lane i)).dim = mass (Y.lane i) := by
      erw [mass, Lat.rk_Λ, W.eval.map_id, Lat.rank_id]
    simp_rw [eq]
    exact ThinLanes.laneDecay a
  have fit (i) : Keel.FitsCore W.tameΛ (Y.lane i) :=
    (((Y.image (RCat.core W.tameΛ .H)).raiseStrong g).lane i).iseq
  exact calibrated_rapid p (fun i => W.eval.obj (Y.lane i)) d
    (fun i => (F.calibration_raw h).iso _ (fit i))
    (fun i => ((F.calibration_raw h).tie _ (fit i)).wt_eq.symm)

/-! ## Column calibration -/
variable [Fintype I]

private lemma spin
    {X Y : P.RAb} {w : I → (X ⟶ Y)} {f : T ⟶ X} [Mono f]
    (a : Adm p T) (h : Frac.Hull (some p.val) f)
    (g : IsIso (biproduct.desc w)) :
    Spun p (fun i => f ≫ w i) := by
  let Q := Frac.functor (C:=P.RAb) (some p.val)
  have : IsIso (Q.map f) := h.isIso
  refine ⟨adm_block a, ?_, ?_⟩
  · rw [← biproduct.map_desc]
    infer_instance
  · change IsIso (Q.map _)
    rw [← biproduct.mapBiproduct_hom_desc]
    simp_rw [Functor.map_comp]
    erw [← biproduct.map_desc, ← biproduct.mapBiproduct_inv_map_desc Q _ w]
    rw [isIso_comp_left_iff]
    exact (biproduct.mapIso (fun _ : I => asIso (Q.map f)) ≪≫
      (Q.mapBiproduct (fun _:I => X)).symm ≪≫ asIso (Q.map (biproduct.desc w))).isIso_hom

lemma adm_of_tie {F : Fleet P p .H} {h : W.IsControlled}
    {X : Raw W.Λ} {fit : Keel.FitsCore W.tameΛ X}
    {f : T ⟶ (F.raw h).rev.obj (Keel.solo .H X fit)} (t : (F.raw h).Tie f) :
    Adm p T :=
  (adm_unit p (W.eval.obj X)).iso (((F.calibration_raw h).tie X fit).iso ≪≫ t.iso.symm)

omit [P.Saturated] in
private lemma fixture_desc {X Y : P.RAb} (u : Fixture I X Y) :
    IsIso (biproduct.desc u.col) := by
  have : biproduct.desc u.col = (Fixture.standard I X).map u (𝟙 _) := by
    apply (Fixture.standard I X).col_ext
    intro i
    rw [Fixture.col_map, id_comp, Fixture.standard_col, biproduct.ι_desc]
  rw [this]
  infer_instance

lemma spun {D : Type*} [Category* D] [Preadditive D]
    (K : Keel P.RAb D p) {X : D} {Y : P.RAb}
    (u : Fixture I (K.rev.obj X) Y) (a : Adm p T)
    {f : T ⟶ K.rev.obj X} (t : K.Tie f) :
    Spun p (fun i => f ≫ u.col i) := by
  have := t.mono
  exact spin a t.hull (fixture_desc u)

end Tilt
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
