import OAI.Geometry.ExoticSphere.SlotAction.IncidenceWords
import OAI.Geometry.ExoticSphere.SlotAction.TensorGenerators

/-!
Matching labels on the two ends of a slot give generators compatible with the geometric vertex
actions.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SlotAction.ActionComparison
open Charge.Collar Decomposition _root_.OAI.Geometry.ExoticSphere.SlotAction.Incidence Manifold.TorusGluing
open OAI.Geometry.ExoticSphere.Incidence

abbrev IncidenceLabels (m : Bool) := SlotAction.Incidence m → TorusLabel

variable {m : Bool}

abbrev localLabels (f : IncidenceLabels m) (i : live m) : IncidentLabels i :=
  fun d => f ⟨i, d, d.prop⟩

abbrev flatten (s : ∀ i : live m, IncidentLabels i) : IncidenceLabels m :=
  fun a => s a.i ⟨a.s, a.touch⟩

abbrev EquivalentLabels (f g : IncidenceLabels m) : Prop :=
  ∀ i, EqualAbsCharge (localLabels f i) (localLabels g i)

abbrev reflect (s : Slot) (x : TorusLabel) := transform (mirror s) x

private theorem reflect_eq (s : Slot) (x : TorusLabel) :
    reflect s x =
      if s = 4 ∨ s = 5 then (-x.1, 2*x.1+x.2) else (x.2, x.1) := by
  unfold reflect mirror
  split <;> simp [transform, TorusMatrix.midpointReflection, TorusMatrix.swap]

theorem reflect_zero (s : Slot) : reflect s 0 = 0 := by
  simp [reflect_eq]

theorem reflect_sq (s : Slot) (x : TorusLabel) :
    reflect s (reflect s x) = x := by
  rw [reflect_eq, reflect_eq]
  split
  · ext <;> simp
  · rfl

abbrev lowerLabel (f : IncidenceLabels m) (s : Slot) := f (.low m s)

def higherLabel (f : IncidenceLabels m) (s : Slot) : TorusLabel :=
  if h : hi s ∈ live m then f (.high m s h) else 0

def Candidate (f : IncidenceLabels m) (s : Slot) (z : TorusLabel) : Prop :=
  ∃ a b, EqualUpToSign (lowerLabel f s) a ∧ EqualUpToSign (reflect s (higherLabel f s)) b ∧ z = a+b

def Matched (f : IncidenceLabels m) : Prop :=
  ∀ s, Candidate f s 0

section
variable {a b c : TorusLabel}

private theorem trans (p : EqualUpToSign a b) (q : EqualUpToSign b c) : EqualUpToSign a c := by
  rcases p with rfl|rfl
  · exact q
  rcases q with rfl|rfl
  · right; rfl
  · left; rw [neg_neg]

private theorem symm (p : EqualUpToSign a b) : EqualUpToSign b a := by
  rcases p with rfl|rfl
  · left; rfl
  · right; rw [neg_neg]

theorem null_same (p : EqualUpToSign a 0) : a = 0 := by
  rcases p with h|h <;> simpa using h

end

private theorem same_matched {f : IncidenceLabels m} (k : Matched f) (s : Slot) :
    EqualUpToSign (lowerLabel f s) (reflect s (higherLabel f s)) := by
  obtain ⟨a, b, ha, hb, e⟩ := k s
  have hab : EqualUpToSign a b := Or.inr (eq_neg_of_add_eq_zero_left e.symm)
  exact trans ha (trans hab (symm hb))

private theorem flat_kill {s : Slot} {a b : TorusLabel}
    (h : EqualUpToSign a (reflect s b)) (p : a.2 = 0) (q : b.2 = 0) :
    a = 0 ∧ b = 0 := by
  have z : (reflect s b).2 = 0 := by
    rcases h with rfl|rfl <;> simpa using p
  rw [reflect_eq] at z
  obtain e : b.1 = 0 := by split at z <;> simp only [q] at z <;> omega
  obtain rfl : b = 0 := Prod.ext e q
  rw [reflect_zero] at h
  exact ⟨null_same h, rfl⟩

theorem kill_matched {f : IncidenceLabels m} (k : Matched f) (p : EquivalentLabels 0 f) :
    f = 0 := by
  have e (a : SlotAction.Incidence m) : (f a).2 = 0 := by
    have h : |(f a).2| = |(0:ℤ)| := (p a.i ⟨a.s,a.touch⟩).symm
    simpa using h
  have kill (s) : lowerLabel f s = 0 ∧ higherLabel f s = 0 := by
    apply flat_kill (same_matched k s) (e _)
    unfold higherLabel
    split
    · exact e _
    · rfl
  funext a
  rcases a.ends m with ha|⟨h,ha⟩
  · rw [ha]; exact (kill _).1
  rw [ha]
  have w := (kill a.s).2
  rw [higherLabel, dite_eq_left h] at w
  exact w

/-! ## Settlement arithmetic -/

def below (m : Bool) (z : Slot → TorusLabel) : IncidenceLabels m :=
  fun a => if lo a.s = a.i then z a.s else 0

theorem lower_below (m : Bool) (z : Slot → TorusLabel) (s) :
    lowerLabel (below m z) s = z s :=
  ite_eq_left rfl

theorem higher_below (m : Bool) (z : Slot → TorusLabel) (s) :
    higherLabel (below m z) s = 0 := by
  unfold higherLabel; split
  · exact ite_eq_right (lo_lt s).ne
  · rfl

abbrev reflectedUpper (f : IncidenceLabels m) (s : Slot) := reflect s (higherLabel f s)

private theorem parity {f : IncidenceLabels m} (k : Matched f) (s) (z) (h : Candidate f s z) :
    (∃ n : ℤ, z.2 = 2*n) ∧ (hi s ∉ live m → z = 0) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  have q : EqualUpToSign a b := trans (symm ha) (trans (same_matched k s) hb)
  constructor
  · rcases q with rfl|rfl
    · exact ⟨_, (two_mul _).symm⟩
    · exact ⟨0, by simp⟩
  intro p
  rw [higherLabel, dite_eq_right p, reflect_zero] at hb
  obtain rfl := null_same (symm hb)
  rw [add_zero]
  exact null_same q

private theorem solve (s) (n : ℤ) :
    ∃ a : TorusLabel, a.2 = 0 ∧ (reflect s a).2 = 2*n := by
  by_cases h : s = 4 ∨ s = 5
  · exact ⟨(n, 0), rfl, by rw [reflect_eq, ite_eq_left h]; simp⟩
  · exact ⟨(2*n, 0), rfl, by rw [reflect_eq, ite_eq_right h]⟩

theorem dispersion {f : IncidenceLabels m} (k : Matched f) (z : Slot → TorusLabel)
    (h : ∀ s, Candidate f s (z s)) :
    ∃ g : IncidenceLabels m, (∀ s, lowerLabel g s = 0) ∧
      EquivalentLabels (below m z) (below m (reflectedUpper g)) ∧ EquivalentLabels g 0 := by
  choose n hn using (fun s => (parity k s _ (h s)).1)
  choose w hw ew using (fun s => solve s (n s))
  let g : IncidenceLabels m := fun a => if lo a.s = a.i then 0 else w a.s
  have e (s) : (z s).2 = (reflectedUpper g s).2 := by
    unfold reflectedUpper higherLabel
    split
    · next p =>
        have t : g (.high m s p) = w s := ite_eq_right (lo_lt s).ne
        rw [t, ew, hn]
    · next p => rw [(parity k s _ (h s)).2 p, reflect_zero]
  refine ⟨g, fun _ => ite_eq_left rfl, ?_, ?_⟩
  · intro i d
    unfold localLabels below
    split
    · rw [e]
    · rfl
  · intro i d
    unfold localLabels g
    split
    · rfl
    · rw [hw]; rfl

end SlotAction.ActionComparison

end

end OAI.Geometry.ExoticSphere

/-! Compositional reading toward band/face outputs, up to `Isomorphic`. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace SlotAction

open OAI.CategoryTheory.DG Charge.Collar _root_.CategoryTheory
open Decomposition Skein.EnhancedSewing AnnularWords Manifold.TorusGluing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open OAI.Geometry.ExoticSphere.Incidence (Slot)
open ContextPresentation

variable {r : HeightSplitting} {P : SeamDecomposition r} {M : Models}
variable {R : PhasedCategories} {H : Morita.PerfectHulls} {b : CylinderOps}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P}
variable {Y : SplitDiagram (TermContext Color) DGCat} {m : Bool}

theorem RealizesAction.pair
    {X : SplitDiagram (TermContext SignedColor) DGCat} {x y : ContextPresentation SignedColor}
    {S T : Morita.BundledCategory}
    {sx : S → (X.obj x.ctx).Obj} {sy : T → (X.obj y.ctx).Obj}
    {f : (x.sum y).toInputs ⟶ x.toInputs} {hf : Inputs.Total f}
    {act : (S.tensorProduct T) → S}
    (h : RealizesAction X x y sx sy hf act) (r : X.FullyFaithfulSurjSplits)
    (w : ContextPresentation SignedColor) (z) (u : w.toInputs ⟶ x.toInputs) (v : w.toInputs ⟶
        y.toInputs)
    (p : Disjoint (Inputs.usedInputs u) (Inputs.usedInputs v))
    (a : S) (b : T)
    (ha : (X.obj x.ctx).bundled.Isomorphic (X.familyMap w x u z) (sx a))
    (hb : (X.obj y.ctx).bundled.Isomorphic (X.familyMap w y v z) (sy b)) :
    (X.obj x.ctx).bundled.Isomorphic (X.familyMap w x (Inputs.pairing u v p ≫ f) z)
      (sx (act (a, b))) := by
  rw [X.derivedEval_comp w (x.sum y), X.derivedEval_total _ _ hf]
  apply h.at_like r a b <;>
    rw [X.splitSum_derivedEval, ← X.derivedEval_comp, ← X.derivedEval_comp]
  · rw [show Inputs.pairing u v p ≫ x.fst y = u from Inputs.pairing_fst ..]
    exact ha
  · rw [show Inputs.pairing u v p ≫ x.snd y = v from Inputs.pairing_snd ..]
    exact hb

namespace ActionComparison

variable (F) in
abbrev reparametrized (t : TorusMatrix) (a : F.annular.category) : F.annular.category :=
  (F.annular.through t).act.obj a

variable (F) in
abbrev stacked (a b : F.annular.category) : F.annular.category :=
  F.annular.stack.act.obj (a, b)

private theorem vacant (Y : SplitDiagram (TermContext Color) DGCat)
    (x y : ContextPresentation SignedColor) (z) :
    (GluingSquare.signedColor Y).familyMap x y (Inputs.zero _ _) z = chosenTensor Y y := by
  let X := GluingSquare.signedColor Y
  have := (HasObjectLabels.unique_obj X LinearGrammar.empty_zero).some
  rw [← Inputs.comp_zero (Inputs.zero x.toInputs ContextPresentation.nil.toInputs),
      X.derivedEval_comp x ContextPresentation.nil]
  have e : X.familyMap x ContextPresentation.nil (Inputs.zero _ _) z = X.distinguishedObj _ :=
    Subsingleton.elim ..
  rw [e, X.derivedEval_distinguishedObj]
  exact Y.distinguishedObj_pull GluingSquare.rename.preservesSlots.toPreservesCuts y.ctx

variable (c : ActionComparison F Y) (x : ContextPresentation SignedColor) (z : ContextCategory Y x)

def ValidBandLabel (u : x.toInputs ⟶ VertexActions.band) (a : F.annular.category) : Prop :=
  (ContextCategory Y (atom .band)).Isomorphic ((GluingSquare.signedColor Y).familyMap x
      (atom .band) u z) (c.band.obj a)

def ValidVertexLabel (i : Incidence.Seam) (u : x.toInputs ⟶ (atom (vertex i)).toInputs)
    (a : (F.v i).category) :
    Prop :=
  (ContextCategory Y (atom (vertex i))).Isomorphic
    ((GluingSquare.signedColor Y).familyMap x (atom (vertex i)) u z) ((c.vertexComparison i).obj a)

theorem validBandLabel_zero : c.ValidBandLabel x z (Inputs.zero _ _) F.annular.unit := by
  have e : c.band.obj F.annular.unit = chosenTensor Y (atom .band) := c.band.eq
  rw [ValidBandLabel, vacant, e]
  exact .refl _ _

theorem validVertexLabel_zero (i) : c.ValidVertexLabel x z i (Inputs.zero _ _) (F.v i).unit := by
  have e : (c.vertexComparison i).obj (F.v i).unit = chosenTensor Y (atom (vertex i)) :=
    (c.vertexComparison i).eq
  rw [ValidVertexLabel, vacant, e]
  exact .refl _ _

section
variable {c x z}

theorem ValidBandLabel.like {u a b} (ha : c.ValidBandLabel x z u a)
    (hb : c.ValidBandLabel x z u b) :
    F.annular.category.Isomorphic a b :=
  c.band.like.mp (Morita.BundledCategory.Isomorphic.trans
      (Morita.BundledCategory.Isomorphic.symm ha) hb)

theorem ValidBandLabel.step {u a} (h : c.ValidBandLabel x z u a) (t : TorusMatrix) :
    c.ValidBandLabel x z (u ≫ VertexActions.step t) (reparametrized F t a) := by
  rw [ValidBandLabel, SplitDiagram.derivedEval_comp _ x (atom .band),
      SplitDiagram.derivedEval_total _ _ _ (VertexActions.total_step t)]
  exact .trans (isomorphic_map _ h) (c.step t a)

theorem ValidBandLabel.stack {u a v b}
    (ha : c.ValidBandLabel x z u a) (hb : c.ValidBandLabel x z v b)
    (p : Disjoint (Inputs.usedInputs u) (Inputs.usedInputs v)) :
    c.ValidBandLabel x z (Inputs.pairing u v p ≫ VertexActions.stack) (stacked F a b) :=
  c.stack.pair c.splitSurjectiveSignedColor x z u v p a b ha hb

theorem ValidVertexLabel.merge {i u a v b}
    (ha : c.ValidVertexLabel x z i u a) (hb : c.ValidBandLabel x z v b) (d : IncidentSlots i)
    (p : Disjoint (Inputs.usedInputs u) (Inputs.usedInputs v)) :
    c.ValidVertexLabel x z i (Inputs.pairing u v p ≫ VertexActions.merge (vertex i) d)
      (((F.v i).collar d).act.obj (a, b)) :=
  (c.merge i d).pair c.splitSurjectiveSignedColor x z u v p a b ha hb

end

private theorem valid (a : F.annular.category) :
    c.ValidBandLabel (atom .band) (c.band.obj a) (𝟙 _) a := by
  rw [ValidBandLabel, SplitDiagram.derivedEval_id]; exact .refl _ _

include c

theorem stacked_vac (a : F.annular.category) :
    F.annular.category.Isomorphic (stacked F a F.annular.unit) a := by
  have e := (valid c a).stack (c.validBandLabel_zero _ _) (by simp [Inputs.usedInputs_zero])
  obtain k : VertexActions.band.left VertexActions.band ≫ VertexActions.stack = 𝟙 _ :=
    VertexActions.delete_attachBand ..
  unfold Inputs.left at k
  rw [k] at e
  exact e.like (valid c a)

theorem vac_stacked (a : F.annular.category) :
    F.annular.category.Isomorphic (stacked F F.annular.unit a) a := by
  have e := (c.validBandLabel_zero _ _).stack (valid c a) (by simp [Inputs.usedInputs_zero])
  obtain k : VertexActions.band.right VertexActions.band ≫ VertexActions.stack = 𝟙 _ :=
    (VertexActions.right_merge ..).trans VertexActions.step_one
  unfold Inputs.right at k
  rw [k] at e
  exact e.like (valid c a)

theorem reparametrized_vac (t : TorusMatrix) :
    F.annular.category.Isomorphic (reparametrized F t F.annular.unit) F.annular.unit := by
  have h := c.validBandLabel_zero ContextPresentation.nil (chosenTensor Y ContextPresentation.nil)
  have e := h.step t
  rw [Inputs.zero_comp] at e
  exact e.like h

theorem mirror_mirror (s) (a : F.annular.category) :
    F.annular.category.Isomorphic (reparametrized F (mirror s) (reparametrized F (mirror s) a))
      a := by
  have e := ((valid c a).step (mirror s)).step (mirror s)
  rw [Category.id_comp, VertexActions.step_mul, mirror_square, VertexActions.step_one] at e
  exact e.like (valid c a)

end ActionComparison
end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace SlotAction

open OAI.CategoryTheory.DG Charge.Collar _root_.CategoryTheory
open Decomposition Skein.EnhancedSewing AnnularWords Manifold.TorusGluing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open OAI.Geometry.ExoticSphere.Incidence (Slot)
open ContextPresentation

variable {r : HeightSplitting} {P : SeamDecomposition r} {M : Models}
variable {R : PhasedCategories} {H : Morita.PerfectHulls} {b : CylinderOps}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P}
variable {Y : SplitDiagram (TermContext Color) DGCat} {m : Bool}

namespace ActionComparison
variable (c : ActionComparison F Y) (t : TorusLines F.annular)

def paired (_c : ActionComparison F Y) (t : TorusLines F.annular) (f : IncidenceLabels m)
    (s : Slot) :
    F.annular.category :=
  stacked F (t.labelObject (lowerLabel f s)) (reparametrized F (mirror s)
      (t.labelObject (higherLabel f s)))

variable (f : IncidenceLabels m)

theorem paired_simple (s) (h : higherLabel f s = 0) :
    F.annular.category.Isomorphic (c.paired t f s) (t.labelObject (lowerLabel f s)) := by
  rw [paired, h, t.zero]
  exact .trans ((c.reparametrized_vac _).map (F.annular.stack.act.right _))
    (c.stacked_vac _)

theorem paired_below (m : Bool) (z : Slot → TorusLabel) (s) :
    F.annular.category.Isomorphic (c.paired t (below m z) s) (t.labelObject (z s)) := by
  have h := c.paired_simple t (below m z) s (higher_below ..)
  rw [lower_below] at h
  exact h

theorem paired_compatible (s) :
    F.annular.category.DiagonalGenerated (c.paired t f s)
      (fun a => ∃ z, Candidate f s z ∧ a = t.labelObject z) := by
  let l := lowerLabel f s
  let h := higherLabel f s
  apply ((t.turn (mirror s) h).diagonalRetract_zero.map (F.annular.stack.act.right
        (t.labelObject l))).retractOfShifts_next
  apply (t.stack l (reflect s h)).mono
  rintro _ _ ⟨a, b, ha, hb, rfl, rfl⟩
  exact ⟨⟨_, ⟨a, b, ha, hb, rfl⟩, rfl⟩, add_neg_cancel _⟩

theorem paired_apart (s) (k : ¬ Candidate f s 0) :
    F.annular.category.Orthogonal (c.paired t f s) F.annular.unit := by
  apply (c.paired_compatible t f s).orthogonal
  rintro _ ⟨z, h, rfl⟩
  rw [← t.zero]
  apply t.orth
  intro e
  obtain rfl := null_same e
  exact k h

theorem backslide (s) (h : lowerLabel f s = 0) :
    F.annular.category.DiagonalRetract (t.labelObject (reflectedUpper f s)) (c.paired t f s) := by
  have k :
      F.annular.category.DiagonalRetract (reparametrized F (mirror s)
          (t.labelObject (reflectedUpper f s)))
      (t.labelObject (reflect s (reflectedUpper f s))) := (t.turn ..).diagonalRetract_zero
  rw [show reflect s (reflectedUpper f s) = higherLabel f s from reflect_sq ..] at k
  rw [paired, h, t.zero]
  apply (c.mirror_mirror s (t.labelObject (reflectedUpper f s))).symm.diagonalRetract.trans
  exact (k.map (F.annular.through (mirror s)).act).trans (c.vac_stacked _).symm.diagonalRetract

end ActionComparison
end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace SlotAction

open OAI.CategoryTheory.DG Charge.Collar _root_.CategoryTheory
open Decomposition Skein.EnhancedSewing AnnularWords Manifold.TorusGluing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open OAI.Geometry.ExoticSphere.Incidence (Slot)
open ContextPresentation

variable {r : HeightSplitting} {P : SeamDecomposition r} {M : Models}
variable {R : PhasedCategories} {H : Morita.PerfectHulls} {b : CylinderOps}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P}
variable {Y : SplitDiagram (TermContext Color) DGCat} {m : Bool}

namespace ActionComparison
variable (c : ActionComparison F Y) (t : TorusLines F.annular)

open IncidenceWords
open _root_.OAI.Geometry.ExoticSphere.Incidence (hi)

variable (f : IncidenceLabels m)

def incidenceTensor : ContextCategory Y (GluingSquare.Incidences m) :=
  (c.incidencesEquiv m).tensorObject (fun a => t.labelObject (f a))

abbrev vertexLabel (_c : ActionComparison F Y) (t : TorusLines F.annular) (f : IncidenceLabels m)
    (i : SlotAction.live m) :=
  (F.v i).block t (localLabels f i)

private theorem validBandLabel (a : SlotAction.Incidence m) :
    c.ValidBandLabel (GluingSquare.Incidences m) (c.incidenceTensor t f) (incidenceProjection a)
      (t.labelObject (f a)) := by
  have e :
      (GluingSquare.signedColor Y).familyMap (GluingSquare.Incidences m) (atom .band)
        (incidenceProjection a) (c.incidenceTensor t f)
      = c.band.obj (t.labelObject (f a)) :=
    (c.incidencesEquiv m).projection_tensorObject _ a
  rw [ValidBandLabel, e]; exact .refl _ _

private theorem slot (s) :
    c.ValidBandLabel (GluingSquare.Incidences m) (c.incidenceTensor t f)
      (GluingSquare.slotSide m ≫ GluingSquare.Bands.projection s) (c.paired t f s) := by
  by_cases h : hi s ∈ SlotAction.live m
  · rw [slotHere m s h, paired, higherLabel, dite_eq_left h]
    exact (validBandLabel c t f _).stack ((validBandLabel c t f _).step _) _
  · rw [slotFree m s h]
    have w := c.paired_simple t f s (dite_eq_right h)
    exact Morita.BundledCategory.Isomorphic.trans (validBandLabel c t f _) (c.band.like.mpr w.symm)

theorem dispatchNorth :
    (ContextCategory Y GluingSquare.Bands).Isomorphic ((GluingSquare.toSlots Y m).obj
        (c.incidenceTensor t f))
      (c.slotsEquiv.tensorObject (c.paired t f)) := by
  rw [GluingSquare.toSlots_signedColor, ← SplitDiagram.derivedEval_total]
  apply TensorDecomposition.like_tensorObject
  intro s
  change (ContextCategory Y (atom .band)).Isomorphic ((GluingSquare.signedColor Y).componentAt
      GluingSquare.Bands s _) _
  rw [SplitDiagram.componentAt_derivedEval]
  exact slot c t f s

private theorem vertexInput (i : SlotAction.live m) (l : List (IncidentSlots i)) (hn : l.Nodup) :
    c.ValidVertexLabel (GluingSquare.Incidences m) (c.incidenceTensor t f) i
      (IncidenceWords.vertexInput i l)
      (l.foldl (fun x d => (F.v i).layer t x d (f (incidence i d))) (F.v i).unit) := by
  induction l using List.reverseRecOn with
  | nil =>
    rw [vertexInputNil]
    exact c.validVertexLabel_zero _ _ _
  | append_singleton l d ih =>
    obtain ⟨hl, _, k⟩ := List.nodup_append.mp hn
    have e : d ∉ l := fun h => k _ h _ (List.mem_singleton.mpr rfl) rfl
    rw [vertexInputSnoc i l d e, List.foldl_append]
    exact (ih hl).merge (validBandLabel c t f (incidence i d)) d _

private theorem vertexOut (i : SlotAction.live m) :
    c.ValidVertexLabel (GluingSquare.Incidences m) (c.incidenceTensor t f) i
      (GluingSquare.vertexSide m ≫ (GluingSquare.Vertices m).projection i)
        (c.vertexLabel t f i) := by
  rw [vertexInputAll i (Charge.Collar.incidentSlots i) (by simp [Charge.Collar.incidentSlots])]
  exact ActionComparison.vertexInput c t f i (Charge.Collar.incidentSlots i)
    (Finset.nodup_toList ..)

theorem dispatchWest :
    (ContextCategory Y (GluingSquare.Vertices m)).Isomorphic ((GluingSquare.toVertices Y m).obj
        (c.incidenceTensor t f))
      ((c.verticesEquiv m).tensorObject (c.vertexLabel t f)) := by
  rw [GluingSquare.toVertices_signedColor, ← SplitDiagram.derivedEval_total]
  apply TensorDecomposition.like_tensorObject
  intro i
  change (ContextCategory Y (atom (vertex i))).Isomorphic ((GluingSquare.signedColor Y).componentAt
      (GluingSquare.Vertices m) i _) _
  rw [SplitDiagram.componentAt_derivedEval]
  exact vertexOut c t f i

end ActionComparison
end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace SlotAction

open OAI.CategoryTheory.DG Charge.Collar _root_.CategoryTheory
open Decomposition Skein.EnhancedSewing AnnularWords Manifold.TorusGluing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open OAI.Geometry.ExoticSphere.Incidence (Slot)
open ContextPresentation

variable {r : HeightSplitting} {P : SeamDecomposition r} {M : Models}
variable {R : PhasedCategories} {H : Morita.PerfectHulls} {b : CylinderOps}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P}
variable {Y : SplitDiagram (TermContext Color) DGCat} {m : Bool}

namespace ActionComparison
variable (c : ActionComparison F Y) (t : TorusLines F.annular)

theorem protectApart {S : Morita.BundledCategory} {x x' y y' : S}
    (a : S.Isomorphic x x') (b : S.Isomorphic y y')
    (k : S.Orthogonal x' y') : S.Orthogonal x y :=
  a.diagonalRetract.orthogonal (b.diagonalRetract.orthogonal k.symm).symm

section Range
variable {S : Morita.BundledCategory} {I : Type}

structure OrthogonalGenerators (g : I → S) : Prop where
  gen : S.Generates g
  orthogonal (i j) : g i ≠ g j → S.Orthogonal (g i) (g j)

theorem OrthogonalGenerators.rangeGen {g : I → S} (q : OrthogonalGenerators g) :
    S.Generates (fun w : Set.range g => w.val) :=
  fun M h => q.gen M (fun i => h ⟨_, i, rfl⟩)

theorem OrthogonalGenerators.rangeApart {g : I → S} (q : OrthogonalGenerators g) :
    Pairwise (fun x y : Set.range g => S.Orthogonal x.val y.val) := by
  rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ n
  exact q.orthogonal i j (fun e => n (Subtype.ext e))

private theorem swapVac {g : I → S} (q : OrthogonalGenerators g) (zero : I)
    {u : S} (b : S.Isomorphic (g zero) u) (k : S → Prop)
    (h : ∀ i, i ≠ zero → k (g i)) :
    ∃ (K : Type) (f : K → S) (o : K), S.Generates f ∧
      Pairwise (fun i j => S.Orthogonal (f i) (f j)) ∧
      f o = u ∧ (∀ i, i ≠ o → k (f i)) := by
  classical
  let o : Set.range g := ⟨_, zero, rfl⟩
  let f := fun x => if x = o then u else x.val
  have e (x : Set.range g) : S.Isomorphic (f x) x.val := by
    unfold f
    by_cases hx : x = o
    · rw [ite_eq_left hx, hx]; exact b.symm
    · rw [ite_eq_right hx]; exact .refl _ _
  refine ⟨_, f, o, ?_, ?_, ite_eq_left rfl, ?_⟩
  · rw [Morita.BundledCategory.generates_iff]
    intro y
    apply (q.rangeGen.builtFrom y).bind
    rintro _ ⟨x, rfl⟩
    exact .isomorphic (.of ⟨x, rfl⟩) (e x)
  · intro x y n
    exact protectApart (e x) (e y) (q.rangeApart n)
  · rintro ⟨_, i, rfl⟩ n
    rw [show f ⟨_, i, rfl⟩ = g i from ite_eq_right n]
    exact h i (by rintro rfl; exact n rfl)

end Range

theorem orthogonalGenerators (m : Bool) : OrthogonalGenerators (c.incidenceTensor t (m := m)) where
  gen := (c.incidencesEquiv m).gen (fun _ => t.labelObject) (fun _ => t.gen)
  orthogonal f g n := by
    have h : ¬ ∀ a, EqualUpToSign (f a) (g a) := by
      intro h
      apply n
      apply congrArg (c.incidencesEquiv m).tensorObject
      funext a
      rcases h a with e|e
      · rw [e]
      · rw [e, t.neg]
    obtain ⟨a, k⟩ := not_forall.mp h
    exact (c.incidencesEquiv m).orthogonal_of_factor _ _ a (t.orth _ _ k)

theorem incidenceTensorZero (m : Bool) :
    (ContextCategory Y (GluingSquare.Incidences m)).Isomorphic (c.incidenceTensor t 0)
      (chosenTensor Y (GluingSquare.Incidences m)) := by
  have e :
      c.incidenceTensor t (m := m) 0 = (c.incidencesEquiv m).tensorObject
        (fun _ => F.annular.unit) :=
    congrArg (c.incidencesEquiv m).tensorObject (funext (fun _ => t.zero))
  rw [e]; exact c.chosenTensorA m

theorem northApart (f : IncidenceLabels m) (n : ¬ Matched f) :
    (ContextCategory Y GluingSquare.Bands).Orthogonal ((GluingSquare.toSlots Y m).obj
        (c.incidenceTensor t f)) (chosenTensor Y GluingSquare.Bands) := by
  apply protectApart (c.dispatchNorth t f) c.chosenTensorT.symm
  obtain ⟨s, k⟩ := not_forall.mp n
  exact c.slotsEquiv.orthogonal_of_factor _ _ s (c.paired_apart t f s k)

theorem westRest (x : ∀ i : SlotAction.live m, (F.v i).category)
    (i : SlotAction.live m) (h : (F.v i).OrthogonalComplement t (x i)) (f : IncidenceLabels m) :
    (ContextCategory Y (GluingSquare.Vertices m)).Orthogonal ((c.verticesEquiv m).tensorObject x)
      ((GluingSquare.toVertices Y m).obj (c.incidenceTensor t f)) := by
  apply protectApart (.refl _ _) (c.dispatchWest t f)
  exact (c.verticesEquiv m).orthogonal_of_factor _ _ i (h _)

variable (vertexBlockHyp : ∀ i, (F.v i).BlockLaws t)
include vertexBlockHyp

theorem westApart (f g : IncidenceLabels m) (n : ¬ EquivalentLabels f g) :
    (ContextCategory Y (GluingSquare.Vertices m)).Orthogonal ((c.verticesEquiv m).tensorObject
        (c.vertexLabel t f))
      ((GluingSquare.toVertices Y m).obj (c.incidenceTensor t g)) := by
  apply protectApart (.refl _ _) (c.dispatchWest t g)
  obtain ⟨i, h⟩ := not_forall.mp n
  exact (c.verticesEquiv m).orthogonal_of_factor _ _ i ((vertexBlockHyp i).cut _ _ h)

theorem tensorVertexLabel_zero_isomorphic (m : Bool) :
    (ContextCategory Y (GluingSquare.Vertices m)).Isomorphic ((c.verticesEquiv m).tensorObject
        (c.vertexLabel t 0)) (chosenTensor Y (GluingSquare.Vertices m)) :=
  .trans ((c.verticesEquiv m).like (fun i => (vertexBlockHyp i).unit)) (c.chosenTensorL m)

include c in

theorem hasGeneratingFamily (m : Bool) : HasGeneratingFamily Y m := by
  apply swapVac (c.orthogonalGenerators t m) 0 (c.incidenceTensorZero t m) (fun a =>
    (ContextCategory Y (GluingSquare.Vertices m)).Orthogonal (chosenTensor Y (GluingSquare.Vertices m)) ((GluingSquare.toVertices Y m).obj a) ∨
    (ContextCategory Y GluingSquare.Bands).Orthogonal ((GluingSquare.toSlots Y m).obj a) (chosenTensor Y GluingSquare.Bands))
  intro f n
  by_cases k : Matched f
  · left
    apply protectApart (c.tensorVertexLabel_zero_isomorphic t vertexBlockHyp m).symm (.refl _ _)
    exact c.westApart t vertexBlockHyp 0 f (fun p => n (kill_matched k p))
  · right; exact c.northApart t f k

end ActionComparison
end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace SlotAction

open OAI.CategoryTheory.DG Charge.Collar _root_.CategoryTheory
open Decomposition Skein.EnhancedSewing AnnularWords Manifold.TorusGluing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open OAI.Geometry.ExoticSphere.Incidence (Slot)
open ContextPresentation

variable {r : HeightSplitting} {P : SeamDecomposition r} {M : Models}
variable {R : PhasedCategories} {H : Morita.PerfectHulls} {b : CylinderOps}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P}
variable {Y : SplitDiagram (TermContext Color) DGCat} {m : Bool}

namespace ActionComparison
variable {S : Morita.BundledCategory} {vac : S}
variable (c : ActionComparison F Y) (v : AmbientComparison Y m S vac) (t : TorusLines F.annular)

theorem stateL (x : ∀ i : SlotAction.live m, (F.v i).category) :
    (Box Y m).Isomorphic (v.ambient.obj (c.tuple v x))
      ((GluingSquare.fromVertices Y m).obj ((c.verticesEquiv m).tensorObject x)) :=
  (c.vertexTensor v).like x

/-- If for these vertex inputs every linked generator is excluded at L, the tuple is apart from
the unit. -/
theorem exclusion (test : GeneratorsCompatible Y m) (x : ∀ i : SlotAction.live m, (F.v i).category)
    (h : ∀ (f : IncidenceLabels m), Matched f →
      (ContextCategory Y (GluingSquare.Vertices m)).Orthogonal ((c.verticesEquiv m).tensorObject x)
        ((GluingSquare.toVertices Y m).obj (c.incidenceTensor t f))) :
    S.Orthogonal (c.tuple v x) vac := by
  have ev :
      v.ambient.obj vac = (GluingSquare.fromSlots Y m).obj (chosenTensor Y GluingSquare.Bands) :=
    v.ambient.eq.trans (Y.map_distinguishedObj
      (GluingSquare.Bands'.act (GluingSquare.Ambient m) (GluingSquare.total_stack m))).symm
  apply v.ambient.orthogonal_iff.mp
  rw [ev]
  apply protectApart (c.stateL v x) (.refl _ _)
  have q := c.orthogonalGenerators t m
  apply test _ _ q.rangeGen q.rangeApart
  rintro ⟨_, f, rfl⟩
  by_cases k : Matched f
  · left; exact h f k
  · right; exact c.northApart t f k

theorem sink (test : GeneratorsCompatible Y m)
    (x : ∀ i : SlotAction.live m, (F.v i).category) (i : SlotAction.live m)
      (h : (F.v i).OrthogonalComplement t (x i)) :
    S.Orthogonal (c.tuple v x) vac :=
  c.exclusion v t test x (fun f _ => c.westRest t x i h f)

/-! ## Crossing between readings -/

abbrev localizedObject (f : IncidenceLabels m) : S :=
  c.tuple v (c.vertexLabel t f)

abbrev singletons (z : Slot → TorusLabel) : S :=
  (c.slotTensor v).send (fun s => t.labelObject (z s))

private theorem meetAt (Y : SplitDiagram (TermContext Color) DGCat) (m : Bool) (a) :
    (GluingSquare.fromVertices Y m).obj ((GluingSquare.toVertices Y m).obj a) =
      (GluingSquare.fromSlots Y m).obj ((GluingSquare.toSlots Y m).obj a) := by
  change (GluingSquare.toVertices Y m ≫ GluingSquare.fromVertices Y m).obj a = _
  rw [← GluingSquare.square]; rfl

theorem tensor_eq_paired (f : IncidenceLabels m) :
    S.Isomorphic (c.localizedObject v t f) ((c.slotTensor v).send (c.paired t f)) := by
  have e := (c.stateL v _).trans (isomorphic_map (GluingSquare.fromVertices Y m) (c.dispatchWest t f).symm)
  rw [meetAt] at e
  apply v.ambient.like.mp
  exact (e.trans (isomorphic_map (GluingSquare.fromSlots Y m) (c.dispatchNorth t f))).trans
    ((c.slotTensor v).like _).symm

theorem layBelow (z : Slot → TorusLabel) :
    S.Isomorphic (c.localizedObject v t (below m z)) (c.singletons v t z) :=
  (c.tensor_eq_paired v t _).trans ((c.slotTensor v).alike (c.paired_below t m z))

theorem consolidate (f : IncidenceLabels m) :
    S.DiagonalGenerated (c.localizedObject v t f)
      (fun x => ∃ z, (∀ s, Candidate f s (z s)) ∧ x = c.localizedObject v t (below m z)) := by
  apply (c.tensor_eq_paired v t f).diagonalRetract.retractOfShifts_next
  apply ((c.slotTensor v).compatible (c.paired_compatible t f)).trans
  rintro _ ⟨y, h, rfl⟩
  choose z hz e using h
  rw [funext e]
  exact (c.layBelow v t z).symm.diagonalRetract.use ⟨z, hz, rfl⟩

theorem via_reflection_of_lower_zero (g : IncidenceLabels m) (h : ∀ s, lowerLabel g s = 0) :
    S.DiagonalRetract (c.localizedObject v t (below m (reflectedUpper g)))
      (c.localizedObject v t g) :=
  ((c.layBelow v t _).diagonalRetract.trans
    ((c.slotTensor v).via (fun s => c.backslide t g s (h s)))).trans
    (c.tensor_eq_paired v t g).symm.diagonalRetract

/-! ## Settlement -/

variable (vertexBlockHyp : ∀ i, (F.v i).BlockLaws t)
include vertexBlockHyp

theorem localizedObjectZero :
    S.Isomorphic (c.localizedObject v t 0) vac :=
  (c.tuple_like v (c.vertexLabel t 0) _ (fun i => (vertexBlockHyp i).unit)).trans (c.tuple_unit v)

theorem via_regrade {f g : IncidenceLabels m} (h : EquivalentLabels f g) :
    S.DiagonalRetract (c.localizedObject v t f) (c.localizedObject v t g) :=
  (c.vertexTensor v).via (fun i => (vertexBlockHyp i).regrade _ _ (h i))

theorem via_matched (f : IncidenceLabels m) (k : Matched f) :
    S.DiagonalRetract (c.localizedObject v t f) vac := by
  apply (c.consolidate v t f).diagonalRetract
  rintro _ ⟨z, h, rfl⟩
  obtain ⟨g, top, r, w⟩ := dispersion k z h
  apply (c.via_regrade v t vertexBlockHyp r).trans
  apply (c.via_reflection_of_lower_zero v t g top).trans
  exact (c.via_regrade v t vertexBlockHyp w).trans (c.localizedObjectZero v t vertexBlockHyp).diagonalRetract

theorem settlement (test : GeneratorsCompatible Y m) (f : IncidenceLabels m) :
    S.Orthogonal (c.localizedObject v t f) vac ∨ S.DiagonalRetract (c.localizedObject v t f)
      vac := by
  by_cases k : ∃ g, Matched g ∧ EquivalentLabels f g
  · obtain ⟨g, kg, h⟩ := k
    right
    exact (c.via_regrade v t vertexBlockHyp h).trans (c.via_matched v t vertexBlockHyp g kg)
  · left
    exact c.exclusion v t test (c.vertexLabel t f) (fun g kg =>
      c.westApart t vertexBlockHyp f g (fun h => k ⟨g, kg, h⟩))

end ActionComparison

theorem ActionComparison.orthogonalBlocks {A : Manifold.Collars.CollaredPiece 2}
    {w : Slot → Sweep.TorusCollar M (Skein.EnhancedSewing.nil .lifted A)}
    (c : ActionComparison F Y) (N : SewingData F (Y := A) w (SlotAction.live m))
    (v : AmbientComparison Y m N.category N.unit) (e : N.tuple = c.tuple v)
    (t : TorusLines F.annular) (vertexBlockHyp : ∀ i, (F.v i).BlockLaws t)
    (test : GeneratorsCompatible Y m) :
    N.OrthogonalBlocks t where
  blockDegree s := by
    rw [e]
    exact c.settlement v t vertexBlockHyp test (ActionComparison.flatten s)
  tupleDegree x i h := by
    rw [e]
    exact c.sink v t test x i h

end SlotAction

end

end OAI.Geometry.ExoticSphere
