import OAI.CategoryTheory.DG.SplitDiagram.Localization
import OAI.Geometry.ExoticSphere.Charge.CollarAction
import OAI.Geometry.ExoticSphere.SlotAction.VacuumCharge

/-!
Slot charges commute with the action and determine the denominators inverted on active operations.
-/

/-! Denominator family for `SignedColor`. -/

namespace OAI

noncomputable section

set_option maxHeartbeats 40000

open OAI.CategoryTheory.DG _root_.CategoryTheory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace Geometry.ExoticSphere.SlotAction
open _root_.OAI.Geometry.ExoticSphere.SlotAction.Incidence Manifold.TorusGluing Manifold.Gluing

variable {F G : SplitDiagram (TermContext SignedColor) DGCat}

abbrev bandContext : ContextPresentation SignedColor := ContextPresentation.atom .band

abbrev denominators (c : SignedColor) : Set (Morita.PolynomialRing c.slots) :=
  Morita.NonvanishingPolynomials (fun d => Incidence.slotCap d.val)

lemma denominators_of_subsingleton {c : SignedColor} (h : Subsingleton c.slots) {p} :
    p ∈ denominators c ↔ p ≠ 0 :=
  not_congr (by
    rw [← map_zero (MvPolynomial.rename (fun d : c.slots => Incidence.slotCap d.val)),
      (MvPolynomial.rename_injective _ (fun _ _ _ => h.elim ..)).eq_iff])

lemma sub_band : Subsingleton (VertexColor.band : SignedColor).slots :=
  ⟨fun a b => Subtype.ext (Eq.trans (b := 0) a.property (Eq.symm b.property))⟩

lemma denominators_band {p} : p ∈ denominators .band ↔ p ≠ 0 :=
  denominators_of_subsingleton sub_band

lemma denominators_band_rename {p : Morita.PolynomialRing (VertexColor.band : SignedColor).slots}
    (hp : p ∈ denominators .band)
    (c : SignedColor) (d : c.slots) :
    MvPolynomial.rename (fun _ => d) p ∈ denominators c := by
  change MvPolynomial.rename _ _ ≠ 0
  rw [MvPolynomial.rename_rename]
  exact fun h => denominators_band.mp hp <| MvPolynomial.rename_injective _
    (fun _ _ _ => sub_band.elim ..) (h.trans (map_zero _).symm)

namespace VacuumCharge
variable (s : VacuumCharge F bandContext)

/-- Fixed under changes of coordinates. -/
def TurnInvariant : Prop :=
  ∀ t, s.cell.map (F.totalMap bandContext bandContext (VertexActions.total_step t)) = s.cell

variable (x : ContextPresentation SignedColor) (i : x.ι) (r : Bool) (d : (x.color i).slots)

def slotCharge : (F.obj x.ctx).bundled.Center :=
  s.center x (VertexActions.total_attachBand _ i d r) (VertexActions.delete_attachBand ..)

/-- Polynomial expression in slot variables. -/
def polynomialMap : Morita.PolynomialRing (x.color i).slots →ₐ[ℂ] (F.obj x.ctx).bundled.Center :=
  MvPolynomial.aeval (s.slotCharge x i r)

lemma polynomialMap_X :
    s.polynomialMap x i r (MvPolynomial.X d) = s.slotCharge x i r d :=
  MvPolynomial.aeval_X ..

lemma slotCharge_markedEnd (a) :
    (s.slotCharge x i r d).markedEnd a = s.transportCharge x x
      (VertexActions.total_attachBand _ i d r) a :=
  (s.transportCharge_center ..).symm

def IndependentOfTurn (a : (F.obj x.ctx).Obj) : Prop :=
  ∀ i r r' d, (s.slotCharge x i r d).at a = (s.slotCharge x i r' d).at a

def centralDenominators : Set (F.obj x.ctx).bundled.Center :=
  {z | ∃ i r, ∃ p ∈ SlotAction.denominators (x.color i), s.polynomialMap x i r p = z}

def pointwiseDenominators : Denominators (F.obj x.ctx) :=
  {d | ∃ z ∈ s.centralDenominators x, ∃ a, (z.markedEnd a).denominator = d}

lemma polynomialMap_centralDenominators (p) (h : p ∈ SlotAction.denominators (x.color i)) :
    s.polynomialMap x i r p ∈ s.centralDenominators x := ⟨i, r, p, h, rfl⟩

lemma polynomialMap_pointwiseDenominators (p) (h : p ∈ SlotAction.denominators (x.color i)) (a) :
    ((s.polynomialMap x i r p).markedEnd a).denominator ∈ s.pointwiseDenominators x :=
  ⟨_, s.polynomialMap_centralDenominators x i r p h, a, rfl⟩

/-- Standard denominator family for `SignedColor`. -/
def denominators (y : TermContext SignedColor) : Denominators (F.obj y) :=
  s.pointwiseDenominators (.ofCtx y)

structure LocalizationConditions : Prop where
  turnInvariant : s.TurnInvariant
  independentOfTurn (x : ContextPresentation SignedColor) (a) :
    (F.obj x.ctx).bundled.BuiltFrom (s.IndependentOfTurn x) a
  caliber (x : ContextPresentation SignedColor) : s.denominators x.ctx = s.pointwiseDenominators x
  admitsLocalization : F.AdmitsLoc s.denominators

lemma IndependentOfTurn.polynomialMap_at {s : VacuumCharge F bandContext}
    {x : ContextPresentation SignedColor} {a} (h : s.IndependentOfTurn x a)
    (i) (r r') (p) :
    (s.polynomialMap x i r p).at a = (s.polynomialMap x i r' p).at a := by
  let π := Morita.BundledCategory.Center.proj (F.obj x.ctx).bundled a
  have e : π.comp (s.polynomialMap x i r) = π.comp (s.polynomialMap x i r') :=
    MvPolynomial.algHom_ext fun d => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, polynomialMap_X, polynomialMap_X]
      exact h i r r' d
  exact DFunLike.congr_fun e p

end VacuumCharge
end Geometry.ExoticSphere.SlotAction

namespace CategoryTheory.DG.BasedEnd₀

variable {A B : DG.DGCat} {X Y : Type}

def AlgebraFamily (a : A.Obj) (f : Morita.PolynomialRing X → BasedEnd₀ A) : Prop :=
  ∃ φ : Morita.PolynomialRing X →ₐ[ℂ] DGCat.End₀ A a, ∀ p, f p = mk a (φ p)

lemma AlgebraFamily.map {a : A.Obj} {f : Morita.PolynomialRing X → BasedEnd₀ A}
    (h : AlgebraFamily a f)
    (g : A ⟶ B) : AlgebraFamily (g.obj a) (fun p => (f p).map g) := by
  obtain ⟨φ, v⟩ := h
  exact ⟨(DGCat.mapEnd₀ g a).comp φ, fun p => congrArg (BasedEnd₀.map g) (v p)⟩

lemma AlgebraFamily.mapMarked {a : A.Obj} {f : Morita.PolynomialRing X → BasedEnd₀ A}
    (h : AlgebraFamily a f)
    (g : A.marked ⟶ B.marked) : AlgebraFamily (g.obj a) (fun p => (f p).mapMarked g) := by
  obtain ⟨φ, v⟩ := h
  exact ⟨(g.mapEnd₀ a).comp φ, fun p => congrArg (BasedEnd₀.mapMarked g) (v p)⟩

lemma AlgebraFamily.rename {a : A.Obj} {f : Morita.PolynomialRing X → BasedEnd₀ A}
    (h : AlgebraFamily a f)
    (ρ : Y → X) : AlgebraFamily a (fun p => f (MvPolynomial.rename ρ p)) := by
  obtain ⟨φ, v⟩ := h
  exact ⟨φ.comp (MvPolynomial.rename ρ), fun _ => v _⟩

lemma algebraFamily_of_center (φ : Morita.PolynomialRing X →ₐ[ℂ] A.bundled.Center) (a) :
    AlgebraFamily a (fun p => (φ p).markedEnd a) :=
  ⟨(Morita.BundledCategory.Center.proj _ _).comp φ, fun _ => rfl⟩

lemma AlgebraFamily.ext {a b : A.Obj} {f g : Morita.PolynomialRing X → BasedEnd₀ A}
    (h : AlgebraFamily a f) (k : AlgebraFamily b g) (e : a = b)
    (v : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) (p) :
    f p = g p := by
  subst b
  obtain ⟨φ, l⟩ := h
  obtain ⟨ψ, r⟩ := k
  simp_rw [l, r, ext_mk] at v
  rw [l, r, MvPolynomial.algHom_ext v]

lemma inverts_iff (f : A ⟶ B) (x : BasedEnd₀ A) :
    (x.denominator.map f).Invertible ↔ IsUnit (DGCat.mapEnd₀ f x.obj x.endo) := by
  rw [map_denominator, denominator_invertible]
  rfl

end CategoryTheory.DG.BasedEnd₀

attribute [local irreducible] Cochain.coh

lemma CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.does_volt
    (b : Morita.FractionCalculus) {A B : DGCat} {Q : A.Obj → Prop} {i}
    (g : A.bundled.BuiltFrom Q i) (z : A.bundled.Center)
    (f : A ⟶ B)
    (step : ∀ k, Q k → IsUnit (DGCat.mapEnd₀ f k (z.at k))) :
    IsUnit (DGCat.mapEnd₀ f i (z.at i)) := by
  simp_rw [Morita.DegreeZeroEnd.unit_iff_invH] at step ⊢
  have c (k) (t : Morita.DegreeZeroEnd A.bundled.underlying k) :
      (DGCat.mapEnd₀ f k t).cls = (DGCat.quasiFunctor f).underlying.mapCohomology t.cls :=
    (MarkedDG.strict f).mapEnd₀_cls k t
  simp_rw [c] at step ⊢
  exact g.invert_center b z (DGCat.quasiFunctor f).underlying step

namespace Geometry.ExoticSphere.SlotAction.VacuumCharge

variable {F G : SplitDiagram (TermContext SignedColor) DGCat} (s : VacuumCharge F bandContext)
variable (x : ContextPresentation SignedColor) (i : x.ι) (r : Bool)

lemma polynomialMap_actionFamily (a) :
    BasedEnd₀.AlgebraFamily a (fun p => (s.polynomialMap x i r p).markedEnd a) :=
  BasedEnd₀.algebraFamily_of_center (A := F.obj x.ctx) _ _

variable {A : DGCat}

lemma inverts_pointwiseDenominators (f : F.obj x.ctx ⟶ A) :
    InvertsClasses (s.pointwiseDenominators x) f ↔
    ∀ i r, ∀ p ∈ SlotAction.denominators (x.color i), ∀ a,
      IsUnit (DGCat.mapEnd₀ f a ((s.polynomialMap x i r p).at a)) := by
  constructor
  · intro h i r p hp a
    exact (BasedEnd₀.inverts_iff f ((s.polynomialMap x i r p).markedEnd a)).mp
      (h _ (s.polynomialMap_pointwiseDenominators x i r p hp a))
  · rintro h _ ⟨_, ⟨i, r, p, hp, rfl⟩, a, rfl⟩
    exact (BasedEnd₀.inverts_iff f ((s.polynomialMap x i r p).markedEnd a)).mpr (h i r p hp a)

lemma independentOfTurn_pointwiseDenominators (b : Morita.FractionCalculus)
    (gen : ∀ a, (F.obj x.ctx).bundled.BuiltFrom (s.IndependentOfTurn x) a)
    (side : x.ι → Bool) (f : F.obj x.ctx ⟶ A) :
    InvertsClasses (s.pointwiseDenominators x) f ↔
    ∀ i, ∀ p ∈ SlotAction.denominators (x.color i), ∀ a, s.IndependentOfTurn x a →
      IsUnit (DGCat.mapEnd₀ f a ((s.polynomialMap x i (side i) p).at a)) := by
  rw [s.inverts_pointwiseDenominators]
  constructor
  · intro h i p hp a _
    exact h i _ p hp a
  · intro h i r p hp a
    apply (gen a).does_volt b (s.polynomialMap x i r p) f
    intro k thin
    rw [thin.polynomialMap_at i r (side i)]
    exact h i p hp k thin

lemma LocalizationConditions.test {x : ContextPresentation SignedColor}
    {s : VacuumCharge F bandContext} (h : s.LocalizationConditions) (b : Morita.FractionCalculus)
    (side : x.ι → Bool) (f : F.obj x.ctx ⟶ A) :
    InvertsClasses (s.denominators x.ctx) f ↔
    ∀ i, ∀ p ∈ SlotAction.denominators (x.color i), ∀ a, s.IndependentOfTurn x a →
      IsUnit (DGCat.mapEnd₀ f a ((s.polynomialMap x i (side i) p).at a)) := by
  rw [h.caliber x, s.independentOfTurn_pointwiseDenominators x b (h.independentOfTurn x) side f]

end Geometry.ExoticSphere.SlotAction.VacuumCharge

end

end OAI

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

namespace SlotAction

open _root_.CategoryTheory OAI.CategoryTheory.DG Inputs VertexActions Manifold.TorusGluing

abbrev SlotMap (c b : SignedColor) := c.slots → b.slots

def same {c b : SignedColor} (e : c = b) : SlotMap c b :=
  fun d => ⟨d.val, by subst b; exact d.prop⟩

def PreservesDenominators {c b : SignedColor} (ρ : SlotMap c b) : Prop :=
  ∀ p ∈ denominators c, MvPolynomial.rename ρ p ∈ denominators b

lemma preservesDenominators_same {c b : SignedColor} (e : c = b) :
    PreservesDenominators (same e) := by
  subst b
  intro p hp
  change MvPolynomial.rename id p ∈ _
  simpa using hp

lemma preservesDenominators_band {c : SignedColor} (h : c = .band) (b : SignedColor) (d : b.slots) :
    PreservesDenominators (fun _ : c.slots => d) := by
  subst c; exact fun _ hp => denominators_band_rename hp b d

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh

namespace VacuumCharge

variable {F : SplitDiagram (TermContext SignedColor) DGCat} (s : VacuumCharge F bandContext)
  (σ : s.TurnInvariant)
    (x y : ContextPresentation SignedColor) {f : x.toInputs ⟶ y.toInputs}
    (hf : Total f) {a} (ha : s.IndependentOfTurn x a)

lemma IndependentOfTurn.slotCharge_markedEnd_eq {s : VacuumCharge F bandContext} {x : ContextPresentation SignedColor}
    {a} (ha : s.IndependentOfTurn x a)
    (i) (r r') (w) :
    (s.slotCharge x i r w).markedEnd a = (s.slotCharge x i r' w).markedEnd a :=
  (BasedEnd₀.ext_mk a).mpr (ha i r r' w)

include σ ha

lemma transportCharge_puncture (i : x.ι) (w : (x.color i).slots) (t : TorusMatrix) (r r' : Bool) :
    s.transportCharge x x (total_insertInverse i w r t) a = (s.slotCharge x i r' w).markedEnd
      a := by
  have h :=
    s.transportCharge_sub s x x x (.id _) (total_step t⁻¹) (total_attachBand _ i w (r ^^ rev t))
      (σ _) a
  rw [F.totalMap_id] at h
  exact h.trans ((s.slotCharge_markedEnd ..).symm.trans (ha.slotCharge_markedEnd_eq i _ r' w))

variable (j : y.ι) (d : (y.color j).slots)

lemma slide {u v} (e : (f.term j).bandWord d.1 = u ++ v)
    {g : (x.sum bandContext).toInputs ⟶ y.toInputs} (hg : Total g)
    (n : MarkedInsertion f j d.1 u v g) :
    s.transportCharge x y hg a =
      (s.slotCharge y j true d).markedEnd ((F.totalMap x y hf).obj a) := by
  induction v generalizing u g with
  | nil =>
    rw [List.append_nil] at e
    subst u
    rw [slotCharge_markedEnd, ← s.transportCharge_pre x y y hf]
    exact s.transportCharge_congr _ _ _ _ _ (n.unique (markedInsertion_final ..))
  | cons p v ih =>
    obtain ⟨i, t⟩ := p
    have m : (i,t) ∈ (f.term j).bandWord d.1 := by simp [e]
    have hi : x.color i = .band := ((f.term j).band m).1
    let w := same hi.symm bandSlot
    have e' : (f.term j).bandWord d.1 = (u ++ [(i,t)]) ++ v := by simp [e]
    rw [s.transportCharge_congr _ _ _ ((total_insertInverse i w false t).comp hf) _
          (n.unique (markedInsertion_band _ _ _ i w false t e)),
        ← ih e' ((total_insertInverse i w true t).comp hf)
          (markedInsertion_band _ _ _ i w true t e),
        ← s.transportCharge_post x x (total_insertInverse i w false t) y hf,
        ← s.transportCharge_post x x (total_insertInverse i w true t) y hf,
        s.transportCharge_puncture σ x ha i w t false true, s.transportCharge_puncture σ x ha i w t true true]

lemma slide_root (i : x.ι) (h : (f.term j).vertexInput = some i)
    (r : Bool) (w : (x.color i).slots) :
    ((s.slotCharge x i r w).markedEnd a).map (F.totalMap x y hf) =
      (s.slotCharge y j true (same ((f.term j).core h).1 w)).markedEnd
        ((F.totalMap x y hf).obj a) := by
  rw [slotCharge_markedEnd, transportCharge_post]
  exact s.slide σ x y hf ha j _ (List.nil_append _).symm _ (markedInsertion_vertexInput _ _ _ _ _ h)

lemma slide_band (i : x.ι) (t : TorusMatrix) (h : (i, t) ∈ (f.term j).bandWord d.1)
    (r : Bool) (w : (x.color i).slots) :
    ((s.slotCharge x i r w).markedEnd a).map (F.totalMap x y hf) =
      (s.slotCharge y j true d).markedEnd ((F.totalMap x y hf).obj a) := by
  obtain ⟨u, v, e⟩ := List.append_of_mem h
  rw [← s.transportCharge_puncture σ x ha i w t false r, transportCharge_post]
  exact s.slide σ x y hf ha j d e _ (markedInsertion_band _ _ _ i w false t e)

lemma slotCharge_active (i : x.ι) :
    ∃ (j : y.ι) (ρ : SlotMap (x.color i) (y.color j)), PreservesDenominators ρ ∧
      ∀ r w, ((s.slotCharge x i r w).markedEnd a).map (F.totalMap x y hf) =
        (s.slotCharge y j true (ρ w)).markedEnd ((F.totalMap x y hf).obj a) := by
  obtain ⟨j, h⟩ := hf i
  use j
  rcases h with h | ⟨d,t,h⟩
  · exact ⟨_, preservesDenominators_same ((f.term j).core h).1, s.slide_root σ x y hf ha j i h⟩
  · obtain ⟨hi, hd, _⟩ := (f.term j).band h
    exact ⟨_, preservesDenominators_band hi _ ⟨d, hd⟩, s.slide_band σ x y hf ha j ⟨d, hd⟩ i t h⟩

lemma pointwiseDenominators_active (z) (hz : z ∈ s.centralDenominators x) :
    (z.markedEnd a).denominator.map (F.totalMap x y hf) ∈ s.pointwiseDenominators y := by
  obtain ⟨i, r, p, hp, rfl⟩ := hz
  obtain ⟨j, ρ, hρ, h⟩ := s.slotCharge_active σ x y hf ha i
  have k := ((s.polynomialMap_actionFamily x i r a).map (F.totalMap x y hf)).ext
    ((s.polynomialMap_actionFamily y j true ((F.totalMap x y hf).obj a)).rename ρ) rfl
  rw [BasedEnd₀.map_denominator, k]
  · exact s.polynomialMap_pointwiseDenominators _ _ _ _ (hρ p hp) _
  intro d
  rw [MvPolynomial.rename_X, polynomialMap_X, polynomialMap_X, h]

omit ha in
lemma inverts_active (b : CategoryTheory.BigradedDG.Morita.FractionCalculus)
    (h : ∀ a, (F.obj x.ctx).bundled.BuiltFrom (s.IndependentOfTurn x) a)
    {Z : DGCat} {g : F.obj y.ctx ⟶ Z} (hg : InvertsClasses (s.pointwiseDenominators y) g) :
    InvertsClasses (s.pointwiseDenominators x) (F.totalMap x y hf ≫ g) := by
  rw [s.independentOfTurn_pointwiseDenominators x b h (fun _ => true)]
  intro i p hp a ha
  apply (BasedEnd₀.inverts_iff (F.totalMap x y hf ≫ g) ((s.polynomialMap x i true p).markedEnd
        a)).mp
  rw [HomogeneousClass.map_comp]
  exact hg _ (s.pointwiseDenominators_active σ x y hf ha _
      (s.polynomialMap_centralDenominators x i true p hp))

end VacuumCharge
end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

namespace SlotAction

open Inputs VertexActions _root_.CategoryTheory

lemma same_onto {c b : SignedColor} (e : c = b) :
    Function.Surjective (same e) := by
  subst b
  exact fun w => ⟨w, rfl⟩

namespace VertexActions

variable {x y : Inputs SignedColor} (k : y.ι → x.ι) (hk : Function.Injective k)
  (hc : ∀ j, x.color (k j) = y.color j) (j : y.ι)
  (w : (x.color (k j)).slots) (r : Bool)

private lemma pick_comm_aux {z : Inputs SignedColor} (f : z ⟶ x.sum band) :
    (f ≫ attachBand x (k j) w r) ≫ pick x y k hk hc =
      (f ≫ sumMap (pick x y k hk hc) (𝟙 band)) ≫ attachBand y j (same (hc j) w) r := by
  classical
  apply hom_ext
  intro j'
  rw [term_comp_pick]
  apply VertexOperation.ext
  · rw [VertexOperation.vertexInput_ascribe, vertexInput_comp_attachBand,
        vertexInput_comp_attachBand,
      ← term_comp_fst (f ≫ _), Category.assoc, sumMap_fst,
      ← Category.assoc, term_comp_pick, VertexOperation.vertexInput_ascribe, term_comp_fst]

  funext d
  rw [VertexOperation.bandWord_ascribe, bandWord_comp_attachBand, bandWord_comp_attachBand,
      ← term_comp_fst (f ≫ _), Category.assoc, sumMap_fst,
      ← Category.assoc, term_comp_pick, VertexOperation.bandWord_ascribe, term_comp_fst,
      ← term_comp_snd (f ≫ _), Category.assoc, sumMap_snd, Category.comp_id, term_comp_snd]
  simp only [hk.eq_iff]
  simp only [show (x.color (k j) = .band) = (y.color j = .band) by rw [hc j]]
  rfl

lemma attachBand_pick :
    attachBand x (k j) w r ≫ pick x y k hk hc =
      sumMap (pick x y k hk hc) (𝟙 band) ≫ attachBand y j (same (hc j) w) r := by
  simpa only [Category.id_comp] using pick_comm_aux k hk hc j w r (𝟙 _)

end VertexActions

structure Reindexing {C : Type} (x y : ContextPresentation C) where
  k : y.ι ≃ x.ι
  spell (j) : x.color (k j) = y.color j

open OAI.CategoryTheory.DG
attribute [local instance] asGrammar

namespace Reindexing

variable {C : Type} {x y : ContextPresentation C} (e : Reindexing x y)

def symm : Reindexing y x :=
  ⟨e.k.symm, fun i => (e.spell _).symm.trans (congrArg _ (e.k.apply_symm_apply i))⟩

variable [LinearGrammar C]

abbrev arrow : x.toInputs ⟶ y.toInputs :=
  pick _ _ e.k e.k.injective e.spell

lemma total : Total e.arrow :=
  total_pick _ _ _ e.k.surjective

lemma cancel : e.arrow ≫ e.symm.arrow = 𝟙 _ := by
  rw [arrow, arrow, pick_comp, ← pick_id]
  exact pick_congr e.k.apply_symm_apply

lemma inv : e.symm.arrow ≫ e.arrow = 𝟙 _ := by
  rw [arrow, arrow, pick_comp, ← pick_id]
  exact pick_congr e.k.symm_apply_apply

abbrev toContextPresentation (y : ContextPresentation C) : Reindexing (.ofCtx y.ctx) y :=
  ⟨y.key, y.spell⟩

variable (F : SplitDiagram (TermContext C) DGCat)

lemma run_symm :
    F.totalMap x y e.total ≫ F.totalMap y x e.symm.total = 𝟙 _ := by
  rw [F.totalMap_comp, F.totalMap_congr _ _ _ (.id _) e.cancel, F.totalMap_id]

lemma symm_run :
    F.totalMap y x e.symm.total ≫ F.totalMap x y e.total = 𝟙 _ := by
  rw [F.totalMap_comp, F.totalMap_congr _ _ _ (.id _) e.inv, F.totalMap_id]

def iso : F.obj x.ctx ≅ F.obj y.ctx :=
  ⟨_, _, e.run_symm F, e.symm_run F⟩

lemma run_toContextPresentation (y : ContextPresentation C) :
    F.totalMap (.ofCtx y.ctx) y (toContextPresentation y).total = 𝟙 _ := by
  unfold SplitDiagram.totalMap
  rw [← F.map_id]
  congr 1
  rw [ContextPresentation.contextMap]
  change asHom ((ContextPresentation.ofCtx _).fromContext ≫ y.fromContext ≫ y.toContext) = _
  rw [ContextPresentation.on_off, Category.comp_id, ContextPresentation.fromContext]
  change asHom (pick _ _ id _ _) = _
  rw [pick_id]; rfl

end Reindexing

namespace VacuumCharge
attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh

variable {F : SplitDiagram (TermContext SignedColor) DGCat} (s : VacuumCharge F bandContext)
    {x y : ContextPresentation SignedColor} (e : Reindexing x y)

lemma slotCharge_realization (j r w a) :
    ((s.slotCharge x (e.k j) r w).markedEnd a).map (F.totalMap x y e.total) =
      (s.slotCharge y j r (same (e.spell j) w)).markedEnd ((F.totalMap x y e.total).obj a) := by
  rw [slotCharge_markedEnd, slotCharge_markedEnd, transportCharge_post, ← s.transportCharge_pre x y y e.total]
  exact s.transportCharge_congr _ _ _ _ _ (attachBand_pick ..)

lemma polynomialMap_realization (j r p a) :
    ((s.polynomialMap x (e.k j) r p).markedEnd a).map (F.totalMap x y e.total) =
      (s.polynomialMap y j r (MvPolynomial.rename (same (e.spell j)) p)).markedEnd
        ((F.totalMap x y e.total).obj a) := by
  refine ((s.polynomialMap_actionFamily x (e.k j) r a).map (F.totalMap x y e.total)).ext
    ((s.polynomialMap_actionFamily y j r _).rename (same (e.spell j))) rfl ?_ p
  intro d
  rw [MvPolynomial.rename_X, polynomialMap_X, polynomialMap_X, slotCharge_realization]

lemma independentOfTurn_realization {a} (ha : s.IndependentOfTurn x a) :
    s.IndependentOfTurn y ((F.totalMap x y e.total).obj a) := by
  intro j r r' w
  obtain ⟨w, rfl⟩ := same_onto (e.spell j) w
  apply (BasedEnd₀.ext_mk _).mp
  change (s.slotCharge ..).markedEnd _ = (s.slotCharge ..).markedEnd _
  rw [← slotCharge_realization, ← slotCharge_realization, ha.slotCharge_markedEnd_eq _ r r']

lemma pointwiseDenominators_realization_mem {d} (hd : d ∈ s.pointwiseDenominators x) :
    d.map (F.totalMap x y e.total) ∈ s.pointwiseDenominators y := by
  obtain ⟨_, ⟨i, r, p, hp, rfl⟩, a, rfl⟩ := hd
  obtain ⟨j, rfl⟩ := e.k.surjective i
  rw [BasedEnd₀.map_denominator, polynomialMap_realization]
  exact s.polynomialMap_pointwiseDenominators y j r _ (preservesDenominators_same (e.spell j) p hp)
    _

lemma pointwiseDenominators_realization :
    (fun d => d.map (F.totalMap x y e.total)) '' (s.pointwiseDenominators x) =
      s.pointwiseDenominators y := by
  ext d
  constructor
  · rintro ⟨d, h, rfl⟩
    exact s.pointwiseDenominators_realization_mem e h
  · intro h
    exact ⟨_, s.pointwiseDenominators_realization_mem e.symm h, by dsimp only; rw [← HomogeneousClass.map_comp, e.symm_run, HomogeneousClass.map_id]⟩

lemma denominators_pointwiseDenominators (y : ContextPresentation SignedColor) :
    s.denominators y.ctx = s.pointwiseDenominators y := by
  have h := s.pointwiseDenominators_realization (Reindexing.toContextPresentation y)
  rw [Reindexing.run_toContextPresentation] at h
  simp only [HomogeneousClass.map_id, Set.image_id'] at h
  exact h

end VacuumCharge
end SlotAction

end

end OAI.Geometry.ExoticSphere
