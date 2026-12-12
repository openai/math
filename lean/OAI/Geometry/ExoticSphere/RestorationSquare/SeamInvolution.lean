import OAI.Geometry.ExoticSphere.RestorationSquare.JointLocalization

/-!
The ratio of the product of seam classes to the product of slot classes squares to one. Its
factorization gives compatible markings across the restoration square.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace RestorationSquare
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
open OAI.CategoryTheory.BigradedDG.Morita.TensorFractions
  OAI.CategoryTheory.BigradedDG.Morita.CentralFractions

variable {A B C D : Morita.DGAlgebra}
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp

open Restoration.OmittedFactor Incidence OAI.Algebra.BigradedComplex.OrderedProduct Function
open _root_.Ring (inverse mul_inverse_cancel inverse_mul_cancel)
attribute [local irreducible] word slots seams seamsExceptThree

structure AdNilpotentLift (f : Morita.AlgebraMorphism A B) (x : Morita.AlgebraCohomology A) :
    Prop where
  sourceNilpotent : AdNilpotentDegreeZero x
  imageNilpotent : AdLocallyNilpotent (f.ring x)

lemma adNilpotentDegreeZero_inverse {x : Morita.AlgebraCohomology A} (h : AdNilpotentDegreeZero x)
    (u : IsUnit x) :
    AdNilpotentDegreeZero (inverse x) := by
  let f : Morita.CohomologyMap (A.homComplex () ()) (A.homComplex () ()) :=
    .atLeft (A.compPair ..) h.gr
  obtain ⟨y, g, e⟩ := numerator f (x := (inverse x).val) (d := 0) (by
    change Morita.Homogeneous 0 (x * _root_.Ring.inverse x).val
    rw [mul_inverse_cancel _ u]
    exact A.one_degree ())
  have w : y = (inverse x).val :=
    u.mul_left_cancel (M := Morita.AlgebraCohomology A) (b := Morita.toEnd y)
      (c := _root_.Ring.inverse x) e
  exact ⟨w ▸ g, adLocallyNilpotent_inverse h.adLocallyNilpotent u⟩

lemma adNilpotentLift_one (f : Morita.AlgebraMorphism A B) : AdNilpotentLift f 1 :=
  ⟨adNilpotentDegreeZero_one A, by rw [map_one]; exact .one _⟩

namespace AdNilpotentLift
variable {f : Morita.AlgebraMorphism A B} {x y : Morita.AlgebraCohomology A}

lemma mul (p : AdNilpotentLift f x) (q : AdNilpotentLift f y) (c : Commute x y) :
    AdNilpotentLift f (x*y) :=
  ⟨adNilpotentDegreeZero_mul p.sourceNilpotent q.sourceNilpotent c,
    by rw [map_mul]; exact p.imageNilpotent.mul q.imageNilpotent (c.map _)⟩

lemma inv (p : AdNilpotentLift f x) (u : IsUnit x) :
    AdNilpotentLift f (inverse x) :=
  ⟨adNilpotentDegreeZero_inverse p.sourceNilpotent u,
    by rw [map_inverse_unit _ u]; exact adLocallyNilpotent_inverse p.imageNilpotent (u.map _)⟩

end AdNilpotentLift

lemma central_involution {R : Type} [Ring R] [_root_.Algebra ℂ R]
    {u : R} (m : AdLocallyNilpotent u) (q : u * u = 1) :
    ∀ x, Commute u x := by
  have h : AdLocallyNilpotent (1 + u) :=
    (AdLocallyNilpotent.one R).add m (Commute.one_left u)
  let v := (1/2 : ℂ) • (1 + u)
  have vv : v * v = v := by
    unfold v
    rw [smul_mul_assoc, mul_smul_comm, add_mul, one_mul, mul_add, mul_one, q]
    module

  intro x
  have e : v * x = x * v :=
    (h.smul _).central_of_idempotent vv x
  unfold v at e
  rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_one, one_mul] at e
  exact add_left_cancel (smul_right_injective _ (show (1/2 : ℂ) ≠ 0 by norm_num) e)

/-! ## `QuadraticBaseChange` reflects units -/

section
variable {keys : Morita.AlgebraMorphism A B} {b : Morita.AlgebraCohomology B}
  {f : Morita.AlgebraMorphism C D}
variable (g : QuadraticBaseChange keys b f)

include g

lemma quadraticBaseChange_injective : Injective f.ring := by
  intro x y e
  have : ((x, 0) : Morita.AlgebraCohomology C × Morita.AlgebraCohomology C) = (y, 0) :=
    g.basis.1 (by simp only [e])
  exact (Prod.mk.inj this).1

lemma quadraticBaseChange_reflects {x : Morita.AlgebraCohomology C} (u : IsUnit (f.ring x)) :
    IsUnit x := by
  obtain ⟨⟨p, q⟩, h⟩ := g.basis.2 (_root_.Ring.inverse (f.ring x))
  change f.ring p + f.ring q * _ = _ at h
  have : (x*p, x*q) = (1, 0) :=
    g.basis.1 (by
      dsimp only
      rw [map_mul, map_mul, mul_assoc, ←mul_add, h, mul_inverse_cancel _ u, map_one, map_zero,
        zero_mul, add_zero])
  have e := (Prod.mk.inj this).1
  refine isUnit_iff_exists.mpr ⟨p, e, quadraticBaseChange_injective g (u.mul_left_cancel ?_)⟩
  rw [←map_mul, ←mul_assoc, e, one_mul, map_one, mul_one]

lemma quadraticBaseChange_lift {y : Morita.AlgebraCohomology D} (r : y ∈ Set.range f.ring)
    (u : IsUnit y) :
    ∃ v : (Morita.AlgebraCohomology C)ˣ, f.ring v = y := by
  obtain ⟨_, rfl⟩ := r
  let ⟨v, e⟩ := quadraticBaseChange_reflects g u
  exact ⟨v, congrArg f.ring e⟩

end

lemma range_word {ι : Type} (f : Morita.AlgebraMorphism A B) (g : ι → Morita.AlgebraCohomology B)
    (l : List ι) (h : ∀ i ∈ l, g i ∈ Set.range f.ring) :
    word l g ∈ Set.range f.ring := by
  induction l with
  | nil => rw [word_nil]; exact ⟨1,map_one _⟩
  | cons i l ih =>
    obtain ⟨x, hx⟩ := h i List.mem_cons_self
    obtain ⟨y, hy⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    exact ⟨x*y, by rw [map_mul, word_cons, hx, hy]⟩

structure SlotLift (f : Morita.AlgebraMorphism A B) (S : Set (Morita.AlgebraCohomology A))
    (p : Morita.DegreeZeroClass B ()) (x : Morita.AlgebraCohomology A) :
    Prop where
  mem : x ∈ S
  matches_pin : f.ring x = p.toEnd
  adNilpotentLift : AdNilpotentLift f x

variable {keys : Morita.AlgebraMorphism A B} {b : Morita.AlgebraCohomology B}
  {res : Morita.AlgebraMorphism C D}
variable (t : RestrictionSquare res)

structure DenominatorData (g : QuadraticBaseChange keys b t.adjoinFactor)
    (l : Detection.Traces D ()) (S : Set (Morita.AlgebraCohomology t.restoredBase))
    (slot : Slot → Morita.AlgebraCohomology t.restoredBase) (i : Seam)
      (x : Morita.AlgebraCohomology t.restoredBase) : Prop where
  slotLift : SlotLift t.full S (l.seam i) x
  square : x ^ 2 = word (incidentSlots i) slot
  mem_range : i ≠ 3 → x ∈ Set.range t.adjoinFactor.ring
  distinguished_eq : i = 3 → x = g.extensionMap.ring b

structure SlotLifts (g : QuadraticBaseChange keys b t.adjoinFactor)
    (l : Detection.Traces D ()) where
  S : Set (Morita.AlgebraCohomology t.restoredBase)
  commute (x y) : x ∈ S → y ∈ S → Commute x y
  slot : Slot → Morita.AlgebraCohomology t.restoredBase
  slotLift (j) : SlotLift t.full S (l.slot j) (slot j)
  unit (j) : IsUnit (slot j)
  slot_mem_range (j) : slot j ∈ Set.range t.adjoinFactor.ring
  seam : Seam → Morita.AlgebraCohomology t.restoredBase
  relations (i) : DenominatorData t g l S slot i (seam i)

namespace SlotLifts
variable {t} {g : QuadraticBaseChange keys b t.adjoinFactor} {l : Detection.Traces D ()}
variable (v : SlotLifts t g l)

lemma seams_unit (i) : IsUnit (v.seam i) :=
  (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp (by
    rw [(v.relations i).square]
    exact word_unit v.unit _)

lemma slots_comm (j k) : Commute (v.slot j) (v.slot k) :=
  v.commute _ _ (v.slotLift j).mem (v.slotLift k).mem

lemma seams_comm (i k) : Commute (v.seam i) (v.seam k) :=
  v.commute _ _ (v.relations i).slotLift.mem (v.relations k).slotLift.mem

def seamProduct := word seams v.seam

def slotProduct := word slots v.slot

def ratio := _root_.Ring.inverse v.slotProduct * v.seamProduct

lemma slotProduct_unit : IsUnit v.slotProduct := word_unit v.unit _

lemma commute_words : Commute v.seamProduct v.slotProduct :=
  comm_words (fun i j => v.commute _ _ (v.relations i).slotLift.mem (v.slotLift j).mem) _ _

lemma square_words : v.seamProduct ^ 2 = v.slotProduct * v.slotProduct := by
  rw [seamProduct, slotProduct, ←word_pow _ _ v.seams_comm,
    word_congr _ (fun i _ => (v.relations i).square),
    ←word_flatMap, word_perm _ v.slots_comm incidentSlots_perm, word_append]

lemma ratio_slotProduct : v.ratio * v.slotProduct = v.seamProduct := by
  rw [ratio, mul_assoc, v.commute_words.eq, ←mul_assoc, inverse_mul_cancel _ v.slotProduct_unit,
      one_mul]

lemma ratio_square : v.ratio * v.ratio = 1 := by
  apply v.slotProduct_unit.mul_right_cancel
  rw [mul_assoc, v.ratio_slotProduct, ratio, mul_assoc, ←pow_two, v.square_words,
    ←mul_assoc, inverse_mul_cancel _ v.slotProduct_unit]

lemma ratio_adNilpotentLift : AdNilpotentLift t.full v.ratio := by
  have x : AdNilpotentLift t.full v.slotProduct :=
    word_induction_of_commute (adNilpotentLift_one _) v.slots_comm AdNilpotentLift.mul (fun i => (v.slotLift i).adNilpotentLift) _
  have y : AdNilpotentLift t.full v.seamProduct :=
    word_induction_of_commute (adNilpotentLift_one _) v.seams_comm AdNilpotentLift.mul (fun i => (v.relations i).slotLift.adNilpotentLift) _
  exact (x.inv v.slotProduct_unit).mul y (comm_inverse v.slotProduct_unit v.commute_words).symm

lemma factor :
    ∃ c : (Morita.AlgebraCohomology t.omittedBase)ˣ, v.ratio = t.adjoinFactor.ring c *
      g.extensionMap.ring b := by
  obtain ⟨p, hp⟩ :=
    quadraticBaseChange_lift g (range_word _ _ _ (fun i _ => v.slot_mem_range i)) v.slotProduct_unit
  obtain ⟨q, hq⟩ := quadraticBaseChange_lift g
    (range_word _ _ seamsExceptThree (fun i h => (v.relations i).mem_range ((mem_seamsExceptThree i).mp h)))
    (word_unit v.seams_unit _)
  change _ = v.slotProduct at hp
  use p⁻¹*q
  rw [ratio, seamProduct, word_perm _ v.seams_comm seams_perm_three_last, word_append,
      word_singleton,
      (v.relations 3).distinguished_eq rfl, ←hp, Units.val_mul, map_mul, hq,
      ←map_inverse_unit _ p.isUnit, Ring.inverse_unit, mul_assoc]

lemma interlock :
    ∃ i : TraceInvolution t g l,
      (∀ j, (i.traces.slot j).toEnd = v.slot j) ∧ (∀ j, (i.traces.seam j).toEnd = v.seam j) := by
  obtain ⟨c, hc⟩ := v.factor
  have sq : t.full.ring v.ratio * t.full.ring v.ratio = 1 := by
    rw [←map_mul, v.ratio_square, map_one]
  let here : Morita.CentralInvolution t.restoredBase :=
    ⟨v.ratio, v.ratio_adNilpotentLift.sourceNilpotent.gr,
    central_involution v.ratio_adNilpotentLift.sourceNilpotent.adLocallyNilpotent v.ratio_square, v.ratio_square⟩
  let last : Morita.CentralInvolution D :=
    ⟨t.full.ring v.ratio, t.full.mapCohomology.map_degree
        v.ratio_adNilpotentLift.sourceNilpotent.gr,
    central_involution v.ratio_adNilpotentLift.imageNilpotent sq, sq⟩
  let z : Detection.Traces t.restoredBase () :=
    ⟨fun j => ⟨v.slot j, (v.slotLift j).adNilpotentLift.sourceNilpotent.gr⟩,
     fun i => ⟨v.seam i, (v.relations i).slotLift.adNilpotentLift.sourceNilpotent.gr⟩⟩
  have carries : Detection.PreservesTraces t.full z l :=
    ⟨fun j => (v.slotLift j).matches_pin,
      fun i => (v.relations i).slotLift.matches_pin⟩
  exact ⟨⟨⟨c, here, hc⟩, z, carries, v.slotProduct_unit, v.ratio_slotProduct, last, rfl⟩,
      fun _ => rfl, fun _ => rfl⟩

end SlotLifts
end RestorationSquare

end

end OAI.Geometry.ExoticSphere

/-!
## Trace incidence at a crossing

Square laws and agreement (including sign).
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace RestorationSquare
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
open OAI.CategoryTheory.BigradedDG.Morita.TensorFractions
  OAI.CategoryTheory.BigradedDG.Morita.CentralFractions

variable {A B C D : Morita.DGAlgebra}
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp

open Restoration.OmittedFactor Charge.Collar Incidence Sweep Skein.EnhancedSewing Decomposition
  AnnularWords JetBounds AxisComparison
open MvPolynomial (X rename)
variable {x : HeightSplitting} {P : SeamDecomposition x} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps} {H : Morita.PerfectHulls}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P} {O : WestComplement P}
  {w : Slot → TorusCollar M x.positiveBoundary}
variable {r : SlotEstimate F.annular.algebra} {l : Morita.JetLocalizations}
variable {d : InvertFirstJet r} {g : VertexCharts F r l}
variable {s : PantsLocalizations g d} {wh : TorusAction d.estimate}
variable {N : OmissionDiagram F O w}
attribute [local irreducible] Morita.tensorFamily Morita.tensorMapFamily Morita.includeFactor

variable {walk : AxisComparisons s} {br : wh.SlotBaseChange}
variable {c : RestorationDiagram N walk br} {a : Restoration.OmittedFactor.RestorationSquare N r.first}

open OAI.Algebra.BigradedComplex.OrderedProduct
variable {tr : Detection.Traces (R.C x.positiveBoundary) emptyTangle}
attribute [local irreducible] word Incidence.incidentSlots

/-! ## Product of variables -/

private lemma enumeration (i : Incidence.Seam) :
    ∃ l : List (IncidentSlots i), l.map Subtype.val = Incidence.incidentSlots i ∧ l.Nodup ∧
      l.toFinset = Finset.univ := by
  have h (j) : j ∈ Incidence.incidentSlots i ↔ Incident i j := by simp [Incidence.incidentSlots]
  let l : List (IncidentSlots i) := (Incidence.incidentSlots i).attachWith _ (fun j => (h j).mp)
  have e : l.map Subtype.val = Incidence.incidentSlots i := by simp [l]
  have n : (Incidence.incidentSlots i).Nodup := by
    unfold Incidence.incidentSlots
    exact (List.nodup_finRange _).filter _
  refine ⟨l, e, (show (l.map Subtype.val).Nodup by rwa [e]).of_map _, ?_⟩
  apply Finset.eq_univ_of_forall
  intro a
  simpa [l, h] using a.property

lemma word_ring {i} (p : Morita.PolynomialRing (IncidentSlots i) →ₐ[ℂ] Morita.AlgebraCohomology A)
    (z : Slot → Morita.AlgebraCohomology A)
    (h : ∀ a, p (X a) = z a) :
    p (∏ a, X a) = word (Incidence.incidentSlots i) z := by
  obtain ⟨l, e, n, u⟩ := enumeration i
  have v : (∏ a : IncidentSlots i, X a) = (word l X : Morita.PolynomialRing (IncidentSlots i)) := by
    rw [←u, List.prod_toFinset _ n, word]
  rw [v, word_map, ←e, word_reindex]
  exact word_congr _ (fun a _ => h a)

/-! ## Seam marks at vertices -/

lemma mark_centralDegreeZero (k : TraceCompatibility g N tr) (i : Incidence.Seam) :
    CentralDegreeZero (k.mark i).toEnd :=
  ⟨(k.mark i).degree, k.central i⟩

def markedImage (s : PantsLocalizations g d) (k : TraceCompatibility g N tr) (i : Incidence.Seam) :=
  (s.localizedVertex i).map.algebraClass.algebraMap (k.mark i).toEnd

lemma markedImage_centralDegreeZero (s : PantsLocalizations g d) (k : TraceCompatibility g N tr)
    (i : Incidence.Seam) :
    CentralDegreeZero (markedImage s k i) :=
  (mark_centralDegreeZero k i).localize (s.localizedVertex i).isLocalization

lemma seamClass_markedImage (s : PantsLocalizations g d) (k : TraceCompatibility g N tr)
    (i : Incidence.Seam) (h : i.val < 6) :
    (s.chart i h).comparison.algebraClass.algebraMap (s.chart i h).root = markedImage s k i := by
  have e : (g i h).comparison.algebraClass ≫ₜ (s.localizedVertex i).map.algebraClass =
      (s.raise i h).algebraClass ≫ₜ (s.chart i h).comparison.algebraClass :=
    ofMorphism_eq.mpr (s.changeS i h).commutes
  rw [←s.equal, ←ofMorphism_algebraMap, ←comp_algebraMap, ←e, comp_algebraMap, markedImage,
      ←k.across i h]
  rfl

lemma seamClass_centralDegreeZero (s : PantsLocalizations g d) (i : Incidence.Seam)
    (h : i.val < 6) :
    CentralDegreeZero (s.chart i h).root :=
  ⟨(s.chart i h).basis.degree true, (s.chart i h).mild.comm _⟩

lemma seamClass_square (s : PantsLocalizations g d) (i : Incidence.Seam) (h : i.val < 6)
    (f : Morita.AlgebraMorphismClass (s.chart i h).coefficientRing A) (z : Slot →
        Morita.AlgebraCohomology A)
    (hz : ∀ a : IncidentSlots i, z a = f.algebraMap ((RestorationSquare.slotMap s i h a).algebraMap
          d.estimate.generators.constantTerm)) :
    f.algebraMap (s.chart i h).root ^ 2 = word (Incidence.incidentSlots i) z := by
  have e :
      (s.chart i h).root ^ 2 = (seamMap s i h).algebraMap ((legModel d l i).eval (∏ a, X a)) := by
    rw [(s.chart i h).square, seamMap, comp_algebraMap]
    rfl
  rw [←map_pow, e]
  exact word_ring (f.algebraMap.comp ((seamMap s i h).algebraMap.comp (legModel d l i).eval)) z
    (fun a => by rw [hz, AlgHom.comp_apply, AlgHom.comp_apply, seamMap_eval])

lemma markedImage_square (s : PantsLocalizations g d) (bs : ParameterCompatibility F r)
    (k : TraceCompatibility g N tr) (i : Incidence.Seam)
    (f : Morita.AlgebraMorphismClass (s.localizedVertex i).target A) (z : Slot →
        Morita.AlgebraCohomology A)
    (hz : ∀ a : IncidentSlots i, z a = f.algebraMap ((targetSlotMap s i a).algebraMap
          d.estimate.generators.constantTerm)) :
    f.algebraMap (markedImage s k i) ^ 2 = word (Incidence.incidentSlots i) z := by
  rw [markedImage, ←map_pow, ←map_pow, k.square]
  exact word_ring (f.algebraMap.comp ((s.localizedVertex i).map.algebraClass.algebraMap.comp
        ((F.v i).vertex.localizedEndEval emptyTangle))) z
    (fun a => by rw [hz, targetSlotMap_t s bs]; rfl)

/-! ## Away from seam 3 -/

namespace RestorationDiagram

variable (c)

def omittedSeamClass (k : TraceCompatibility g N tr) (i : Incidence.Seam) (hi : i ≠ 3) :
    Morita.AlgebraCohomology c.H0 :=
  if h : i < 3 then
    let j : HandleSeams := ⟨i, h⟩
    (c.p j).algebraMap (s.chart j (handleSeam_lt_six j)).root
  else
    let j : RemainingSeams := ⟨i, (lt_or_gt_of_ne hi).resolve_left h⟩
    (c.q j).algebraMap (markedImage s k j)

lemma omittedSeamClass_spec (bs : ParameterCompatibility F r) (k : TraceCompatibility g N tr)
    (i : Incidence.Seam) (hi : i ∈ includedSeams) :
    let z := c.omittedSeamClass k i hi
    z ∈ c.initialImages ∧ Morita.Homogeneous 0 z.val ∧ z ^ 2 =
      word (Incidence.incidentSlots i) c.slotClass ∧
      c.omittedPath.algebraMap z =
      c.omitLift.algebraMap ((N.omitted.v i hi).algebraClass.algebraMap (k.mark i).toEnd) := by
  revert i
  apply includedSeams_cases
  · intro i
    have a := seamClass_centralDegreeZero s i (handleSeam_lt_six i)
    rw [omittedSeamClass, dite_eq_left (show i.val < 3 from i.property)]
    change (c.p i).algebraMap (s.chart i (handleSeam_lt_six i)).root ∈ _ ∧ Morita.Homogeneous 0 _ ∧
      _ ∧
      c.omittedPath.algebraMap ((c.p i).algebraMap (s.chart i (handleSeam_lt_six i)).root) = _
    refine ⟨c.toInitialCorner.p_initialImages i ⟨_, a.centralAntidiagonal, rfl⟩,
        (c.p i).onCohomology.map_degree a.degree,
      seamClass_square s i (handleSeam_lt_six i) (c.p i) _ (c.toInitialCorner.p_slotClass i), ?_⟩
    rw [←comp_algebraMap, ←comp_algebraMap, omittedPath, c.handle_compatibility,
        c.handle_factorization, comp_algebraMap, seamClass_markedImage s k,
      comp_algebraMap]
    rfl
  · intro i
    have a := markedImage_centralDegreeZero s k i
    rw [omittedSeamClass, dite_eq_right (not_lt_of_ge (show (3 : Incidence.Seam) <
            i.val from i.property).le)]
    change (c.q i).algebraMap (markedImage s k i) ∈ _ ∧ Morita.Homogeneous 0 _ ∧ _ ∧
      c.omittedPath.algebraMap ((c.q i).algebraMap (markedImage s k i)) = _
    refine ⟨c.toInitialCorner.q_initialImages i ⟨_, a.centralAntidiagonal, rfl⟩,
        (c.q i).onCohomology.map_degree a.degree,
      markedImage_square s bs k i (c.q i) _ (c.toInitialCorner.q_slotClass i), ?_⟩
    rw [←comp_algebraMap _ c.omitLift, c.remaining_factorization, comp_algebraMap, comp_algebraMap]
    rfl

def fullSlotClass (j : Slot) := c.build.algebraMap (c.slotClass j)

structure SupportedLift (p : Morita.DegreeZeroClass N.full.algebra ())
    (z : Morita.AlgebraCohomology c.A0) :
    Prop where
  mem : z ∈ c.fullImages
  gr : Morita.Homogeneous 0 z.val
  image_eq : c.fullPath.algebraMap z = c.fullLift.algebraMap p.toEnd
  mem_legDenominators : p.toEnd ∈ legDenominators N.full

lemma fullSlotClass_fullImages (bs : ParameterCompatibility F r) (j : Slot) :
    c.fullSlotClass j ∈ c.fullImages :=
  .inl ⟨_, c.toInitialCorner.slotClass_initialImages bs j, rfl⟩

lemma slot_supportedLift (bs : ParameterCompatibility F r) (u : SewingConditions N.full)
    (k : TraceCompatibility g N tr) (j : Slot) :
    c.SupportedLift ((localizedTraces N tr).slot j) (c.fullSlotClass j) :=
  ⟨c.fullSlotClass_fullImages bs j, c.build.onCohomology.map_degree
      (c.toInitialCorner.slotClass_gr j),
    by rw [k.atSlot]; exact c.fullPath_slotCompatibility bs j,
    by rw [k.atSlot]; exact u.localizedEval_legDenominators j⟩

lemma seam_mem_denominators (k : TraceCompatibility g N tr) (i : Incidence.Seam) :
    ((localizedTraces N tr).seam i).toEnd ∈ legDenominators N.full := by
  rw [k.atSeam]
  exact pier_legDenominators N.full i trivial (mark_centralDegreeZero k i).centralAntidiagonal

def fullSeamClass (k : TraceCompatibility g N tr) (i : Incidence.Seam) :
    Morita.AlgebraCohomology c.A0 :=
  if h : i = 3 then c.piece.algebraMap (distinguishedSeam s).root else c.build.algebraMap
    (c.omittedSeamClass k i h)

lemma fullSeamClass_spec (bs : ParameterCompatibility F r) (k : TraceCompatibility g N tr)
    (i : Incidence.Seam) :
    let z := c.fullSeamClass k i
    c.SupportedLift ((localizedTraces N tr).seam i) z ∧ z ^ 2 =
      word (Incidence.incidentSlots i) c.fullSlotClass ∧
      (i ≠ 3 → z ∈ Set.range c.build.algebraMap) ∧ (i = 3 → z = c.piece.algebraMap
          (distinguishedSeam s).root) := by
  by_cases h : i = 3
  · subst i
    have a := seamClass_centralDegreeZero s 3 (by decide)
    rw [fullSeamClass, dite_eq_left rfl]
    dsimp only
    refine ⟨
      ⟨.inr ⟨_, a.centralAntidiagonal, rfl⟩, c.piece.onCohomology.map_degree a.degree, ?_, seam_mem_denominators k 3⟩,
      seamClass_square s 3 (by decide) c.piece _ c.piece_slotClass,
      fun w => (w rfl).elim, fun _ => rfl⟩
    rw [k.atSeam, ←ofMorphism_algebraMap, ←comp_algebraMap, ←comp_algebraMap, fullPath,
        c.distinguished_compatibility,
      c.distinguished_factorization, comp_algebraMap, seamClass_markedImage s k, comp_algebraMap]
    rfl
  · rw [fullSeamClass, dite_eq_right h]
    dsimp only
    let x := c.omittedSeamClass k i h
    obtain ⟨m, g, w, d⟩ := c.omittedSeamClass_spec bs k i h
    refine ⟨
      ⟨.inl ⟨x, m, rfl⟩, c.build.onCohomology.map_degree g, ?_, seam_mem_denominators k i⟩,
      by rw [←map_pow,w,word_map]; rfl,
      fun _ => ⟨x, rfl⟩, fun r => (h r).elim⟩
    have e :
        (N.omitted.v i h).algebraClass ≫ₜ N.restore.algebraClass =
          (N.full.v i trivial).algebraClass :=
      ofMorphism_eq.mpr (N.atPier i h)
    rw [k.atSeam, ←comp_algebraMap, ←c.comm, comp_algebraMap, d, ←comp_algebraMap, c.via,
      comp_algebraMap, ←comp_algebraMap (N.omitted.v i h).algebraClass, e]
    rfl

end RestorationDiagram
end RestorationSquare

end

end OAI.Geometry.ExoticSphere

/-! Through joint localization and to the final actual traces. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace RestorationSquare
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
open OAI.CategoryTheory.BigradedDG.Morita.TensorFractions
  OAI.CategoryTheory.BigradedDG.Morita.CentralFractions

variable {A B C D : Morita.DGAlgebra}
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp

open Restoration.OmittedFactor Charge.Collar Incidence Sweep Skein.EnhancedSewing Decomposition
  AnnularWords JetBounds AxisComparison
open MvPolynomial (X rename)
variable {x : HeightSplitting} {P : SeamDecomposition x} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps} {H : Morita.PerfectHulls}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P} {O : WestComplement P}
  {w : Slot → TorusCollar M x.positiveBoundary}
variable {r : SlotEstimate F.annular.algebra} {l : Morita.JetLocalizations}
variable {d : InvertFirstJet r} {g : VertexCharts F r l}
variable {s : PantsLocalizations g d} {wh : TorusAction d.estimate}
variable {N : OmissionDiagram F O w}
attribute [local irreducible] Morita.tensorFamily Morita.tensorMapFamily Morita.includeFactor

variable {walk : AxisComparisons s} {br : wh.SlotBaseChange}
variable {c : RestorationDiagram N walk br} {a : Restoration.OmittedFactor.RestorationSquare N r.first}

open OAI.Algebra.BigradedComplex.OrderedProduct
variable {tr : Detection.Traces (R.C x.positiveBoundary) emptyTangle}
attribute [local irreducible] word Incidence.incidentSlots

namespace JointLocalization

variable (n : JointLocalization a c)

def localizedImages : Set (Morita.AlgebraCohomology n.restrictionSquare.restoredBase) :=
  n.right.algebraMap '' c.fullImages

lemma localizedImages_denominators (bs : ParameterCompatibility F r) :
    Denominators n.localizedImages := by
  apply n.right_loc.push c.fullImages_denominators
  rintro x m _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
  exact poly_commute (c.build.algebraMap.comp n.slotEvaluation) x
    (fun j => by
      rw [AlgHom.comp_apply, n.val]
      exact c.fullImages_denominators.comm _ _ m (c.fullSlotClass_fullImages bs j)) p

lemma image_lift (u : SewingConditions N.full) (bs : ParameterCompatibility F r)
    {p : Morita.DegreeZeroClass N.full.algebra ()} {z : Morita.AlgebraCohomology c.A0}
      (h : c.SupportedLift p z) :
    SlotLift n.restrictionSquare.full n.localizedImages (p.map a.full.map)
      (n.right.algebraMap z) := by
  have m : n.right.algebraMap z ∈ n.localizedImages := ⟨_, h.mem, rfl⟩
  have e :
      n.restrictionSquare.full.algebraClass.algebraMap (n.right.algebraMap z) =
        a.full.map.algebraClass.algebraMap p.toEnd := by
    rw [←comp_algebraMap, n.full_commutes, comp_algebraMap, h.image_eq, ←comp_algebraMap,
        n.ends.full_lift]
  rw [ofMorphism_algebraMap, ofMorphism_algebraMap] at e
  exact ⟨m, e, ⟨n.right.onCohomology.map_degree h.gr,
        ((n.localizedImages_denominators bs).adLocallyNilpotent _ m).adLocallyNilpotent⟩,
    by rw [e]; exact (u.legDenominators_final r a.full p.toEnd h.mem_legDenominators).adLocallyNilpotent⟩

lemma mem_range {z : Morita.AlgebraCohomology c.A0} (h : z ∈ Set.range c.build.algebraMap) :
    n.right.algebraMap z ∈ Set.range n.restrictionSquare.adjoinFactor.ring := by
  obtain ⟨x, rfl⟩ := h
  rw [←comp_algebraMap, n.beckChevalley.comm, comp_algebraMap]
  exact ⟨_, rfl⟩

def slot (j : Slot) := n.right.algebraMap (c.fullSlotClass j)

lemma slot_unit (j : Slot) : IsUnit (n.slot j) :=
  n.right_loc.unit _ ⟨_, ⟨_, nonvanishing_X _ j, n.val j⟩, rfl⟩

variable (u : SewingConditions N.full) (bs : ParameterCompatibility F r)
  (k : TraceCompatibility g N tr)

include u bs k

lemma slot_lifts (j : Slot) :
    SlotLift n.restrictionSquare.full n.localizedImages ((a.traces tr).slot j) (n.slot j) :=
  n.image_lift u bs (c.slot_supportedLift bs u k j)

lemma seamRelation (gem : QuadraticRelation s n.restrictionSquare.adjoinFactor)
    (h : gem.extensionMap.algebraClass = c.piece ≫ₜ n.right) (i : Incidence.Seam) :
    DenominatorData n.restrictionSquare gem (a.traces tr) n.localizedImages n.slot i
      (n.right.algebraMap (c.fullSeamClass k i)) := by
  obtain ⟨m, q, y, b⟩ := c.fullSeamClass_spec bs k i
  exact ⟨n.image_lift u bs m,
    by rw [←map_pow,q,word_map]; rfl, fun e => n.mem_range (y e),
    fun e => by rw [b e,←comp_algebraMap,←h,ofMorphism_algebraMap]⟩

lemma exists_compatibleLifts (gem : QuadraticRelation s n.restrictionSquare.adjoinFactor)
    (h : gem.extensionMap.algebraClass = c.piece ≫ₜ n.right) :
    ∃ i : TraceInvolution n.restrictionSquare gem (a.traces tr),
      (∀ j, (i.traces.slot j).toEnd = n.slot j) ∧
      (∀ j, (i.traces.seam j).toEnd = n.right.algebraMap (c.fullSeamClass k j)) := by
  exact SlotLifts.interlock ⟨n.localizedImages, (n.localizedImages_denominators bs).comm, n.slot,
      n.slot_lifts u bs k,
    n.slot_unit, fun j => n.mem_range ⟨c.slotClass j, rfl⟩, _, n.seamRelation u bs k gem h⟩

end JointLocalization

structure CompatibleMarkings (a : Restoration.OmittedFactor.RestorationSquare N r.first) (c : RestorationDiagram N walk br) extends JointLocalization a c where
  quadraticBaseChange : QuadraticRelation s restrictionSquare.adjoinFactor
  distinguishedMap_eq : quadraticBaseChange.extensionMap.algebraClass = c.piece ≫ₜ right
  edgeMap_eq : (legModel d l 3).map.algebraClass ≫ₜ quadraticBaseChange.baseMap.algebraClass = c.edgeMap ≫ₜ left
  compatible {tr : _} : TraceCompatibility g N tr → TraceInvolution restrictionSquare quadraticBaseChange (a.traces tr)
  traces {tr : _} (k : TraceCompatibility g N tr) :
    (∀ j, ((compatible k).traces.slot j).toEnd = toJointLocalization.slot j) ∧
    (∀ j, ((compatible k).traces.seam j).toEnd = right.algebraMap (c.fullSeamClass k j))

theorem exists_compatibleMarkings (crew : JointConditions N) (t : LocalizationStep) (a : Restoration.OmittedFactor.RestorationSquare N r.first)
    (c : RestorationDiagram N walk br) (beat : r.mark = F.annular.parameter) :
    Nonempty (CompatibleMarkings a c) := by
  have bs : ParameterCompatibility F r := ⟨crew.centralParameters, beat⟩
  obtain ⟨n⟩ := JointLocalization.exists_jointLocalization t bs a c
  obtain ⟨gem, h, y⟩ := n.exists_quadraticBaseChange t
  exact ⟨n, gem, h, y, fun k => (n.exists_compatibleLifts crew.full bs k gem h).choose,
    fun k => (n.exists_compatibleLifts crew.full bs k gem h).choose_spec⟩

def JointConditions.compatibleMarkings (crew : JointConditions N) (fr : Morita.FractionCalculus)
    (st : Morita.LocalizationBaseChange)
    (walk : AxisComparisons s) (br : wh.SlotBaseChange) (a : Restoration.OmittedFactor.RestorationSquare N r.first)
    (c : RestorationDiagram N walk br) (beat : r.mark = F.annular.parameter) :
    CompatibleMarkings a c :=
  (exists_compatibleMarkings crew ⟨fr, st⟩ a c beat).some

end RestorationSquare

end

end OAI.Geometry.ExoticSphere
