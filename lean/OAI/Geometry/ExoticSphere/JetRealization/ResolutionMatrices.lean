import OAI.Geometry.ExoticSphere.JetRealization.DiskOperations
import OAI.Geometry.ExoticSphere.JetRealization.PhasedAction
import OAI.RepresentationTheory.CurrentAlgebra.DualModes
import OAI.RepresentationTheory.CurrentAlgebra.HomogeneousCocycles
import OAI.RepresentationTheory.Graded.CobarProjection
import OAI.RepresentationTheory.Graded.MatrixKernel

/-!
Slot inclusions and evaluations embed the matrix complexes of a disk diagram into the coordinate
resolution and intertwine its products and splittings.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JetRealization.Resolution
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
  OAI.RepresentationTheory.CurrentAlgebra
open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
    {O : CoordinateRing FreeGroupOnNonzeroMatrices}

local notation "Loc" => RepresentationTheory.Graded.SlotSystem.slots J
local notation "Pal" => diskMatrixLabels J

section Model
variable {x : J}

abbrev coefficientDiagram (g : EquivariantCoordinates O)
    (T : RepresentationTheory.Graded.DilationCharacter J) :
    SplitDiagram J DGCat :=
  (Loc).cobarDiagram (phasedAction g.joint) T Pal

abbrev scalarMap (g : EquivariantCoordinates O) (T : RepresentationTheory.Graded.DilationCharacter
      J) :
    (Pal).scalarDiagram ⟶ coefficientDiagram g T :=
  (Pal).includeScalars _

abbrev Label (x : J) := (Pal).Label x

abbrev slotDilation (g : EquivariantCoordinates O) (x : J) := (Loc).dilationGroup g.dilationGroup x

abbrev slotAction (g : EquivariantCoordinates O) (x : J) :=
  (Loc).reductiveAction (phasedAction g.joint) x

lemma positive (g : EquivariantCoordinates O) (x : J) : (slotDilation g x).Positive :=
  (slotAction g x).positive

abbrev matrixCategory (g : EquivariantCoordinates O) (x : J) : Morita.IndexedCategory (Label x) :=
  ((slotAction g x).equivariantDGA False).homCategory ((Pal).matrixModules x)

/-- Matrix complex of forms. -/
abbrev matrixComplex (g : EquivariantCoordinates O) (x : J) (s t : Label x) :=
  (matrixCategory g x).homComplex s t

variable {s t : Label x} {g : EquivariantCoordinates O}

abbrev entry (z : matrixComplex g x s t) :
    Matrix ((Pal).idx t) ((Pal).idx s) ((slotDilation g x).Form False) :=
  Subtype.val z

lemma matrixComplex_ext {z z' : matrixComplex g x s t} (h : ∀ i j, entry z i j = entry z' i j) :
    z = z' :=
  Subtype.ext (Matrix.ext h)

lemma matrixComplex_homogeneous_iff {i : Degree} {z : matrixComplex g x s t} :
    z ∈ (matrixComplex g x s t).G i ↔ ∀ a b, entry z a b ∈ ((slotDilation g x).form False).component
      i :=
  RepresentationTheory.Graded.MatrixModule.mem (h :=
      ((slotAction g x).equivariantDGA False).equivariantComplex) ..

/-! ## Inclusion in the free model -/

variable (g)

abbrev coordinateInclusion :
    RepresentationTheory.Graded.DilationHom equivariantCoordinates_free.dilationGroup
      g.dilationGroup :=
  ⟨_, g.free_arrow⟩

abbrev coefficientInclusion (T : RepresentationTheory.Graded.DilationCharacter J) :=
  RepresentationTheory.Graded.SystemMap.intertwinesAlong T (Loc).id (coordinateInclusion g)

theorem compatible (T : RepresentationTheory.Graded.DilationCharacter J) :
    (coefficientInclusion g T).Compatible (phasedAction g.joint)
      (phasedAction equivariantCoordinates_free.joint) (Loc).id :=
  RepresentationTheory.Graded.SystemMap.compatible_intertwinesAlong T (Loc).id
    (coordinateInclusion g) (fun _ _ => rfl)

abbrev slotInclusion (x : J) :
    RepresentationTheory.Graded.DilationHom (slotDilation equivariantCoordinates_free x)
      (slotDilation g x) :=
  RepresentationTheory.Graded.SystemMap.viaLoc (Loc).id (coordinateInclusion g) x

private lemma pull_inj {N N' : Type} [Group N] [Group N']
    {R : RepresentationTheory.Graded.DilationGroup N} {R' :
        RepresentationTheory.Graded.DilationGroup N'} (a : RepresentationTheory.Graded.DilationHom R
        R') (s : Function.Surjective a.groupHom) :
    Function.Injective (a.forms False) :=
  omega_pull_inj a.arrow fun _ _ h => ev_ext fun n => by
    obtain ⟨n, rfl⟩ := s n
    exact congrArg (ev n) h

lemma slotInclusion_inj (x : J) : Function.Injective ((slotInclusion g x).forms False) :=
  pull_inj (slotInclusion g x) (fun n => ⟨n, rfl⟩)

lemma slotInclusion_equivariant (x : J) :
    RepresentationTheory.Graded.IntertwinesAlong (.id _) ((slotAction g x).forms False)
      ((slotAction equivariantCoordinates_free x).forms False)
      ((slotInclusion g x).forms False).toLinearMap :=
  ((coefficientInclusion g (.none J)).tensorCoefficients (id : False → False)).intertwinesAlong
    ((compatible g (.none J)).tensorCoefficients id) x

def includeDiagram (T : RepresentationTheory.Graded.DilationCharacter J) :
    coefficientDiagram g T ⟶ coefficientDiagram equivariantCoordinates_free T :=
  ((coefficientInclusion g T).tensorCoefficients (id : False → False)).matrixDiagram (Pal).id
    ((compatible g T).tensorCoefficients id)

/-- Matrix inclusion. -/
def embed (x : J) (s t : Label x) :
    Hom (matrixComplex g x s t) (matrixComplex equivariantCoordinates_free x s t) :=
  ((includeDiagram g (.none J)).app x).map s t

lemma entry_embed (z : matrixComplex g x s t) (i j) :
    entry (embed g x s t z) i j = (slotInclusion g x).forms False (entry z i j) := rfl

lemma embed_inj (x : J) (s t : Label x) : Function.Injective (embed g x s t) :=
  fun _ _ h => matrixComplex_ext fun i j => slotInclusion_inj g x
    (by rw [← entry_embed, ← entry_embed, h])

lemma embed_lift {z : matrixComplex equivariantCoordinates_free x s t} (h : ∀ i j,
    ∃ a, (slotInclusion g x).forms False a = entry z i j) :
    ∃ y, embed g x s t y = z := by
  choose a ha using h
  have e :
      (RepresentationTheory.Graded.IdentifiesRep.id ((Pal).matrixModule s)).move
        (.id ((Pal).matrixModule t))
      ((slotInclusion g x).forms False).toLinearMap (Matrix.of a) = entry z :=
    Matrix.ext ha
  have hy :=
    (RepresentationTheory.Graded.IdentifiesRep.id ((Pal).matrixModule s)).reflect_mem
      (.id ((Pal).matrixModule t))
    (slotInclusion_equivariant g x) Function.surjective_id (slotInclusion_inj g x) (M := Matrix.of a)
      (by rw [e]; exact Subtype.property z)
  exact ⟨⟨Matrix.of a, hy⟩, matrixComplex_ext ha⟩

abbrev evalSlot (P : DiskOperations J) (g : EquivariantCoordinates O) :
    RepresentationTheory.Graded.DilationHom (slotDilation g P.one) g.dilationGroup :=
  ⟨_, RepresentationTheory.Graded.DilationGroup.DilationMap.eval (fun _ :
        Slot P.one => g.dilationGroup) P.slot.default⟩

abbrev constantSlot (P : DiskOperations J) (g : EquivariantCoordinates O) :
    RepresentationTheory.Graded.DilationHom g.dilationGroup (slotDilation g P.one) :=
  ⟨_, RepresentationTheory.Graded.DilationGroup.DilationMap.pi fun _ :
      Slot P.one => RepresentationTheory.Graded.DilationGroup.DilationMap.id g.dilationGroup⟩

lemma evalSlot_comp_constant (P : DiskOperations J) (g : EquivariantCoordinates O) :
    (evalSlot P g).comp (constantSlot P g) = .id _ :=
  rfl

lemma constant_comp_evalSlot (P : DiskOperations J) (g : EquivariantCoordinates O) :
    (constantSlot P g).comp (evalSlot P g) = .id _ := by
  let := P.slot
  exact RepresentationTheory.Graded.DilationHom.ext fun n => funext fun i =>
    congrArg n (Subsingleton.elim (α := Slot P.one) P.slot.default i)

lemma constant_eval_forms (P : DiskOperations J) (g : EquivariantCoordinates O)
    (a : g.dilationGroup.Form False) :
    (constantSlot P g).forms False ((evalSlot P g).forms False a) = a := by
  rw [← RepresentationTheory.Graded.DilationHom.forms_comp, evalSlot_comp_constant,
      RepresentationTheory.Graded.DilationHom.forms_id]

lemma eval_constant_forms (P : DiskOperations J) (g : EquivariantCoordinates O)
    (a : (slotDilation g P.one).Form False) :
    (evalSlot P g).forms False ((constantSlot P g).forms False a) = a := by
  rw [← RepresentationTheory.Graded.DilationHom.forms_comp, constant_comp_evalSlot,
      RepresentationTheory.Graded.DilationHom.forms_id]

lemma slotInclusion_evalSlot (P : DiskOperations J) (g : EquivariantCoordinates O)
    (a : g.dilationGroup.Form False) :
    (slotInclusion g P.one).forms False ((evalSlot P g).forms False a) =
      (evalSlot P equivariantCoordinates_free).forms False
        ((coordinateInclusion g).forms False a) := by
  rw [← RepresentationTheory.Graded.DilationHom.forms_comp,
      ← RepresentationTheory.Graded.DilationHom.forms_comp]

lemma evalSlot_generator (P : DiskOperations J) (g : EquivariantCoordinates O) {n : ℕ} {f : O}
    (hf : f ∈ weightSpace g.dilationGroup n) :
    (evalSlot P g).forms False (g.dilationGroup.tau False f) ∈ Component
      (slotDilation g P.one) False 1 n :=
  ((evalSlot P g).dforms False).chainCompatible.grade (component_tau False hf)

lemma exists_generator_preimage (P : DiskOperations J) (g : EquivariantCoordinates O) {n : ℕ}
    {a : (slotDilation g P.one).Form False}
    (ha : a ∈ Component (slotDilation g P.one) False 1 n) :
    ∃ f ∈ weightSpace g.dilationGroup n, (evalSlot P g).forms False (g.dilationGroup.tau False f) =
      a := by
  obtain ⟨f, hf, h⟩ :=
    component_one g.positive (((constantSlot P g).dforms False).chainCompatible.grade ha)
  exact ⟨f, hf, by rw [h]; exact eval_constant_forms ..⟩

end Model

section Generate
variable {Q : CoordinateRing FreeGroupOnNonzeroMatrices}

/-! ## The maximal-coordinate construction -/

abbrev EntryTest (P : DiskOperations J) :=
  ∀ (s t : Label P.one), matrixComplex equivariantCoordinates_free P.one s t → Prop

variable {P : DiskOperations J} (T : EntryTest P)

def ContainsTestEntries (O Q : CoordinateRing FreeGroupOnNonzeroMatrices) : Prop :=
  ∀ (s t : Label P.one) (n : ℕ) (z : matrixComplex equivariantCoordinates_free P.one s t)
    (f : Matrix ((Pal).idx t) ((Pal).idx s) free.O),
    1 < n →
    T s t z →
    (∀ i j, f i j ∈ weightSpace free n) →
    (∀ i j, entry z i j =
      (evalSlot P equivariantCoordinates_free).forms False (free.tau False (f i j))) →
    (∀ i j, (f i j).val ∈ O) →
    ∀ i j, (f i j).val ∈ Q

def GeneratedByTest (O : CoordinateRing FreeGroupOnNonzeroMatrices) : Prop :=
  ∀ Q, additiveCoordinates ≤ Q → ContainsTestEntries T O Q → O ≤ Q

def ClosedUnderTest (O : CoordinateRing FreeGroupOnNonzeroMatrices) : Prop :=
  ∀ (s t : Label P.one) (n : ℕ) (z : matrixComplex equivariantCoordinates_free P.one s t)
    (f : Matrix ((Pal).idx t) ((Pal).idx s) free.O),
    1 < n →
    T s t z →
    (∀ i j, f i j ∈ weightSpace free n) →
    (∀ i j, entry z i j =
      (evalSlot P equivariantCoordinates_free).forms False (free.tau False (f i j))) →
    EquivariantCoordinates (O ⊔ Algebra.adjoin ℂ {a | ∃ i j, (f i j).val = a}) →
    ∀ i j, (f i j).val ∈ O

lemma ContainsTestEntries.smaller {T : EntryTest P} {O' : CoordinateRing FreeGroupOnNonzeroMatrices}
    (c : ContainsTestEntries T O Q)
    (h : O' ≤ O) : ContainsTestEntries T O' Q :=
  fun s t n z f hn hz hf e h' =>
    c s t n z f hn hz hf e fun i j => h (h' i j)

lemma generatedByTest_minimal : GeneratedByTest T additiveCoordinates := fun _ h _ => h

lemma generatedByTest_sSup {s : Set (CoordinateRing FreeGroupOnNonzeroMatrices)}
    (h : ∀ O ∈ s, GeneratedByTest T O) : GeneratedByTest T (sSup s) :=
  fun Q hw c =>
    sSup_le fun _ ho => h _ ho Q hw (c.smaller (le_sSup ho))

theorem exists_maximal :
    ∃ O, EquivariantCoordinates O ∧ GeneratedByTest T O ∧ ClosedUnderTest T O := by
  let A := {O | EquivariantCoordinates O ∧ GeneratedByTest T O}
  let M := sSup A
  have ne : A.Nonempty :=
    ⟨additiveCoordinates, equivariantCoordinates_additiveCoordinates, generatedByTest_minimal T⟩
  have g : EquivariantCoordinates M := EquivariantCoordinates.sSup (fun _ h => h.1) ne
  have w : GeneratedByTest T M := generatedByTest_sSup T fun _ h => h.2
  refine ⟨M, g, w, ?_⟩
  intro s t n z f hn hz hf e g'
  let N := M ⊔ Algebra.adjoin ℂ {a | ∃ i j, (f i j).val = a}
  have incl : M ≤ N := le_sup_left
  have entries (i j) : (f i j).val ∈ N :=
    (show Algebra.adjoin ℂ _ ≤ N from le_sup_right) (Algebra.subset_adjoin ⟨i, j, rfl⟩)
  have w' : GeneratedByTest T N := by
    intro Q h c
    refine sup_le (w Q h (c.smaller incl)) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, j, rfl⟩
    exact c s t n z f hn hz hf e entries i j
  have nm : N ≤ M := le_sSup (show N ∈ A from ⟨g', w'⟩)
  exact fun i j => nm (entries i j)

/-! ## Homogeneous generation test -/

variable (g : EquivariantCoordinates O) {n : ℕ}

private lemma weightSpace_le_span (V : Submodule ℂ O) (hn : 1 < n)
    (prod : ∀ a b : ℕ, 0 < a → 0 < b → a + b = n →
      ∀ x ∈ weightSpace g.dilationGroup a, ∀ y ∈ weightSpace g.dilationGroup b, x * y ∈ V)
    (gen : ∀ Q : CoordinateRing FreeGroupOnNonzeroMatrices, additiveCoordinates ≤ Q →
      (∀ m, ∀ x ∈ weightSpace g.dilationGroup m, (m = n → x ∈ V) → x.val ∈ Q) →
      O ≤ Q) :
    weightSpace g.dilationGroup n ≤ V := by
  let S := {x : O | ∃ a, x ∈ weightSpace g.dilationGroup a ∧ (a = n → x ∈ V)}
  let W := Submodule.span ℂ S
  have smul_case {x y : O} (hx : x ∈ weightSpace g.dilationGroup 0) (hy : y ∈ V) : x * y ∈ V := by
    have hx0 : x ∈ g.dilationGroup.levels.component 0 := by
      simpa only [weightSpace, Nat.cast_zero, RepresentationTheory.Graded.loop_zero] using hx
    rw [← g.dilationGroup.positive_scalar g.positive hx0, smul_mul_assoc, one_mul]
    exact V.smul_mem _ hy
  have closed {x y : O} (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S := by
    obtain ⟨a, hx, hx'⟩ := hx
    obtain ⟨b, hy, hy'⟩ := hy
    refine ⟨a+b, ?_, fun e => ?_⟩
    · rw [weightSpace, Nat.cast_add, RepresentationTheory.Graded.loop_add]
      exact g.dilationGroup.gra.mul hx hy
    · by_cases ha : a = 0
      · subst a
        exact smul_case hx (hy' (by omega))
      by_cases hb : b = 0
      · subst b
        rw [mul_comm]
        exact smul_case hy (hx' (by omega))
      exact prod a b (by omega) (by omega) e x hx y hy
  have algebraMap_mem (c : ℂ) : algebraMap ℂ O c ∈ W :=
    Submodule.subset_span <| show _ ∈ S from
      ⟨0, by rw [weightSpace, Nat.cast_zero, RepresentationTheory.Graded.loop_zero]; exact g.dilationGroup.gra.scalar c, by omega⟩
  let A : Subalgebra ℂ O := {
    carrier := W
    add_mem' := W.add_mem
    algebraMap_mem' := algebraMap_mem
    mul_mem' := by
      intro x y hx hy
      induction hx, hy using Submodule.span_induction₂ with
      | mem_mem x y hx hy => exact Submodule.subset_span (closed hx hy)
      | zero_left => rw [zero_mul]; exact W.zero_mem
      | zero_right => rw [mul_zero]; exact W.zero_mem
      | add_left x y z _ _ _ hx hy => rw [add_mul]; exact W.add_mem hx hy
      | add_right x y z _ _ _ hx hy => rw [mul_add]; exact W.add_mem hx hy
      | smul_left r x y _ _ h => rw [smul_mul_assoc]; exact W.smul_mem _ h
      | smul_right r x y _ _ h => rw [mul_smul_comm]; exact W.smul_mem _ h
  }
  let Q := A.map O.val
  have ok (m) (x : O) (hx : x ∈ weightSpace g.dilationGroup m)
      (h : m = n → x ∈ V) : x.val ∈ Q :=
    ⟨x, Submodule.subset_span (show x ∈ S from ⟨m, hx, h⟩), rfl⟩
  have hw : additiveCoordinates ≤ Q := by
    refine reg_additiveCoordinates.mpr (reads_of_weight fun f hf => ?_)
    obtain ⟨v, rfl⟩ := equivariantCoordinates_free.linearCoordinate_surj hf
    exact ok 1 (g.linearCoordinate v) (g.linearCoordinate_weight v) (by omega)
  intro x hx
  obtain ⟨u, hu, e⟩ := gen Q hw ok x.property
  have e' : u = x := Subtype.ext e
  subst u
  rw [← g.dilationGroup.levels.mem_component.mp hx]
  have inc :
      W ≤ V.comap (g.dilationGroup.levels.proj (RepresentationTheory.Graded.loopDegree n)) := by
    refine Submodule.span_le.mpr ?_
    rintro y ⟨a, hy, h⟩
    change g.dilationGroup.levels.proj (RepresentationTheory.Graded.loopDegree n) y ∈ V
    by_cases e : a = n
    · subst a
      rw [g.dilationGroup.levels.mem_component.mp hy]
      exact h rfl
    rw [g.dilationGroup.levels.proj_eq_zero_of_ne (show RepresentationTheory.Graded.loopDegree n ≠
          RepresentationTheory.Graded.loopDegree a from ?_) hy]
    · exact V.zero_mem
    · intro eq
      have := congrArg Prod.snd eq
      rw [RepresentationTheory.Graded.loop_Q, RepresentationTheory.Graded.loop_Q] at this
      omega
  exact inc hu

/-- The weight-n letters at the singleton are spanned by actual entries of weight-n passing
matrices in Ω(O), plus letters given by products of two positive homogeneous coordinates. -/
theorem generatorSpace_le (w : GeneratedByTest T O) (hn : 1 < n)
    (W : Submodule ℂ ((slotDilation g P.one).Form False))
    (pass : ∀ (s t : Label P.one) (z : matrixComplex g P.one s t),
      z ∈ (matrixComplex g P.one s t).G (bidegree 1 n) →
      T s t (embed g P.one s t z) → ∀ i j, entry z i j ∈ W)
    (prod : ∀ a b : ℕ, 0 < a → 0 < b → a + b = n →
      ∀ x ∈ weightSpace g.dilationGroup a, ∀ y ∈ weightSpace g.dilationGroup b,
        (evalSlot P g).forms False (g.dilationGroup.tau False (x * y)) ∈ W) :
    Component (slotDilation g P.one) False 1 n ≤ W := by
  let V := W.comap (((evalSlot P g).forms False).toLinearMap ∘ₗ g.dilationGroup.tau False)
  suffices h : weightSpace g.dilationGroup n ≤ V by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := exists_generator_preimage P g ha
    exact h hf
  refine weightSpace_le_span g V hn prod fun Q hw ok => w Q hw ?_
  intro s t m z f _ hz hf e ho
  let b (i j) : O := ⟨_, ho i j⟩
  have hb (i j) : b i j ∈ weightSpace g.dilationGroup m :=
    (mem_weight ..).mpr ((mem_weight free m (f i j)).mp (hf i j))
  intro i j
  refine ok m (b i j) (hb i j) ?_
  intro he
  subst n
  let a (k l) := (evalSlot P g).forms False (g.dilationGroup.tau False (b k l))
  have rises (k l) : (slotInclusion g P.one).forms False (a k l) = entry z k l := by
    unfold a
    rw [slotInclusion_evalSlot, RepresentationTheory.Graded.DilationHom.tau, e]
    rfl
  obtain ⟨v, rfl⟩ := embed_lift g (z := z) fun k l => ⟨a k l, rises k l⟩
  have ea (k l) : a k l = entry v k l := slotInclusion_inj g P.one (rises k l)
  have gv : v ∈ (matrixComplex g P.one s t).G (bidegree 1 m) := by
    refine matrixComplex_homogeneous_iff.mpr fun k l => ?_
    rw [← ea]
    exact evalSlot_generator P g (hb k l)
  change a i j ∈ W
  rw [ea]
  exact pass s t v gv hz i j

end Generate

open scoped TensorProduct

variable {x y a b : J} {f : x ⟶ y}
    {p : x ⟶ a} {q : x ⟶ b}

variable (g : EquivariantCoordinates O) (T : RepresentationTheory.Graded.DilationCharacter J)

/-- Matrix push along an active arrow. -/
abbrev liftActive (hf : Active f) (s t : Label x) :
    Hom (matrixComplex g x s t)
      (matrixComplex g y ((Pal).tag f s) ((Pal).tag f t)) :=
  ((coefficientDiagram g T).map hf).map s t

/-- Splitting a matrix. -/
abbrev splitMap (c : Cuts p q) (s t : Label x) :
    CochainMap (matrixComplex g x s t).cx
      (RepresentationTheory.Graded.tensorCx
        (matrixComplex g a ((Pal).tag p s) ((Pal).tag p t)).cx
        (matrixComplex g b ((Pal).tag q s) ((Pal).tag q t)).cx) :=
  ((coefficientDiagram g T).split c).map s t

abbrev splitDiagram (c : Cuts p q) :=
  (Loc).productDiagram g.dilationGroup T c

variable {s t : Label x}

lemma entry_active (hf : Active f) (z : matrixComplex g x s t)
    (i : (Pal).idx t) (j : (Pal).idx s) :
    entry (liftActive g T hf s t z) ((Pal).col f i) ((Pal).col f j) =
      ((Loc).transition g.dilationGroup T f).forms False (entry z i j) :=
  ((Loc).formsAction (phasedAction g.joint) T False).map_entry Pal hf z j i

abbrev entryMap (i : (Pal).idx t) (j : (Pal).idx s) :
    (matrixComplex g x s t) →ₗ[ℂ] (slotDilation g x).Form False :=
  (((slotAction g x).equivariantDGA False).entryMap ((Pal).matrixModules x) j i :
      CochainMap _ _).map

lemma entryMap_apply (i : (Pal).idx t) (j : (Pal).idx s) (z : matrixComplex g x s t) :
    entryMap g i j z = entry z i j := rfl

abbrev tensorEntries (_c : Cuts p q) (i : (Pal).idx t) (j : (Pal).idx s) :=
  TensorProduct.map (entryMap g ((Pal).col p i) ((Pal).col p j))
    (entryMap g ((Pal).col q i) ((Pal).col q j))

lemma entry_splitMap (c : Cuts p q) (z : matrixComplex g x s t) (i : (Pal).idx t)
    (j : (Pal).idx s) :
    tensorEntries g c i j (splitMap g T c s t z) =
      (splitDiagram g T c).split False (entry z i j) :=
  ((Loc).formsAction (phasedAction g.joint) T False).split_entry Pal c z j i

lemma tensorEntries_ext (c : Cuts p q)
    {u v : (matrixComplex g a ((Pal).tag p s) ((Pal).tag p t)) ⊗[ℂ]
      (matrixComplex g b ((Pal).tag q s) ((Pal).tag q t))}
    (h : ∀ i j, tensorEntries g c i j u = tensorEntries g c i j v) :
    u = v := by
  have h' (i₁ j₁ i₂ j₂) : TensorProduct.map (entryMap g i₁ j₁) (entryMap g i₂ j₂) u =
      TensorProduct.map (entryMap g i₁ j₁) (entryMap g i₂ j₂) v := by
    obtain ⟨i, ei⟩ := ((Pal).col_cuts c t).surjective (i₁, i₂)
    obtain ⟨j, ej⟩ := ((Pal).col_cuts c s).surjective (j₁, j₂)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ei
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ej
    exact h i j
  refine prodL_ext fun l => matrixComplex_ext fun i j => dual_ext fun r => ?_
  change (r ∘ₗ entryMap g i j) (contractLeft l u) = (r ∘ₗ entryMap g i j) (contractLeft l v)
  rw [← contractions_commute, ← contractions_commute]
  exact congrArg l (matrixComplex_ext fun m n => by rw [← entryMap_apply, ← entryMap_apply,
    ← contractRight_map, ← contractRight_map, h'])

lemma splitMap_kernel (c : Cuts p q) (z : matrixComplex g x s t)
    (h : ∀ i j, (splitDiagram g T c).split False (entry z i j) = 0) :
    splitMap g T c s t z = 0 :=
  tensorEntries_ext g c (fun i j => by rw [entry_splitMap, map_zero]; exact h i j)

/-! ## Spanning by matrix coefficients -/

private theorem le_of_coefficients {G : Type} [Group G] {R : CoordinateRing G} (r : Reductive R)
    {I : Type} {X : I → RepresentationTheory.Graded.MatrixModule R}
      (sp : RepresentationTheory.Graded.MatrixKernel.SpansCoordinates X)
    {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : RationalRep R V}
    (S W : Submodule ℂ V) (hs : ρ.Stable S)
    (test : ∀ s t (A : (X s).hom (X t) ρ),
      (∀ i j, A.val i j ∈ S) → ∀ i j, A.val i j ∈ W) :
    S ≤ W := by
  let α := ρ.sub S hs
  intro v hv
  refine sp.pair_induction r (α.along (MonoidHom.fst _ _) IsRegular.fst) ⟨v, hv⟩
    (p := fun x => x.val ∈ W) W.zero_mem (fun _ _ => W.add_mem) ?_
  intro s t A i j
  let B : (X s).hom (X t) α := ⟨A.val, fun g => A.property (g, g)⟩
  let C := (X s).coeff (X t) (ρ.maps_sub S hs) B
  exact test s t C (fun i j => (A.val i j).property) i j

private lemma kernel_generators (c : Cuts p q) (hf : Active f)
    (sp : RepresentationTheory.Graded.MatrixKernel.SpansCoordinates ((Pal).matrixModules x))
    (W : Submodule ℂ ((slotDilation g y).Form False)) (n : ℕ)
    (test : ∀ (s t : Label x) (z : matrixComplex g x s t),
      z ∈ (matrixComplex g x s t).G (bidegree 1 n) → splitMap g T c s t z = 0 →
      ∀ i j, entry (liftActive g T hf s t z) i j ∈ W)
    {v : (slotDilation g x).Form False} (hv : v ∈ Component (slotDilation g x) False 1 n)
    (h : (splitDiagram g T c).split False v = 0) :
    ((Loc).transition g.dilationGroup T f).forms False v ∈ W := by
  let S := Component (slotDilation g x) False 1 n ⊓
    LinearMap.ker ((splitDiagram g T c).split False).toLinearMap
  have stable : ((slotAction g x).forms False).Stable S := by
    intro r v hv
    refine ⟨(((slotAction g x).equivariantDGA False).equivariantComplex r).grade hv.1, ?_⟩
    let gear := (Loc).formsAction (phasedAction g.joint) T False
    have h' : ((Loc).forms g.dilationGroup T False).split c v = 0 := hv.2
    exact (gear.act_split c r v).trans (by rw [h', map_zero])
  refine le_of_coefficients (slotAction g x).reductive sp S
    (W.comap (((Loc).transition g.dilationGroup T f).forms False).toLinearMap)
    stable ?_ (show v ∈ S from ⟨hv, h⟩)

  intro s t A hA i j
  change matrixComplex g x s t at A
  change ((Loc).transition g.dilationGroup T f).forms False (entry A i j) ∈ W
  rw [← entry_active g T hf]
  exact test s t A (matrixComplex_homogeneous_iff.mpr fun i j => (hA i j).1)
    (splitMap_kernel g T c A (fun i j => (hA i j).2)) _ _

variable (P : DiskOperations J)

abbrev binarySplit := splitDiagram g T P.cut

abbrev stack := (Loc).transition g.dilationGroup T P.m

lemma binarySplit_stack (ht : T.val P.m = 1) :
    (binarySplit g T P).fst.comp (stack g T P) = .id _ ∧
    (binarySplit g T P).snd.comp (stack g T P) = .id _ := by
  let := P.slot
  have both (i : Slot P.two) (j : Slot P.one) (n : Slot P.one → FreeGroupOnNonzeroMatrices) :
      (stack g T P).groupHom n i = n j := by
    rw [stack, (Loc).transition_some g.dilationGroup T ((Loc).loc_active P.stack i), ht,
      RepresentationTheory.Graded.DilationGroup.dilate_one]
    exact congrArg n (Subsingleton.elim (α := Slot P.one) _ j)
  exact ⟨RepresentationTheory.Graded.DilationHom.ext (fun n => funext fun j => both
        ((Loc).sourceSlot P.cut.fst j) j n),
    RepresentationTheory.Graded.DilationHom.ext (fun n => funext fun j => both ((Loc).sourceSlot P.cut.snd j) j n)⟩

lemma stack_left (ht : T.val P.m = 1) (x : (slotDilation g P.one).Form False) :
    (stack g T P).forms False ((binarySplit g T P).fst.forms False x) = x := by
  rw [← RepresentationTheory.Graded.DilationHom.forms_comp, (binarySplit_stack g T P ht).1,
      RepresentationTheory.Graded.DilationHom.forms_id]

lemma product_span (ht : T.val P.m = 1)
    (sp : RepresentationTheory.Graded.MatrixKernel.SpansCoordinates ((Pal).matrixModules P.two))
    (W : Submodule ℂ ((slotDilation g P.one).Form False)) (n : ℕ)
    (test : ∀ (s t : Label P.two) (z : matrixComplex g P.two s t),
      z ∈ (matrixComplex g P.two s t).G (bidegree 1 n) → splitMap g T P.cut s t z = 0 →
      ∀ i j, entry (liftActive g T P.stack s t z) i j ∈ W) :
    ∀ a b : ℕ, 0 < a → 0 < b → a + b = n →
      ∀ x ∈ weightSpace g.dilationGroup a, ∀ y ∈ weightSpace g.dilationGroup b,
        (evalSlot P g).forms False (g.dilationGroup.tau False (x * y)) ∈ W := by
  intro a b ha hb e x hx y hy
  rw [RepresentationTheory.Graded.DilationHom.tau, map_mul]
  let x' := (evalSlot P g).pull x
  let y' := (evalSlot P g).pull y
  have hx' : x' ∈ weightSpace (slotDilation g P.one) a := (evalSlot P g).arrow.pull hx
  have hy' : y' ∈ weightSpace (slotDilation g P.one) b := (evalSlot P g).arrow.pull hy
  let C := binarySplit g T P
  let z := C.fst.pull x' * C.snd.pull y'
  have hz : z ∈ weightSpace (slotDilation g P.two) n := by
    rw [weightSpace, ← e, Nat.cast_add, RepresentationTheory.Graded.loop_add]
    exact (slotDilation g P.two).gra.mul (C.fst.arrow.pull hx') (C.snd.arrow.pull hy')

  have l : C.l.pull z = 0 := by
    have : C.l.pull (C.snd.pull y') = 0 := ev_ext fun r => by
      change ev (C.snd.groupHom (C.l.groupHom r)) y' = _
      rw [C.snd_l, map_zero]
      exact unit_weight _ hb.ne' hy'
    unfold z
    rw [map_mul, this, mul_zero]
  have r : C.r.pull z = 0 := by
    have : C.r.pull (C.fst.pull x') = 0 := ev_ext fun r => by
      change ev (C.fst.groupHom (C.r.groupHom r)) x' = _
      rw [C.fst_r, map_zero]
      exact unit_weight _ ha.ne' hx'
    unfold z
    rw [map_mul, this, zero_mul]
  have f : C.split False ((slotDilation g P.two).tau False z) = 0 := by
    rw [RepresentationTheory.Graded.CommutingMaps.split_tau, l, r]
    simp
  have dz : (stack g T P).pull z = x' * y' := by
    unfold z
    rw [map_mul]
    change ((binarySplit g T P).fst.comp (stack g T P)).pull x' *
      ((binarySplit g T P).snd.comp (stack g T P)).pull y' = _
    rw [(binarySplit_stack g T P ht).1, (binarySplit_stack g T P ht).2]
    rfl
  have w := kernel_generators g T P.cut P.stack sp W n test (component_tau False hz) f
  change (stack g T P).forms False _ ∈ W at w
  rw [RepresentationTheory.Graded.DilationHom.tau, dz] at w
  exact w

abbrev scalarMatrix (s t : Label x) : (Pal).scalarHom s t →ₗ[ℂ] matrixComplex g x s t :=
  ((Pal).matrixModule s).includeScalar ((Pal).matrixModule t)
    ((slotAction g x).equivariantDGA False)

lemma scalarMatrix_grade (u : (Pal).scalarHom s t) :
    scalarMatrix g s t u ∈ (matrixComplex g x s t).G 0 :=
  RepresentationTheory.Graded.MatrixModule.includeScalar_gr ..

lemma entry_scalarMatrix (u : (Pal).scalarHom s t) (i j) :
    entry (scalarMatrix g s t u) i j = u.val i j • 1 := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact RepresentationTheory.Graded.MatrixModule.includeScalar_val ..

private def restrictSlots (c : Cuts p q) :
    (Slot x → GL2.G) →* (Slot a → GL2.G) × (Slot b → GL2.G) where
  toFun := (Loc).parts c
  map_one' := rfl
  map_mul' _ _ := rfl

private def tensorIdentification (c : Cuts p q) (s : Label x) :
    RepresentationTheory.Graded.IdentifiesRep (restrictSlots c)
      (((Pal).matrixModule ((Pal).tag p s)).externalTensor ((Pal).matrixModule ((Pal).tag q s)))
      ((Pal).matrixModule s) where
  idx := ((Pal).splitIndices c s).symm
  m r i j := by
    obtain ⟨i, rfl⟩ := ((Pal).splitIndices c s).surjective i
    obtain ⟨j, rfl⟩ := ((Pal).splitIndices c s).surjective j
    erw [((Pal).splitIndices c s).symm_apply_apply i, ((Pal).splitIndices c s).symm_apply_apply j]
    exact (Pal).m_cuts c r i j

private def leftFactorMap (c : Cuts p q) :
    ((slotDilation g a).Form False ⊗[ℂ] ℂ) →ₗ[ℂ] (slotDilation g x).Form False :=
  ((splitDiagram g T c).fst.forms False).toLinearMap ∘ₗ
    (TensorProduct.rid ℂ ((slotDilation g a).Form False)).toLinearMap

private lemma leftFactor_tmul (c : Cuts p q) (u : (slotDilation g a).Form False) (v : ℂ) :
    leftFactorMap g T c (u ⊗ₜ[ℂ] v) = v • (splitDiagram g T c).fst.forms False u :=
  map_smul ((splitDiagram g T c).fst.forms False) v u

private lemma leftFactor_equivariant (c : Cuts p q) :
    RepresentationTheory.Graded.IntertwinesAlong (restrictSlots c)
      (((slotAction g a).forms False).outer
        (RationalRep.trivial (RepresentationTheory.Graded.powers (wordCoordinates .lifted) (Slot b)) ℂ))
      ((slotAction g x).forms False) (leftFactorMap g T c) := by
  intro r n
  induction n with
  | add _ _ h k => rw [map_add, map_add, h, k, map_add, map_add]
  | tmul u v =>
    rw [RationalRep.outer_tmul, leftFactor_tmul, leftFactor_tmul, map_smul]
    exact congrArg (fun w => v • w) (RepresentationTheory.Graded.DilationHom.squared
      ((Loc).restrictSlots_part (phasedAction g.joint) c.fst r) False u)

def tensorScalar (c : Cuts p q) (s t : Label x)
    (u : matrixComplex g a ((Pal).tag p s) ((Pal).tag p t))
    (v : (Pal).scalarHom ((Pal).tag q s) ((Pal).tag q t)) :
    matrixComplex g x s t :=
  (tensorIdentification c s).map (tensorIdentification c t) (leftFactor_equivariant g T c)
    (RepresentationTheory.Graded.MatrixModule.tensorHomEquiv _ _ _ _ _ _ (u ⊗ₜ[ℂ] v))

section

lemma entry_tensorScalar (c : Cuts p q) (s t : Label x)
    (u : matrixComplex g a ((Pal).tag p s) ((Pal).tag p t))
    (v : (Pal).scalarHom ((Pal).tag q s) ((Pal).tag q t))
    (i : (Pal).idx t) (j : (Pal).idx s) :
    entry (tensorScalar g T c s t u v) i j =
      (v.val ((Pal).col q i) ((Pal).col q j) : ℂ) •
        (splitDiagram g T c).fst.forms False (entry u ((Pal).col p i) ((Pal).col p j)) :=
  leftFactor_tmul g T c _ _

lemma grade_tensorScalar (c : Cuts p q) (s t : Label x)
    (u : matrixComplex g a ((Pal).tag p s) ((Pal).tag p t))
    (v : (Pal).scalarHom ((Pal).tag q s) ((Pal).tag q t))
    {d : Degree}
    (h : u ∈ (matrixComplex g a ((Pal).tag p s) ((Pal).tag p t)).G d) :
    tensorScalar g T c s t u v ∈ (matrixComplex g x s t).G d := by
  refine matrixComplex_homogeneous_iff.mpr fun i j => ?_
  rw [entry_tensorScalar]
  exact Submodule.smul_mem _ _
    (((splitDiagram g T c).fst.dforms False).chainCompatible.grade (matrixComplex_homogeneous_iff.mp h _ _))

lemma splitMap_tensorScalar (c : Cuts p q) (s t : Label x)
    (u : matrixComplex g a ((Pal).tag p s) ((Pal).tag p t))
    (v : (Pal).scalarHom ((Pal).tag q s) ((Pal).tag q t)) :
    splitMap g T c s t (tensorScalar g T c s t u v) =
      u ⊗ₜ[ℂ] (scalarMatrix g _ _ v) := by
  refine tensorEntries_ext g c fun i j => ?_
  rw [entry_splitMap, entry_tensorScalar, map_smul, tensorEntries, TensorProduct.map_tmul,
    entryMap_apply, entryMap_apply, entry_scalarMatrix, TensorProduct.tmul_smul]
  exact congrArg (fun z => (v.val ((Pal).col q i) ((Pal).col q j) : ℂ) • z)
    (DFunLike.congr_fun ((splitDiagram g T c).split_fst False) _)

end

lemma stack_tensorScalar (ht : T.val P.m = 1) (s t : Label P.two)
    (u : matrixComplex g P.one ((Pal).tag P.p s) ((Pal).tag P.p t))
    (v : (Pal).scalarHom ((Pal).tag P.q s) ((Pal).tag P.q t))
    (w : matrixComplex g P.one ((Pal).tag P.m s) ((Pal).tag P.m t))
    (h : ∀ i j,
      entry w ((Pal).col P.m i) ((Pal).col P.m j) =
        v.val ((Pal).col P.q i) ((Pal).col P.q j) •
          entry u ((Pal).col P.p i) ((Pal).col P.p j)) :
    liftActive g T P.stack s t (tensorScalar g T P.cut s t u v) = w := by
  refine matrixComplex_ext fun i j => ?_
  obtain ⟨i, rfl⟩ := ((Pal).col_active P.stack t).surjective i
  obtain ⟨j, rfl⟩ := ((Pal).col_active P.stack s).surjective j
  rw [entry_active, entry_tensorScalar, map_smul, h]
  exact congrArg (fun z => v.val ((Pal).col P.q i) ((Pal).col P.q j) • z) (stack_left g T P ht _)

end JetRealization.Resolution

end

end OAI.Geometry.ExoticSphere
