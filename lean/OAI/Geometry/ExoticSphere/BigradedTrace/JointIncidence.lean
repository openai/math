import OAI.Geometry.ExoticSphere.BigradedTrace.LabeledDiagram

/-!
Incident slots form a joint context. Its decomposition into singletons identifies the action of each
leg on labels.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex Incidence Manifold.TorusGluing OAI.CategoryTheory.DG SlotAction

namespace Joint

variable (i : Incidence.Seam)

abbrev incidentSlots := (Finset.univ : Finset (IncidentSlots i)).toList

def bundle (n : ℕ) : TermContext HandleColors := ⟨n, fun _ => .band⟩

abbrev ctx := bundle (Joint.incidentSlots i).length

def incidentSlot : Fin (Joint.incidentSlots i).length ≃ IncidentSlots i :=
  Equiv.ofBijective (Joint.incidentSlots i).get
    ⟨List.nodup_iff_injective_get.mp (Finset.nodup_toList _),
      fun l => List.mem_iff_get.mp (by simp [Joint.incidentSlots])⟩

def word (s : Slot) : Word (ctx i).Pos :=
  if h : Incident i s then [((incidentSlot i).symm ⟨s, h⟩, 1)] else []

theorem mem {s} {j} {u} (h : (j, u) ∈ word i s) :
    (incidentSlot i j).1 = s ∧ u = 1 := by
  unfold word at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    simp
  · simp at h

variable (hi : i.val < 6)

def term : SubstitutionSystem.Term (ctx i) (.vertex i hi) where
  vertexInput := none
  bandWord := word i
  core := by simp
  band := by
    intro s j u h
    obtain ⟨rfl, rfl⟩ := mem i h
    exact ⟨rfl, (incidentSlot i j).2, fun _ => rfl⟩
  nodup s := by unfold word; split <;> set_option backward.isDefEq.respectTransparency false in simp [LinearWord]
  unique h k := (mem i h).1.symm.trans (mem i k).1

def op : ctx i ⟶ ctx⟦.vertex i hi⟧ where
  term j := Fin.cases (term i hi) (fun k => Fin.elim0 k) j
  apart := fun {_ _ _} _ _ => @Subsingleton.elim (Fin 1) _ _ _

theorem active : Active (op i hi) := by
  refine (TermContext.active_iff _).mpr ?_
  intro j
  refine ⟨⟨0, Nat.zero_lt_succ _⟩, VertexOperation.used_bandWord _ (s := (incidentSlot i j).1)
      (t := 1) ?_⟩
  change (j, (1 : TorusMatrix)) ∈ word i _
  erw [word, dite_eq_left (incidentSlot i j).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  exact List.mem_singleton.mpr rfl

variable (n : ℕ)

def head : bundle (n+1) ⟶ ctx⟦.band⟧ :=
  TermContext.select _ _ (fun _ => (⟨0, Nat.zero_lt_succ _⟩ : Fin (n+1)))
    (fun _ _ _ => @Subsingleton.elim (Fin 1) _ _ _)
    (fun j => by
      obtain rfl : j = ⟨0, Nat.zero_lt_succ _⟩ := @Subsingleton.elim (Fin 1) _ _ _
      rfl)

def tail : bundle (n+1) ⟶ bundle n :=
  TermContext.select _ _ Fin.succ (Fin.succ_injective _) (fun _ => rfl)

theorem cut : Cuts (head n) (tail n) := by
  constructor
  · exact TermContext.projects_select _ (fun {a b} h =>
      (ne_of_lt h (@Subsingleton.elim (Fin 1) _ a b)).elim) _
  · exact TermContext.projects_select _ Fin.strictMono_succ _
  · erw [head, tail, TermContext.select_live, TermContext.select_live]
    change Set.range (@Fin.succ n) =
      (Set.range (fun _ : Fin 1 => (0 : Fin (n+1))))ᶜ
    rw [Set.range_const, Fin.range_succ]

theorem bundle_empty : IsEmpty ((bundle 0).Pos) := inferInstanceAs (IsEmpty (Fin 0))

end Joint
end BigradedTrace

end

end OAI.Geometry.ExoticSphere

/-! Individual injections into the joint. These are active operations, hence strict in every
`SplitDiagram`. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

namespace Joint
open SlotAction

abbrev singleSlot := ctx⟦(.band : HandleColors)⟧

variable {n : ℕ}

abbrev slotTerm (i j : Fin n) : SubstitutionSystem.Term singleSlot .band :=
  if j = i then SubstitutionSystem.var singleSlot (0 : Fin 1) else VertexOperation.vac _ _

lemma slotTerm_support {i j : Fin n} {k} (h : k ∈ SubstitutionSystem.used (Joint.slotTerm i j)) :
    j = i := by
  unfold Joint.slotTerm at h
  split at h
  · assumption
  · change k ∈ (VertexOperation.vac _ _).used at h
    rw [(VertexOperation.used_empty _).mpr rfl] at h
    exact h.elim

def inclusion (i : Fin n) : singleSlot ⟶ bundle n where
  term := Joint.slotTerm i
  apart := fun {_ _ _} h k => (slotTerm_support h).trans (slotTerm_support k).symm

lemma active_inclusion (i : Fin n) : Active (inclusion i) := by
  refine (TermContext.active_iff _).mpr ?_
  intro j
  obtain rfl := @Subsingleton.elim (Fin 1) _ j 0
  refine ⟨i, ?_⟩
  change (0 : Fin 1) ∈ SubstitutionSystem.used (Joint.slotTerm i i)
  rw [Joint.slotTerm, ite_eq_left rfl, SubstitutionSystem.used_var]
  exact Set.mem_singleton _

private lemma term_head (i : Fin (n+1)) :
    (inclusion i ≫ head n).term (0 : Fin 1) = Joint.slotTerm i 0 :=
  SubstitutionSystem.var_sub (x := bundle (n+1)) (0 : Fin (n+1)) _ (inclusion i).apart

private lemma term_tail (i : Fin (n+1)) (j : Fin n) :
    (inclusion i ≫ tail n).term j = Joint.slotTerm i j.succ :=
  SubstitutionSystem.var_sub (x := bundle (n+1)) j.succ _ (inclusion i).apart

private def drop : singleSlot ⟶ bundle 0 :=
  TermContext.select _ _ Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

private lemma cuts : Cuts drop (𝟙 singleSlot) := by
  refine ⟨TermContext.projects_select _ (fun {i} => Fin.elim0 i) _,
    Projects.id_mem _, Set.ext fun i => ⟨?_, fun _ => Active.id singleSlot i⟩⟩
  rintro _ ⟨j, _⟩
  exact Fin.elim0 j

def fromEmpty (x : TermContext HandleColors) : bundle 0 ⟶ x where
  term _ := VertexOperation.vac _ _
  apart := fun {_ _ i} => Fin.elim0 i

lemma active_fromEmpty (x) : Active (fromEmpty x) := fun i => Fin.elim0 i

private lemma term_fromEmpty (x) (i : x.Pos) :
    (drop ≫ fromEmpty x).term i = VertexOperation.vac _ _ := by
  apply (VertexOperation.used_empty _).mp
  change SubstitutionSystem.used ((drop ≫ fromEmpty x).term i) = ∅
  rw [TermContext.term_comp, SubstitutionSystem.used_sub]
  exact Set.eq_empty_of_forall_notMem (fun _ ⟨j, _⟩ => Fin.elim0 j)

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
variable (X : SplitDiagram (TermContext HandleColors) C)

def unitInclusion (x) : 𝟙_ C ⟶ X.obj x :=
  (X.unit bundle_empty).inv ≫ X.map (active_fromEmpty x)

private lemma map_split {y a b} {p : y ⟶ a} {q : y ⟶ b}
    (c : Cuts p q)
    {f : singleSlot ⟶ y} (hf : Active f)
    {r : singleSlot ⟶ b} (hr : Active r)
    (l : f ≫ p = drop ≫ fromEmpty _)
    (r' : f ≫ q = r) :
    X.map hf ≫ X.split c =
      X.map hr ≫ (λ_ _).inv ≫ unitInclusion X a ▷ X.obj b := by
  rw [X.natural cuts c hf (active_fromEmpty _) hr l (by rw [id_comp]; exact r'),
    leftUnitor_inv_naturality_assoc, ← X.cons_assoc cuts rfl bundle_empty]
  simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
    id_comp, comp_id, unitInclusion, Iso.hom_inv_id_assoc]

lemma split_succ (i : Fin n) :
    X.map (active_inclusion i.succ) ≫ X.split (cut n) =
      X.map (active_inclusion i) ≫ (λ_ _).inv ≫ unitInclusion X singleSlot ▷ X.obj (bundle n) := by
  apply map_split
  · apply mono_ext
    rw [term_head, term_fromEmpty, Joint.slotTerm, ite_eq_right (Ne.symm i.succ_ne_zero)]
    rfl
  · apply TermContext.hom_ext
    intro j
    rw [term_tail]
    change _ = Joint.slotTerm i j
    simp only [Joint.slotTerm, Fin.succ_inj]

lemma split_zero (n : ℕ) :
    X.map (active_inclusion 0) ≫ X.split (cut n) =
      (ρ_ _).inv ≫ X.obj singleSlot ◁ unitInclusion X (bundle n) := by
  rw [X.flip (cut n).flip, ← assoc,
    map_split X (cut n).flip (active_inclusion 0) (Active.id singleSlot)]
  · rw [X.map_id, id_comp, assoc, BraidedCategory.braiding_naturality_left]
    simp
  · apply TermContext.hom_ext
    intro j
    rw [term_tail, term_fromEmpty, Joint.slotTerm, ite_eq_right (Fin.succ_ne_zero _)]
    rfl
  · apply mono_ext
    rw [term_head, Joint.slotTerm, ite_eq_left rfl]
    rfl

open Incidence Manifold.TorusGluing

theorem inclusion_op (i : Incidence.Seam) (hi : i.val < 6) (j : Fin (Joint.incidentSlots i).length) :
    inclusion j ≫ op i hi = legOp _ _ i hi (incidentSlot i j) := by
  apply slotOperation_unique
  rw [TermContext.term_comp, VertexOperation.sub_eq, VertexOperation.bandWord_sub]
  refine List.mem_append.mpr (.inr ((mem_relabel ..).mpr
    ⟨j, 1, ?_, 1, ?_, TorusMatrix.left_one _⟩))
  · change (j, 1) ∈ word i _
    rw [word, dite_eq_left (incidentSlot i j).2, Subtype.coe_eta, Equiv.symm_apply_apply]
    exact List.mem_singleton.mpr rfl
  · change _ ∈ (Joint.slotTerm j j).bandWord 0
    rw [Joint.slotTerm, ite_eq_left rfl, VertexOperation.var_eq, VertexOperation.bandWord_var,
        ite_eq_left ⟨rfl, rfl⟩]
    exact List.mem_singleton.mpr rfl

theorem map_inclusion_op (i : Incidence.Seam) (hi : i.val < 6) (j : Fin (Joint.incidentSlots i).length) :
    X.map (active_inclusion j) ≫ X.map (active i hi) =
      X.map (leg_active _ _ i hi (incidentSlot i j)) := by
  rw [← X.map_comp]
  congr 1
  exact inclusion_op i hi j

end Joint
end BigradedTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex Incidence Manifold.TorusGluing OAI.CategoryTheory.DG SlotAction

set_option backward.isDefEq.respectTransparency false

namespace LabeledDiagram
open Joint
variable {A : HandleColors → CategoryTheory.BigradedDG.Morita.DGAlgebra} (x : LabeledDiagram A)

/-- Split context to a tensor of slot values, using labels. -/
def unpack {I : Type} (l : List I) :
    DerivedHom (x.diagram.obj (bundle l.length)) (CategoryTheory.BigradedDG.Morita.tensorList
        (fun _ => A .band) l) :=
  match l with
  | [] => ho (x.diagram.unit bundle_empty).hom
  | _ :: t => ho (x.diagram.split (cut t.length)) ≫ DerivedHom.tensor (x.label .band) (unpack t)

instance unpack_iso {I : Type} (l : List I) : IsIso (x.unpack l) := by
  induction l with
  | nil =>
    rw [unpack]
    exact (WeakEq.iso _).isIso
  | cons a l ih =>
    have := (x.segal (cut l.length)).isIso
    have := DerivedHom.tensor_isIso (x.label .band) (x.unpack l)
    rw [unpack]
    exact IsIso.comp_isIso

def join (i : Incidence.Seam) (hi : i.val < 6) :
    DerivedHom (CategoryTheory.BigradedDG.Morita.tensorPower (A .band) (IncidentSlots i))
      (A (.vertex i hi)) :=
  inv (x.unpack (Joint.incidentSlots i)) ≫ ho (x.diagram.map (active i hi)) ≫ x.label _

end LabeledDiagram
end BigradedTrace

end

end OAI.Geometry.ExoticSphere
