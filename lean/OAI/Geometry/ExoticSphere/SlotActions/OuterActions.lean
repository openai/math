import OAI.Geometry.ExoticSphere.SlotActions.ParallelStacks
import OAI.Geometry.ExoticSphere.VertexCharge.Models

/-!
An action at every boundary leg of a vertex specifies its outer slot decorations.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SlotActions

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open Charge.Collar Skein.TorusSlopes Manifold.TorusGluing Decomposition
open Incidence

variable {i : Seam}

namespace SlotOperations
variable {g : SlotCategories} (e : SlotOperations g)

/-- Act on vertex successively, along a list of legs. -/
def actAtPorts (l : List (IncidentSlots i)) (x : g.vertices i) (z : IncidentSlots i → g.slots) :=
  l.foldl (fun x d => (e.leg d).obj₂ x (z d)) x

lemma actAtPorts_cons (d : IncidentSlots i) l x z :
    e.actAtPorts (d :: l) x z = e.actAtPorts l ((e.leg d).obj₂ x (z d)) z := rfl

abbrev actAtAllPorts (x : g.vertices i) (z : IncidentSlots i → g.slots) : g.vertices i :=
  e.actAtPorts (Charge.Collar.incidentSlots i) x z

abbrev actOnVacuum (z : IncidentSlots i → g.slots) : g.vertices i :=
  e.actAtAllPorts (g.vertexVacuum i) z

end SlotOperations

namespace ChargeLabels
variable {S : Morita.BundledCategory} (c : ChargeLabels S)

/-- Parallel along v, centered, with signs adding to zero. -/
def Parallel (v : TorusLabel) (x : S) : Prop :=
  ∃ ps, (∀ u ∈ ps, EqualUpToSign u v) ∧ ps.sum = 0 ∧ c.NeutralLabel ps x

def AxialLabel (b : TorusLabel) (x : S) : Prop :=
  ∃ ps, (∀ u ∈ ps, EqualUpToSign u firstSlope) ∧ c.HasLabel b ps x

end ChargeLabels

structure BalanceRules (i : Seam) where
  Balanced : Bool → IncidentLabels i → Prop
  common {flag b} : Balanced flag b →
    ∃ n, (∀ d, (b d).2 = n) ∧ (flag = true ↔ VertexCharge.cable i = true ∧ Odd n)
  zero : Balanced false 0
  four : ∃ b, Balanced false (b+b) ∧ ∀ d, (b d).2 = 2

def TranslationAction.Inner {p : SlotSystem} (t : TranslationAction p) (flag : Bool)
    (y : p.vertices i) :
    Prop :=
  (flag = false → (p.vertices i).Isomorphic y (p.vertexVacuum i)) ∧
  ∃ a : ℂ, (t.vertex i).cls y = a • (p.vertices i).one y

structure VertexBounds (p : SlotSystem) (c : ChargeLabels p.slots)
    (i : Seam) extends BalanceRules i where
  vertical {b} (z) : Balanced false b → (∀ d, c.AxialLabel (b d) (z d)) →
    (p.vertices i).DiagonalRetract (p.actOnVacuum z) (p.vertexVacuum i)
  of_parallel_horizontal (z) : (∀ d, c.Parallel firstSlope (z d)) →
    (p.vertices i).RetractOfCopies (p.actOnVacuum z) (p.vertexVacuum i) 0
  pure_charge_bound {b} (z) : Balanced false b → (∀ d, c.HasLabel (b d) [] (z d)) →
    (p.vertices i).DiagonalRetract (p.vertexVacuum i) (p.actOnVacuum z)
  across : IncidentLabels i
  transverse (d) : (across d).2 = 1
  low : VertexCharge.cable i = false → ∀ z z',
    (∀ d, c.Parallel (across d) (z d)) → (∀ d, c.Parallel (across d) (z' d)) →
    ∃ m : ℤ, ∀ (r : Degree) (u : (p.vertices i).cohomology (p.actOnVacuum z) (p.actOnVacuum z')),
      Morita.Homogeneous r u → u ≠ 0 → r.1 ≤ m

def BalanceRules.BalancedPresentation {p : SlotSystem} (w : BalanceRules i)
    (t : TranslationAction p) (c : ChargeLabels p.slots)
    (flag : Bool) (x : p.vertices i) : Prop :=
  ∃ b, w.Balanced flag b ∧
    ∃ y, t.Inner flag y ∧
      ∃ z, (∀ d, ∃ ps, c.HasLabel (b d) ps (z d)) ∧ (p.vertices i).DiagonalRetract x
        (p.actAtAllPorts y z)

def BalanceRules.GeneratesByBalanced {p : SlotSystem} (w : BalanceRules i) (t : TranslationAction p)
    (c : ChargeLabels p.slots)
    {L : Morita.BundledCategory} (erase : L ⥤ₕ p.vertices i) : Prop :=
  L.Generates (@Subtype.val _ (fun x => ∃ flag, w.BalancedPresentation t c flag (erase.obj x)))

lemma TranslationAction.inner_vac {p} (t : TranslationAction p) :
    t.Inner false (p.vertexVacuum i) :=
  ⟨fun _ => .refl _ _, 1, by rw [one_smul, t.vertex_vac]⟩

lemma TranslationAction.inner_pos {p} (t : TranslationAction p) (y : p.vertices i) (a : ℂ)
    (h : (t.vertex i).cls y = a • (p.vertices i).one y) : t.Inner true y :=
  ⟨by simp, a, h⟩

namespace SlotOperations
variable {g : SlotCategories} (e : SlotOperations g)

lemma actAtPorts_isomorphic {l} {x x' : g.vertices i} {z z'}
    (v : (g.vertices i).Isomorphic x x') (w : ∀ d ∈ l, g.slots.Isomorphic (z d) (z' d)) :
    (g.vertices i).Isomorphic (e.actAtPorts l x z) (e.actAtPorts l x' z') := by
  induction l generalizing x x' with
  | nil => exact v
  | cons d l ih => simp only [List.forall_mem_cons] at w; exact ih ((e.leg d).isomorphic v w.1) w.2

lemma actAtAllPorts_isomorphic {x x' : g.vertices i} {z z'}
    (v : (g.vertices i).Isomorphic x x') (w : ∀ d, g.slots.Isomorphic (z d) (z' d)) :
    (g.vertices i).Isomorphic (e.actAtAllPorts x z) (e.actAtAllPorts x' z') :=
  e.actAtPorts_isomorphic v (fun d _ => w d)

end SlotOperations

namespace PreservesActions
variable {g g'} {e : SlotOperations g} {e' : SlotOperations g'} {j : ActionMap g g'}
  (k : PreservesActions e e' j)
include k

lemma actAtPorts (l) (x : g.vertices i) (z) :
    (g'.vertices i).Isomorphic ((j.vertices i).obj (e.actAtPorts l x z))
      (e'.actAtPorts l ((j.vertices i).obj x) (j.slots.obj ∘ z)) := by
  induction l generalizing x with
  | nil => exact .refl ..
  | cons d l ih =>
    rw [SlotOperations.actAtPorts_cons, SlotOperations.actAtPorts_cons]
    exact (ih _).trans (e'.actAtPorts_isomorphic ((k.leg d).isomorphic (x, z d))
        (fun _ _ => .refl ..))

lemma actAtAllPorts (x : g.vertices i) (z) :
    (g'.vertices i).Isomorphic ((j.vertices i).obj (e.actAtAllPorts x z))
      (e'.actAtAllPorts ((j.vertices i).obj x) (j.slots.obj ∘ z)) :=
  k.actAtPorts ..

lemma actOnVacuum (z) :
    (g'.vertices i).Isomorphic ((j.vertices i).obj (e.actOnVacuum z))
      (e'.actOnVacuum (j.slots.obj ∘ z)) :=
  (k.actAtAllPorts ..).trans (e'.actAtAllPorts_isomorphic (k.vacV i) (fun _ => .refl ..))

end PreservesActions

lemma mem_incidentSlots (d : IncidentSlots i) : d ∈ Charge.Collar.incidentSlots i := by
  classical
  simp [Charge.Collar.incidentSlots]

lemma incidentSlots_nodup (i) : (Charge.Collar.incidentSlots i).Nodup := by
  classical
  exact Finset.univ.nodup_toList

namespace SlotSystem
variable (p : SlotSystem)

lemma actAtAllPorts_vac (x : p.vertices i) :
    (p.vertices i).Isomorphic (p.actAtAllPorts x (fun _ => p.slotUnit)) x := by
  unfold SlotOperations.actAtAllPorts
  induction Charge.Collar.incidentSlots i generalizing x with
  | nil => exact .refl ..
  | cons d l ih => exact (ih _).trans ((p.legUnit d).isomorphic x)

lemma actAtPorts_skip (d : IncidentSlots i) (l) (h : d ∉ l) (x : p.vertices i) (y z) :
    (p.vertices i).Isomorphic (p.actAtPorts l ((p.leg d).obj₂ x y) z)
      ((p.leg d).obj₂ (p.actAtPorts l x z) y) := by
  induction l generalizing x with
  | nil => exact .refl ..
  | cons c l ih =>
    simp only [List.mem_cons, not_or] at h
    rw [SlotOperations.actAtPorts_cons, SlotOperations.actAtPorts_cons]
    exact (p.actAtPorts_isomorphic ⟨(p.cross d c h.1).app x y (z c)⟩ (fun _ _ => .refl ..)).trans
      (ih h.2 _)

lemma actAtPorts_pop (l : List (IncidentSlots i)) (nd : l.Nodup) (d : IncidentSlots i) (h : d ∈ l)
    (x : p.vertices i) (z) :
    (p.vertices i).Isomorphic (p.actAtPorts l x z) ((p.leg d).obj₂ (p.actAtPorts (l.erase d) x z)
        (z d)) := by
  induction l generalizing x with
  | nil => simp at h
  | cons c l ih =>
    obtain ⟨ne, n⟩ := List.nodup_cons.mp nd
    rw [SlotOperations.actAtPorts_cons]
    by_cases hc : c = d
    · subst c
      rw [List.erase_cons_head]
      exact p.actAtPorts_skip d l ne ..
    · rw [List.erase_cons_tail (fun a => hc (eq_of_beq a)), SlotOperations.actAtPorts_cons]
      exact ih n ((List.mem_cons.mp h).resolve_left (Ne.symm hc)) _

lemma actAtAllPorts_pop (d : IncidentSlots i) (x : p.vertices i) (z) :
    (p.vertices i).Isomorphic (p.actAtAllPorts x z)
      ((p.leg d).obj₂ (p.actAtPorts ((Charge.Collar.incidentSlots i).erase d) x z) (z d)) :=
  p.actAtPorts_pop _ (incidentSlots_nodup _) d (mem_incidentSlots d) x z

lemma actAtAllPorts_fray {z z'} (d : IncidentSlots i) (x : p.vertices i)
    (v : p.slots.Isomorphic (z' d) p.slotUnit) (h : ∀ c, c ≠ d → p.slots.Isomorphic (z c) (z' c)) :
    (p.vertices i).Isomorphic (p.actAtAllPorts x z) ((p.leg d).obj₂ (p.actAtAllPorts x z')
        (z d)) := by
  have e :=
    ((p.actAtAllPorts_pop d x z').trans ((p.leg d).isomorphic (.refl ..) v)).trans
      ((p.legUnit d).isomorphic _)
  refine (p.actAtAllPorts_pop d x z).trans ((p.leg d).isomorphic (Isomorphic.trans ?_ e.symm)
      (.refl ..))
  refine p.actAtPorts_isomorphic (.refl ..) (fun c m => h c ?_)
  rintro rfl
  exact (incidentSlots_nodup i).not_mem_erase m

end SlotSystem
end SlotActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SlotActions

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open Decomposition Charge.Collar Incidence Manifold.TorusGluing
open OAI.CategoryTheory.Graded.ScalarExtension

set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.toQuasiFunctor Morita.IndexedCategory.identity

open Skein.TorusSlopes
open OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory (component)

attribute [local irreducible] GradedCategory.CentralFamily.rootExtension GradedCategory.Karoubi
  GradedCategory.CentralFamily.baseChange
  GradedCategory.PreservesBoth.extendFunctor GradedCategory.PreservesFamily.extendFunctor
attribute [local irreducible] SlotSystem.splitTensor SlotSystem.actAtPort SlotSystem.changeBasis
  SlotSystem.slotDiscriminant SlotSystem.vertexDiscriminants
  GradedCategory.CentralFamily.karoubiRoot GradedCategory.CentralFamily.conjugateKaroubi GradedCategory.CentralFamily.extendKaroubiCenter SlotSystem.splitSlotsCenterMap SlotSystem.splitVertexCenterMap TranslationAction.splitAction TranslationAction.splitVertex
  SlotSystem.slotRatio SlotSystem.legRatio

variable {i : Seam} {p : SlotSystem}

namespace SlotSystem
variable (p)

lemma raise_via {x y} (v : (p.vertices i).DiagonalRetract x y) :
    (p.splitVertex i).TotalZeroSpan ((p.raiseVertex i).obj x) ((p.raiseVertex i).obj y) :=
  GradedCategory.TotalZeroSpan.map (S := (p.vertices i).gradedHomCategory) (x := x) (y := y) v
    (p.raiseVertex i)

lemma raise_byOne {x y a} (v : (p.vertices i).RetractOfCopies x y a) :
    (p.splitVertex i).GeneratedByOne ((p.raiseVertex i).obj x) ((p.raiseVertex i).obj y) a :=
  GradedCategory.GeneratedByOne.map (S := (p.vertices i).gradedHomCategory) (x := x) (y := y)
    (d := a) v (p.raiseVertex i)

lemma raise_isomorphic {x y} (v : (p.vertices i).Isomorphic x y) :
    (p.splitVertex i).EquivalentShift ((p.raiseVertex i).obj x) ((p.raiseVertex i).obj y) 0 :=
  GradedCategory.EquivalentShift.map (S := (p.vertices i).gradedHomCategory) (x := x) (y := y)
    (d := 0) v.mutuallyGenerate (p.raiseVertex i)

def splitActAtPorts (l : List (IncidentSlots i)) (x : p.splitVertex i)
    (z : IncidentSlots i → p.splitSlots) :=
  l.foldl (fun x d => (p.actAtPort d).obj x (z d)) x

lemma splitActAtPorts_cons (l : List (IncidentSlots i)) (d x z) :
    p.splitActAtPorts (d::l) x z = p.splitActAtPorts l ((p.actAtPort d).obj x (z d)) z := rfl

abbrev splitActAtAllPorts (x : p.splitVertex i) (z : IncidentSlots i → p.splitSlots) :=
  p.splitActAtPorts (Charge.Collar.incidentSlots i) x z

abbrev vertexTensor (z : IncidentSlots i → p.splitSlots) :=
  p.splitActAtAllPorts (p.splitVertexVac i) z

lemma splitActAtAllPorts_enter (x : p.vertices i) (z : IncidentSlots i → p.balancedSlots) :
    p.splitActAtAllPorts ((p.raiseVertex i).obj x) (fun d => p.raiseSlot.obj (z d)) =
      (p.raiseVertex i).obj (p.actAtAllPorts x (fun d => (z d).val)) := by
  unfold splitActAtAllPorts SlotOperations.actAtAllPorts
  induction Charge.Collar.incidentSlots i generalizing x with
  | nil => rfl
  | cons d l ih =>
    rw [p.splitActAtPorts_cons, p.actAtPort_enter, ih]; rfl

lemma vertexTensor_enter (z : IncidentSlots i → p.balancedSlots) :
    p.vertexTensor (fun d => p.raiseSlot.obj (z d)) =
      (p.raiseVertex i).obj (p.actOnVacuum (fun d => (z d).val)) :=
  p.splitActAtAllPorts_enter _ _

variable {l : List (IncidentSlots i)} {x y : p.splitVertex i} {z w : IncidentSlots i → p.splitSlots}

lemma splitActAtPorts_congr (e : ∀ d ∈ l, z d = w d) :
    p.splitActAtPorts l x z = p.splitActAtPorts l x w := by
  induction l generalizing x with
  | nil => rfl
  | cons d l ih =>
    simp only [List.forall_mem_cons] at e
    rw [p.splitActAtPorts_cons, p.splitActAtPorts_cons, e.1, ih e.2]

lemma splitActAtPorts_mutuallyGenerate (l) {a}
    (h : (p.splitVertex i).EquivalentShift x y a) (k : ∀ d, p.splitSlots.EquivalentShift (z d)
        (w d) 0) :
    (p.splitVertex i).EquivalentShift (p.splitActAtPorts l x z) (p.splitActAtPorts l y w) a := by
  induction l generalizing x y with
  | nil => exact h
  | cons d l ih => exact ih (((p.actAtPort d).equivalentShiftL h _).transR ((p.actAtPort d).equivalentShiftR _ (k d)))

lemma splitActAtPorts_mutuallyGenerateL (l) {a} (h : (p.splitVertex i).EquivalentShift x y a) (z) :
    (p.splitVertex i).EquivalentShift (p.splitActAtPorts l x z) (p.splitActAtPorts l y z) a :=
  p.splitActAtPorts_mutuallyGenerate l h (fun _ => .refl _)

lemma splitActAtAllPorts_byOne (h : (p.splitVertex i).GeneratedByOne x y 0)
    (k : ∀ d, p.splitSlots.GeneratedByOne (z d) (w d) 0) :
    (p.splitVertex i).GeneratedByOne (p.splitActAtAllPorts x z) (p.splitActAtAllPorts y w) 0 := by
  unfold splitActAtAllPorts
  induction Charge.Collar.incidentSlots i generalizing x y with
  | nil => exact h
  | cons d l ih => exact ih ((p.actAtPort d).generatedByOne₀ h (k d))

lemma splitActAtAllPorts_via (h : (p.splitVertex i).TotalZeroSpan x y)
    (k : ∀ d, p.splitSlots.TotalZeroSpan (z d) (w d)) :
    (p.splitVertex i).TotalZeroSpan (p.splitActAtAllPorts x z) (p.splitActAtAllPorts y w) := by
  unfold splitActAtAllPorts
  induction Charge.Collar.incidentSlots i generalizing x y with
  | nil => exact h
  | cons d l ih => exact ih ((p.actAtPort d).totalZeroSpan h (k d))

lemma vertexTensor_byOne (k : ∀ d, p.splitSlots.GeneratedByOne (z d) (w d) 0) :
    (p.splitVertex i).GeneratedByOne (p.vertexTensor z) (p.vertexTensor w) 0 :=
  p.splitActAtAllPorts_byOne (.refl _) k

lemma vertexTensor_via (k : ∀ d, p.splitSlots.TotalZeroSpan (z d) (w d)) :
    (p.splitVertex i).TotalZeroSpan (p.vertexTensor z) (p.vertexTensor w) :=
  p.splitActAtAllPorts_via (.refl _) k

lemma splitActAtPorts_occurs {P : IncidentSlots i → p.splitSlots → Prop} (nd : l.Nodup)
    (k : ∀ d, p.splitSlots.GeneratedInTotalZero (z d) (P d))
    {Q} (h : (p.splitVertex i).GeneratedInTotalZero x Q) :
    (p.splitVertex i).GeneratedInTotalZero (p.splitActAtPorts l x z) (fun y =>
      ∃ a, Q a ∧ ∃ w, (∀ d ∈ l, P d (w d)) ∧ y = p.splitActAtPorts l a w) := by
  induction l generalizing x Q with
  | nil => exact h.mono fun _ b => ⟨_,b,z,by simp,rfl⟩
  | cons d l ih =>
    obtain ⟨n, s⟩ := List.nodup_cons.mp nd
    have t : (p.splitVertex i).GeneratedInTotalZero ((p.actAtPort d).obj x (z d)) (fun y =>
        ∃ a, Q a ∧ ∃ b, P d b ∧ y = (p.actAtPort d).obj a b) :=
      (p.actAtPort d).generatedTotalZero h (k d) (fun _ _ g e => ⟨_, g, _, e, rfl⟩)
    apply (ih s t).mono
    rintro _ ⟨_, ⟨a, g, b, e, rfl⟩, w, r, rfl⟩
    have same : ∀ c ∈ l, w c = Function.update w d b c := by
      intro c m
      rw [Function.update_of_ne]
      rintro rfl
      exact n m
    refine ⟨a, g, Function.update w d b, ?_, ?_⟩
    · rw [List.forall_mem_cons, Function.update_self]
      exact ⟨e, fun c m => same c m ▸ r c m⟩
    · rw [p.splitActAtPorts_cons, Function.update_self]
      exact p.splitActAtPorts_congr same

lemma splitActAtAllPorts_occurs (x) {P : IncidentSlots i → p.splitSlots → Prop}
    (k : ∀ d, p.splitSlots.GeneratedInTotalZero (z d) (P d)) :
    (p.splitVertex i).GeneratedInTotalZero (p.splitActAtAllPorts x z) (fun y =>
      ∃ w, (∀ d, P d (w d)) ∧ y = p.splitActAtAllPorts x w) := by
  apply (p.splitActAtPorts_occurs (incidentSlots_nodup _) k (x := x) (Q := (·=x)) (.of rfl)).mono
  rintro _ ⟨_, rfl, w, a, rfl⟩
  exact ⟨w, fun d => a d (mem_incidentSlots _), rfl⟩

lemma splitActAtPorts_skip (d : IncidentSlots i) (n : d ∉ l) (x z u) :
    (p.splitVertex i).EquivalentShift (p.splitActAtPorts l ((p.actAtPort d).obj x u) z)
      ((p.actAtPort d).obj (p.splitActAtPorts l x z) u) 0 := by
  induction l generalizing x with
  | nil => exact .refl _
  | cons c l ih =>
    simp only [List.mem_cons, not_or] at n
    exact (p.splitActAtPorts_mutuallyGenerateL _ ((p.actAtPort_cross n.1).equivalentShift ..)
        _).transL (ih n.2 _)

lemma splitActAtPorts_splice (nd : l.Nodup) (x z w) :
    (p.splitVertex i).EquivalentShift (p.splitActAtPorts l (p.splitActAtPorts l x z) w)
      (p.splitActAtPorts l x (fun d => p.splitTensor.obj (z d) (w d))) 0 := by
  induction l generalizing x with
  | nil => exact .refl _
  | cons d l ih =>
    obtain ⟨n, s⟩ := List.nodup_cons.mp nd
    rw [p.splitActAtPorts_cons, p.splitActAtPorts_cons, p.splitActAtPorts_cons]
    exact (p.splitActAtPorts_mutuallyGenerateL _ ((p.splitActAtPorts_skip d n ..).symm_zero.transL
      (p.splitActAtPorts_mutuallyGenerateL _ ((p.actAtPort_assoc d).equivalentShift ..) _)) _).transL (ih s _)

lemma vertexTensor_splice (z w : IncidentSlots i → p.splitSlots) :
    (p.splitVertex i).EquivalentShift (p.splitActAtAllPorts (p.vertexTensor z) w)
      (p.vertexTensor (fun d => p.splitTensor.obj (z d) (w d))) 0 :=
  p.splitActAtPorts_splice (incidentSlots_nodup _) ..

lemma splitActAtPorts_actAtPort {d : IncidentSlots i} {u a} (nd : l.Nodup) (m : d ∈ l)
    (k : p.splitSlots.EquivalentShift (p.splitTensor.obj (z d) u) (w d) a)
    (e : ∀ c, c ≠ d → z c = w c) :
    (p.splitVertex i).EquivalentShift ((p.actAtPort d).obj (p.splitActAtPorts l x z) u)
      (p.splitActAtPorts l x w) a := by
  induction l generalizing x with
  | nil => cases m
  | cons c l ih =>
    obtain ⟨n, s⟩ := List.nodup_cons.mp nd
    rw [p.splitActAtPorts_cons, p.splitActAtPorts_cons]
    by_cases t : c = d
    · subst c
      apply (p.splitActAtPorts_skip _ n ..).symm_zero.transL
      rw [← p.splitActAtPorts_congr (x := (p.actAtPort d).obj x (w d)) (z := z) (l := l)
        (fun c hc => e c (by rintro rfl; exact n hc))]
      exact p.splitActAtPorts_mutuallyGenerateL _ (((p.actAtPort_assoc d).equivalentShift ..).transL
          ((p.actAtPort d).equivalentShiftR _ k)) _
    · rw [e _ t]
      exact ih s ((List.mem_cons.mp m).resolve_left (Ne.symm t))

lemma splitActAtPorts_pass {d : IncidentSlots i} {u a} (nd : l.Nodup) (m : d ∈ l)
    (k : p.splitSlots.EquivalentShift (p.splitTensor.obj (z d) u) (p.splitTensor.obj u (z d)) a) :
    (p.splitVertex i).EquivalentShift ((p.actAtPort d).obj (p.splitActAtPorts l x z) u)
      (p.splitActAtPorts l ((p.actAtPort d).obj x u) z) a := by
  induction l generalizing x with
  | nil => cases m
  | cons c l ih =>
    obtain ⟨n, s⟩ := List.nodup_cons.mp nd
    rw [p.splitActAtPorts_cons, p.splitActAtPorts_cons]
    by_cases t : c = d
    · subst c
      apply (p.splitActAtPorts_skip _ n ..).symm_zero.transL
      apply p.splitActAtPorts_mutuallyGenerateL
      exact (((p.actAtPort_assoc d).equivalentShift ..).transL
        ((p.actAtPort d).equivalentShiftR _ k)).transR ((p.actAtPort_assoc d).equivalentShift ..).symm_zero
    · exact (ih s ((List.mem_cons.mp m).resolve_left (Ne.symm t))).transR
        (p.splitActAtPorts_mutuallyGenerateL _ ((p.actAtPort_cross t).equivalentShift ..) _)

lemma splitActAtAllPorts_vac (x : p.splitVertex i) :
    (p.splitVertex i).EquivalentShift (p.splitActAtAllPorts x (fun _ => p.splitSlotsVac)) x 0 := by
  unfold splitActAtAllPorts
  induction Charge.Collar.incidentSlots i generalizing x with
  | nil => exact .refl _
  | cons d l ih => exact (ih _).transL ((p.actAtPort_unit d).equivalentShift x)

lemma actAtPort_only (x : p.splitVertex i) (d : IncidentSlots i) (u) :
    (p.splitVertex i).EquivalentShift ((p.actAtPort d).obj x u)
      (p.splitActAtAllPorts x (Function.update (fun _ => p.splitSlotsVac) d u)) 0 := by
  apply ((p.actAtPort d).equivalentShiftL (p.splitActAtAllPorts_vac x).symm_zero u).transL
  apply p.splitActAtPorts_actAtPort (incidentSlots_nodup _) (mem_incidentSlots _)
  · rw [Function.update_self]
    exact p.tensor_unitL.equivalentShift u
  · intro c n; rw [Function.update_of_ne n]

end SlotSystem

namespace ChargeDecomposition
variable (L : ChargeDecomposition p)
variable {u v a b : TorusLabel}

def RealizedAxially (u v : TorusLabel) : Prop :=
  ∃ x, L.HasChargeClass u v x ∧ ∃ y : p.balancedSlots, L.chargeLabels.AxialLabel (u+v) y.val ∧
    p.splitSlots.TotalZeroSpan x (p.raiseSlot.obj y)

lemma realizedAxially_doubleCharge (u) : L.RealizedAxially u u :=
  ⟨_, L.doubleCharge_hasChargeClass u, L.doubleCharge u, ⟨[], by simp, L.hasLabel_doubleCharge u⟩,
      .refl _⟩

lemma realizedAxially_add (g : L.RealizedAxially u v) (k : L.RealizedAxially a b) :
    L.RealizedAxially (u+a) (v+b) := by
  obtain ⟨_, s, x, ⟨_, e, r⟩, i⟩ := g
  obtain ⟨_, t, y, ⟨_, f, w⟩, j⟩ := k
  refine ⟨_, s.tensor t, p.balancedTensor.obj x y, ?_, ?_⟩
  · rw [add_add_add_comm]
    exact ⟨_, by simp +contextual [or_imp, e, f], L.compatibleSlotOperations.stack r w⟩
  · rw [←p.tensor_enter]
    exact p.splitTensor.totalZeroSpan i j

lemma realizedAxially_of_firstSlope (h : Primitive v) (g : EqualUpToSign v firstSlope) :
    L.RealizedAxially v 0 := by
  refine ⟨_, L.positive_hasChargeClass h, (L.pair h).balancedSlots true, ?_, ?_⟩
  · rw [add_zero]
    exact ⟨_, by simp [g], L.hasLabel_blue h⟩
  · exact ((L.show_positiveObject h).occurs true).totalZeroSpan_zero

lemma realizedAxially_up (m : ℤ) : L.RealizedAxially (m • firstSlope) 0 := by
  induction m using Int.induction_on with
  | zero => rw [zero_smul]; exact L.realizedAxially_doubleCharge _
  | succ m ih => simpa [add_smul] using L.realizedAxially_add ih (L.realizedAxially_of_firstSlope primitive_firstSlope (.inl rfl))
  | pred m ih => simpa [sub_eq_add_neg,add_smul] using L.realizedAxially_add ih (L.realizedAxially_of_firstSlope primitive_firstSlope.neg (.inr rfl))

lemma realizedAxially (g : u.2 = v.2) : L.RealizedAxially u v := by
  have t :=
    L.realizedAxially_add (L.realizedAxially_doubleCharge v) (L.realizedAxially_up (u.1-v.1))
  rwa [add_zero, show v + (u.1-v.1) • firstSlope = u by ext <;> simp [firstSlope, g]] at t

lemma cut_away {x} (s : L.HasChargeClass u v x) (a : TorusLabel) (m : (u-v).2 = 2*a.2) :
    ∃ y : p.balancedSlots, L.chargeLabels.AxialLabel (u+v) y.val ∧
      p.splitSlots.TotalZeroSpan x (p.splitTensor.obj (p.raiseSlot.obj y) (L.pureCharge a)) := by
  obtain ⟨_, t, y, r, g⟩ := L.realizedAxially (u := u-a) (v := v+a) (by dsimp at *; omega)
  rw [show u-a+(v+a) = u+v by abel] at r
  have w := t.tensor (L.pureCharge_hasChargeClass a)
  rw [sub_add_cancel, add_neg_cancel_right] at w
  exact ⟨y, r, (s.via w).trans (p.splitTensor.totalZeroSpanL g _)⟩

abbrev vertexCharge (f : IncidentLabels i) := p.vertexTensor (L.pureCharge ∘ f)

variable (W : VertexBounds p L.chargeLabels i)

lemma isomorphic_to_generator {u v : IncidentLabels i} {z : IncidentSlots i → p.splitSlots}
    (h : W.Balanced false (u+v)) (s : ∀ d, L.HasChargeClass (u d) (v d) (z d))
    (f : IncidentLabels i) (m : ∀ d, (u d - v d).2 = 2 * (f d).2) :
    (p.splitVertex i).TotalZeroSpan (p.vertexTensor z) (L.vertexCharge f) := by
  choose y r g using fun d => L.cut_away (s d) (f d) (m d)
  apply (p.vertexTensor_via g).trans
  apply (p.vertexTensor_splice _ _).symm_zero.1.totalZeroSpan_zero.trans
  apply p.splitActAtAllPorts_via _ (fun _ => .refl _)
  rw [p.vertexTensor_enter y]
  exact p.raise_via (W.vertical _ h r)

include W

lemma vertexCharge_retract (f g : IncidentLabels i) (m : ∀ d, (f d).2 = (g d).2) :
    (p.splitVertex i).TotalZeroSpan (L.vertexCharge f) (L.vertexCharge g) :=
  L.isomorphic_to_generator W (u := f) (v := -f) (by rw [add_neg_cancel]; exact W.zero)
    (fun d => L.pureCharge_hasChargeClass (f d)) g (by intro; simp [m, two_mul])

lemma regenerate_even {u v : IncidentLabels i} {z}
    (h : W.Balanced false (u+v)) (s : ∀ d, L.HasChargeClass (u d) (v d) (z d))
    (e : ∀ d, Even ((u+v) d).2) :
    ∃ f, (p.splitVertex i).TotalZeroSpan (p.vertexTensor z) (L.vertexCharge f) := by
  refine ⟨fun d => (0, (u d - v d).2 / 2), L.isomorphic_to_generator W h s _ (fun d => ?_)⟩
  obtain ⟨n, t⟩ := e d
  dsimp at *
  omega

end ChargeDecomposition

namespace ChargeDecomposition
variable (L : ChargeDecomposition p)
variable {v : TorusLabel}

lemma parallel_vac (v) : L.chargeLabels.Parallel v p.slotUnit :=
  ⟨[], by simp, rfl, L.compatibleSlotOperations.eye⟩

lemma parallelStack_parallel {n x} (g : L.chargeLabels.ParallelStack v n x) :
    L.chargeLabels.Parallel v x := by
  have : ∃ qs, (∀ u ∈ qs, EqualUpToSign u v) ∧ qs.sum = 0 ∧
      List.Forall₂ EqualUpToSign (List.replicate (n*2) v) qs := by
    clear g
    induction n with
    | zero => exact ⟨[],by simp,rfl,.nil⟩
    | succ n ih =>
      obtain ⟨qs, e, w, t⟩ := ih
      rw [Nat.succ_mul, List.replicate_succ, List.replicate_succ]
      exact ⟨v :: -v :: qs, by simpa [EqualUpToSign] using e, by simp [w],
        .cons (.inl rfl) (.cons (.inr (neg_neg _).symm) t)⟩
  obtain ⟨qs, e, w, t⟩ := this
  exact ⟨qs, e, w, L.chargeRules.flip t g⟩

lemma exists_parallel_generator (h : Primitive v) (m : ℤ) :
    ∃ y : p.balancedSlots, L.chargeLabels.Parallel v y.val ∧
      p.splitSlots.GeneratedByOne (L.pureCharge (m • v)) (p.raiseSlot.obj y) 0 := by
  obtain ⟨y, g, t⟩ := L.exists_parallelStack h m.natAbs
  refine ⟨y, L.parallelStack_parallel g, ?_⟩
  rcases same_symm (same_end v (k:=m) rfl) with e|e
  · rw [e]; exact t.east
  · rw [e]; exact t.west

/-- A line action detects Hom. -/
lemma pureCharge_detects (d : IncidentSlots i) (v) :
    ((p.actAtPort d).left (L.pureCharge v)).Reflects :=
  (p.actAtPort_assoc d).reflects (p.actAtPort_unit d) (L.pureCharge_cancel v).symm_zero.1

lemma pureCharge_commute (u v) :
    p.splitSlots.EquivalentShift (p.splitTensor.obj (L.pureCharge u) (L.pureCharge v))
      (p.splitTensor.obj (L.pureCharge v) (L.pureCharge u)) (AnnularWords.writheShift
          (4 * intersectionNumber v u)) := by
  have t := L.pureCharge_tensor v u
  rw [add_comm v u] at t
  have g := (L.pureCharge_tensor u v).trans t.symm
  rwa [show degreeShift u v + -degreeShift v u = AnnularWords.writheShift
      (4 * intersectionNumber v u) by
    ext <;> simp [degreeShift, AnnularWords.writheShift, intersectionNumber] <;> ring] at g

lemma vertexCharge_portAction (f : IncidentLabels i) (d : IncidentSlots i) (u) :
    (p.splitVertex i).TotalZeroSpan ((p.actAtPort d).obj (L.vertexCharge f) (L.pureCharge u))
      (L.vertexCharge (Function.update f d (f d + u))) := by
  let g := Function.update f d (f d + u)
  refine (p.splitActAtPorts_actAtPort (w := L.pureCharge ∘ g) (a := degreeShift (f d) u)
      (incidentSlots_nodup _) (mem_incidentSlots d)
    ?_ ?_).1.totalZeroSpan (by simp [degreeShift])
  · simp only [Function.comp_apply, g, Function.update_self]
    exact L.pureCharge_tensor _ _
  · intro c n
    simp only [Function.comp_apply, g, Function.update_of_ne n]

variable (W : VertexBounds p L.chargeLabels i)
include W

lemma horizontalAction_bound (d : IncidentSlots i) (m : ℤ) :
    (p.splitVertex i).GeneratedByOne ((p.actAtPort d).obj (p.splitVertexVac i)
        (L.pureCharge (m • firstSlope))) (p.splitVertexVac i) 0 := by
  obtain ⟨y, a, t⟩ := L.exists_parallel_generator primitive_firstSlope m
  apply ((p.actAtPort d).generatedByOneR _ t).transL
  apply (p.actAtPort_only ..).1.transL
  let z := Function.update (fun _ => p.balancedUnit) d y
  have e : Function.update (fun _ => p.splitSlotsVac) d (p.raiseSlot.obj y) =
      fun c => p.raiseSlot.obj (z c) := by
    funext c; unfold z; by_cases n : c = d
    · subst c; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne n, Function.update_of_ne n]
  rw [e, p.splitActAtAllPorts_enter (p.vertexVacuum i) z]
  apply p.raise_byOne (W.of_parallel_horizontal _ _)
  intro c; unfold z; by_cases n : c = d
  · subst c; rw [Function.update_self]; exact a
  · rw [Function.update_of_ne n]; exact L.parallel_vac _

lemma march (d : IncidentSlots i) (m : ℤ) (f : IncidentLabels i) :
    (p.splitVertex i).GeneratedByOne ((p.actAtPort d).obj (L.vertexCharge f)
        (L.pureCharge (m • firstSlope)))
      (L.vertexCharge f) (AnnularWords.writheShift (-4 * m * (f d).2)) := by
  have e : -4 * m * (f d).2 = 4 * intersectionNumber (m • firstSlope) (f d) := by
    simp [intersectionNumber, firstSlope]; ring
  rw [e]
  refine (p.splitActAtPorts_pass (incidentSlots_nodup _) (mem_incidentSlots d) ?_).1.transR
    (p.splitActAtAllPorts_byOne (L.horizontalAction_bound W d m) (fun _ => .refl _))
  exact L.pureCharge_commute _ _

def transverseCharges (f : IncidentLabels i) : IncidentLabels i :=
  fun d => (f d).2 • W.across d

lemma transverseCharges_offset (f : IncidentLabels i) (d) :
    (L.transverseCharges W f d).2 = (f d).2 := by simp [transverseCharges,W.transverse]

lemma via_transverseCharges (f) :
    (p.splitVertex i).TotalZeroSpan (L.vertexCharge f) (L.vertexCharge (L.transverseCharges W f)) :=
  L.vertexCharge_retract W _ _ (fun d => (L.transverseCharges_offset W f d).symm)

lemma transverseCharges_parallel (f) :
    ∃ z, (∀ d, L.chargeLabels.Parallel (W.across d) (z d)) ∧
      (p.splitVertex i).GeneratedByOne (L.vertexCharge (L.transverseCharges W f))
        ((p.raiseVertex i).obj (p.actOnVacuum z)) 0 := by
  choose y a t using fun d => L.exists_parallel_generator (v := W.across d)
    (by simp [Primitive, W.transverse]) (f d).2
  refine ⟨fun d => (y d).val, a, ?_⟩
  rw [←p.vertexTensor_enter y]
  exact p.vertexTensor_byOne t

lemma transverseCharges_low (k : VertexCharge.cable i = false) (f g) :
    ∃ m : ℤ, ∀ d, (p.splitVertex i).HasDegree (L.vertexCharge (L.transverseCharges W f))
      (L.vertexCharge (L.transverseCharges W g)) d →
      d.1 ≤ m := by
  obtain ⟨_, a, t⟩ := L.transverseCharges_parallel W f
  obtain ⟨_, b, w⟩ := L.transverseCharges_parallel W g
  obtain ⟨m, bnd⟩ := W.low k _ _ a b
  refine ⟨m, fun d s => ?_⟩
  have s' := t.hasDegree w s
  rw [add_zero, sub_zero] at s'
  obtain ⟨x, z, n⟩ := ((p.vertexDiscriminants i).hasDegree_iff d).mp s'
  exact bnd d x z n

omit W in
private lemma slope (m d a b : ℤ)
    (h : ∀ n : ℤ, d + -4 * n * a - -4 * n * b ≤ m) :
    a = b := by
  have e := h 0
  simp at e
  rcases lt_trichotomy a b with f|f|f
  · nlinarith [h (m-d+1)]
  · exact f
  · nlinarith [h (-(m-d+1))]

lemma transverseCharges_cut (k : VertexCharge.cable i = false) {f g : IncidentLabels i} (c)
    (ne : (f c).2 ≠ (g c).2) :
    Subsingleton ((p.splitVertex i).h (L.vertexCharge (L.transverseCharges W f))
        (L.vertexCharge (L.transverseCharges W g))) := by
  apply GradedCategory.subsingleton_iff.mpr
  intro d s
  obtain ⟨m, bnd⟩ := L.transverseCharges_low W k f g
  apply ne
  apply slope m d.1
  intro n
  have t := bnd _ ((L.march W c n _).hasDegree (L.march W c n _)
    (GradedCategory.GradedFunctor.Reflects.hasDegree (L.pureCharge_detects c (n • firstSlope)) s))
  rw [L.transverseCharges_offset, L.transverseCharges_offset] at t
  exact t

lemma product_cut (k : VertexCharge.cable i = false) {f g : IncidentLabels i} (d)
    (ne : (f d).2 ≠ (g d).2) :
    (p.splitVertex i).Orthogonal (L.vertexCharge f) (L.vertexCharge g) :=
  (L.via_transverseCharges W f).orthogonal ((L.via_transverseCharges W g).orthogonal
    ⟨L.transverseCharges_cut W k d ne.symm, L.transverseCharges_cut W k d ne⟩).symm

end ChargeDecomposition

end SlotActions

end

end OAI.Geometry.ExoticSphere
