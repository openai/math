module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.PunctureMotion
public import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Separation.Lemmas

/-!
# Moving punctures in a family of lines with a section
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CocycleAction

open OAI.NumberTheory.Transcendence Set Filter Topology
open OAI.NumberTheory.Transcendence.PeriodRelations.Equisingularity unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Moving punctures with a section avoiding them. -/
structure SquareLift (p : C(Y,X)) (A : Type) where
  z : C(Y,ℂ)
  emp : IsEmbedding (fun y => (p y,z y))
  bad : X → Set ℂ
  avoid (y) : z y ∉ bad (p y)
  make (x w) : w ∉ bad x → ∃ y, p y = x ∧ z y = w
  seat : C(X,ℂ)
  safe (x) : seat x ∉ bad x
  label (f : C(Box,X)) : ∃ g : C(Box,A → ℂ),
    ∀ u, Function.Injective (g u) ∧ range (g u) = bad (f u)

variable {p : C(Y,X)} {A : Type}

namespace SquareLift

variable (D : SquareLift p A)

lemma ext {v w} (e : p v = p w) (q : D.z v = D.z w) : v = w :=
  D.emp.injective (Prod.ext e q)

lemma create {B : Type*} [TopologicalSpace B] (f : C(B,X)) (z : C(B,ℂ))
    (h : ∀ b, z b ∉ D.bad (f b)) :
    ∃ g : C(B,Y), (∀ b, p (g b) = f b) ∧ ∀ b, D.z (g b) = z b := by
  choose g e r using fun b => D.make _ _ (h b)
  have c : Continuous g := by
    rw [D.emp.continuous_iff]
    change Continuous (fun b => (p (g b),D.z (g b)))
    simp_rw [e,r]
    exact f.continuous.prodMk z.continuous
  exact ⟨⟨g,c⟩,e,r⟩

def sit : C(X,Y) := (D.create (.id X) D.seat D.safe).choose

lemma psit (x) : p (D.sit x) = x := (D.create (.id X) D.seat D.safe).choose_spec.1 x

lemma zsit (x) : D.z (D.sit x) = D.seat x := (D.create (.id X) D.seat D.safe).choose_spec.2 x

lemma count (x) : Nonempty (A ≃ D.bad x) := by
  obtain ⟨g,h⟩ := D.label (.const _ x)
  obtain ⟨i,e⟩ := h (0,0)
  change _ = D.bad x at e
  rw [← e]
  exact ⟨Equiv.ofInjective _ i⟩

variable [Finite A]

lemma finite (x) : (D.bad x).Finite := by
  rw [← Set.finite_coe_iff]
  exact Finite.of_equiv _ (D.count x).some

lemma shift (f : C(Box,X)) :
    ∃ M : Motion Box ℂ,
      (∀ s t w, M.e (s,t) w ∈ D.bad (f (s,t)) ↔ w ∈ D.bad (f (0,t))) ∧
      (∀ s t, M.e (s,t) (D.seat (f (0,t))) = D.seat (f (s,t))) ∧
      (∀ t w, M.e (0,t) w = w) ∧
      (∀ t, (∀ s, f (s,t) = f (0,t)) → ∀ s w, M.e (s,t) w = w) := by
  let := Fintype.ofFinite A
  obtain ⟨g,h⟩ := D.label f
  let q (u : Box) : Option A → ℂ := fun i => i.elim (D.seat (f u)) (g u)
  have cq : Continuous q := continuous_pi (by
    rintro (_|a)
    · exact D.seat.continuous.comp f.continuous
    · exact (continuous_apply a).comp g.continuous)
  have sep (u) (a) : g u a ≠ D.seat (f u) := by
    intro e
    exact D.safe _ ((h u).2 ▸ show _ ∈ range (g u) from ⟨a,e⟩)
  obtain ⟨M,m,i,k⟩ := move q cq (by
    rintro u (_|a) (_|b) e
    · rfl
    · exact (sep _ _ e.symm).elim
    · exact (sep _ _ e).elim
    · exact congrArg some ((h u).1 e))
  refine ⟨M, fun s t w => ?_, fun s t => m s t none, i, fun t e => k t (fun s => ?_)⟩
  · rw [← (h _).2,← (h _).2]
    constructor
    · rintro ⟨a,r⟩
      exact ⟨a,(M.e _).injective ((m s t (some a)).trans r)⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a,(m s t (some a)).symm⟩
  · funext a
    cases a with
    | none => exact congrArg D.seat (e s)
    | some a =>
      let v s := g (s,t) a
      have cv : Continuous v :=
        ((continuous_apply a).comp g.continuous).comp (continuous_id'.prodMk continuous_const)
      have fin := (D.finite (f (0,t))).subset (show range v ⊆ _ from by
        rintro _ ⟨r,rfl⟩
        rw [← e r, ← (h _).2]
        exact ⟨a,rfl⟩)
      exact fin.countable.isTotallyDisconnected (range v) Subset.rfl
        (isPreconnected_range cv) (mem_range_self s) (mem_range_self 0)
include D in
theorem correct {v w} (q : Path v w) (r : Path (p v) (p w))
    (e : (q.map p.continuous).Homotopic r) :
    ∃ q', q.Homotopic q' ∧ ∀ t, p (q' t) = r t := by
  obtain ⟨H⟩ := e
  let f : C(Box,X) := H.toContinuousMap
  have init (t) : f (0,t) = p (q t) := H.map_zero_left t
  obtain ⟨M,m,_,z,k⟩ := D.shift f
  let h : C(Box,ℂ) := ⟨fun u => M.e u (D.z (q u.2)),
    M.cont continuous_id (D.z.continuous.comp (q.continuous.comp continuous_snd))⟩
  obtain ⟨g,l,n⟩ := D.create f h (by
    rintro ⟨s,t⟩
    exact mt (m s t _).mp (by rw [init]; exact D.avoid (q t)))
  have off (t) (ht : ∀ s, f (s,t) = p (q t)) (s) : g (s,t) = q t :=
    D.ext ((l _).trans (ht s)) ((n _).trans (k t (fun a => (ht a).trans (ht 0).symm) s _))
  have left := off 0 (fun s => by rw [q.source]; exact H.source s)
  have right := off 1 (fun s => by rw [q.target]; exact H.target s)
  let q' : Path v w := {
    toFun := fun t => g (1,t)
    continuous_toFun := g.continuous.comp (continuous_const.prodMk continuous_id)
    source' := (left 1).trans q.source
    target' := (right 1).trans q.target }
  exact ⟨q', ⟨{
    toContinuousMap := g
    map_zero_left := fun t => D.ext ((l _).trans (init t)) ((n _).trans (z t _))
    map_one_left := fun _ => rfl
    prop' := by rintro s _ (rfl|rfl); exact left s; exact right s
  }⟩, fun t => (l _).trans (H.map_one_left t)⟩

theorem confine {x v} (ev : v = D.sit x) (q : Path v v)
    (ver : ∀ t, p (q t) = x) (nul : q.Homotopic (.refl _)) :
    ∃ H : q.Homotopy (.refl _), ∀ u, p (H u) = x := by
  subst v
  obtain ⟨H⟩ := nul
  let f : C(Box,X) := p.comp H.toContinuousMap
  have init (t) : f (0,t) = x := (congrArg p (H.map_zero_left t)).trans (ver t)
  obtain ⟨M,m,r,z,-⟩ := D.shift f
  let h : C(Box,ℂ) := ⟨fun u => (M.e u).symm (D.z (H u)),
    M.cont_symm continuous_id (D.z.continuous.comp H.toContinuousMap.continuous)⟩
  have eq (u) : M.e u (h u) = D.z (H u) := (M.e u).apply_symm_apply _
  obtain ⟨g,l,n⟩ := D.create (.const _ x) h (by
    rintro ⟨s,t⟩
    change _ ∉ D.bad x
    rw [← init t, ← m s t, eq]
    exact D.avoid _)
  change ∀ u, p (g u) = x at l
  have seat (s t) (e : H (s,t) = D.sit x) : g (s,t) = D.sit x := by
    have fn : f (s,t) = x := (congrArg p e).trans (D.psit x)
    refine D.ext ((l _).trans (D.psit x).symm) ((M.e (s,t)).injective ?_)
    have a := r s t
    rw [init,fn] at a
    rw [n,eq,e,zsit,a]
  exact ⟨{
    toContinuousMap := g
    map_zero_left := fun t => D.ext ((l _).trans (ver t).symm) ((n _).trans
      ((z t _).symm.trans ((eq _).trans (congrArg D.z (H.map_zero_left t)))))
    map_one_left := fun t => seat _ _ (H.map_one_left t)
    prop' := by
      rintro s _ (rfl|rfl)
      · exact (seat _ _ (H.source s)).trans q.source.symm
      · exact (seat _ _ (H.target s)).trans q.target.symm
  }, l⟩
