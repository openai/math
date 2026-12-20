module

public import OAI.NumberTheory.BSD.C07.Local.Sheet.Through

/-!
# Assembling validity by slices
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

variable {E : Geo} {g : Grid E}

namespace Grid

variable {g' : Grid E}

/-- A slice resets some coordinates (all live values allowed there). -/
structure Slice (g' g : Grid E) : Prop extends Sub g' g where
  here {i : Axis} (hi : i ∈ g'.J) : g'.o i = g.o i

theorem Face.slice (h : g'.Face g) : g'.Slice g :=
  ⟨h.sub, fun _ => congrFun h.eq _⟩

theorem exists_face {s : Scope} (sub : s ⊆ g.J) :
    ∃ g' : Grid E, g'.Face g ∧ g'.J = s :=
  ⟨⟨g.o, s, fun _ hi => g.div (sub hi)⟩, ⟨sub,rfl⟩, rfl⟩

theorem exists_slice {s : Scope} (sub : s ⊆ g.J) {a : Addr} (ha : g.Live a) :
    ∃ g' : Grid E, g'.Slice g ∧ g'.J = s ∧ g'.Live a := by
  let d i := if i ∈ s then g.o i else a i
  refine ⟨⟨d, s, fun _ hi => g.div (sub hi)⟩,
    ⟨⟨sub, ⟨?_,?_⟩⟩, fun hi => ite_eq_left hi⟩,
    rfl, ⟨?_, fun hi => (ite_eq_right hi).symm⟩⟩
  · exact fun i => by
      change _ ≤ d i
      unfold d
      split
      · exact le_rfl
      · exact ha.le i
  · intro i hi
    change d i = _
    unfold d
    split
    · rfl
    · exact ha.off hi
  · exact fun i => by
      change d i ≤ _
      unfold d
      split
      · exact ha.le i
      · exact le_rfl

theorem Step.slice {i : Axis} {a b : Addr} (h : g.Step i a b)
    (sl : g'.Slice g) (ha : g'.Live a) (hi : i ∈ g'.J) :
    g'.Step i a b := by
  refine ⟨hi, ha, ⟨fun j => ?_,?_⟩, h.axis⟩
  · by_cases hj : j = i
    · rw [hj, sl.here hi]
      exact h.tgt.le i
    · rw [← h.axis j hj]
      exact ha.le j
  · intro j hj
    rw [← h.axis j (by rintro rfl; contradiction)]
    exact ha.off hj

/-- Predicate holds on slices of given scope, including existence of that scope. -/
structure On (g : Grid E) (s : Scope) (P : Grid E → Prop) : Prop where
  subset : s ⊆ g.J
  proof {g' : Grid E} (sl : g'.Slice g) (scope : g'.J = s) : P g'

theorem On.imp {s} {P Q : Grid E → Prop} (h : g.On s P)
    (f : ∀ g', P g' → Q g') : g.On s Q :=
  ⟨h.subset, fun sl e => f _ (h.proof sl e)⟩

end Grid

namespace Sheet

open ShaFiniteness Stage

variable {C : Stage} {X : Sheet C} {k : C.Scalars Kalg}

abbrev Slices (X : Sheet C) (g : Grid E) (k : C.Scalars Kalg) (s) :=
  g.On s fun t => X.Valid t k

theorem Valid.of_cover₁ (comm : X.Commutes g)
    (cover : ∀ i ∈ g.J, ∃ s, X.Slices g k s ∧ i ∈ s) :
    X.Valid g k where
  toCommutes := comm
  line {i _ _ _} ab bc := by
    obtain ⟨s,h,hi⟩ := cover i ab.mem
    obtain ⟨g',sl,rfl,ha⟩ := Grid.exists_slice h.subset ab.src
    have a := ab.slice sl ha hi
    exact (h.proof sl rfl).line a (bc.slice sl a.tgt hi)

theorem Valid.of_cover₂
    (cover : ∀ i ∈ g.J, ∀ j ∈ g.J, ∃ s, X.Slices g k s ∧ i ∈ s ∧ j ∈ s) :
    X.Valid g k := by
  refine Valid.of_cover₁ ?_ ?_
  · constructor
    intro i j a b c d hne ab ac bd cd
    obtain ⟨s,h,hi,hj⟩ := cover i ab.mem j ac.mem
    obtain ⟨g',sl,rfl,ha⟩ := Grid.exists_slice h.subset ab.src
    have b' := ab.slice sl ha hi
    have c' := ac.slice sl ha hj
    exact (h.proof sl rfl).sq hne b' c' (bd.slice sl b'.tgt hj) (cd.slice sl c'.tgt hi)
  · intro i hi
    obtain ⟨s,h,h₁,_⟩ := cover i hi i hi
    exact ⟨s,h,h₁⟩

structure GoodCut (X : Sheet C) (g : Grid E) (k : C.Scalars Kalg) (U : X.Part) : Prop where
  stable : X.Stable g U
  child : (X.cut U).Valid g k

variable {U : X.Part}

theorem GoodCut.mono (h : X.GoodCut g k U) {g' : Grid E} (sub : Grid.Sub g' g) :
    X.GoodCut g' k U :=
  ⟨h.stable.mono sub,h.child.mono sub⟩

theorem GoodCut.of_cover (hv : X.Valid g k)
    (cover : ∀ i ∈ g.J, ∃ s, g.On s (fun t => X.GoodCut t k U) ∧ i ∈ s) :
    X.GoodCut g k U := by
  have st : X.Stable g U := by
    constructor
    intro i a b u m
    obtain ⟨s,h,hi⟩ := cover i m.mem
    obtain ⟨g',sl,rfl,ha⟩ := Grid.exists_slice h.subset m.src
    exact (h.proof sl rfl).stable.step ⟨m.toStep.slice sl ha hi,m.mark⟩
  refine ⟨st, Valid.of_cover₁ (hv.toCommutes.reflect st.incl st.mono_incl) ?_⟩
  intro i hi
  obtain ⟨s,h,h₁⟩ := cover i hi
  exact ⟨s,h.imp (fun _ => GoodCut.child),h₁⟩

variable {y x z : Axis}

theorem Valid.triple (e : g.J = {y,x,z})
    (lo : X.Slices g k {y,x}) (hi : X.Slices g k {y,z}) (side : X.Slices g k {x,z}) :
    X.Valid g k := by
  apply Valid.of_cover₂
  rw [e]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro i (rfl|rfl|rfl) j (rfl|rfl|rfl)
  · exact ⟨_,lo,by simp⟩
  · exact ⟨_,lo,by simp⟩
  · exact ⟨_,hi,by simp⟩
  · exact ⟨_,lo,by simp⟩
  · exact ⟨_,lo,by simp⟩
  · exact ⟨_,side,by simp⟩
  · exact ⟨_,hi,by simp⟩
  · exact ⟨_,side,by simp⟩
  · exact ⟨_,hi,by simp⟩

theorem GoodCut.triple (e : g.J = {y,x,z}) (hv : X.Valid g k)
    (lo : g.On {y,x} (fun t => X.GoodCut t k U)) (hi : g.On {y,z} (fun t => X.GoodCut t k U)) :
    X.GoodCut g k U := by
  apply GoodCut.of_cover hv
  rw [e]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro i (rfl|rfl|rfl)
  · exact ⟨_,lo,by simp⟩
  · exact ⟨_,lo,by simp⟩
  · exact ⟨_,hi,by simp⟩

end Sheet
end OAI.NumberTheory.BSD.C07.Local
