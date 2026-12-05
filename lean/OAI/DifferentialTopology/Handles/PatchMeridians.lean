module

public import OAI.DifferentialTopology.Handles.FreeLoops

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X]

variable {U : Set X} {G : Type} [Group G] {H : (timeParameter → X) → G}

variable {p q : timeParameter → X}

def TransportPotential (U : Set X) (H : (timeParameter → X) → G) (g : X → G) :=
   ∀ {p}, ContinuousInto p U → g (p 0) * H p = g (p 1)

lemma TrivialHolonomyOn.transport_eq (h : IsPathTransport U H) (d : TrivialHolonomyOn H U)
   (a : ContinuousInto p U) (b : ContinuousInto q U)
   (e : p 0 = q 0) (f : p 1 = q 1) :
 H p = H q := by
 let v := q ∘ unitInterval.symm
 have j : ContinuousInto v U := b.precomp unitInterval.continuous_symm
 have t := d (a.link j (by simp [v, f])) (by simp [v, e])
 rw [h.map_concat a j, h.map_reverse b, mul_inv_eq_one] at t
 · exact t
 simp [v, f]

lemma ContinuousInto.joinedIn (a : ContinuousInto p U) : JoinedIn U (p 0) (p 1) :=
  ⟨toPath a, a.mapsInto⟩

def chooseBasepoint (C : Set X) (e : C.Nonempty) := e.some

lemma origin :
    ∃ g : X → X, (∀ x ∈ U, JoinedIn U (g x) x) ∧
       (∀ x y, JoinedIn U x y → g x = g y) := by
 classical
 have j (x : X) (m : x ∈ U) : (pathComponentIn U x).Nonempty := ⟨x, JoinedIn.refl m⟩
 let g := fun x => if e : x ∈ U then chooseBasepoint _ (j x e) else x
 refine ⟨g,?_,?_⟩
 · intro x e
   rw [show g x = _ from dite_eq_left e]
   exact JoinedIn.symm (j x e).some_mem
 intro x y l
 simp only [g, dite_eq_left l.source_mem, dite_eq_left l.target_mem]
 congr! 1
 exact pathComponentIn_congr l.symm

lemma TrivialHolonomyOn.potential (h : IsPathTransport U H) (d : TrivialHolonomyOn H U) :
    ∃ g, TransportPotential U H g := by
 classical
 obtain ⟨j, w, f⟩ := origin (U := U)
 choose P r using w
 let g x := if i : x ∈ U then H (P x i) else 1
 refine ⟨g,?_⟩
 intro p a
 let k := P (p 0) (a.mapsInto _)
 let l := P (p 1) (a.mapsInto _)
 have u : ContinuousInto k U := ⟨k.continuous, r (p 0) _⟩
 simp only [g, dite_eq_left (a.mapsInto _)]
 exact (h.map_concat u a k.target).symm.trans (d.transport_eq h (u.link a k.target)
    ⟨l.continuous, r (p 1) _⟩ (by rw [concatPath_zero, k.source, l.source]; exact f _ _ a.joinedIn)
    (by rw [concatPath_one]; symm; exact l.target))

lemma TransportPotential.of_locally (h : IsPathTransport U H)
    {g : X → G} {V : Set X} (v : V ⊆ U)
    (d : ∀ x ∈ V, ∃ S ∈ 𝓝 x, TransportPotential S H g) : TransportPotential V H g := by
 intro p a
 have j := a.mono v
 let r t := H (p ∘ intervalSegment 0 t) * (g (p t))⁻¹
 have i : IsLocallyConstant r := by
   rw [IsLocallyConstant.iff_eventually_eq]
   intro x
   obtain ⟨s, m, w⟩ := d _ (a.mapsInto x)
   have n : ∀ᶠ t in 𝓝 x, ∀ z : timeParameter, p (intervalSegment x t z) ∈ s :=
      (isCompact_univ (X := timeParameter)).eventually_uniform_on_compact (q := fun t z => p (intervalSegment x t z) ∈ s) (fun z _ =>
       ((a.continuous.comp (by fun_prop : Continuous (fun v : timeParameter × timeParameter => intervalSegment x v.1 v.2))).continuousAt.eventually (by simpa using m))) |>.mono fun _ q z => q z trivial
   filter_upwards [n] with y u
   have l := w (p := p ∘ intervalSegment x y) ⟨a.continuous.comp (by fun_prop), u⟩
   rw [comp_apply, comp_apply, intervalSegment_l, intervalSegment_r] at l
   dsimp only [r]; rw [← h.pieces j 0 x y, ← l, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
 have e := i.apply_eq_of_preconnectedSpace 1 0
 simp only [r, comp_def, intervalSegment_unit, intervalSegment_self, h.const _ (j.mapsInto _), one_mul] at e
 exact mul_inv_eq_one.mp (by rw [mul_assoc, e, mul_inv_cancel])

lemma TransportPotential.potential_eq_mul {A B : Set X} {f g : X → G}
   (a : TransportPotential A H f) (b : TransportPotential B H g)
   {x y} (s : JoinedIn (A ∩ B) x y) :
   f y = (f x * (g x)⁻¹) * g y := by
 obtain ⟨u, t⟩ := s
 have m := a (p :=⇑u) ⟨u.continuous, fun z => (t z).1⟩
 have n := b (p :=⇑u) ⟨u.continuous, fun z => (t z).2⟩
 rw [u.source, u.target] at m n
 rw [←m,←n, mul_assoc, inv_mul_cancel_left]

lemma TransportPotential.trivialHolonomyOn {A : Set X} {g : X → G} (a : TransportPotential A H g) :
    TrivialHolonomyOn H A := by
 intro p b c
 exact mul_left_cancel ((a b).trans (by rw [←c, mul_one]))

theorem TrivialHolonomyOn.union {A B P Q : Set X}
   (h : IsPathTransport U H)
   (ta : A ⊆ U) (tb : B ⊆ U) (l : TrivialHolonomyOn H A) (m : TrivialHolonomyOn H B)
   (p : IsOpen P) (q : IsOpen Q) (k : P ⊆ A) (n : Q ⊆ B)
   (w : ∀ x ∈ P ∩ Q, ∀ y ∈ P ∩ Q, JoinedIn (A ∩ B) x y) :
 TrivialHolonomyOn H (P ∪ Q) := by
 classical
 obtain ⟨f, a⟩ := l.potential (h.restrict ta)
 obtain ⟨g, b⟩ := m.potential (h.restrict tb)
 obtain ⟨v, t⟩ : ∃ v, ∀ y ∈ P ∩ Q, f y = v * g y := by
    by_cases y : (P ∩ Q).Nonempty
    · exact ⟨_, fun _ e => a.potential_eq_mul b (w _ y.some_mem _ e)⟩
    exact ⟨1, fun _ e => (y ⟨_, e⟩).elim⟩
 let j x := if x ∈ P then f x else v * g x
 have u {x} (m : x ∈ P) : j x = f x := ite_eq_left m
 have r {x} (m : x ∈ Q) : j x = v*g x := by
    by_cases y : x ∈ P
    · exact (u y).trans (t _ ⟨y, m⟩)
    exact ite_eq_right y
 apply TransportPotential.trivialHolonomyOn
 refine TransportPotential.of_locally h (g := j)
   (union_subset (k.trans ta) (n.trans tb)) ?_
 rintro x (e|e)
 · refine ⟨P, p.mem_nhds e,?_⟩
   intro c d; rw [u (d.mapsInto _), u (d.mapsInto _), a (d.mono k)]
 refine ⟨Q, q.mem_nhds e,?_⟩
 intro c d
 rw [r (d.mapsInto _), r (d.mapsInto _), mul_assoc, b (d.mono n)]

end DifferentialTopology.Handles

end

end

end OAI
