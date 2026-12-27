module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential

/-!
# Refinement of the contact operations

A contact operation has full refinement including centers.

We achieve this locally in the strong sense: on some cover, we have
refinements on that slice, and recursively so. The requests for an
entire tree of refinements can be enumerated; and after splitting the
multiplier *classes*, we lift to labels jointly using saturation.
Corrections in the quiet kernel permit splitting the given labels on
the nose.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
open _root_.CategoryTheory CategoryTheory BSD.P2 Probe

variable {R : Realization} [R.World] {D : R.Rect} {U V : R.sat.C} {A : Finset ℝ}

namespace Scene

variable {d : Desk} {X : R.Rect}

/-- Vertex in a tree of refinement requests. -/
structure Node (s : Scene R d A X) (U : R.sat.C) where
  c : Contact
  g : ℝ → Arc
  z : G R U
  fit : through (s.stage g c) z

namespace Node

variable {s : Scene R d A X} (r : Node s U)

abbrev Code (A : Finset ℝ) := Σ n : ℕ+, Fin (n.val ^ (A.card + 3))

variable (n : ℕ+)

def grid : Grid s r.c n := (s.partial_grid n.pos r.fit A le_rfl).choose

def w : (r.grid n).ι → G R U := (s.partial_grid n.pos r.fit A le_rfl).choose_spec.choose

omit [R.World] in
theorem grid_spec :
    ∑ i, r.w n i = r.z ∧ (∀ i, (r.grid n).center i ≤ r.g) ∧
      ∀ i, through ((r.grid n).cell i) (r.w n i) := by
  obtain ⟨p,q,k⟩ := (s.partial_grid n.pos r.fit A le_rfl).choose_spec.choose_spec
  exact ⟨p,q,fun i => (k i).1⟩

def next (j : (r.grid n).Paths) : Node s U :=
  ⟨(r.grid n).node j,(r.grid n).center j.1,r.w n j.1,(r.grid_spec n).2.2 _⟩

def child : Code A → Node s U :=
  fun ⟨n,i⟩ => r.next n ((Fintype.equivFinOfCardEq (r.grid n).card_paths).symm i)

omit [R.World] in
theorem exists_child (j : (r.grid n).Paths) :
    ∃ k, r.child k = r.next n j :=
  ⟨⟨n,Fintype.equivFinOfCardEq (r.grid n).card_paths j⟩,
    congrArg (r.next n) (Equiv.symm_apply_apply _ _)⟩

def path (l : List (Code A)) : Node s U :=
  l.foldr (fun i q => q.child i) r

end Node
end Scene

variable {ι : Type*} [Fintype ι]

open Classical in
def correct (x : L R U) (y : ι → L R U) (i₀ : ι) (i : ι) :=
  y i + (if i = i₀ then x - ∑ j, y j else 0)

omit [R.World] in
theorem sum_correct (x : L R U) (y : ι → L R U) (i₀ : ι) :
    ∑ i, correct x y i₀ i = x := by
  classical
  simp [correct,Finset.sum_add_distrib]

omit [R.World] in
theorem cls_correct {x : L R U} {y : ι → L R U} {z : ι → G R U}
    (hx : ∑ i, z i = cls x) (hy : ∀ i, cls (y i) = z i) (i₀ i : ι) :
    cls (correct x y i₀ i) = z i := by
  rw [correct,map_add,hy]
  split <;> simp [map_sum,hy,hx]

omit [R.World] in
theorem exists_correct [Nonempty ι] {x : L R U} {z : ι → G R U}
    (hx : ∑ i, z i = cls x) (hy : ∀ i, ∃ y, cls y = z i) :
    ∃ y : ι → L R U, ∑ i, y i = x ∧ ∀ i, cls (y i) = z i := by
  choose y hy using hy
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨_,sum_correct x y i,cls_correct hx hy i⟩

namespace Scene
namespace Node

variable {d : Desk} {X : R.Rect} {s : Scene R d A X}

theorem step (r : Node s U) (a : V ⟶ U)
    {p : Band → Op R A V X X → Prop}
    (lift : ∀ j, ∃ y, cls y = (G R).res a (r.child j).z)
    (hp : ∀ j y, cls y = (G R).res a (r.child j).z →
      p ((r.child j).c.band (r.child j).g) (s.H (r.child j).c y))
    {x} (hx : cls x = (G R).res a r.z) :
    Step p (r.c.band r.g) (s.H r.c x) := by
  refine ⟨s.carries_H (by rw [hx]; exact r.fit.res a), fun δ hδ => ?_⟩
  obtain ⟨n,hn⟩ : ∃ n : ℕ+, r.c.Quota n δ :=
    (r.c.quota_exists hδ).elim fun n hn => ⟨⟨n,hn.1⟩,hn⟩
  let T := r.grid n
  have := T.nonempty n.pos
  have hsum : ∑ i, (G R).res a (r.w n i) = cls x := by
    rw [← PreAb.res_sum,(r.grid_spec n).1,hx]
  obtain ⟨y,e,hy⟩ := exists_correct hsum (fun i => by
    obtain ⟨j,h⟩ := r.exists_child n (i,0,0)
    have := lift j
    rw [h] at this
    exact this)
  have fit : T.Fits y := fun i => by
    rw [hy]; exact ((r.grid_spec n).2.2 i).res a
  refine ⟨T.Paths,inferInstance,T.band,T.act y, by rw [← e]; exact T.sum n.pos fit, fun j => ?_⟩
  obtain ⟨k,h⟩ := r.exists_child n j
  have := hp k
  rw [h] at this
  exact ⟨this _ (hy j.1), ⟨Contact.slope_mono (r.c.mesh_le ..),(r.grid_spec n).2.1 j.1⟩,
    T.thin hn j⟩

theorem loc_good (r : Node s U) :
    Loc fun a => ∀ x, cls x = (G R).res a r.z → Good (r.c.band r.g) (s.H r.c x) := by
  refine (Loc.all fun l => loc_cls (r.path l).z).mono fun a lift x hx => ?_
  refine ⟨fun B f => ∃ l y, cls y = (G R).res a (r.path l).z ∧
      B = (r.path l).c.band (r.path l).g ∧ f = s.H (r.path l).c y,
    ?_, [], x, hx,rfl,rfl⟩
  rintro _ _ ⟨l,y,hy,rfl,rfl⟩
  exact (r.path l).step a (fun j => lift (j::l))
    (fun j z hz => ⟨j::l,z,hz,rfl,rfl⟩) hy

end Node

theorem loc_good {d X} (s : Scene R d A X) {c g} {x : L R U}
    (hx : through (s.stage g c) (cls x)) :
    Loc fun a => Good (c.band g) (s.H c (pull a x)) :=
  (Node.loc_good (s:=s) ⟨c,g,_,hx⟩).mono fun _ h => h _ (res_cls ..).symm

end Scene
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
