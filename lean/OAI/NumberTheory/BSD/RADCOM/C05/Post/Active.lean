module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldBasic
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldGood
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Basic

/-!
# Active edges in worlds

For convenience in padded diagrams, we package edge validity in a
grid domain together with the assertion that the axes are in scope.

Also, a constructor for the action compatibility with edges.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.World

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} (W : World T C)

/-- Active edge. -/
structure Active (r : Scope) (t : Finset ℕ) (e : Grid.Edge T) : Prop where
  axes : r.axes t
  edge : (W.domain r t).Active e

abbrev Edge := W.Active W.all

abbrev TestEdge (s : Finset ℕ) := W.Active (W.over s)

variable {W} {r : Scope} {s t u : Finset ℕ} {e : Grid.Edge T}
  {F G : Face} {A B : HMat ℕ}

theorem On.wall (h : W.On r t F A) {p : Wall ℤ} (hp : W.Step t p) :
    W.Active r t (.wall F p A) :=
  ⟨h.axes, .wall h.face h.valid hp⟩

theorem On.mark (h : W.On r t F A) (hB : W.k.Allows t B) {z} (hz : z ∈ T.H B) :
    W.Active r t (.mark F B A z) :=
  ⟨h.axes, .mark h.face h.valid hB hz⟩

theorem On.res (h : W.On r t F A) (hG : W.IsFace (r.tail t) G)
    (hr : G.Refines F) :
    W.Active r t (.res F G A) :=
  ⟨h.axes, .res h.face hG hr h.valid⟩


namespace Action

variable [C.Tensor]

/-- Compatibility with edges of the right grid. -/
def Left (W : World T C) (r : Scope) (P : PadGrid T C) : Prop :=
  ∀ ⦃t u F A e⦄, W.On r t F A → W.Edge u e → Disjoint t u →
    P.mul t u F e.tgtF A e.tgtA ⊚ ((P.grid t).X F A).id * (W.grid u).arrow e =
    (P.grid (t ∪ u)).arrow (e.freeze F A) ⊚ P.mul t u F e.srcF A e.srcA

/-- Compatibility with edges of the left grid. -/
def Right (W : World T C) (r : Scope) (P : PadGrid T C) : Prop :=
  ∀ ⦃t u G B e⦄, W.Active r t e → W.At u G B → Disjoint t u →
    P.mul t u e.tgtF G e.tgtA B ⊚ (P.grid t).arrow e * (W.X u G B).id =
    (P.grid (t ∪ u)).arrow (e.freeze G B) ⊚ P.mul t u e.srcF G e.srcA B

variable {P : PadGrid T C}


theorem comm_left (h : W.Action r P) : Left W r P := by
  intro _ _ _ _ _ hf he hd
  simpa only [Grid.tensorLeft_arrow, Grid.freeze_arrow] using
    (h.left hf he.axes hd).comm he.edge

theorem comm_right (h : W.Action r P) : Right W r P := by
  intro _ _ _ _ _ he hg hd
  simpa only [Grid.tensorRight_arrow, Grid.freeze_arrow] using
    (h.right he.axes hg hd).comm he.edge

variable
  (on : ∀ ⦃t u F G A B⦄, W.On r t F A → W.At u G B → Disjoint t u →
    P.mul t u F G A B :ₒ (P.grid t).X F A * W.X u G B ⟶
      (P.grid (t ∪ u)).X (F ∪ G) (A + B))
  (iso : ∀ ⦃t u F G A B⦄, W.On r t F A → W.At u G B → Disjoint t u →
    (P.mul t u F G A B).Iso)
include on iso

theorem mkLeft (h : Left W r P)
    (hf : W.On r t F A) (hu : W.Has u) (hd : Disjoint t u) :
    ((W.grid u).tensorLeft ((P.grid t).X F A)).Iso (W.dom u)
      ((P.grid (t ∪ u)).freeze F A) (fun G B => P.mul t u F G A B) where
  on f b := on hf ⟨hu,f,b⟩ hd
  iso f b := iso hf ⟨hu,f,b⟩ hd
  comm he := by
    rw [Grid.tensorLeft_arrow, Grid.freeze_arrow]
    exact h hf ⟨hu,he⟩ hd

theorem mkRight (h : Right W r P)
    (ht : r.axes t) (hg : W.At u G B) (hd : Disjoint t u) :
    ((P.grid t).tensorRight (W.X u G B)).Iso (W.domain r t)
      ((P.grid (t ∪ u)).freeze G B) (fun F A => P.mul t u F G A B) where
  on f a := by
    rw [Grid.freeze_X, Finset.union_comm G, add_comm]
    exact on ⟨ht,f,a⟩ hg hd
  iso f a := iso ⟨ht,f,a⟩ hg hd
  comm he := by
    rw [Grid.tensorRight_arrow, Grid.freeze_arrow]
    exact h ⟨ht,he⟩ hg hd

end Action

theorem Active.src (h : W.Active r t e) :
    W.On r t e.srcF e.srcA :=
  ⟨h.axes, h.edge.srcF, h.edge.srcA⟩

theorem Active.tgt (h : W.Active r t e) :
    W.On r t e.tgtF e.tgtA :=
  ⟨h.axes, h.edge.tgtF, h.edge.tgtA (W.closed ..)⟩

theorem Active.above (h : W.TestEdge s t e) : W.Above s t := h.axes

theorem arrow_on [C.Tensor] [C.Linear KB] [C.Length] (W : World T C) [W.Good]
    (h : W.Edge t e) :
    (W.grid t).arrow e :ₒ W.X t e.srcF e.srcA ⟶ W.X t e.tgtF e.tgtA :=
  (W.regular h.axes).typed h.edge

/-- A closure rule for evaluations under unions gives a freeze of domains. -/
theorem freeze_of_on {r' : Scope} (ht : r.axes t) (htu : t ⊆ u)
    (h : ∀ ⦃G B⦄, W.On r t G B → W.On r' u (F ∪ G) (A + B)) :
    (W.domain r t).Freeze F A (W.domain r' u) where
  node g := (h ⟨ht, g, Kinds.Valid.zero⟩).face
  valid b := (h (.empty ht b)).valid
  step hp := hp.kmono htu
  allows ha := Kinds.Allows.mono ha htu

theorem Active.freeze_of_on {r' : Scope} (he : W.Active r t e) (htu : t ⊆ u)
    (h : ∀ ⦃G B⦄, W.On r t G B → W.On r' u (F ∪ G) (A + B)) :
    W.Active r' u (e.freeze F A) :=
  ⟨(h he.src).axes, he.edge.freeze (World.freeze_of_on he.axes htu h)⟩

theorem On.freeze (h : W.Test s t F A) (hu : W.Above t u) :
    (W.fresh t u).Freeze F A (W.fresh s u) :=
  freeze_of_on hu le_rfl fun _ _ => h.trans

theorem Active.trans (h : W.TestEdge t u e) (g : W.Test s t F A) :
    W.TestEdge s u (e.freeze F A) :=
  h.freeze_of_on le_rfl (fun _ _ => g.trans)


theorem Active.plug (h : W.TestEdge s t e) (g : W.At s F A) :
    W.Edge t (e.freeze F A) :=
  h.freeze_of_on le_rfl (fun _ _ => g.plug)

theorem Active.weaken (h : W.TestEdge t u e) (hs : s ⊆ t) :
    W.TestEdge s u e := by
  simpa using h.trans (.zero (show W.Above s t from ⟨h.above.base, hs⟩))

theorem Active.ambient (h : W.TestEdge s t e) : W.Edge t e := by
  simpa using h.plug (.zero h.above.base)

theorem Active.union_left (he : W.Edge u e) (h : W.At t F A)
    (hd : Disjoint t u) :
    W.Edge (t ∪ u) (e.freeze F A) :=
  he.freeze_of_on Finset.subset_union_right fun _ _ g => h.union g hd

theorem Active.union_right (he : W.Edge t e) (g : W.At u G B)
    (hd : Disjoint t u) :
    W.Edge (t ∪ u) (e.freeze G B) := by
  rw [Finset.union_comm]
  exact he.union_left g hd.symm

theorem Active.split_left (he : W.Edge u e) (h : W.Test s t F A)
    (hd : Disjoint t u) :
    W.TestEdge s (t ∪ u) (e.freeze F A) :=
  he.freeze_of_on Finset.subset_union_right fun _ _ g => h.split g hd

theorem Active.split_right (he : W.TestEdge s t e) (g : W.At u G B)
    (hd : Disjoint t u) :
    W.TestEdge s (t ∪ u) (e.freeze G B) :=
  he.freeze_of_on Finset.subset_union_left fun _ _ h => by
    rw [Finset.union_comm G, add_comm]; exact h.split g hd

end OAI.NumberTheory.BSD.RADCOM.C05.World
