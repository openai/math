module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridBasic

/-!
# Playing actors by cell edges

A `Score` specifies edges between cells, labelled by a ring; under five local checks
this assembles to an action of that ring.
-/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
noncomputable section

open scoped Ac

variable {C : Ac.{0}} [Abel C] {P : Type} [SemilatticeSup P] [Nonempty P]
  {g : Grid C P} {p q r : P}

namespace Actor

/-- The actor acts by this map from `p` to `q`. -/
@[expose] def Plays (a : g.Actor) (f : Mor (g.obj p) (g.obj q)) : Prop :=
  ∀ x, g.incl q (f x) = a (g.incl p x)

variable {a b : g.Actor} {f f' : Mor (g.obj p) (g.obj q)}

theorem Plays.sends (h : a.Plays f) : a.Sends p q :=
  sends_iff.mpr fun x => ⟨_, h x⟩

theorem Sends.plays (h : a.Sends p q) : a.Plays h.mor :=
  h.incl_mor

theorem Plays.unique (h : a.Plays f) (k : a.Plays f') : f = f' :=
  Mor.ext fun x => incl_injective _ _ ((h x).trans (k x).symm)

theorem Plays.mor (h : a.Plays f) : h.sends.mor = f :=
  h.sends.plays.unique h

theorem Plays.zero : (0 : g.Actor).Plays (0 : Mor (g.obj p) (g.obj q)) := by
  intro x
  simp

theorem Plays.inc (h : p ≤ q) : (1 : g.Actor).Plays (g.inc h) := by
  intro x
  simp

theorem Plays.add (h : a.Plays f) (k : b.Plays f') :
    (a+b).Plays (f + f') := by
  intro x
  simp [h _, k _]

theorem Plays.neg (h : a.Plays f) : (-a).Plays (-f) := by
  intro x
  simp [h _]

theorem Plays.mul {j : Mor (g.obj q) (g.obj r)} (h : a.Plays j) (k : b.Plays f) :
    (a*b).Plays (f ≫ₐ j) := by
  intro x
  simp [h _, k _]

theorem Plays.widen (h : a.Plays f) (k : q ≤ r) : a.Plays (f ≫ₐ g.inc k) := by
  simpa only [one_mul] using (Plays.inc k).mul h

theorem Plays.narrow (h : a.Plays f) (k : r ≤ p) : a.Plays (g.inc k ≫ₐ f) := by
  simpa only [mul_one] using h.mul (Plays.inc k)

theorem ext_plays (h : ∀ p, ∃ q, ∃ f : Mor (g.obj p) (g.obj q),
    a.Plays f ∧ b.Plays f) : a = b := by
  apply ext_incl
  intro p x
  obtain ⟨_,_,e,d⟩ := h p
  exact (e x).symm.trans (d x)

end Actor

variable {R : Type*}

/-- Enough edges to specify an action. -/
structure Score (R : Type*) [Semiring R] (g : Grid C P) where
  edge : R → {p q : P} → Mor (g.obj p) (g.obj q) → Prop
  total (a p) : ∃ q, ∃ f : Mor (g.obj p) (g.obj q), edge a f
  unique {a p q} {f f' : Mor (g.obj p) (g.obj q)} : edge a f → edge a f' → f = f'
  inc {p q : P} (h : p ≤ q) : edge 1 (g.inc h)
  add {a b p q} {f f' : Mor (g.obj p) (g.obj q)} :
    edge a f → edge b f' → edge (a+b) (f+f')
  mul {a b p q r} {f : Mor (g.obj p) (g.obj q)} {j : Mor (g.obj q) (g.obj r)} :
    edge a j → edge b f → edge (a*b) (f ≫ₐ j)

namespace Score

variable [Semiring R] (s : Score R g) {a : R} {f : Mor (g.obj p) (g.obj q)}

theorem widen (h : s.edge a f) (k : q ≤ r) : s.edge a (f ≫ₐ g.inc k) := by
  simpa only [one_mul] using s.mul (s.inc k) h

theorem narrow (h : s.edge a f) (k : r ≤ p) : s.edge a (g.inc k ≫ₐ f) := by
  simpa only [mul_one] using s.mul h (s.inc k)

private theorem exists_play (a : R) :
    ∃ x : g.Actor, ∀ {p q : P} {f : Mor (g.obj p) (g.obj q)}, s.edge a f → x.Plays f := by
  choose v e good using s.total a
  have h : g.Natural v e := fun k =>
    s.unique (s.narrow (s.widen (good _) _) k) (s.widen (good _) _)
  refine ⟨g.actor v e h, ?_⟩
  intro p q j w y
  rw [actor_incl]
  have u : j ≫ₐ g.inc (le_sup_left (b := v p)) = e p ≫ₐ g.inc le_sup_right :=
    s.unique (s.widen w _) (s.widen (good _) _)
  simpa using congrArg (fun t => g.incl _ (t y)) u

private theorem exists_hom :
    ∃ u : R →+* g.Actor, ∀ {a p q} {f : Mor (g.obj p) (g.obj q)}, s.edge a f → (u a).Plays f := by
  choose x h using s.exists_play
  have hadd (a b) : x (a+b) = x a + x b := by
    apply Actor.ext_plays
    intro p
    obtain ⟨q,i,d⟩ := s.total a p
    obtain ⟨r,j,e⟩ := s.total b p
    have d' := s.widen d (le_sup_left (b := r))
    have e' := s.widen e (le_sup_right (a := q))
    exact ⟨_, _, h _ (s.add d' e'), (h _ d').add (h _ e')⟩
  exact ⟨{
    toFun := x
    map_zero' := by simpa using hadd 0 0
    map_add' := hadd
    map_one' := Actor.ext_plays fun _ => ⟨_,_,h _ (s.inc le_rfl),.inc _⟩
    map_mul' a b := Actor.ext_plays fun p => by
      obtain ⟨q,i,d⟩ := s.total b p
      obtain ⟨r,j,e⟩ := s.total a q
      exact ⟨_, _, h _ (s.mul e d), (h _ e).mul (h _ d)⟩
  }, h _⟩

def play : R →+* g.Actor := s.exists_hom.choose

theorem plays (h : s.edge a f) : (s.play a).Plays f :=
  s.exists_hom.choose_spec h

end Score

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
