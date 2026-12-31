module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridReindex
public import Mathlib.Algebra.Ring.Subring.Basic
import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Conjugate

/-!
# Spread conjugate actions to full grids

An action on a restriction (e.g. at pins) extends to commute with a transitive family
of translations, provided that on the restriction there is commutation with
operators whose shifts are controlled by shifts of the restriction.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join

open Script Grid
open scoped Ac

variable {C : Ac.{0}} [Abel C]
  {P Q : Type} [SemilatticeSup P] [AddCommGroup P] [SemilatticeSup Q] [AddCommGroup Q]
  (g : Grid C Q)
  (j : P → Q)
  (m : Monotone j)
  {R S : Type} [Ring R] [Ring S]
  (w : R →+* g.Actor)
  (b : S →+* (g.reindex j m).Actor)

/-- Data for conjugating `b` by the action `w`. `moves` records certified shifts. -/
structure Spread where
  jadd : ∀ x y, j (x + y) = j x + j y
  moves : R → Q → Prop
  total : ∀ r, ∃ q, moves r q
  mul {r s x y} : moves r x → moves s y → moves (r*s) (x+y)
  mono {r x y} : moves r x → x ≤ y → moves r y
  shifts {r x} : moves r x → (w r).Shifts x
  translate (q : Q) : ∃ (u : Rˣ) (p : P), moves u (j p-q) ∧ moves ↑(u⁻¹) (q-j p)
  commute {r p} : moves r (j p) → ∀ h s, Commute (g.onActor j m ⟨w r, h⟩) (b s)

namespace Spread

variable {g j m w b} (s : Spread g j m w b)

private theorem undo (w : R →+* g.Actor) (u : Rˣ) (x) :
    (w ↑(u⁻¹)) ((w u) x) = x := by
  rw [← Actor.mul_apply, ← map_mul, Units.inv_mul, map_one, Actor.one_apply]

include s

private theorem respects {r p} (e : s.moves r (j p)) :
    Conjugate.Respects (g.reindexSpace j m) (g.action.comp w)
      ((g.reindex j m).action.comp b) r := by
  have h : w r ∈ g.onActors j m :=
    fun a => ⟨a+p, s.jadd a p |>.symm ▸ s.shifts e (j a)⟩
  let c : g.onActors j m := ⟨w r,h⟩
  intro x
  refine ⟨_, (g.reindexSpace_onActor j m c x).symm, fun t => ?_⟩
  change c.val (g.reindexSpace j m (b t x)) =
    g.reindexSpace j m (b t (g.onActor j m c x))
  rw [← g.reindexSpace_onActor, ← Actor.mul_apply, ← Actor.mul_apply]
  rw [show _ = _ from (s.commute e h t).eq]

private theorem clear [IsOrderedAddMonoid Q] :
    Conjugate.CanClear (g.reindexSpace j m) (g.action.comp w)
      ((g.reindex j m).action.comp b) := by
  intro r
  obtain ⟨q,e⟩ := s.total r
  obtain ⟨u,p,v,_⟩ := s.translate (q ⊔ 0)
  refine ⟨u, ?_, s.respects (s.mono v (sub_le_self _ le_sup_right)),
    s.respects (p:=p) (s.mono (s.mul v (s.mono e (le_sup_left (b:=0)))) ?_)⟩
  · exact Function.LeftInverse.injective (undo w u)
  · exact (sub_add_cancel _ _).le

private theorem reaches :
    Conjugate.Reaches (g.reindexSpace j m) (g.action.comp w) := by
  intro x y
  obtain ⟨q,h⟩ := g.exists_wire (fun i : Bool => if i then x else y)
  obtain ⟨u,p,e,_⟩ := s.translate q
  have step {z} (hz : z ∈ g.wire q) : w u z ∈ g.wire (j p) := by
    have a := s.shifts e q hz
    rwa [add_comm q, sub_add_cancel] at a
  obtain ⟨X,ex⟩ := g.mem_wire.mp (step (h true))
  obtain ⟨Y,ey⟩ := g.mem_wire.mp (step (h false))
  exact ⟨u, _, _, ex.symm.trans (g.reindexSpace_incl j m p X).symm,
                  ey.symm.trans (g.reindexSpace_incl j m p Y).symm⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Extend shifts and action. -/
theorem extend [IsOrderedAddMonoid Q] (total : ∀ a, ∃ p, (b a).Shifts p) :
    ∃ f : S →+* g.Actor,
      (∀ a p, (b a).Shifts p → (f a).Shifts (j p)) ∧
      (∀ a r, Commute (f a) (w r)) := by
  obtain ⟨z,comm,act⟩ :=
    Conjugate.extend _ _ _ (g.reindexSpace_injective j m) s.clear s.reaches
  have edge (a p) (h : (b a).Shifts p) (q : Q) :
      ∃ i : Mor (g.obj q) (g.obj (q + j p)),
        ∀ x, g.incl (q + j p) (i x) = z a (g.incl q x) := by
    obtain ⟨u,d,t,t'⟩ := s.translate q
    have tx : (w u).Sends q (j d) := by
      simpa only [add_comm q, sub_add_cancel] using s.shifts t q
    have rx : (w ↑(u⁻¹)).Sends (j (d+p)) (q + j p) := by
      have e : j (d+p) + (q-j d) = q + j p := by
        rw [s.jadd, add_right_comm, add_comm (j d), sub_add_cancel]
      exact e ▸ s.shifts t' _
    let mid : Mor (g.obj (j d)) (g.obj (j (d+p))) := (h d).mor
    refine ⟨tx.mor ≫ₐ mid ≫ₐ rx.mor, fun x => ?_⟩
    have a1 : w u (g.incl q x) =
        g.reindexSpace j m ((g.reindex j m).incl d (tx.mor x)) := by
      rw [reindexSpace_incl, tx.incl_mor]
    have a2 : w u (z a (g.incl q x)) =
        g.reindexSpace j m (b a ((g.reindex j m).incl d (tx.mor x))) :=
      act _ _ _ _ a1
    rw [← (h d).incl_mor, reindexSpace_incl] at a2
    rw [Mor.seq_apply, Mor.seq_apply, rx.incl_mor, ← a2, undo]
  have isAct (a) : g.IsActor (z a) := by
    obtain ⟨p,h⟩ := total a
    exact fun q => ⟨_,edge a p h q⟩
  let f (a) := Actor.ofIsActor _ (isAct a)
  have eq (a x) : f a x = z a x := by simp [f]; rfl
  refine ⟨{
    toFun := f
    map_add' a c := Actor.ext fun _ => by simp [eq]; rfl
    map_zero' := Actor.ext fun _ => by simp [eq]
    map_mul' a c := Actor.ext fun _ => by simp [eq]
    map_one' := Actor.ext fun _ => by simp [eq]
  }, ?_, ?_⟩
  · intro a p h q
    obtain ⟨i,e⟩ := edge a p h q
    exact Actor.Plays.sends (a := f a) (f := i) (fun x => by rw [e,eq])
  · intro a r
    change Commute (f a) (w r)
    apply Actor.ext
    intro x
    rw [Actor.mul_apply, Actor.mul_apply, eq, eq]
    exact DFunLike.congr_fun (comm a r).eq x

end Spread

end OAI.NumberTheory.Langlands.BlochKato.TP.Join
