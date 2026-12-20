module
public import OAI.NumberTheory.EllipticRank.Particle.Observe

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Run
open ShelfModel Oracle

@[internal] def lost (f : Read) : Event :=
  ★[c := dial](fun x => ¬ (1 < x f ∧ x f < c.M))

@[internal] def won (a f : Read) : Event :=
  ★[c := dial](fun x => x a ≤ (1+c.e)*x f)

namespace Trail

variable {r} {t : Trail r} {a f : Read}

theorem loses (h : t.Knows (lost f)) : ¬Box (t.observer.eval f) := by
  obtain ⟨x,e,b⟩ := consistent (t.exactCost f) h
  unfold lost dial at b
  unfold Box ceiling
  rw [show precision - t.observer.eval f = t.residual f from sub_sub_cancel ..]
  standardize with e b
  rw [←e]; exact b

theorem wins (h : t.Knows (won a f)) : Wins (t.observer.eval a) (t.observer.eval f) := by
  obtain ⟨x,e,g,b⟩ := consistent3 (t.exactCost a) (t.exactCost f) h
  unfold won dial at b
  have eq (x) : precision - t.observer.eval x = t.residual x := sub_sub_cancel ..
  unfold Wins
  rw [eq,eq]
  standardize with e g b
  rw [←e,←g]; exact b

end Trail

@[internal] def Won (A : Book) (m : Menu) (a : Read) :=
  a ∈ m ∧ ∀ f ∈ m, ded A (won a f)

@[internal] def Escape (r : ℕˢ) (s : Anchor) (v : Vector) (m : Menu) :=
  ∃ B : Book, incl origin B ∧ viable B (cost r) ∧ ded B (pin s v) ∧
    ∃ f ∈ m, ded B (lost f)

theorem reply {s : Anchor} {q : Calls} {A : Book} {r}
    (h : response A r (★((s,q)))) :
    ∃ v, ded A (pin s v) ∧
      ∀ m : Menu, ★(m ∈ q) → (∃ f, f ∈ m) →
        (∃ a, Won A m a) ∨ Escape r s v m := by
  standardize with h; exact h

theorem witness {s v m} (e : Escape capacity s v m) :
    ∃ u : Observer True, (∀ f : Read, ★(f ∈ s) → u.eval f = precision - v f) ∧
      ∃ a ∈ m, ¬Box (u.eval a) := by
  obtain ⟨B,b,g,p,f,hf,l⟩ := e
  obtain ⟨t,lift⟩ := trail 0 B b (by simpa)
  refine ⟨_,?_,f,hf,Trail.loses (Trail.learns lift l)⟩
  intro a ha
  exact congrArg (precision - ·) (t.at_pin (Trail.learns lift p) a ha)

theorem Trail.spec (t : Trail capacity) : Spec t.observer where
  opt q hq h := by
    obtain ⟨s,hs,guard⟩ := h
    obtain ⟨i,g⟩ := t.query hs hq
    obtain ⟨v,p,b⟩ := reply g

    have all (m : Menu) (hm : ★(m ∈ q)) : ∃ a, Won (t.stage i) m a := by
      apply (b m hm (guard t.observer (fun _ _ => rfl) m hm).1).resolve_right
      intro e
      obtain ⟨u,r,a,ha,no⟩ := witness e
      refine no ((guard u ?_ m hm).2 a ha)
      intro f hf
      rw [r f hf, ← t.at_pin ⟨i,p⟩ f hf]; rfl

    obtain ⟨pick,w⟩ : ∃ pick : Menu ⟶ᵢ Read,
        ∀ m : Menu, ★(m ∈ q) → Won (t.stage i) m (pick m) := by
      standardize with all
      choose! f hf using all; exact ⟨f,hf⟩
    exact ⟨pick,fun m hm => ⟨(w m hm).1,fun f hf =>
      Trail.wins ⟨i,(w m hm).2 f hf⟩⟩⟩

/-- Sparse particle oracle. -/
theorem _root_.OAI.NumberTheory.RankCircuits.NSA.Oracle.ready : Ready :=
  let ⟨t⟩ := Run.first; ⟨t.observer,t.spec⟩
