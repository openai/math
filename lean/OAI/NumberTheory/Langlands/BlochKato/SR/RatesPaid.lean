module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Slice
import OAI.NumberTheory.Langlands.BlochKato.SR.EditTap

/-!
# Menu pricing via wordwise transfers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

/-- Conditions at one rendered word for billing. -/
structure Render.Registered (r : Render a) (i : T.I) : Prop where
  warm : r.q.Safe → r.Transfer i
  axis (quiet : IsEmpty r.q.Id) (v : r.q.Valid) (hf : r.q.age = 0)
    (F : Frost T a i) : F.Holds r.q.axis → 0 ≤ r.price i
  rel (quiet : IsEmpty r.q.Id) (v : r.q.Valid) (ha : r.q.axis = 0)
    (F : Frost T a i) : F.Holds r.q.rel → F.rate * T.music.cost r.q.age ≤ r.price i

theorem Venue.Good.prices_of {A : Venue T} (h : A.Good) (hl : T.Leased)
    (reg : ∀ {a : T.R} (r : Render a) (_ : r.A.Good) (i), r.Registered i) :
    A.Prices := by
  have w := h.toRunning
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro a t M (ht|ht)
    · have f := ht.fresh w
      refine ⟨f.strength,fun o u => ⟨(Edit.safe_axis f).valid,fun N x i => ?_⟩⟩
      exact ((reg (A.render _ _ _ _) h i).warm (Edit.safe_axis f)).free w
        (inferInstanceAs (IsEmpty Empty)) rfl
    · have s := ht.strength w
      refine ⟨s,fun o u => ⟨Edit.valid_axis s.limited,fun N x i => ?_⟩⟩
      obtain ⟨F,hF,-⟩ := ht.frost w i
      exact (reg (A.render _ _ _ _) h i).axis (inferInstanceAs (IsEmpty Empty))
        (Edit.valid_axis s.limited) rfl _ hF

  · intro a t M o f ht hp sf
    have s := ht.strength w
    have v := Edit.valid_rel hp sf s.limited
    refine ⟨s,v,fun N x i => ?_⟩
    obtain ⟨F,hF,rfl⟩ := ht.frost w i
    exact (reg (A.render o _ N x) h i).rel (inferInstanceAs (IsEmpty Empty)) v rfl _ hF
  · intro a t M o v f ht hp th
    have s := ht.fresh w
    have k := Edit.safe_rel hp.nonneg hp.short s
    exact ⟨s.strength,k.valid,fun N x i => ((reg (A.render o _ N x) h i).warm k).masked w hl
      (inferInstanceAs (IsEmpty Empty)) ht hp th⟩
  · intro a t o f L ht hp hf hL
    have s := ht.fresh w
    have k := Edit.safe_rel hp (narrow_short hf) s
    exact ⟨s.strength,k.valid,fun N x i => ((reg (A.render o _ N x) h i).warm k).bare w hl
      (inferInstanceAs (IsEmpty Empty)) ht hp hf hL⟩
  · intro a q o v d t th
    have k := d.safe w (fun j => (t j).fresh w)
    exact ⟨k.valid,fun N x i => ((reg (A.render o q N x) h i).warm k).probe w hl d t th⟩
  · intro a q o L d t hL
    have k := d.safe w (fun j => (t j).fresh w)
    exact ⟨k.valid,fun N x i => ((reg (A.render o q N x) h i).warm k).launch w hl d t hL⟩

end OAI.NumberTheory.Langlands.BlochKato.SR
