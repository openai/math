module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsPinching
public import OAI.NumberTheory.Langlands.FundamentalCurve.Audience
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.ClockRead
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.OrchardShift
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.DeskOrbit
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.DeskRegular
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.StencilBegin
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.StencilReturn
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.DeskMerge
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.DeskRaw
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.DeskPb
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Orchard pinching for equipped desks

To begin, take a stencil at a closed state, then split until on a
descendant grade each piece is full or visibly zero. Return that stencil
(ignoring zeros) back to the chart. This gives the initial scene needed
for refinement.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms
open CategoryTheory Global Via Measured

variable {k : Type} [Field k] [Points k]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma Stencil.Show.fill {R : CommAlgCat.{0} k} [Nontrivial R] {d : Deco R}
    {z : Col ι d.O} {n m} {s : Stencil d ι n m} (h : s.Show z)
    (P : R → Prop) (hp : ∀ t, s.x t = 0 ∨ P (s.x t)) :
    0 < m ∧ ∃ s : Stencil d ι n m, s.Show z ∧ ∀ t, P (s.x t) := by
  obtain ⟨t,ht⟩ : ∃ t, P (s.x t) := by
    by_contra! hz
    refine top_ne_bot (α := Ideal R) (s.span.symm.trans ?_)
    exact bot_unique (Ideal.span_le.mpr (by rintro _ ⟨t,rfl⟩; exact (hp t).resolve_right (hz t)))
  classical
  let g u := if P (s.x u) then u else t
  have span : Ideal.span (Set.range (s.x ∘ g)) = ⊤ := by
    apply top_unique
    rw [← s.span]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨u,rfl⟩
    rcases hp u with e|e
    · rw [e]; exact Ideal.zero_mem _
    · exact Ideal.subset_span ⟨u,congrArg s.x (ite_eq_left e)⟩
  obtain ⟨w,hw⟩ := h
  refine ⟨t.pos, ⟨_,span,fun u => s.page (g u)⟩, ⟨w,fun u => hw (g u)⟩, ?_⟩
  intro u
  change P (s.x (if P (s.x u) then u else t))
  split
  · assumption
  · exact ht

namespace Desk.Orchard

variable {X : Desk k} [X.Geared] {A : X.B.State} (O : X.Orchard A)

omit [Points k] in
lemma isolate {σ : Type} (b : σ → (X.see A).total) (s : Finset σ) :
    ∃ g, ∀ t ∈ s, b t ∈ O.grove.ann g ∨ IsUnit (O.ρ g (b t)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨O.root,by simp⟩
  | @insert t s _ ih =>
    obtain ⟨g,hg⟩ := ih
    rcases (O.grove.size_le_one g (b t)).eq_or_lt with h|h
    · rw [O.size,X.s.rank_eq_one] at h
      refine ⟨g,fun u hu => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact .inr h
      · exact hg u hu
    · have r := Grove.Reach.ker h
      refine ⟨O.grove.ker g (b t),fun u hu => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact .inl (O.grove.ker_mem h)
      · exact (hg _ hu).imp (fun h => r.ann h) (O.full r _)

variable [X.Working] [HaveOmega k] [RatPSD.StepAction] [Points.HeightAPI k]
  [HaveComponent k] [ClockRead k] [Points.AccessAPI k]

include O in
lemma start (hc : FppfClosed (X.state A)) {z : Col ι X.d.O} (hz : X.invariant z) :
    ∃ n, Nonempty (X.room.Scene z n) := by
  obtain ⟨n,m,hle,s,h⟩ := stencil_first hc (X.placed A z)
  obtain ⟨g,hg⟩ := O.isolate (fun t => (X.see A).inc (s.x t)) Finset.univ
  obtain ⟨r⟩ := O.replay g
  have hs := (h.map r.ok).change (hz.placed r.spectator)
  have := X.s.nontrivial
  have : Nontrivial (X.state r.B) := (X.observe r.B).domain_nontrivial
  obtain ⟨pos,s',hs',full⟩ := hs.fill (fun x => IsUnit ((X.see r.B).inc x)) (by
    intro t
    apply (hg t (Finset.mem_univ _)).imp
    · intro ht
      refine X.gear.observe_injective r.B ?_
      change X.observe _ (r.f _) = _
      rw [r.acts,map_zero]
      exact (O.ann ..).mp ht
    · intro ht
      apply ((X.see _).unit_inc _).mpr
      change IsUnit (X.observe _ (r.f _))
      rwa [r.acts])
  obtain ⟨_,h',hp⟩ := return_chart hz hs' (Stencil.Profile.default full)
  obtain ⟨p,_⟩ := stencil_scene hz h' hp pos hle
  exact ⟨n, ⟨p⟩⟩

lemma pinches (hc : FppfClosed (X.state A)) (H : O.Hall) :
    Room.Pinches ι X.move (listener H) where
  fine hz := by
    obtain ⟨n,⟨p⟩⟩ := O.start hc hz
    exact ⟨n,Hall.fine H hz p⟩
  squeeze hz p _ hp := Hall.squeeze H hz p hp
  dry := dry

end Desk.Orchard

variable [HaveOmega k] [RatPSD.StepAction] [Points.HeightAPI k]
  [HaveComponent k] [ClockRead k] [Points.AccessAPI k] [HaveAudience k]

lemma Desk.features (X : Desk k) [X.Working] [X.Geared] : X.Features where
  pb _ h := X.whole.base_le ⟨_,h,rfl⟩
  dmem := X.whole.val_mem
  regular := X.regular
  merge := X.merge
  pinch := by
    obtain ⟨A,hc⟩ := X.gear.exists_closed
    obtain ⟨O⟩ := X.gear.planted A
    obtain ⟨H⟩ := O.hall hc
    exact ⟨_,Orchard.fresh H,Orchard.freshTwist H,fun _ _ _ => O.pinches hc H⟩

public theorem pinching : Pinching k where
  working X _ h :=
    have : X.Geared := { gear := h }
    X.working
  features X _ h :=
    have : X.Geared := { gear := h }
    X.features

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
