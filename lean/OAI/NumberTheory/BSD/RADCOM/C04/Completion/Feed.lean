module

public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Along

/-!
# Slot evaluation arrow
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Completion
open Sheet Coh Filter Topology

variable {W : Coh} [W.Here]

namespace Seed
variable {s : Seed W} {B A D : Box} {u v v' w x : ℝ} {p q r : Nat.Primes}
open Arr (comp_assoc comp_id id_comp)

variable [W.FormComplete]

/-- Relation for arrows from a fixed source; left projection suffices. -/
structure Feed (s : Seed W) (Z : W.C.Ob) (B : Box) (u : ℝ)
    (lead : ℕ → W.C.Arr) (f : W.C.Arr) : Prop where
  on : f :ₒ Z ⟶ s.S B u
  stages : ∀ᶠ n in atTop, ∃ k : W.C.Arr, (k :ₒ Z ⟶ (s.pad B u n).V) ∧
    (s.pad B u n).l ⊚ k = lead n ∧ s.leg B u n ⊚ k = f

namespace Feed
variable {Z Y : W.C.Ob} {L M : ℕ → W.C.Arr} {f g t : W.C.Arr}

theorem pre (hf : s.Feed Z B u L f) (ht : t :ₒ Y ⟶ Z) :
    s.Feed Y B u (fun n ↦ L n ⊚ t) (f ⊚ t) := by
  refine ⟨hf.on.comp ht,?_⟩
  filter_upwards [hf.stages] with n h
  obtain ⟨k,on,l,e⟩ := h
  exact ⟨k ⊚ t,on.comp ht,by rw [← comp_assoc,l],by rw [← comp_assoc,e]⟩

theorem post (hf : s.Feed Z B u L f) (hg : s.Along B u A v M g) :
    s.Feed Z A v (fun n ↦ M n ⊚ L n) (g ⊚ f) := by
  refine ⟨hg.on.comp hf.on,?_⟩
  filter_upwards [hf.stages,hg.stages] with n hf hg
  obtain ⟨k,on,l,e⟩ := hf
  obtain ⟨_,j,jn,jl,_,je⟩ := hg
  exact ⟨j ⊚ k,jn.comp on,by rw [← comp_assoc,jl,comp_assoc,l],
    by rw [← comp_assoc,← je,comp_assoc,e]⟩

theorem unique (hf : s.Feed Z B u L f) (hg : s.Feed Z B u M g) (eq : L =ᶠ[atTop] M) :
    f = g := by
  obtain ⟨n,⟨k,_,l,e⟩,⟨j,_,l',e'⟩,he,h⟩ :=
    (hf.stages.and (hg.stages.and (eq.and (s.ready B u)))).exists
  have kj := h.pad_reg.left.mono.cancel (by wt) (by wt) (l.trans (he.trans l'.symm))
  rw [← e,← e',kj]

end Feed

def ask (s : Seed W) (B) (u) (n) :=
  (s.pad B u n).lift (s.π B (σ u n) ⊚ s.T.rad s.a u (σ u n))
    (s.π B (σ u n) ⊚ s.T.rad s.b u (σ u n))

variable {n : ℕ}

omit [W.FormComplete] in
theorem ask_spec (l : s.Late B (σ u n)) :
    (s.pad B u n).Lifts (s.T.obj u)
      (s.π B (σ u n) ⊚ s.T.rad s.a u (σ u n))
      (s.π B (σ u n) ⊚ s.T.rad s.b u (σ u n))
      (s.ask B u n) := by
  refine (s.pad B u n).lifts (by wt) (by wt) ?_
  have e := rad_π l.toGood (l.toGood.mono (le_τ ..))
  have d : σ u n - u = τ u n - σ u n := by unfold τ σ; ring
  rw [← comp_assoc,e,comp_assoc,s.h.tape.rad_comm _ _ d,← comp_assoc,← e,comp_assoc]

theorem feed_ask (l : s.Late B (σ u n)) :
    s.Feed (s.T.obj u) B u (fun m ↦ s.π B (σ u m) ⊚ s.T.rad s.a u (σ u m))
      (s.leg B u n ⊚ s.ask B u n) := by
  refine ⟨(leg_iso l).on.comp (ask_spec l).on,?_⟩
  filter_upwards [eventually_ge_atTop n] with m hm
  have a := ask_spec (l.mono (σ_mono _ hm))
  refine ⟨_,a.on,a.left,?_⟩
  clear a
  induction hm with
  | refl => rfl
  | @step m hm ih =>
    have lm := l.mono (σ_mono _ hm)
    have ls := lm.mono (σ_succ ..)
    have am := ask_spec lm
    have as := ask_spec ls
    have r := rise_spec lm
    have e : s.ask B u (m+1) = s.rise B u m ⊚ s.ask B u m := by
      apply ls.pad_reg.left.mono.cancel (by wt) (by wt)
      rw [as.left, ← comp_assoc _ _ (s.ask ..), r.left, comp_assoc, am.left, ← comp_assoc (s.rad ..),
        rad_π lm.toGood ls.toGood, comp_assoc, s.h.tape.rad_comp _ (le_σ ..) (σ_succ ..)]
    rw [e, ← comp_assoc, leg_rise lm, ih]

theorem eval_exists (s : Seed W) (B) (u) :
    ∃ f, s.Feed (s.T.obj u) B u (fun n ↦ s.π B (σ u n) ⊚ s.T.rad s.a u (σ u n)) f :=
  let ⟨_,l⟩ := (s.ready B u).exists; ⟨_,feed_ask l⟩

end Seed
end OAI.NumberTheory.BSD.RADCOM.Completion
