module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Wrap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Mirror

/-!
# Extension to all sizes; exchange theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

section
variable {ι L : Type*} [Lattice ι] [Lattice L] [Ranked L]

theorem twin_of_large {W V : ι → L} {P : ι → Prop}
    (w : ∀ x y, W x ⊓ W y = W (x ⊓ y))
    (v : ∀ x y, V x ⊓ V y = V (x ⊓ y))
    (gen : ∀ x, ∃ l r, P l ∧ P r ∧ l ⊓ r = x)
    (h : ∀ q : Term ι, (∀ x ∈ q.vars, P x) → rk (q.eval W) = rk (q.eval V)) :
    Twin W V := by
  intro q
  choose l r hl hr eq using gen
  let k x := Term.cap (.gen (l x)) (.gen (r x))
  have all (p : Term ι) : ∀ x ∈ (p.bind k).vars, P x := by
    induction p with
    | gen i =>
      intro x h
      change x = l i ∨ x = r i at h
      rcases h with rfl|rfl
      · exact hl i
      · exact hr i
    | cap p q hp hq | cup p q hp hq =>
      exact fun x hx => Or.elim hx (hp x) (hq x)
  simpa only [Term.eval_bind,k,Term.eval,w,v,eq] using h _ (all q)
end

section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

variable {x y : ℕ}
private theorem boost_gen (t : Weight) (p : Seam K) (ne : x ≠ y)
    (B : Box (Pole K)) :
    ∃ l r, Large t x y p l ∧ Large t x y p r ∧ l ⊓ r = B := by
  let a := 4*p.mass - (t.atBox B).w x
  let b := 4*p.flip.mass - (t.atBox B).w y
  let c := max 0 (max a b)
  have nn : 0 ≤ c := le_max_left ..
  have big (u : Pole K) (w : mass u = c) : Large t x y p (boost B x y u u) := by
    rw [boost_cut,Large,t.w_away ne.symm,t.w_cut,t.w_cut,t.w_away ne,map_neg,w]
    have : a ≤ c ∧ b ≤ c := max_le_iff.mp (le_max_right ..)
    unfold a b at this
    constructor <;> linarith
  obtain ⟨u,nu,wu⟩ := money_nonneg (P := Pole K) nn
  obtain ⟨v,d,wv⟩ := fresh nu nn
  refine ⟨_, _, big u wu, big v wv, ?_⟩
  have eq : pairBox x y u u ⊓ pairBox x y v v = 0 := by
    have h : u ⊓ v = 0 := d
    ext i : 1
    by_cases a : x = i
    · subst i; simp [pairBox,ne.symm,h]
    by_cases b : y = i
    · subst i; simp [pairBox,ne,h]
    simp [pairBox,a,b]
  rw [boost,boost,← inf_add,eq,zero_add]

private theorem pair_loss (A C : Pole K) (p : Seam K)
    (wa : mass A = p.mass) (wc : mass C = p.flip.mass) :
    drift (pairBox x y A C) = loss x y p := by
  rw [pairBox,map_add,loss,← wa, ← wc]
  simp [drift]
end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable [Fine K] [HaveEdgeGeometry] (R : Rates K) [R.Valid]

theorem mirror : Mirror R where
  compensation {L} _ _ _ _ {W t} w {x y} ne {p} hs := by
    rcases hs.1.eq_or_lt with e|hp
    · subst p
      refine ⟨0, by simp [loss], ?_⟩
      simp only [zero_add, w.toRect.soak_zero ne]
      exact fun _ => rfl
    obtain ⟨A,fa⟩ := minted (K := K) (Seam.mass_pos hp).le
    obtain ⟨C,fc⟩ := minted (K := K) (Seam.mass_pos (pos_flip hp)).le
    refine ⟨_, pair_loss A C p fa.2 fc.2, ?_⟩
    exact twin_of_large w.meet ((w.soak_rect ne hs).shift _).meet (boost_gen t p ne)
      (fun q l => (w.proposal_eq ne hs hp l fa fc).symm)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
