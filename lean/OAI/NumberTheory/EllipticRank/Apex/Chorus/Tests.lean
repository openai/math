module
public import OAI.NumberTheory.EllipticRank.Apex.Chorus.Build

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

variable [Finite α] [Nonempty α] {v : K →+* L} {I : Type}

open Real (exp)

namespace Theater

variable (T : Theater S v α) (base : Log S L α)
variable {ts : Multiset (Test S L α)} {p : Tape S L α}

/-- Semantic test target. -/
def Passes (ts : Multiset (Test S L α)) (u : Log S L α) :=
  ∀ t ∈ ts, Pass (T.showAt u).profile t

/-- Can buy tests by paying for a fresh implementation. -/
lemma enter (held : ∀ t ∈ ts, (t : Test S L α).Held T.c)
    (i : Impl v ts p) (d : Apart base.1 p)
    (b : ℝ) (paid : T.cost (base.1+p) ≤ b) :
    T.Reach base b (T.Passes ts) := by
  let w : Log S L α := ⟨_,base.2.add i.physical⟩
  refine ⟨w,(le_self_add : base.1 ≤ w.1),?_,paid,fun u le _ m =>
    i.pass m (le_add_self.trans le) (held _ m)⟩
  intro q phys hq
  change _ ≤ T.cost (base.1+p+q)
  rw [add_right_comm base.1 p]
  refine i.mono (W := T.showAt ⟨_,base.2.add phys⟩) ?_ held
  change Apart (base.1+q) p
  refine (apart_add.mpr ⟨d.symm,hq.mono_left ?_⟩).symm
  exact fun _ h => ⟨used_mono le_add_self h,disjoint_right.mp d h⟩

variable {base}

/-- Can install fresh implementation for free if tests pass
through all extensions. -/
lemma pay_pass (held : ∀ t ∈ ts, (t : Test S L α).Held T.c)
    (i : Impl v ts p) (d : Apart base.1 p)
    (pass : ∀ u, base ≤ u → T.Passes ts u) :
    T.cost (base.1 + p) ≤ T.cost base.1 := by
  induction i generalizing base with
  | zero => simp
  | @single t p z P =>
    have h := pass ⟨_,base.2.add P.physical⟩ (le_self_add : base.1 ≤ base.1 + p) t (by simp)
    unfold cost
    simpa only [fee,mul_zero,add_zero,EReal.coe_zero] using!
      P.buy (W := T.showAt base) (apart_add.mp d).1 (held t (by simp))
        (show Accept t 0 0 by simp [Accept])
        (by unfold Near depth; simpa [Pass] using! h)
  | @add _ a _ _ i _ g l r =>
    obtain ⟨d₁,d₂⟩ := apart_add.mp d
    rw [←add_assoc]
    simp only [Multiset.mem_add,or_imp,forall_and] at held
    refine le_trans (r (base := ⟨_,base.2.add i.physical⟩) held.2
      (apart_add.mpr ⟨d₂.symm,g.symm⟩).symm ?_) (l held.1 d₁ ?_)
    · exact fun u lu _ m => pass u
        ((le_self_add : base.1 ≤ base.1+a).trans lu) _ (Multiset.mem_add.mpr (.inr m))
    · exact fun u lu _ m => pass u lu _ (Multiset.mem_add.mpr (.inl m))

/-- Paying for semantic tests and a target P suffices to pay for
literal test implementation together with a literal command for P.
Add the records for free; strip the extension via `Keeps`. -/
lemma exit (held : ∀ t ∈ ts, (t : Test S L α).Held T.c)
    {b P q} (h : T.Reach base b (fun u => T.Passes ts u ∧ P u))
    (cmd : T.Cmd base P q) :
    ∃ p, Impl v ts p ∧ Apart base.1 p ∧ T.cost (base.1 + (p+q)) ≤ b := by
  obtain ⟨t,l,k,paid,out⟩ := h
  obtain ⟨p,i,d⟩ := implement_fresh v ts (used_fin t.1)
  refine ⟨p,i,d.mono_left (used_mono l),
    (k _ (i.physical.add cmd.physical) ?_).trans ?_⟩
  · rw [used_add,disjoint_union_right]
    exact ⟨d.mono_left sdiff_subset,
      disjoint_left.mpr fun _ hx hy => hx.2 (cmd.footprint hy)⟩
  · rw [←add_assoc]
    let u : Log S L α := ⟨_,t.2.add i.physical⟩
    have lu : t ≤ u := (le_self_add : t.1 ≤ u.1)
    exact (cmd.install u (l.trans lu) (fun _ le => (out _ (lu.trans le)).2)).trans
      ((T.pay_pass (base := t) held i d (fun _ le => (out _ le).1)).trans paid)

/-- Can strip the block preparation too, down to seed
(`Block.free`, trivial alphabet map). -/
lemma Rehearsal.free {T : Theater S v α} (R : T.Rehearsal) (B : Block R.J)
    (phys : Physical p) (d : Disjoint (used p \ used R.J.seed) (used B.tape)) :
    T.cost (B.tape+p) = T.cost (R.J.seed+p) := by
  rw [add_comm _ p,add_comm _ p]
  simpa only [atLog,copy_id] using! B.free (R.atLog ⟨_,phys⟩) d

end Theater
end OAI.NumberTheory.EllipticRank.Apex
