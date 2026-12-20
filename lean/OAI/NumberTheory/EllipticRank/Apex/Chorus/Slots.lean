module
public import OAI.NumberTheory.EllipticRank.Apex.Chorus.Tests

@[expose] public section
set_option autoImplicit false
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

variable [Finite α] [Nonempty α] {v : K →+* L} {I : Type}

open Real (exp)

namespace Cage
variable (c : Cage D) (f : F.Slot → Row S L)

/-- Use starter rows fresh and physical. -/
structure Ready (t : Tape S L α) : Prop where
  rows (s) : f s ∈ rows S L
  inj : Function.Injective f
  fresh (s) : f s ∉ used t

omit [Finite α] [Nonempty α] in
lemma ready (t : Tape S L α) : ∃ g : F.Slot → Row S L, Ready g t := by
  let D := rows S L \ used t
  let : Infinite D := ((rows_infinite S L).sdiff (used_fin t)).to_subtype
  let e : F.Slot ↪ D := (Fintype.equivFin _).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding D))
  exact ⟨_,fun s => (e s).2.1,Subtype.val_injective.comp e.injective,fun s => (e s).2.2⟩

omit [Finite α] [Nonempty α] in
lemma footprint (u : Finset F.Slot) :
    used (∑ s ∈ u, c.starter (α := α) f s) = f '' u := by
  induction u using Finset.cons_induction with
  | empty => simp [used_zero]
  | cons s _ _ ih =>
    rw [Finset.sum_cons,used_add,ih,starter,used_single]
    simp [Extra.vars,vars,image_insert_eq]

omit [Finite α] [Nonempty α] in
lemma used_ignite :
    used (c.ignite (α := α) f) = range f := by simp [ignite,footprint]

omit [Finite α] in
lemma own_spawn (s) : Own (c.ignite f) (spawn (α := α) f s) := by
  rw [Own,used_ignite]
  simp [spawn,vars,variableAt]

variable {f} {t : Tape S L α}

omit [Finite α] [Nonempty α] in
lemma Ready.physical (r : Ready f t) : Physical (c.ignite (α := α) f) := by
  rw [Physical,used_ignite]; rintro _ ⟨s,rfl⟩; exact r.rows s

/-- Install slot variables for free, by `Hydro.blank`. -/
lemma Ready.free (r : Ready f t) (T : Theater S v α) (e : Hydro T.E) :
    T.cost (t+c.ignite f) = T.cost t := by
  suffices ∀ u : Finset F.Slot, T.cost (t + ∑ s ∈ u, c.starter f s) = T.cost t from
    this Finset.univ
  intro u
  induction u using Finset.cons_induction with
  | empty => simp
  | cons s u hs ih =>
    rw [Finset.sum_cons,add_comm (c.starter ..),←add_assoc]
    refine (e.blank _ _ ?_ _).trans ih
    rw [used_add,footprint]
    exact not_or.mpr ⟨r.fresh s,fun ⟨_,h,d⟩ => hs (r.inj d ▸ h)⟩

variable {c} {W : World S v α}

omit [Finite α] [Nonempty α] in
lemma starter_le (s : F.Slot) : c.starter (α := α) f s ≤ c.ignite f :=
  Finset.single_le_sum (fun _ _ => Multiset.zero_le _) (Finset.mem_univ s)

lemma passes (h : c.ignite f ≤ W.tape) (s : F.Slot) (p : Line C.M)
    (m : ∀ n, p n ∈ (c.book n s).pairs) :
    W.Tap (spawn f s) (plot C p) := by
  have e : W.Exposes (f s) 0 (design C (fun n => c.cut n s)) :=
    World.exposes_mem (Multiset.mem_of_le ((starter_le s).trans h)
      (Multiset.mem_singleton_self _))
  exact (e.row_line (.of_forall fun n => ⟨_,m n,fits_refl _⟩)).neg

/-- Installation yields center tap at score zero. -/
lemma pass (h : c.ignite f ≤ W.tape) (s : F.Slot) :
    W.Tap (spawn f s) (rod (S.core 0) 0) := by
  rw [←plot_axis C]
  exact passes h s _ (fun n => by simpa [axis,rod,center] using c.center_mem n s)

/-- Also steep walls. -/
lemma keeps (h : c.ignite f ≤ W.tape) (s : F.Slot) :
    W.Keeps (spawn f s) 0 (c.gates s) :=
  fun g m => ⟨0,passes h s _ (fun n => c.wall_mem n s g m)⟩

omit [Finite α] [Nonempty α] in
lemma copy_ignite {β : Type} (g : β → α) :
    copy g (c.ignite f) = c.ignite f := by
  suffices ∀ u : Finset F.Slot, copy g (∑ s ∈ u, c.starter f s)
      = ∑ s ∈ u, c.starter f s from this Finset.univ
  intro u
  induction u using Finset.cons_induction with
  | empty => simp [copy_zero]
  | cons _ _ _ ih => rw [Finset.sum_cons,Finset.sum_cons,copy_add,ih]; simp [starter,copy_single,Extra.pull]

end Cage

namespace Theater
variable (T : Theater S v α)
variable (f : F.Slot → Row S L)

/-- Voice for the slot. -/
def sw (s : F.Slot) : T.Voice :=
  fun u => (T.showAt u).val 0 (Cage.spawn f s)

variable {T f}
variable {c : Cage D} {u : Log S L α}

lemma sw_high (h : c.ignite f ≤ u.1) (s) : High 0 (T.sw f s u) :=
  (Cage.pass (W := T.showAt u) h s).norm_le

/-- Supported on slot window. -/
lemma sw_cut (h : c.ignite f ≤ u.1) (s) :
    (T.showAt u).e 0 C (D s) (T.sw f s u) = T.sw f s u :=
  (World.e_fixed (c.path s).cell).mpr
    ((Cage.keeps (W := T.showAt u) h s).band (c.path s) (Cage.pass h s).eval)

lemma Rehearsal.play_sw {R : T.Rehearsal} (h : c.ignite f ≤ R.first.tape)
    (s) : R.Plays (T.sw f s) := by
  refine R.began.mono fun B l => ⟨Cage.spawn f s,
    (c.own_spawn f s).mono (h.trans l),⟨0,?_⟩,fun _ _ => rfl⟩
  intro t e
  have le := (copy_mono t.f (h.trans l)).trans e
  rw [Cage.copy_ignite] at le
  rw [Cage.spawn,map_neg,sig_var]
  exact Cage.pass le s

end Theater
end OAI.NumberTheory.EllipticRank.Apex
