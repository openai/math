module

public import OAI.Geometry.Langlands.EF.Shrink.Export
public import OAI.Geometry.Langlands.Quad
import Mathlib.Logic.Equiv.Fintype

/-!
# Allocating Four demands
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Shape.Four

open Basket
variable {d k : ℕ}

/-- Identify copies with pairs (slot, Dem).
Thin copies are (i,none), all others thick. -/
abbrev Indexing (d k : ℕ) := Fin d × Dem ≃ Copies k

variable (r : Indexing d k)

def spur (c : Copies k) := (r.symm c).1

def thick (c : Copies k) : Bool := (r.symm c).2.isSome

/-- A reindexing of copies customized to a particular mask.
Thin slots remain fixed. Thick slots stay thick; 14 out of every 15
also *land* thick after crossing the mask. -/
structure Allocation (mask : Copies k) where
  use : Indexing d k
  thin (i) : use (i,none) = r (i,none)
  lands (i j) : thick r (use (i, some (some j)) + mask) = true

@[simp] theorem thick_apply (p : Fin d × Dem) : thick r (r p) = p.2.isSome := by
  simp [thick]

@[simp] theorem spur_apply (p : Fin d × Dem) : spur r (r p) = p.1 := by
  simp [spur]

theorem not_thick (c : Copies k) (h : thick r c ≠ true) :
    c = r (spur r c, none) := by
  symm
  apply r.eq_symm_apply.mp
  refine Prod.ext rfl ?_
  exact (show (r.symm c).2 = none by simpa [thick] using h).symm

theorem Allocation.thick_use {r : Indexing d k} {mask} (a : Allocation r mask)
    (i : Fin d) (e : Dem) : thick r (a.use (i,e)) = e.isSome := by
  cases e with
  | none => simp [a.thin]
  | some e =>
    by_contra h
    have he := not_thick r _ h
    rw [← a.thin] at he
    cases (Prod.mk.inj (a.use.injective he)).2

theorem allocation_exists (mask : Copies k) : Nonempty (Allocation r mask) := by
  let Critical := {p : Fin d × Dem // p.2 = none ∨ thick r (r p + mask) ≠ true}
  -- Assign new index for critical slots (thin, or landing thin).
  let f (p : Fin d × Dem) : Fin d × Dem :=
    if p.2 = none then p else (spur r (r p + mask), some none)
  have inj : Function.Injective (fun p : Critical => f p.val) := by
    rintro ⟨p,hp⟩ ⟨q,hq⟩ h
    change f p = f q at h
    apply Subtype.ext
    change p = q
    unfold f at h
    split at h <;> split at h
    · exact h
    · subst p; contradiction
    · subst q; contradiction
    · rename_i h₁ h₂
      apply r.injective
      have he : r p + mask = r q + mask := by
        calc
          _ = _ := not_thick r _ (hp.resolve_left h₁)
          _ = _ := by rw [(Prod.mk.inj h).1]
          _ = _ := (not_thick r _ (hq.resolve_left h₂)).symm
      exact add_right_cancel he
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair Subtype.val _
    Subtype.val_injective inj
  refine ⟨⟨σ.symm.trans r, ?_, ?_⟩⟩
  · intro i
    apply congrArg r
    apply σ.symm_apply_eq.mpr
    have hh : σ (i,none) = f (i,none) := hσ ⟨_, .inl rfl⟩
    simp [hh, f]
  · intro i j
    let q := σ.symm (i,some (some j))
    by_contra h
    have hh : σ q = f q := hσ ⟨q, .inr h⟩
    have h2 : some (some j) = (f q).2 :=
      congrArg Prod.snd ((σ.apply_symm_apply _).symm.trans hh)
    unfold f at h2
    split at h2
    · rename_i he
      cases h2.trans he
    · cases h2

def allocation (mask : Copies k) : Allocation r mask :=
  Classical.choice (allocation_exists r mask)

/-! ## Assigning arcs to demands

Event at v indexed by (i,j). AB slot i, CD slot j. CD is on thin
copy i. The 15 other demands use all 15 thick copies for j on AB,
labeled to keep AB destinations thick. -/

abbrev events (d k : ℕ) := full d k (Fin d × Fin d)
abbrev Event (G : Base d k) := (events d k).Obj G

variable (G : Base d k)

def main (t : Event G) : G.Arc := (t.1,t.2.1)
def cross (t : Event G) : G.Arc := (t.1,t.2.2)

def shuffle : (Σ _ : Event G, Dem) ≃ G.Arc × (Fin d × Dem) where
  toFun
    | ⟨t, none⟩ => (cross G t, t.2.1, none)
    | ⟨t, some e⟩ => (main G t, t.2.2, some e)
  invFun
    | (p, i, none) => ⟨(p.1,i,p.2), none⟩
    | (p, i, some e) => ⟨(p.1,p.2,i), some e⟩
  left_inv := by rintro ⟨t,_ | e⟩ <;> rfl
  right_inv := by rintro ⟨p,i,_ | e⟩ <;> rfl

def allocate : G.Arc × (Fin d × Dem) ≃ G.OldArc where
  toFun p := G.copy p.1 ((allocation r (G.mask p.1)).use p.2)
  invFun e := (G.base e, (allocation r (G.mask (G.base e))).use.symm e.1.2)
  left_inv := by intro p; simp
  right_inv := by intro e; simp

def chain := (shuffle G).trans (allocate r G)

def assign (t : Event G) (e : Dem) := chain r G ⟨t,e⟩

theorem assign_none (t : Event G) :
    assign r G t none = G.copy (cross G t) (r (t.2.1,none)) :=
  congrArg (G.copy (cross G t)) ((allocation r (G.mask (cross G t))).thin _)

theorem assign_some (t : Event G) (e) :
    assign r G t (some e) =
      G.copy (main G t) ((allocation r (G.mask (main G t))).use (t.2.2,some e)) :=
  rfl

theorem thick_assign (t : Event G) (e : Dem) :
    thick r (assign r G t e).1.2 = e.isSome := by
  cases e with
  | none => simp [assign_none]
  | some e => simp [assign_some, Allocation.thick_use]

theorem thick_lands (t : Event G) (i) :
    thick r (G.oldRot (assign r G t (some (some i)))).1.2 = true :=
  (allocation r (G.mask (main G t))).lands _ _

/-! ## Locality of assignment -/

theorem reach_main (d k : ℕ) : (events d k).Reach (arc d k) main :=
  .rooted _ _ (fun _ _ => rfl) ((events d k).here_key.map Prod.fst)

abbrev tickets (d k : ℕ) := (events d k).sigma (fun _ => Dem)

theorem reach_allocate :
    ((arc d k).prod (Fin d × Dem)).Reach (oldArc d k) (fun G p => allocate r G p) :=
  .rooted _ _ (fun _ _ => rfl)
    (((here_mask d k).comp ((arc d k).reach_fst (Fin d × Dem))).pair
      (((arc d k).prod (Fin d × Dem)).here_key) |>.map
        (fun p => ((allocation r p.1).use p.2.2, p.2.1)))

theorem reach_shuffle (d k : ℕ) :
    (tickets d k).Reach ((arc d k).prod (Fin d × Dem)) (fun G p => shuffle G p) :=
  .rooted _ _ (by rintro G ⟨t,_|_⟩ <;> rfl) (by
    refine ⟨0, ?_⟩
    rintro G H ⟨x,e⟩ ⟨y,f⟩ h
    have hx : x.2 = y.2 := (Sigma.mk.inj h.key).1
    have he : e = f := eq_of_heq (Sigma.mk.inj h.key).2
    rcases x with ⟨x, i⟩
    rcases y with ⟨y, j⟩
    cases (show i = j from hx)
    subst f
    cases e <;> rfl)

theorem reach_chain :
    (tickets d k).Reach (oldArc d k) (fun G p => chain r G p) :=
  (reach_allocate r).comp (reach_shuffle d k)

theorem reach_assign (e : Dem) :
    (events d k).Reach (oldArc d k) (fun G t => assign r G t e) := by
  have hk : (events d k).Reach (tickets d k) (fun _ t => ⟨t,e⟩) :=
    .rooted _ _ (fun _ _ => rfl)
      ((events d k).here_key.map fun i => (⟨i,e⟩ : (tickets d k).Key))
  exact (reach_chain r).comp hk

end Shape.Four

end OAI.Geometry.Langlands.EF.Shrink
