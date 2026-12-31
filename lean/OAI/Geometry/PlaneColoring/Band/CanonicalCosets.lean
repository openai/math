module

public import OAI.Geometry.PlaneColoring.Band.Link

/-!
# Band coset dictionary checks

Certify the lookup for canonical representatives. Factor checks by
group ID (same subgroup and type) to cover many tree nodes together.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band
open Book Pipes Angular SIMD

namespace CanonicalCosets

abbrev Tags := Table (Bool × Ty)
abbrev GroupId := BitVec 10

variable (d : Tree) (c : CanonicalCosets) (t : Tags)

def rep (k : GroupId) (g : GI) : GI := c.row (k ++ g).toNat
def member (k : GroupId) (g : GI) : Bool := d.groups.row (k ++ g).toNat
def tag (k : GroupId) : Bool × Ty := t.row k.toNat

/-- Index frames jointly with type, to encourage sparse joins on type. -/
def stab (g : GI) (t : Ty) : Prop :=
  (g ++ t) < 5760 ∧ g.offset t ≠ 4095

lemma stab_of {g : GI} {t : Ty} (h : g.stab t) : stab g t := by
  simp only [GI.stab, GI.valid, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    BitVec.ult_iff_toNat_lt] at h
  refine ⟨?_, h.2⟩
  rw [BitVec.lt_def, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
  change _ < 5760
  have : g.toNat < 1440 := h.1
  omega

def tagOk (i : Ctx) : Prop :=
  d.valid i → tag t (d.get i).grp = (true, d.ty i)

def repOk (k : GroupId) (g : GI) : Prop :=
  (tag t k).1 → stab g (tag t k).2 →
  (rep c k g).valid ∧ member d k ((rep c k g).comp g.inv) ∧
    rep c k (rep c k g) = rep c k g

def uniqueOk (k : GroupId) (g h : GI) : Prop :=
  (tag t k).1 → stab g (tag t k).2 → stab h (tag t k).2 →
  member d k (g.comp h.inv) → rep c k g = rep c k h

theorem good
    (ht : ∀ i, tagOk d t i)
    (hr : ∀ k g, repOk d c t k g)
    (hu : ∀ k g h, uniqueOk d c t k g h) :
    Good d c where
  change {b} hi hg := by
    have h := hr (d.get b.i).grp b.g
    rw [repOk, ht b.i hi] at h
    obtain ⟨hv, hm, he⟩ := h rfl (stab_of hg)
    exact ⟨hv, hm, congrArg (Port.mk b.i) he⟩
  unique := by
    rintro ⟨i, g⟩ ⟨j, h⟩ he
    change i = j at he; subst j
    intro hi hg hh hk
    have he := hu (d.get i).grp g h
    rw [uniqueOk, ht i hi] at he
    exact congrArg (Port.mk i) (he rfl (stab_of hg) (stab_of hh) hk)

end CanonicalCosets

end OAI.Geometry.PlaneColoring.Band
