module

public import OAI.NumberTheory.EllipticRank.Inv.API.Reindex

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

variable {P : Ports}

namespace Block

/-- Equivalence preserving price (`Same.cost`, assuming table invariance):
reindex context, match starts exactly, compare payloads both ways. -/
def Same (A B : Block α P) : Prop :=
  ∃ r : Ctx.Reindex A.c B.c, (∀ i, A.s i = B.s (r.a i)) ∧
    AntisymmRel (· ≤ ·) A.t (B.t.pull r.b)

namespace Same

variable {A B C D : Block α P}

theorem of_eq (r : Ctx.Reindex A.c B.c)
    (hs : ∀ i, A.s i = B.s (r.a i)) (ht : A.t = B.t.pull r.b) : Same A B :=
  ⟨r,hs,ht.le,ht.ge⟩

@[refl] theorem refl (A : Block α P) : Same A A :=
  of_eq (.refl _) (fun _ => rfl) (Test.pull_id A.t).symm

@[symm] theorem symm (h : Same A B) : Same B A := by
  obtain ⟨r,s,t⟩ := h
  refine ⟨r.symm,?_,?_⟩
  · intro i
    exact (show A.s (r.a.symm i) = B.s i by rw [s,r.a.apply_symm_apply]).symm
  · have h := And.intro (Test.pull_mono t.2 r.b.symm) (Test.pull_mono t.1 r.b.symm)
    rw [Test.pull_pull, show r.b ∘ r.b.symm = id from funext (fun _ => r.b.apply_symm_apply _),
      Test.pull_id] at h
    exact h

theorem trans (h : Same A B) (k : Same B C) : Same A C := by
  obtain ⟨r,s,t⟩ := h
  obtain ⟨r',s',t'⟩ := k
  refine ⟨r.trans r',fun i => (s i).trans (s' _),t.trans ?_⟩

  have h := And.intro (Test.pull_mono t'.1 r.b) (Test.pull_mono t'.2 r.b)
  rw [Test.pull_pull] at h
  exact h

theorem prod (h : Same A B) (k : Same C D) :
    Same (A.prod C) (B.prod D) := by
  obtain ⟨r,s,t⟩ := h
  obtain ⟨r',s',t'⟩ := k
  refine ⟨r.prod r',?_,?_⟩
  · rintro (i|i); exact s i; exact s' i
  · have h : AntisymmRel (· ≤ ·)
          (A.t.pull Prod.fst + C.t.pull Prod.snd)
          (((B.t.pull Prod.fst) + D.t.pull Prod.snd).pull (r.b.prodCongr r'.b)) := by
      rw [Test.add_pull, Test.pull_pull, Test.pull_pull]
      change AntisymmRel (· ≤ ·) _ (B.t.pull (r.b ∘ Prod.fst) + D.t.pull (r'.b ∘ Prod.snd))
      rw [← Test.pull_pull, ← Test.pull_pull]
      exact ⟨add_le_add (Test.pull_mono t.1 _) (Test.pull_mono t'.1 _),
        add_le_add (Test.pull_mono t.2 _) (Test.pull_mono t'.2 _)⟩
    exact h

theorem map (h : Same A B) (ρ : Rename α β) :
    Same (A.map ρ) (B.map ρ) := by
  obtain ⟨r,s,t⟩ := h
  exact ⟨r.map ρ,s,t⟩

theorem bag (h : Same A B) : A.slots.bag = B.slots.bag :=
  h.elim fun r _ => r.bag

theorem size (h : Same A B) : A.slots.size = B.slots.size := by
  simpa only [SlotList.card_bag] using congrArg Multiset.card h.bag

theorem cost {K : Clock} {v} {A B : Block α (K.ports v)}
    (h : Same A B) {p : Db α K} (hp : p.Invariant) :
    p.cost v A = p.cost v B := by
  obtain ⟨r,s,t⟩ := h
  unfold Db.cost
  rw [← hp.reindex r, (show A.s = B.s ∘ r.a from funext s)]
  exact le_antisymm (hp.mono _ _ (add_le_add le_rfl t.1)) (hp.mono _ _ (add_le_add le_rfl t.2))

end Same

theorem prod_comm (A B : Block α P) :
    Same (A.prod B) (B.prod A) := by
  refine Same.of_eq
    ⟨Equiv.sumComm A.c.I B.c.I, Equiv.prodComm A.c.Ω B.c.Ω,
     by rintro (_|_) <;> rfl, by rintro (_|_) x <;> rfl⟩
    (by rintro (_|_) <;> rfl) ?_
  change A.t.pull Prod.fst + B.t.pull Prod.snd =
    (B.t.pull Prod.fst + A.t.pull Prod.snd).pull Prod.swap
  rw [Test.add_pull, Test.pull_pull, Test.pull_pull]
  exact add_comm ..

theorem prod_assoc (A B C : Block α P) :
    Same ((A.prod B).prod C) (A.prod (B.prod C)) := by
  refine Same.of_eq
    ⟨Equiv.sumAssoc A.c.I B.c.I C.c.I, Equiv.prodAssoc A.c.Ω B.c.Ω C.c.Ω,
     by rintro ((_|_)|_) <;> rfl, by rintro ((_|_)|_) x <;> rfl⟩
    (by rintro ((_|_)|_) <;> rfl) ?_
  change (A.t.pull Prod.fst + B.t.pull Prod.snd).pull Prod.fst + C.t.pull Prod.snd =
    (A.t.pull Prod.fst + (B.t.pull Prod.fst + C.t.pull Prod.snd).pull Prod.snd).pull
      (Equiv.prodAssoc _ _ _)
  simp only [Test.add_pull,Test.pull_pull]
  exact add_assoc ..

local instance : Unique (nil : Block α P).c.Ω :=
  ⟨⟨fun i => Empty.elim i⟩,fun _ => funext fun i => Empty.elim i⟩

theorem prod_nil (A : Block α P) : Same (A.prod .nil) A := by
  let Ω := (nil : Block α P).c.Ω
  let e : A.c.Ω × Ω ≃ A.c.Ω :=
    ⟨Prod.fst, fun x => (x,default),
      fun _ => Prod.ext rfl (Subsingleton.elim ..), fun _ => rfl⟩
  refine Same.of_eq
    ⟨Equiv.sumEmpty A.c.I Empty,e,
      by rintro (_|i); rfl; exact Empty.elim i,
      by rintro (_|i) x; rfl; exact Empty.elim i⟩
    (by rintro (_|i); rfl; exact Empty.elim i) ?_
  exact add_zero (A.t.pull (Prod.fst : A.c.Ω × Ω → _))

theorem nil_prod (A : Block α P) : Same (nil.prod A) A :=
  (prod_comm ..).trans (prod_nil ..)

end Block
end OAI.NumberTheory.EllipticRank.Gems
