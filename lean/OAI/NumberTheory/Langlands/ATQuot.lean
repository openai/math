module

public import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AFExact
public import OAI.NumberTheory.Langlands.ATBasic

/-!
# Cokernel of a natural transformation

Including a common quotient: cokernel of the pairing of two transformations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {D : Ac} {F G H : AF C D} {X Y : C}

namespace AT

variable [Abel D] (α : AT F G)

theorem sendsQuot (f : Mor X Y) :
    (G.map f).Sends (α.app X).range (α.app Y).range := by
  rintro _ ⟨x,rfl⟩
  rw [← Mor.seq_apply,← α.natural,Mor.seq_apply]
  exact ⟨_,rfl⟩

/-- Objectwise cokernel. -/
def quotAF : AF C D where
  obj X := (α.app X).range.quot
  map f := (α.sendsQuot f).onQuot
  map_aid X := (α.app X).range.proj_epic.cancel.mp (by rw [Mor.Sends.proj_onQuot]; simp)
  map_seq {X _ _} _ _ := (α.app X).range.proj_epic.cancel.mp (by
    rw [Mor.Sends.proj_onQuot,← Mor.seq_assoc _ (Mor.Sends.onQuot _),Mor.Sends.proj_onQuot,
      Mor.seq_assoc,Mor.Sends.proj_onQuot,G.map_seq,Mor.seq_assoc])
  map_add {X _} _ _ := (α.app X).range.proj_epic.cancel.mp (by
    rw [Mor.Sends.proj_onQuot,Mor.seq_add,Mor.Sends.proj_onQuot,Mor.Sends.proj_onQuot,
      G.map_add,Mor.add_seq])

/-- Quotient map. -/
def quotMap : AT G α.quotAF where
  app X := (α.app X).range.proj
  natural f := (α.sendsQuot f).proj_onQuot.symm

theorem quotEpic (X : C) : (α.quotMap.app X).Epic := (α.app X).range.proj_epic

theorem quotExact (X : C) : ExactA (α.app X) (α.quotMap.app X) := (α.app X).exact_range

theorem rightExact_quotAF [Abel C] (hF : F.RightExact) (hG : G.RightExact) :
    α.quotAF.RightExact := by
  intro X Y Z f g e hg
  obtain ⟨t,p⟩ := hG e hg
  have nat {X Y} (u : Mor X Y) (x) :
      α.quotAF.map u (α.quotMap.app X x) = α.quotMap.app Y (G.map u x) := by
    rw [← Mor.seq_apply,← α.quotMap.natural,Mor.seq_apply]
  constructor
  · intro y
    constructor
    · obtain ⟨y,rfl⟩ := α.quotEpic Y y
      rw [nat,α.quotExact Z]
      rintro ⟨z,hz⟩
      obtain ⟨w,rfl⟩ := hF.map_epic hg z
      rw [← Mor.seq_apply,α.natural,Mor.seq_apply] at hz
      have : G.map g (y - α.app Y w) = 0 := by rw [Mor.map_sub,hz,sub_self]
      obtain ⟨x,hx⟩ := (t _).mp this
      refine ⟨_, (nat f x).trans ?_⟩
      rw [hx,Mor.map_sub,(α.quotExact _ _).mpr ⟨w,rfl⟩,sub_zero]
    · rintro ⟨x,rfl⟩
      rw [← Mor.seq_apply,← α.quotAF.map_seq,e.seq_eq_zero,α.quotAF.map_zero,Mor.zero_apply]
  · intro z
    obtain ⟨z,rfl⟩ := α.quotEpic Z z
    obtain ⟨y,rfl⟩ := p z
    exact ⟨_,nat g y⟩

end AT

/-- Sum target, objectwise. -/
@[instance_reducible] def AF.bipTwo (F G : AF C D) : AF C D where
  obj X := bip (F X) (G X)
  map f := bip.map (F.map f) (G.map f)
  map_aid X := by simp
  map_seq f g := by rw [F.map_seq,G.map_seq,bip.map_seq_map]
  map_add f g := by apply bip.ext_in <;> simp [Mor.seq_add,Mor.add_seq]

@[simp] theorem AF.bipTwo_obj (F G : AF C D) (X : C) :
    F.bipTwo G X = bip (F X) (G X) := rfl
@[simp] theorem AF.bipTwo_map (F G : AF C D) (f : Mor X Y) :
    (F.bipTwo G).map f = bip.map (F.map f) (G.map f) := rfl

theorem AF.RightExact.bipTwo [Abel C] [Abel D] (hF : F.RightExact) (hG : G.RightExact) :
    (F.bipTwo G).RightExact := by
  intro X Y Z f g e hg
  obtain ⟨ef,p⟩ := hF e hg
  obtain ⟨eg,q⟩ := hG e hg
  constructor
  · intro y
    constructor
    · intro h
      obtain ⟨x,hx⟩ := (ef (bip.fst.act y)).mp (by
        simpa using congrArg (fun z => bip.fst.act z) h)
      obtain ⟨x',hx'⟩ := (eg (bip.snd.act y)).mp (by
        simpa using congrArg (fun z => bip.snd.act z) h)
      exact ⟨bip.pair x x',by simp [hx,hx']⟩
    · rintro ⟨x,rfl⟩
      rw [← Mor.seq_apply,← AF.map_seq,e.seq_eq_zero,AF.map_zero,Mor.zero_apply]
  · intro z
    obtain ⟨x,hx⟩ := p (bip.fst.act z)
    obtain ⟨x',hx'⟩ := q (bip.snd.act z)
    exact ⟨bip.pair x x',by simp [hx,hx']⟩

namespace AT

variable (α : AT F G) (β : AT F H)

/-- Pair of transformations. -/
def bipTwo : AT F (G.bipTwo H) where
  app X := bip.lift (α.app X) (β.app X)
  natural f := by apply bip.ext_in <;> simp [natural]

variable [Abel D]

def pairQuotLeft : AT G (α.bipTwo β).quotAF :=
  let i : AT G (G.bipTwo H) := ⟨fun _ => bip.inl,fun _ => (bip.inl_map ..).symm⟩
  i.seq (α.bipTwo β).quotMap

def pairQuotRight : AT H (α.bipTwo β).quotAF :=
  let i : AT H (G.bipTwo H) := ⟨fun _ => bip.inr,fun _ => (bip.inr_map ..).symm⟩
  i.seq (α.bipTwo β).quotMap

theorem pairQuotLeft_epic (e : (β.app X).Epic) :
    ((α.pairQuotLeft β).app X).Epic := by
  let γ := α.bipTwo β
  intro z
  obtain ⟨z,rfl⟩ := γ.quotEpic _ z
  obtain ⟨x,hx⟩ := e (bip.snd.act z)
  let v : El (bip (G X) (H X)) := z - γ.app X x
  have hv : bip.inl.act (bip.fst.act v) = v := by
    apply bip.el_ext
    · simp
    · simp [v,γ,bipTwo,hx]
  refine ⟨bip.fst.act v,?_⟩
  change (bip.inl ≫ₐ γ.quotMap.app X).act _ = _
  rw [Mor.seq_apply,hv]
  rw [show v = z - γ.app X x from rfl,Mor.map_sub,(γ.quotExact _ _).mpr ⟨x,rfl⟩,sub_zero]

theorem pairQuotRight_epic (e : (α.app X).Epic) :
    ((α.pairQuotRight β).app X).Epic := by
  let γ := α.bipTwo β
  intro z
  obtain ⟨z,rfl⟩ := γ.quotEpic _ z
  obtain ⟨x,hx⟩ := e (bip.fst.act z)
  let v : El (bip (G X) (H X)) := z - γ.app X x
  have hv : bip.inr.act (bip.snd.act v) = v := by
    apply bip.el_ext
    · simp [v,γ,bipTwo,hx]
    · simp
  refine ⟨bip.snd.act v,?_⟩
  change (bip.inr ≫ₐ γ.quotMap.app X).act _ = _
  rw [Mor.seq_apply,hv]
  rw [show v = z - γ.app X x from rfl,Mor.map_sub,(γ.quotExact _ _).mpr ⟨x,rfl⟩,sub_zero]

end AT
end OAI.NumberTheory.Langlands
