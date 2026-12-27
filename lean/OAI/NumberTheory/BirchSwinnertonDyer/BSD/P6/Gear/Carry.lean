module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Scene.Anchor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Relocate

/-!
# Carrying gear and transfers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Stars BSD.SharedCat

namespace BSD.P6.Gear

variable {I G : Type} [LinearOrder I] [Group G]
  {u v w : Aster I G → Prop}
  {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  {X : Subtype u ⥤ C} {Y : Subtype v ⥤ D} {Z : Subtype w ⥤ E}
  {h : u ≤ v} {F F' : C ⥤ D}

namespace Move

/-- Same move, up to equality of functors. -/
structure Same (m : Move h F X Y) (m' : Move h F' X Y) : Prop where
  eq : F = F'
  compat : m.Compatible m' (eqToHom eq)

variable {m : Move h F X Y} {m' : Move h F' X Y}

omit [LinearOrder I] [Preadditive C] [Preadditive D]

lemma Same.of_eq {n : Move h F X Y} (e : m = n) : m.Same n := by
  subst e; exact ⟨rfl,fun _ => Category.id_comp _⟩

lemma Same.heq (s : m.Same m') : HEq m m' := by
  obtain ⟨rfl,c⟩ := s
  obtain ⟨i⟩ := m
  obtain ⟨i'⟩ := m'
  have : i' = i := Iso.ext (NatTrans.ext (by funext j; exact (Category.id_comp _).symm.trans (c j)))
  subst i'
  rfl


lemma Same.of_heq (e : F = F') (he : HEq m m') : m.Same m' := by
  subst e; exact Same.of_eq (eq_of_heq he)

lemma Same.refl (m : Move h F X Y) : m.Same m := Same.of_eq rfl

lemma Same.symm (s : m.Same m') : m'.Same m := of_heq s.eq.symm s.heq.symm

lemma Same.trans {F'' : C ⥤ D} {m'' : Move h F'' X Y}
    (s : m.Same m') (t : m'.Same m'') : m.Same m'' :=
  of_heq (s.eq.trans t.eq) (s.heq.trans t.heq)

omit [Preadditive E] in
lemma Same.horiz {V V' : D ⥤ E} {h' : v ≤ w}
    {n : Move h' V Y Z} {n' : Move h' V' Y Z}
    (s : m.Same m') (t : n.Same n') : (m.trans n).Same (m'.trans n') := by
  cases s.eq; cases t.eq; cases s.heq; cases t.heq
  exact Same.refl _

end Move

variable {A : Sample u} {A' : Sample v} {A'' : Sample w}
  {K : CochainComplex C ℤ} {K' : CochainComplex D ℤ} {K'' : CochainComplex E ℤ}

namespace Move

variable [F.Additive]

/-- Gear is transported. -/
structure Takes (m : Move h F X Y) (a : Gear X A K) (a' : Gear Y A' K') : Prop where
  sample : A.relax h = A'
  obj : CImage F K = K'
  heq : HEq (m.push a) a'


variable {m : Move h F X Y} {a : Gear X A K} {a' : Gear Y A' K'}

lemma takes_push (m : Move h F X Y) (a : Gear X A K) : m.Takes a (m.push a) :=
  ⟨rfl,rfl,.refl _⟩

lemma takes_refl (a : Gear X A K) : (refl X).Takes a a :=
  ⟨rfl,rfl,heq_of_eq (refl_push _)⟩

lemma Takes.same [F'.Additive] {m' : Move h F' X Y}
    (i : m.Takes a a') (s : m.Same m') : m'.Takes a a' := by
  cases s.eq
  cases s.heq
  exact i

variable {V : D ⥤ E} [V.Additive] {h' : v ≤ w}
  {n : Move h' V Y Z} {a'' : Gear Z A'' K''}

lemma Takes.trans_iff (i : m.Takes a a') :
    (m.trans n).Takes a a'' ↔ n.Takes a' a'' := by
  obtain ⟨rfl,rfl,k⟩ := i
  cases k
  constructor
  · rintro ⟨j,e,k⟩; rw [trans_push] at k; exact ⟨j,e,k⟩
  · rintro ⟨j,e,k⟩; exact ⟨j,e, by rw [trans_push]; exact k⟩

lemma Takes.trans (i : m.Takes a a') (j : n.Takes a' a'') : (m.trans n).Takes a a'' :=
  i.trans_iff.mpr j

lemma Takes.second (i : m.Takes a a') (j : (m.trans n).Takes a a'') : n.Takes a' a'' :=
  i.trans_iff.mp j

end Move


namespace Scene

variable [FDel C] [FDel D] [HasFastSums C] [HasFastSums D]
  [F.Additive] [PreservesDel F]
  {d d' : Base I G}
  {s : Scene d X} (t : Scene d' Y)
  {B : Sample u} {B' : Sample v}
  {L : CochainComplex C ℤ} {L' : CochainComplex D ℤ}
  {a : Gear X A K} {a' : Gear Y A' K'}
  {b : Gear X B L} {b' : Gear Y B' L'}
  {k : ℤ} {p : PMor k K K} {f : PMor k K L}
  {m : Move h F X Y}

lemma Anchor.carry (e : Enlarge d d')
    (i : m.Takes a a') (hp : s.Anchor a p) :
    t.Anchor a' (p.carry F i.obj i.obj) := by
  obtain ⟨rfl,rfl,k⟩ := i
  cases k
  exact hp.map t m e

lemma Transfer.carry (e : Enlarge d d')
    (i : m.Takes a a') (j : m.Takes b b') (hf : s.Transfer a b p f) :
    t.Transfer a' b' (p.carry F i.obj i.obj) (f.carry F i.obj j.obj) := by
  obtain ⟨rfl,rfl,k⟩ := i
  obtain ⟨rfl,rfl,l⟩ := j
  cases k; cases l
  exact hf.map t m e

end Scene
end BSD.P6.Gear

end OAI.NumberTheory.BirchSwinnertonDyer
