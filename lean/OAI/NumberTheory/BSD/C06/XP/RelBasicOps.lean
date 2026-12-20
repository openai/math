module

public import OAI.NumberTheory.BSD.C06.XP.BasicOps
public import OAI.NumberTheory.BSD.C06.XP.RelDefs
import OAI.NumberTheory.BSD.C06.Lex.Push
import OAI.NumberTheory.BSD.Cat.NaryLink

/-! Compatibility of basic XP operations with links. -/

public section

namespace OAI.NumberTheory.BSD.LexMod
open ShaFiniteness Stage AG

variable {C D : Stage} [C.Tensor] [D.Tensor] {T : LexChart}
variable {P : AddFun C D} [P.LExact] [P.Monoidal]

section bool
variable {S : Bool → LexChart} {p : ∀ i, AG.Hom T.X (S i).X}
  {F : ∀ i, LexMod (S i) C} {G : ∀ i, LexMod (S i) D}
  {H : LexMod T C} {K : LexMod T D}
  {l : ∀ i, Link P (F i) (G i)} {m : Link P H K}

@[xfer] theorem XP.Rel.bool {x : XP p F H} {y : XP p G K} (h : Rel l m x y) :
    XP₂.Rel (l false) (l true) m x.bool y.bool := by
  intro U V
  rw [x.bool_iso (Bool.rec U V), y.bool_iso (Bool.rec U V)]
  exact (m.rel_homIso _).symm.trans ((h _).trans (AddFun.Link.rel_tensorBool _))

@[xfer] theorem XP₂.Rel.ofBool (p : ∀ i, AG.Hom T.X (S i).X)
    (l : ∀ i, Link P (F i) (G i))
    {x : XP₂ (p false) (p true) (F false) (F true) H}
    {y : XP₂ (p false) (p true) (G false) (G true) K}
    (h : Rel (l false) (l true) m x y) :
    XP.Rel l m (XP.ofBool p F H x) (XP.ofBool p G K y) := by
  intro U
  rw [XP.ofBool_iso, XP.ofBool_iso]
  exact (m.rel_homIso _).trans ((h _ _).trans (AddFun.Link.rel_tensorBool _).symm)

theorem XP.rel_bool {x : XP p F H} {y : XP p G K} :
    XP₂.Rel (l false) (l true) m x.bool y.bool ↔ Rel l m x y :=
  ⟨fun h => by
    simpa only [ofBool_bool] using h.ofBool p l,
   fun h => h.bool⟩

end bool

namespace XP₂
variable {S R : LexChart} {p : AG.Hom T.X S.X} {q : AG.Hom T.X R.X}
  {F : LexMod S C} {G : LexMod R C} {H : LexMod T C}
  {F' : LexMod S D} {G' : LexMod R D} {H' : LexMod T D}
  {l : Link P F F'} {r : Link P G G'} {m : Link P H H'}
  {x : XP₂ p q F G H} {y : XP₂ p q F' G' H'}

theorem rel_toBool :
    XP.Rel (Bool.rec l r) m x.toBool y.toBool ↔ Rel l r m x y := by
  rw [← XP.rel_bool, bool_toBool, bool_toBool]

@[xfer] theorem Rel.toBool (h : Rel l r m x y) :
    XP.Rel (Bool.rec l r) m x.toBool y.toBool :=
  rel_toBool.mpr h

end XP₂

namespace XP
variable {ι κ : Type} [Finite ι] [Finite κ]
  {S : ι → LexChart} {p : ∀ i, AG.Hom T.X (S i).X}
  {F : ∀ i, LexMod (S i) C} {G : ∀ i, LexMod (S i) D}
  {H : LexMod T C} {K : LexMod T D}
  {l : ∀ i, Link P (F i) (G i)} {m : Link P H K}

variable (e : κ ≃ ι)

@[xfer] theorem Rel.reindex {x : XP p F H} {y : XP p G K} (h : Rel l m x y) :
    Rel (fun j => l (e j)) m (x.reindex e) (y.reindex e) := by
  have surj : Function.Surjective (fun U : ∀ i, (S i).Obj => fun j => U (e j)) :=
    (Equiv.piCongrLeft (fun i => (S i).Obj) e).symm.surjective
  intro U
  obtain ⟨U,rfl⟩ := surj U
  rw [reindex_iso, reindex_iso]
  exact (m.rel_homIso _).trans ((h U).trans (AddFun.Link.rel_tensorEquiv e _).symm)

section
variable (p l)

@[xfer] theorem Rel.unreindex {x : XP (fun j => p (e j)) (fun j => F (e j)) H}
    {y : XP (fun j => p (e j)) (fun j => G (e j)) K}
    (h : Rel (fun j => l (e j)) m x y) :
    Rel l m (XP.unreindex p F e x) (XP.unreindex p G e y) := by
  intro U
  rw [unreindex_iso, unreindex_iso]
  exact (m.rel_homIso _).symm.trans ((h (fun j => U (e j))).trans
    (AddFun.Link.rel_tensorEquiv e (fun i => (l i).link (U i))))

theorem rel_unreindex {x y} :
    Rel l m (unreindex p F e x) (unreindex p G e y) ↔ Rel (fun j => l (e j)) m x y :=
  ⟨fun h => by simpa only [reindex_unreindex] using h.reindex e, .unreindex p l e⟩
end

theorem rel_reindex {x : XP p F H} {y : XP p G K} :
    Rel (fun j => l (e j)) m (x.reindex e) (y.reindex e) ↔ Rel l m x y := by
  rw [← rel_unreindex p l e, unreindex_reindex, unreindex_reindex]

variable (p l)

@[xfer] theorem rel_empty [IsEmpty ι] {a : H.base ≅ₒ C.unit} {b : K.base ≅ₒ D.unit}
    (h : (m.link T.baseObj).relIso P.unitLink a b) :
    Rel l m (empty p F H a) (empty p G K b) := by
  intro U
  rw [empty_iso, empty_iso]
  exact (m.rel_homIso _).trans (h.trans (AddFun.Link.rel_tensorEmpty _).symm)

variable [Unique ι]

@[xfer] theorem rel_one (q : ∀ i, AG.Hom (S default).X (S i).X) (h : q default = .id _) :
    Rel l (l default) (one F q h) (one G q h) := by
  intro U
  rw [one_iso, one_iso]
  exact ((l default).rel_mapIsoObj _ _ _).trans (AddFun.Link.rel_tensorOne _).symm

end XP
end OAI.NumberTheory.BSD.LexMod
