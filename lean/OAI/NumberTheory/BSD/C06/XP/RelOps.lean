module

public import OAI.NumberTheory.BSD.C06.XP.Pre
public import OAI.NumberTheory.BSD.C06.XP.BinaryOps
public import OAI.NumberTheory.BSD.C06.XP.RelBasic
import OAI.NumberTheory.BSD.Cat.NaryLink

/-! Compatibility of XP operations with links. -/

public section

namespace OAI.NumberTheory.BSD.LexMod
open ShaFiniteness Stage AG

variable {C D : Stage} [C.Tensor] [D.Tensor]
variable {P : AddFun C D} [P.LExact]
variable {T T' : LexChart}

namespace XP
variable {ι : Type} [Finite ι] {S S' : ι → LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X} {p' : ∀ i, AG.Hom T'.X (S' i).X}
variable {c : ∀ i, (S i).Pre (S' i)} {d : T.Pre T'}
variable {F : ∀ i, LexMod (S' i) C} {F' : ∀ i, LexMod (S' i) D}
variable {H : LexMod T' C} {H' : LexMod T' D}

@[xfer] theorem Rel.pre [P.Monoidal] {x : XP p' F H} {y : XP p' F' H'}
    {l : ∀ i, Link P (F i) (F' i)} {m : Link P H H'}
    (h : Rel l m x y) (b : PreSplit p p' c d) :
    Rel (fun i => (l i).pre (c i)) (m.pre d) (x.pre b) (y.pre b) :=
  fun _ => h.via ..

end XP

namespace XP₂
variable {S S' : Bool → LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X} {p' : ∀ i, AG.Hom T'.X (S' i).X}
variable {c : ∀ i, (S i).Pre (S' i)} {d : T.Pre T'}
variable {F : LexMod (S' false) C} {F' : LexMod (S' false) D}
variable {G : LexMod (S' true) C} {G' : LexMod (S' true) D}
variable {H : LexMod T' C} {H' : LexMod T' D}
variable {x : XP₂ (p' false) (p' true) F G H} {y : XP₂ (p' false) (p' true) F' G' H'}

theorem PairRel.pre {Q R : AddFun C D} [Q.LExact] [R.LExact] {a : P.Pairing Q R}
    {l : Link Q F F'} {r : Link R G G'} {m : Link P H H'}
    (h : PairRel a l r m x y) (b : PreSplit p p' c d) :
    PairRel a (l.pre (c false)) (r.pre (c true)) (m.pre d) (x.pre b) (y.pre b) := by
  intro U V
  rw [pre_iso, pre_iso]
  exact h.via ..

@[xfer] theorem Rel.pre [P.Monoidal] {l : Link P F F'} {r : Link P G G'} {m : Link P H H'}
    (h : Rel l r m x y) (b : PreSplit p p' c d) :
    Rel (l.pre (c false)) (r.pre (c true)) (m.pre d) (x.pre b) (y.pre b) :=
  by
    intro U V
    rw [pre_iso, pre_iso]
    exact h.via ..

end XP₂
end OAI.NumberTheory.BSD.LexMod

namespace OAI.NumberTheory.BSD.LexMod
open ShaFiniteness Stage AG

variable {C D : Stage} [C.Tensor] [D.Tensor] {P : AddFun C D} [P.LExact] [P.Monoidal]
variable {T : LexChart} {ι : Type} [Finite ι]

namespace XP
variable {R : ι → LexChart} {p : ∀ i, AG.Hom T.X (R i).X}
variable {G : ∀ i, LexMod (R i) C} {G' : ∀ i, LexMod (R i) D} {H : LexMod T C} {H' : LexMod T D}
variable {x : XP p G H} {x' : XP p G' H'} {l : ∀ i, Link P (G i) (G' i)} {m : Link P H H'}

@[xfer] theorem Rel.castProj (w : Rel l m x x') (p') (h : p' = p) :
    Rel l m (x.castProj p' h) (x'.castProj p' h) := by
  cases h
  exact w

variable {κ : ι → Type} [∀ i, Finite (κ i)] {S : Sigma κ → LexChart}
variable {q : ∀ i j, AG.Hom (R i).X (S ⟨i,j⟩).X}
variable {F : ∀ z, LexMod (S z) C} {F' : ∀ z, LexMod (S z) D}
variable {y : ∀ i, XP (q i) (fun j => F ⟨i,j⟩) (G i)}
variable {y' : ∀ i, XP (q i) (fun j => F' ⟨i,j⟩) (G' i)}

@[xfer] theorem Rel.flatten (w : Rel l m x x') (r) (n : ∀ z, Link P (F z) (F' z))
    (v : ∀ i, Rel (fun j => n ⟨i,j⟩) (l i) (y i) (y' i))
    (h) : Rel n m (x.flatten r F y h) (x'.flatten r F' y' h) := by
  intro U
  rw [flatten_iso, flatten_iso]
  exact (w.via _ _ _).trans ((AddFun.Link.relIso.tensor
    (fun i => (v i).iso (fun j => U ⟨i,j⟩))).trans
    (AddFun.Link.rel_tensorSigma (fun z => (n z).link (U z))).symm)

end XP

namespace XP₂
variable {R S : LexChart} {p : AG.Hom T.X R.X} {q : AG.Hom T.X S.X}
variable {F : LexMod R C} {G : LexMod S C} {H : LexMod T C}
variable {F' : LexMod R D} {G' : LexMod S D} {H' : LexMod T D}
variable {x : XP₂ p q F G H} {x' : XP₂ p q F' G' H'}
variable {l : Link P F F'} {k : Link P G G'} {m : Link P H H'}

@[xfer] theorem Rel.swap (w : Rel l k m x x') : Rel k l m x.swap x'.swap := by
  intro U V
  rw [swap_iso, swap_iso]
  exact (w.via V U _ _).trans ((l.link V).rel_braid (k.link U))

theorem rel_swap : Rel k l m x.swap x'.swap ↔ Rel l k m x x' :=
  ⟨fun h => by simpa only [swap_swap] using h.swap, .swap⟩

variable {κ : Type} [Finite κ] {L : ι ⊕ κ → LexChart}
variable {u : ∀ i, AG.Hom R.X (L (.inl i)).X} {v : ∀ j, AG.Hom S.X (L (.inr j)).X}
variable {M : ∀ z, LexMod (L z) C}
variable {M' : ∀ z, LexMod (L z) D}
variable {y : XP u (fun i => M (.inl i)) F} {z : XP v (fun j => M (.inr j)) G}
variable {y' : XP u (fun i => M' (.inl i)) F'} {z' : XP v (fun j => M' (.inr j)) G'}

@[xfer] theorem Rel.combine (w : Rel l k m x x') (r) (n : ∀ t, Link P (M t) (M' t))
    (wl : XP.Rel (fun i => n (.inl i)) l y y')
    (wr : XP.Rel (fun j => n (.inr j)) k z z')
    (hu hv) : XP.Rel n m (x.combine r M y z hu hv) (x'.combine r M' y' z' hu hv) := by
  intro U
  rw [combine_iso, combine_iso]
  exact (w.via _ _ _ _).trans (((wl.iso (fun i => U (.inl i))).tens
    (wr.iso (fun j => U (.inr j)))).trans
    (AddFun.Link.rel_tensorSum (fun t => (n t).link (U t))).symm)

end XP₂
end OAI.NumberTheory.BSD.LexMod
