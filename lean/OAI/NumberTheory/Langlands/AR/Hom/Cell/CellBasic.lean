module

public import OAI.NumberTheory.Langlands.AR.Hom.HomBasic
public import OAI.NumberTheory.Langlands.AR.Basic

/-!
# Vertical composition and whiskering of arithmetic cells
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Hom.Cell

open scoped Ac

variable {I : Type} {n : I → ℝ} {R S T : AR n}

section Paste

variable {A B : Ac}

theorem paste {X Y Z X' Y' Z' : A}
    {f : Mor X Y} {g : Mor Y Z} {f' : Mor X' Y'} {g' : Mor Y' Z'}
    {a : Mor X X'} {b : Mor Y Y'} {c : Mor Z Z'}
    (h : a ≫ₐ f' = f ≫ₐ b) (k : b ≫ₐ g' = g ≫ₐ c) :
    a ≫ₐ f' ≫ₐ g' = (f ≫ₐ g) ≫ₐ c := by
  rw [← Mor.seq_assoc, h, Mor.seq_assoc, k, Mor.seq_assoc]

theorem map_square (P : AF A B) {X Y X' Y' : A}
    {f : Mor X Y} {f' : Mor X' Y'} {a : Mor X X'} {b : Mor Y Y'}
    (h : a ≫ₐ f' = f ≫ₐ b) :
    P.map a ≫ₐ P.map f' = P.map f ≫ₐ P.map b := by
  rw [← AF.map_seq, ← AF.map_seq, h]

end Paste

variable {F G H : Hom R S}

@[instance_reducible]
def seq (p : F.Cell G) (q : G.Cell H) : F.Cell H where
  row := p.row.seq q.row
  gen := p.gen.seq q.gen
  loc v := (p.loc v).seq (q.loc v)
  gen_sq X := by
    rw [AT.seq_app, AT.seq_app, AF.map_seq]
    exact (paste (p.gen_sq X).symm (q.gen_sq X).symm).symm
  loc_sq v X a b := by
    rw [AT.seq_app, AT.seq_app, ← winAt_map, AF.map_seq]
    exact (paste (p.loc_sq v X a b).symm (q.loc_sq v X a b).symm).symm

@[instance_reducible]
def pre (P : Hom T R) (p : F.Cell G) : (P.seq F).Cell (P.seq G) where
  row := p.row.pre P.row
  gen := p.gen.pre P.gen
  loc v := (p.loc v).pre (P.loc v)
  gen_sq X := paste (p.gen.natural (P.genIso X).hom).symm (p.gen_sq (P.row X))
  loc_sq v X a b := paste ((p.loc v).natural (P.winIso v X a b).hom).symm (p.loc_sq v (P.row X) a b)

@[instance_reducible]
def post (p : F.Cell G) (P : Hom S T) : (F.seq P).Cell (G.seq P) where
  row := p.row.post P.row
  gen := p.gen.post P.gen
  loc v := (p.loc v).post (P.loc v)
  gen_sq X := paste (map_square P.gen (p.gen_sq X)) (P.genIso_nat (p.row.app X))
  loc_sq v X a b :=
    paste (map_square (P.loc v) (p.loc_sq v X a b)) (P.winIso_nat v a b (p.row.app X))

end OAI.NumberTheory.Langlands.AR.Hom.Cell
