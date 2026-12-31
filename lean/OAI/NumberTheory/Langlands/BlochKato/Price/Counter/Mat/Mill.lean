module

public import OAI.NumberTheory.Langlands.BlochKato.Price.PriceSite
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Mat.Axes

/-!
# Scalar site

Finite matrices, frame of columns; tensor and coherence act by the expected
maps on column vectors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical
variable {O : Type} [CommRing O]

namespace Mat

lemma left : Between (fun x => tensor e x) id (L (O := O)) Linv where
  fr x y := by
    apply ext_zip
    intro u v
    simp only [run_mul, tensor_zip, L_zip]
    have : run e u 0 = u 0 := by simp [run_e, cell_self]
    rw [this]
  fl x y := ext_zip (by simp)
  gr x y := ext_run (by simp)
  gl x y := by
    apply ext_run
    intro u
    have : run e (cell 0 : Vec O) = cell 0 := by simp [run_e, cell_self]
    simp [this]
  fg x y := ext_run (by simp [cell_self])
  gf x y := by
    apply ext_zip
    intro u v
    simp [run_e]

lemma right : Between (fun x => tensor x e) id (Rho (O := O)) Rinv where
  fr x y := by
    apply ext_zip
    intro u v
    simp only [run_mul, tensor_zip, Rho_zip]
    have : run e v 0 = v 0 := by simp [run_e, cell_self]
    rw [this]
  fl x y := ext_zip (by simp)
  gr x y := ext_run (by simp)
  gl x y := by
    apply ext_run
    intro u
    have : run e (cell 0 : Vec O) = cell 0 := by simp [run_e, cell_self]
    simp [this]
  fg x y := ext_run (by simp [cell_self])
  gf x y := by
    apply ext_zip
    intro u v
    simp [run_e]

lemma braid : Between (T := Mat O × Mat O)
    (fun x => tensor x.1 x.2) (fun x => tensor x.2 x.1)
    (fun x => B x.1 x.2) (fun x => B x.2 x.1) := by
  constructor <;> intro x y <;> exact ext_zip (by simp)

lemma assoc : Between (T := Mat O × Mat O × Mat O)
    (fun x => tensor (tensor x.1 x.2.1) x.2.2)
    (fun x => tensor x.1 (tensor x.2.1 x.2.2))
    (fun x => A x.1 x.2.1 x.2.2)
    (fun x => Ainv x.1 x.2.1 x.2.2) where
  fr _ _ := ext_zip₃ (by simp)
  fl _ _ := ext_zip₃ (by simp)
  gr _ _ := ext_zip₃' (by simp)
  gl _ _ := ext_zip₃' (by simp)
  fg _ _ := ext_zip₃' (by simp)
  gf _ _ := ext_zip₃ (by simp)

lemma pentagon {x y z w : Mat O} (a : Obj x) (b : Obj y) (c : Obj z) (d : Obj w) :
    tensor x (A y z w) * A x (tensor y z) w * tensor (A x y z) w =
    A x y (tensor z w) * A (tensor x y) z w :=
  ext_zip₄ (by simp [a.run_idem, b.run_idem, c.run_idem, d.run_idem])

lemma hexagon {x y z : Mat O} (a : Obj x) (b : Obj y) (c : Obj z) :
    A y z x * B x (tensor y z) * A x y z =
    tensor y (B x z) * A y x z * tensor (B x y) z :=
  ext_zip₃ (by simp [a.run_idem, b.run_idem, c.run_idem])

lemma triangle {x y : Mat O} (a : Obj x) (b : Obj y) :
    tensor x (L y) * A x e y = tensor (Rho x) y :=
  ext_zip₃ (by simp [run_e, cell_self, a.run_idem, b.run_idem])

variable (O)

abbrev site : Site O where
  R := Mat O
  Obj := Obj
  obj_zero := obj_zero
  idem := Obj.idem
  obj_add a b h _ := a.add b h
  units := units
  e := e
  t := tensor
  tt := tt
  obj_e := obj_e
  obj_t := Obj.tensor
  te := te
  L := L
  Linv := Linv
  Rho := Rho
  Rinv := Rinv
  B := B
  A := A
  Ainv := Ainv
  left := left
  right := right
  braid := braid
  assoc := assoc
  pentagon := pentagon
  hexagon := hexagon
  triangle := triangle
  Le := Le
  Re := Re
  Be := Be
  Ae := Ae

def frame : (site O).Frame where
  c j := piece j 0
  r j := piece 0 j
  ce j := show piece j 0 * piece 0 0 = (piece j 0 : Mat O) by simp [piece_mul]
  er j := show piece 0 0 * piece 0 j = (piece 0 j : Mat O) by simp [piece_mul]
  rc i j := piece_mul (O := O) 0 i j 0
  cr j := show Obj (piece j 0 * (piece 0 j : Mat O)) by simp [piece_mul, obj_piece]
  c0 := rfl
  r0 := rfl

end Mat

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
