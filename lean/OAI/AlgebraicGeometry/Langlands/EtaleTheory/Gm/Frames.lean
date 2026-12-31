module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafCocycle
public import OAI.NumberTheory.Langlands.AG.LinePic
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.FrameMul

/-! # Frame cocycles -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space QC Function

variable {S T : Site} {X Y U V : Spc}
variable {A B : CommAlgCat.{0} ℤ} {L M : Line X} {P : Family X} {Q : Family Y}

namespace Gm

/-- A trivialization of `L` over `f`, with an evaluation API allowing
change of point by equality. -/
structure Window (L : Line X) (f : U ⟶ X) where
  get {A : _} {x : X A} (y : U A) (h : f.app y = x) : L.Frame x
  natural {A B : _} {x : X A} {x' : X B} {y : U A} {y' : U B}
    (φ : A ⟶ B) (g : U.map φ y = y') (hx hx' h) :
      (get (x := x) y hx).map φ h = get (x := x') y' hx'

namespace Window

variable {u : U ⟶ X}
open Line.Frame

def ofFrame (e : ∀ {A} (y : U A), L.Frame (u.app y))
    (he : ∀ {A B} (φ : A ⟶ B) (y : U A),
      (e y).map φ (u.naturality φ y).symm = e _) :
    Window L u where
  get y h := h ▸ e y
  natural φ g hx hx' h := by subst g hx hx'; exact he φ _

def ofIso (e : (QC.pull u).obj L.sheaf ≅ unit U) : Window L u :=
  ofFrame (fun y => ⟨{
    toLinearMap := e.hom.appL y
    invFun := e.inv.app y
    left_inv := QC.inv_hom_app e y
    right_inv := QC.hom_inv_app e y }⟩)
    (fun φ y => Line.Frame.ext _ _ (by
      rw [vec_map]
      exact (e.inv.naturality φ rfl 1).symm.trans
        (congrArg (e.inv.app _) (map_one φ.hom))))

lemma natural_vec (e : Window L u) {x : X A} {x' : X B} {y : U A} {y' : U B}
    (φ : A ⟶ B) (g : U.map φ y = y') (hx hx' h) :
    L.sheaf.map φ h (e.get (x := x) y hx).vec = (e.get (x := x') y' hx').vec := by
  rw [← vec_map, e.natural φ g hx hx']

def along {v : V ⟶ Y} {f : Y ⟶ X} (e : Window L u)
    (g : V ⟶ U) (h : g ≫ u = v ≫ f) : Window (L.pull f) v where
  get y hy := (e.get (g.app y) ((congrArg (·.app y) h).trans (congrArg f.app hy))).pull f
  natural φ k _ _ _ := Line.Frame.ext _ _ (by
    rw [vec_map]
    exact e.natural_vec φ ((g.naturality φ _).symm.trans (congrArg g.app k)) ..)

def res {v : V ⟶ X} (e : Window L u) (g : V ⟶ U) (h : g ≫ u = v) : Window L v where
  get y hy := e.get (g.app y) ((congrArg (·.app y) h).trans hy)
  natural φ k _ _ _ := e.natural φ ((g.naturality φ _).symm.trans (congrArg g.app k)) ..

def mul (e : Window L u) (d : Window M u) : Window (L.mul M) u where
  get y h := (e.get y h).mul (d.get y h)
  natural φ g hx hx' _ := by rw [mul_map, e.natural φ g hx hx', d.natural φ g hx hx']

def transport (e : Window L u) (f : L.sheaf ≅ M.sheaf) : Window M u where
  get y h := (e.get y h).transport f
  natural φ g hx hx' _ := Line.Frame.ext _ _ (by
    rw [vec_map, vec_transport, vec_transport, ← f.hom.naturality, e.natural_vec φ g hx hx'])

def factor (e d : Window L u) : Func U where
  eval y := (e.get y rfl).coeff (d.get y rfl).vec
  naturality {_ _ y _} φ h := by
    subst h
    change φ _ = _
    have hn := (u.naturality φ y).symm
    rw [← coeff_map (h := hn), e.natural φ rfl rfl rfl, d.natural_vec φ rfl rfl rfl]

lemma factor_swap (e d : Window L u) : e.factor d * d.factor e = 1 :=
  Func.ext fun _ y => coeff_mul_coeff (e.get y rfl) _

def ratio (e d : Window L u) : Section U :=
  .ofMul ⟨e.factor d, d.factor e, factor_swap .., factor_swap ..⟩

end Window

structure Frames (L : Line X) (P : Family X) where
  win : ∀ i, Window L (P.u i)

namespace Frames

variable {u : U ⟶ X}

def slice (E : Frames L P) (s : P.Slice u) : Window L u :=
  (E.win _).res s.map s.over

def along (E : Frames L P) {f : Y ⟶ X} (g : Q.Hom P f) : Frames (L.pull f) Q :=
  ⟨fun i => (E.win _).along _ (g.over i)⟩

def mul (E : Frames L P) (D : Frames M P) : Frames (L.mul M) P :=
  ⟨fun i => (E.win i).mul (D.win i)⟩

def transport (E : Frames L P) (f : L.sheaf ≅ M.sheaf) : Frames M P :=
  ⟨fun i => (E.win i).transport f⟩

open Line.Frame

lemma coc {x : X A} (a b c : L.Frame x) :
    a.coeff b.vec * b.coeff c.vec = a.coeff c.vec := by
  rw [mul_comm, ← a.coeff_smul, b.coeff_smul_vec]

lemma ext {r s : Section X}
    (h : ∀ (A) (x : X A), (eval x r).toMul.val = (eval x s).toMul.val) : r = s :=
  Gm.ext fun _ x => Additive.toMul.injective (Units.ext (h _ x))

def cocycle (E : Frames L P) : (Gm X).Cocycle P where
  val s t := (E.slice s).ratio (E.slice t)
  natural _ _ _ := rfl
  cocycle s t v := ext fun _ y => coc ((E.slice s).get y rfl)
    ((E.slice t).get y rfl) ((E.slice v).get y rfl)

lemma eval_cocycle (E : Frames L P) (s t : P.Slice u) (y : U A) :
    (eval y (E.cocycle.val s t)).toMul.val =
      ((E.slice s).get y rfl).coeff ((E.slice t).get y rfl).vec := rfl

lemma along_cocycle (E : Frames L P) {f : Y ⟶ X} (g : Q.Hom P f) :
    (E.along g).cocycle = E.cocycle.pull g := rfl

lemma mul_cocycle (E : Frames L P) (D : Frames M P) :
    (E.mul D).cocycle = E.cocycle + D.cocycle := by
  apply Psh.Cocycle.ext
  funext U u s t
  refine ext fun _ y => ?_
  let a := fun v : P.Slice u => (E.slice v).get y rfl
  let b := fun v : P.Slice u => (D.slice v).get y rfl
  change ((a s).mul (b s)).coeff ((a t).mul (b t)).vec = _
  rw [vec_mul, coeff_mul]
  rfl

lemma transport_cocycle (E : Frames L P) (f : L.sheaf ≅ M.sheaf) :
    (E.transport f).cocycle = E.cocycle := by
  apply Psh.Cocycle.ext
  funext U u s t
  refine ext fun _ y => ?_
  let a := fun v : P.Slice u => ((E.slice v).get y rfl).transport f
  change (a s).coeff (a t).vec = _
  unfold a
  rw [vec_transport, coeff_transport, QC.inv_hom_app]
  rfl

end Frames
end Gm
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
