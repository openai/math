module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Day
public import OAI.NumberTheory.Langlands.Price.JPActs.Layers
public import OAI.NumberTheory.Langlands.TriAc
public import OAI.NumberTheory.Langlands.Wires.Window

/-! # Active/passive interface for the static JP estimate -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Double
open _root_.CategoryTheory Diagonal
open Depths
open scoped Ac

/-- Active window functor; passive endofunctors for wires. -/
structure Frame (D : Cloud) (t : ℝ) (C : TriCat.{0}) where
  L : AF (Win D.C t) C.ac
  T : D.N → (C ⥤ C)
  iso (X V : D.N) : C.unpack (L (D.W.panel t (X ⊗ₒ V))) ≅
      (T V).obj (C.unpack (L (D.W.panel t X)))

namespace Frame

variable {D : Cloud} {t : ℝ} {C : TriCat.{0}} (F : Frame D t C)

def obj (X : D.N) : C := C.unpack (F.L (D.W.panel t X))

def act {X Y : D.N} (f : D.W.Mat X Y) : F.obj X ⟶ F.obj Y :=
  (F.L.map (D.W.paneCoeff le_rfl f)).untri

def boost (V : D.N) {Y : D.N} {Z : C} (u : F.obj Y ⟶ Z) :
    F.obj (Y ⊗ₒ V) ⟶ (F.T V).obj Z :=
  (F.iso Y V).hom ≫ (F.T V).map u


structure Sound (P : Price C) (w : C → ℝ) (k : ℝ) : Prop where
  short {X Y Z : Win D.C t} {f : Mor X Y} {g : Mor Y Z} : ShortExactA f g →
    C.tri (F.L.map f).untri (F.L.map g).untri
  narrow (X) : P.Icc (-1/8) (1/8) (C.unpack (F.L X))
  mass (X) : P.mass (C.unpack (F.L X)) ≤ k/t * len _ X
  acts (V) : P.JPActs w (F.T V) (D.W.rank V)
  left {X Y} (f : D.W.Mat X Y) (V) :
    F.act (D.R.active.wr f V) ≫ (F.iso Y V).hom =
      (F.iso X V).hom ≫ (F.T V).map (F.act f)
  right {V W} (f : D.W.Mat V W) (h : D.R.stored.Supports ⊥ f) :
    ∃ τ : F.T V ⟶ F.T W, ∀ X,
      F.act (D.R.active.wl X f) ≫ (F.iso X W).hom =
        (F.iso X V).hom ≫ τ.app (F.obj X)

end Frame

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Double
