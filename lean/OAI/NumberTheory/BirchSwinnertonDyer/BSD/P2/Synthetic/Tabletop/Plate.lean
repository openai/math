module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Tabletop.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Rep.Cert.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.BoxWide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Extension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Scalar.Widen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
open _root_.CategoryTheory CategoryTheory Limits SharedCat MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C] [Abelian C] [Length C]
    [MonoidalCategory C] [TensorExact C]
variable {W : Wire C} {f : ℝ} {A I J K : Type}

open Test Box Log
namespace Tabletop

variable {D : Type*} [Category* D] [Abelian D] [Length D]
variable [Length.Complete C] [SymmetricCategory C]
variable (t : Tabletop W f A D)

attribute [local instance] Abelian.hasFiniteBiproducts

open Rect _root_.CategoryTheory.Functor CategoryTheory.Functor

variable [Length.Multiplicative C]

abbrev dots := t.cert.rectangular Seam

lemma pos_H : 0 < mass Pole.H := by change 0 < Pole.H.width; simp

structure Plate where
  X : Scalar (WideLayout A Seam pos_H.le) (coarse _) t.bench.M
  frame {I : Type} [Finite I] (k : AxBlock A I) :
    IsProjectiveFrame 0 0 FrameRule (X.wide k)
  ribbon : (t.dots.restrict (wideRect_le_rect pos_H.le)).Eqv
    (X.restrict (wideRect_le_wide pos_H.le))

variable [Length.Complete D]

lemma input (d) : SharpInputs t.dots ((lab t.B).eval d) := by
  intro k
  let v := t.bench.view k
  have eq : factor Bool (mass Pole.H) = (f ^ Nat.card Bool)⁻¹ * (f*f) := by
    rw [factor_bool, show mass Pole.H = 1 by change Pole.H.width = 1; simp,
      show Nat.card Bool = 2 by simp, sq, inv_mul_cancel₀ (mul_ne_zero t.ready.pos.ne'
        t.ready.pos.ne')]
    simp
  rw [eq]
  apply sharp_after t.ready.sharp v.F _ v.len_eq
  exact isoWhiskerLeft pairBox_mono.functor
    (isoWhiskerLeft (window_mono k).functor (t.rep.native.iso (Raw.frame _)) ≪≫ v.iso.symm) ≪≫
    isoWhiskerRight (rectSquare W (.refl Bool)) _

theorem cook [Infinite A] : Nonempty t.Plate := by
  obtain ⟨_,sound⟩ := t.bench.sound
  obtain ⟨Y,⟨e⟩,yn,out⟩ :=
    extend_pair t.dots (t.cert.law _) pos_H sound (fun d => (t.input d).pair)
  obtain ⟨X,⟨g⟩,frame,_⟩ :=
    Scalar.widen _ pos_H sound (nullData yn out t.input pos_H.le)
  exact ⟨⟨X,(fun k => X.isProjectiveFrame k),(e.symm.restrict (wideRect_le_rect _)).trans
    (g.symm.restrict (wideRect_le_wideNull _))⟩⟩

end Tabletop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
