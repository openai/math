module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Desk.Gauge

/-!
# Tag position: reference vs sector
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Route

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common TruncPath
open scoped Analytic

open Interp

abbrev Tag (D : Desk) (m : ℕ+) := Image (ZMod m) D.d D.src D.src
abbrev Book (D : Desk) := Atlas D.XΩ D.d D.aΩ

variable {D : Desk} {T : Tower} {U : DivTable T} {m n : ℕ+}
    (B : Book D) (F : Along T B.system)

abbrev pos (γ : ArchSector) (x : D.Pose) (i : U.Index m) : Tag D m :=
  B.pos F (D.sect γ) (D.sect_src γ) x i

def ink (x : D.Pose) (i : U.Index m) : D.height.Frame :=
  D.frame (Image.loop_surj (pos B F 1 x i)).choose

lemma printed {v : D.XΩ.pts Ω} {x y : D.Pose} {γ : ArchSector} {i : U.Index n}
    (h : (m:ℕ) ∣ n) (hx : x.proj = D.spot 1 v) (hy : y.proj = D.spot γ v)
    (hi : B.tip F i = v) {g : Loop D.src} (hg : Image.loop g = pos B F γ y i) :
    D.H m (D.root_spot 1) (D.root_spot γ) * (D.frame g).mat.castInt (ZMod m) =
    (ink B F x (i.down h)).mat.castInt (ZMod m) * D.H m hx hy := by
  subst v
  unfold ink
  apply D.H_frame
  refine B.gal_pos F _ _ _ _ (i := i.down h) rfl (D.aimed hx) (D.aimed hy)
    (Image.loop_surj _).choose_spec ?_
  have k := B.pos_down F _ (D.sect_src γ) h (D.aimed hy)
  exact (Image.reduce_img h (Loop.arc g)).symm.trans ((congrArg (Image.reduce h) hg).trans k)


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Route
