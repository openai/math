module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Sounds

/-! Answers with high control. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

open _root_.Filter Lab Probe

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}
variable (x : Years K S) (U : UFrame I) (c : Seal.Mode) (F : Face) (m : S.Records)
variable {Z : Type}

variable {x U c F m} {wide : Qty → Prop} {R : Recipe U (x.lamp m) Z} {z : Z}
variable {G : Graph} {f : G.Map (program x U F m).seeds} {v : G.Obj} {J}
  {u : (showSeed x U c F m).obj (f.obj v) ⟶ J}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Stencil σ F} {r : ℝ} {a : Wheel x m d}

structure Reply (x : Years K S) (U : UFrame I) (c : Seal.Mode) (F : Face) (m : S.Records)
    (wide : Qty → Prop) (R : Recipe U (x.lamp m) Z) (z : Z)
    (s : Stencil σ F) (r : ℝ) (a : Wheel x m d)
    (f : G.Map (program x U F m).seeds) (v : G.Obj) {J}
    (u : (showSeed x U c F m).obj (f.obj v) ⟶ J) : Prop where
  ex : Probed x U c F m wide R z s r a f v u
  high : ((a.roll (program x U F m)).pre f).High
  far : ∀ᶠ t in probeHigh d, far x U F m wide a (f.obj v) t
  swell (t) : (a.roll (program x U F m)).live (f.obj v) t →
    let p := a.plate (program x U F m) (f.obj v) t
    ∃ w, Swell (x.machine m) (m.station U F) p.tag.width p.box p.tag.year a.stamp.mark w

theorem Sounds.reply (h : Sounds x U c F m wide R z)
    {b} (prod : (program x U F m).Production F.cone b)
    (val : a.Valid (program x U F m) s r f)
    (ent : s.route.Enters (orthant σ) F.cone)
    (hu : Bears x U c F m wide R z (f.obj v) u) :
    Reply x U c F m wide R z s r a f v u where
  ex := h.answers val hu
  high i := (h.broad.eventually val.calibrated ent prod (f.obj i)).mono (fun _ p => p.1)
  far := (h.broad.eventually val.calibrated ent prod (f.obj v)).mono (fun _ p => p.2)
  swell _ := swell prod val.calibrated.accepts val.toPlaced v

theorem Sounds.restrict (h : Sounds x U c F m wide R z)
    (f : G.Map (program x U F m).seeds) (v : G.Obj) {J}
    {u : (showSeed x U c F m).obj (f.obj v) ⟶ J}
    {b} (prod : (program x U F m).Production F.cone b)
    (val : a.Valid (program x U F m) s r (.id _))
    (ent : s.route.Enters (orthant σ) F.cone)
    (hu : Bears x U c F m wide R z (f.obj v) u) :
    Reply x U c F m wide R z s r a f v u :=
  h.reply prod ⟨val.toPlaced.pre f,val.calibrated⟩ ent hu

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
