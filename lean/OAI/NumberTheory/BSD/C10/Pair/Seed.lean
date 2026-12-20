module
public import OAI.NumberTheory.BSD.C10.Pair.Noise
public import OAI.NumberTheory.BSD.C10.Stage.Power
public import OAI.NumberTheory.BSD.C10.Pair.Kernel
public import OAI.NumberTheory.BSD.C10.DSL.FormulaLaws
import OAI.NumberTheory.BSD.C10.DSL.Squares
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Transport External

namespace OAI.NumberTheory.BSD.C10.Formula

/-- Formula for the kernel on all groups. -/
def kernel (e : Engine) (C : Cfg) (E : e.External) (η : ℝ) :
    Formula e C E :=
  exitComap C.allFace (.perm e.a _ η) ⊥

variable {e : Engine} [FormulaLaws] [e.Coherent]
variable {A C D : Cfg}

theorem eval_kernel (u : C.Hom D) (E : e.External) (η : ℝ) :
    (kernel e C E η).eval u = e.kernel u η ⊗ₛₓ ⊤ := by
  let g := D.removeFace u.pack
  obtain ⟨_,s⟩ := C.allFace.exists_sq_right g u rfl
  rw [kernel, eval_exitComap s, eval_bot, e.kernel_eq u g rfl]
  ext i : 1
  simp [extproj, Engine.exitRFin, Obj.Hom.passR, Obj.Hom.ker_comp]

theorem tr_kernel (f : A.Hom C) (hf : f.pack.Bij) (E : e.External) (η : ℝ) :
    (kernel e A E η).tr f = kernel e C E η := by
  ext _ g : 1
  rw [eval_tr, eval_kernel, eval_kernel, e.kernel_relabel f hf]

end OAI.NumberTheory.BSD.C10.Formula

namespace OAI.NumberTheory.BSD.C10

structure PairSeed (e : Engine) where
  noise : Noise
  root : XStage .unit noise.sample
  base : PConfig
  emb : base.Emb root.p
  η : ℝ
  ηpos : 0 < η
  S : e.External
  left : Formula e base.cfg S
  right : Formula e base.cfg S
  edge : (S ⊗ₓ S).Cut
  q : QHerm Bool

namespace PairSeed

variable {e : Engine} (d : PairSeed e)

/-- The pair top (on the static configuration). -/
def pair : Formula e (d.base.cfg.pow (.of Bool)) (d.S ⊗ₓ d.S) :=
    (d.left.tr (d.base.cfg.single _ false)).cyl d.S ⊓
    ((d.right.tr (d.base.cfg.single _ true)).cyl d.S).map (braid _ _).hom ⊓
    Formula.const e _ d.edge

variable {I : Idx} {E : e.External}

/-- The permanent kernel. -/
def ker (I : Idx) (E : e.External) : Formula e (d.root.pow I).cfg E :=
  Formula.kernel e _ _ d.η

/-- Top lifted from static configuration. -/
def top (t : Formula e (d.base.cfg.pow I) E) : Formula e (d.root.pow I).cfg E :=
  t.tr (d.emb.hom.pow I)

/-- Bottom for given top. -/
def bot (t : Formula e (d.base.cfg.pow I) E) : Formula e (d.root.pow I).cfg E :=
  d.top t ⊓ d.ker I E

theorem bot_le_top (t : Formula e (d.base.cfg.pow I) E) : d.bot t ≤ d.top t :=
  by intro d g; exact inf_le_left

end PairSeed
end OAI.NumberTheory.BSD.C10
