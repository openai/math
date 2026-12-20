module

public import OAI.NumberTheory.BSD.C07.Local.Sheet.Charge
public import OAI.NumberTheory.BSD.C12.Test.Subst

/-!
# Computing the charge on faces and via modules at a width
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open ShaFiniteness Stage Obj

variable [AG.stage.GradeAPI]

private theorem lin_shrink {E : Geo} {C : Stage}
    {I J : Scope} {F : LexMod (widthChart E J) C} {k : C.Scalars Kalg}
    (h : F.IsLinear k) (sub : I ⊆ J) : (F.shrink sub).IsLinear k :=
  h.pre ((WidthAffine.incl sub).isLinear_pre E)

namespace Sheet

variable {E : Geo} {C : Stage} {g g' : Grid E}
variable {X : Sheet C}

variable {I : Scope} {F : LexMod (widthChart E I) C}

structure Window (g : Grid E) (I : Scope) (W : Addr → Width) : Prop where
  subset : g.J ⊆ I
  eq_add {a} (ha : g.Live a) : W a = g.w a + W g.o

variable {W : Addr → Width}

variable [AG.EncodeAPI]

private def isoShrink (h : g.J ⊆ I) :
    IsoOn g (onGrid g (F.shrink h)) (eval F g.w) where
  iso {a} _ := F.shrinkEval h (g.good a)
  sq _ := .of_apply (F.shrinkEval_act h _ _ _)

private def isoShift (h : GoodWidthIn I (W g.o)) :
    IsoOn g (eval (F.shift h) g.w) (eval F (fun a => g.w a + W g.o)) where
  iso _ := .refl _
  sq {_ _ _ s} _ := ⟨F.shift_act h _ _ s⟩

private theorem modelEval {k : C.Scalars Kalg} (hw : Window g I W)
    (lin : F.IsLinear k) (hf : F.Good (W g.o)) :
    Model g (eval F W) k ((F.shift hf.valid).shrink hw.subset) := by
  constructor
  · exact lin_shrink (lin.pre ((WidthAffine.shift hf.valid).isLinear_pre E)) hw.subset
  · apply LexMod.Good.shrink _ .zero
    apply LexMod.Good.shift
    rwa [zero_add]
  · refine ⟨(evalCongr F hw.eq_add).trans ?_⟩
    exact ((isoShrink _).trans (isoShift _)).symm

variable [ChorusAPI] [MarkAPI]

theorem valid_eval {k : C.Scalars Kalg} (hw : Window g I W)
    (lin : F.IsLinear k) (hf : F.Good (W g.o)) :
    (eval F W).Valid g k :=
  (modelEval hw lin hf).valid

variable [C.Tensor] [C.TensorFlat] [C.TensorVol]
  [Probes.API] [Probes.ShortAPI] [Probes.SubstAPI]

variable {d : Gauge E C}

theorem hc_eval (hw : Window g I W)
    (lin : F.IsLinear d.r) (hf : F.Good (W g.o)) :
    (eval F W).HC d g (d.P.H F (W g.o)) := by
  refine (modelEval hw lin hf).hc.trans ⟨fun hi hj => ?_⟩
  have lin' : (F.shift hf.valid).IsLinear d.r :=
    lin.pre ((WidthAffine.shift hf.valid).isLinear_pre E)
  have good : (F.shift hf.valid).Good 0 := by
    apply LexMod.Good.shift
    rwa [zero_add]
  rw [d.good.H_shrink lin' hw.subset .zero good .zero hi hj,
    d.good.H_shift ⟨lin,hf.hasGood⟩ hf.valid .zero, zero_add]

theorem Valid.face (h : X.Valid g d.r) (f : g'.Face g) :
    X.HC d g' (X.charge d g) := by
  have ho : g.w g'.o = 0 := by rw [f.eq, g.w_o]
  have hw : Window g' g.J g.w := ⟨f.subset, fun ha => by rw [ho, add_zero, f.w ha]⟩
  have hh := h.model
  have := (hc_eval hw hh.linear (ho.symm ▸ hh.good)).iso (hh.iso.some.symm.restrict f.sub)
  rwa [ho] at this

theorem HC.face {L : QPair} (h : X.HC d g L) (f : g'.Face g) : X.HC d g' L :=
  (h.valid.face f).trans (h.matchOn.mono f.subset)

end Sheet
end OAI.NumberTheory.BSD.C07.Local
