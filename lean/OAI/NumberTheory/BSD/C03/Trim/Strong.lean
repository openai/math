module

public import OAI.NumberTheory.BSD.C03.Trim.Narrow
public import OAI.NumberTheory.BSD.C03.Strong.Defs
public import OAI.NumberTheory.BSD.C03.Strong.Scalable
public import OAI.NumberTheory.BSD.C03.Slope.Conv
import OAI.NumberTheory.BSD.C03.Strong.Pressure
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.SquareTensor

/-!
# Strong maps and trimming

Trimming does not affect pressures since the regular cuts are unchanged.
Trimming preserves ambient properties (in particular tilted convolution,
for which we show general reflection along strong maps).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AC
open ShaFiniteness Stage Obj

variable {A B C : AC}

/-! ## Reflection -/

theorem Map.presTilt_of_comp (F : Map A B) (G : Map B C)
    [G.PresTilt] [(G.comp F).PresTilt] : F.PresTilt where
  pressure {X Y} l t p := by
    let m := G.root Y
    rw [← m.pressure, ← (m.comp l).pressure,
      Penalty.push_push, funext (m.comp_cut l)]

theorem Map.reflect_tilted [A.Tensor] [B.Tensor] (F : Map A B) [F.Monoidal]
    [F.PresTilt] [B.Tilted] : A.Tilted where
  convolution X Y p q := by
    let l := F.root X
    let m := F.root Y
    let n : F.Link (X ⊗ᵦ Y) (F.bundle X ⊗ᵦ F.bundle Y) :=
      ⟨l.obj.tens m.obj, l.fiber.tens m.fiber, l.comm.tens m.comm F.monoidal_sq⟩
    have h {X : A.Bundle} {x : B.Bundle} (k : F.Link X x) (p : Penalty X.Cut) :
        (X.D.penalize p).law = (x.D.penalize (p.push k.fiber.cut)).law :=
      BSD.Degree.law_congr _ (k.penalize_call p).symm
    rw [h n, h l, h m, ← Tilted.convolution]
    rw [Penalty.add_push]
    have eq : n.fiber = l.fiber.tens m.fiber := rfl
    simp only [Penalty.push_push, eq, AddFun.Link.cut_tens, AddFun.Link.cut_top]

theorem Strong.reflect_tilted [A.Tensor] [B.Tensor] (F : Strong A B) [B.Tilted] :
    A.Tilted := F.toMap.reflect_tilted

/-! ## Lifting all good cuts -/

theorem Map.Link.trim_obj_cut {X : A.trim.Bundle} {Y : A.Bundle}
    (l : A.trimMap.Link X Y) (U : X.obj.Cut) :
    l.obj.cut U = l.obj.iso.hom.map U :=
  congrArg _ U.range_incl

theorem Map.Link.trim_good {X : A.trim.Bundle} {Y : A.Bundle}
    (l : A.trimMap.Link X Y) (u) (hu : Y.Good u) :
    ∃ v, l.fiber.cut v = u ∧ X.Good v := by
  obtain ⟨U,rfl⟩ := Y.good_iff.mp hu
  refine ⟨X.generic (l.obj.iso.symm.hom.map U), ?_, X.good_generic _⟩
  rw [l.cut_generic, l.trim_obj_cut, l.obj.iso.hom_symm_map]

instance : A.trimMap.PresTilt where
  pressure {X Y} l t p := by
    refine le_antisymm (Y.D.pressure_le ?_) (l.pressure_le t p)
    intro u hu
    obtain ⟨v,rfl,hv⟩ := l.trim_good u hu
    rw [Bundle.d_D, l.price_of_good hv, l.fiber.len_cut, l.cost]
    exact X.D.le_pressure hv t p

theorem Map.Link.trim_clear {X : A.trim.Bundle} {Y : A.Bundle}
    (l : A.trimMap.Link X Y) (u) (hu : Y.Clear u) :
    ∃ v, l.fiber.cut v = u ∧ X.Clear v := by
  have ug : Y.Good u := (Y.deg_ne_bot _).mp (by rw [hu.2]; exact WithBot.coe_ne_bot)
  obtain ⟨v,rfl,hv⟩ := l.trim_good u ug
  exact ⟨v, rfl, l.neutral_iff.mp hu.1, (l.deg_of_good hv).symm.trans hu.2⟩

instance (F : Map A B) [F.G.Scaling] [A.Dense] [A.Trimmed] [F.PresTilt] :
    F.narrow.PresTilt := by
  have : (B.trimMap.comp F.narrow).PresTilt := show F.PresTilt from inferInstance
  exact F.narrow.presTilt_of_comp B.trimMap

variable [A.Tensor]

variable (A) in
@[implicit_reducible] def trimStrong : Strong A.trim A where
  toMap := A.trimMap

@[implicit_reducible] def Strong.narrow [B.Tensor] [A.Dense] [A.Trimmed]
    (F : Strong A B) : Strong A B.trim where
  toMap := F.toMap.narrow

instance : A.trimStrong.C.Faithful := show A.trimMap.C.Faithful from inferInstance

instance : A.trimStrong.C.Full := show A.trimMap.C.Full from inferInstance

instance : A.trimStrong.C.EssSurj := show A.trimMap.C.EssSurj from inferInstance

instance : A.trimStrong.G.Faithful := show A.trimMap.G.Faithful from inferInstance

instance [A.Tilted] : A.trim.Tilted := A.trimStrong.reflect_tilted

instance [A.Ambient] : A.trim.Ambient where

/-! ## Rank scalers -/

omit [A.Tensor] in
theorem Bundle.neutral_untrim (X : A.trim.Bundle) : X.untrim.Neutral ↔ X.Neutral :=
  (A.trimMap.root X).neutral_iff

@[implicit_reducible] def Scaler.trim {r : ℝ} (s : A.Scaler r) :
    A.trim.Scaler r where
  U := s.U.trim
  V := s.V.trim
  rank_U := s.rank_U
  rank_V := s.rank_V
  neutral_U := (Bundle.neutral_untrim _).mp s.neutral_U
  neutral_V := (Bundle.neutral_untrim _).mp s.neutral_V
  braid_U := s.braid_U
  braid_V := s.braid_V
  iso := Bundle.trimIso _ _ s.iso

instance [A.Scalable] : A.trim.Scalable where
  has r h := ⟨(A.scaler r h).trim⟩

end OAI.NumberTheory.BSD.AC
