module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.RevWeb

/-!
# Stage reversal

Use before category construction, to realize the reversed windows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open AR

variable {P : Type} {ν : P → ℝ}

@[instance_reducible] def Bare.rev (S : Bare ν) (w : S.Windows) : Bare ν where
  F := S.F
  pos := S.pos
  X := S.X.rev
  blocks := Web.revBlocks w.gen
  Y v := (S.Y v).rev
  locBlocks v := Web.revBlocks (w.loc v)
  R v x := ⟨S.R v x.val⟩
  solar v := (S.solar v).rev
  R_act v g x := Rev.ext (S.R_act v g x.val)
  R_ten v x y := Rev.ext (S.R_ten v x.val y.val)
  R_stack v I x := Rev.ext (S.R_stack v I fun i => (x i).val)
  R_mix v I g x := Rev.ext (S.R_mix v I (I.dual g) x.val)

theorem Bare.Windows.rev {S : Bare ν} (w : S.Windows) : (S.rev w).Windows where
  gen := Web.Windows.rev w.gen
  loc v := Web.Windows.rev (w.loc v)

/-- Reverse orientation without changing metric, height, charges. -/
@[instance_reducible] def Stage.rev (S : Stage ν) (w : S.Windows) : Stage ν where
  toBare := S.toBare.rev w
  h x := S.h x.val
  isHeight := {
    arith := S.arith.rev
    h_act g x := S.isHeight.h_act g x.val
    h_ten x y := S.isHeight.h_ten x.val y.val
    h_stack I x := S.isHeight.h_stack I fun i => (x i).val
    h_mix I g x := S.isHeight.h_mix I (I.dual g) x.val
  }

namespace Reversed

lemma val_powPt {F : Frame} {A : F} {W : Web F} (x : W.rev A) (n : ℕ) :
    (powPt x n).val = powPt x.val n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powPt_succ, powPt_succ, val_ten, ih]

variable (S : Stage ν) (w : S.Windows) {A : S.F}

lemma height (x : (S.rev w).X A) : (S.rev w).h x = S.h x.val := rfl

lemma val_R (v : P) (x : (S.rev w).X A) :
    ((S.rev w).R v x).val = S.R v x.val := rfl

lemma charge_eq (v : P) (x : (S.rev w).X A) (z : (S.rev w).Y v A) :
    charge ((S.rev w).R v) x z = charge (S.R v) x.val z.val := rfl

end Reversed

variable {S : Stage ν}

theorem Robust.rev (h : Robust S) (w : S.Windows) : Robust (S.rev w) := by
  intro A x a ha
  obtain ⟨C, hC⟩ := h x.val a ha
  refine ⟨C, fun n y => ?_⟩
  rw [Reversed.dist_eq, Reversed.val_powPt]
  exact hC n y.val

theorem Stage.Trimmed.rev (h : S.Trimmed) (w : S.Windows) : (S.rev w).Trimmed := by
  intro A x
  have map : Set.MapsTo Rev.mk {x : S.X A | S.h x ≠ ⊤}
      {y : (S.rev w).X A | (S.rev w).h y ≠ ⊤} := fun _ => id
  exact map.closure Rev.isometry_mk.continuous (h A x.val)

theorem Stage.Refined.rev (h : S.Refined) : (S.rev h.windows).Refined where
  windows := h.windows.rev
  corner := Web.Corner.rev h.corner
  corner_loc v := Web.Corner.rev (h.corner_loc v)
  robust := Robust.rev h.robust h.windows
  trimmed := Stage.Trimmed.rev h.trimmed h.windows

end OAI.NumberTheory.HeckeWeil.G
