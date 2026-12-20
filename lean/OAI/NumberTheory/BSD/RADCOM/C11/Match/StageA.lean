module
public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Lane
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Raw
public import OAI.NumberTheory.BSD.RADCOM.C11.Match.TraceTest

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11

open Sheet Filter
open scoped RealInnerProductSpace Topology

structure StageA (C : Sheet) [C.Length] [C.Complete] [C.Tensor] [C.Linear KB] where
  r : ℕ
  n : ℕ
  Λ : Type
  [fintype : Fintype Λ]
  [decEq : DecidableEq Λ]
  P : PermObj C Λ (Fin r)
  raw : Raw P.X.total (Fin r × Bool)
  T : Twin r →ₗ[ℝ] QCol (Fin r × Bool)
  grid : WordGrid P.X.total ((Fin r × Bool) ⊕ Unit) Λ

attribute [instance] StageA.fintype StageA.decEq

namespace StageA

variable {C : Sheet} [C.Length] [C.Complete] [C.Tensor] [C.Linear KB] (A : StageA C)

abbrev W := A.P.X.total

def lane : LaneData A.Λ A.r where
  w l := (A.P.X.part l).rk
  π := A.P.π
  centered := true

abbrev h : Deg A.W.Lat (HMat (Fin A.r × Bool)) :=
  A.raw.letter.single

def tr (F : A.W.Flag) : ℝ :=
  ⟪traceTest A.T, A.h.fd F⟫

variable [C.Rectangle]

structure Valid (β : Beta) (K γ ε : ℝ) : Prop where
  lane : A.lane.Valid
  n : 0 < A.n
  raw : A.raw.Valid β
  width : A.P.GoodWidth K γ A.n
  reg : A.h.FinReg A.P.F
  lane_reg (l) : A.raw.letter.row.Reg (A.P.X.inc l).im
  lane_deg (l z) :
    (A.raw.letter.row.deg (A.P.X.inc l).im).quad (A.T z) = A.lane.w l * A.lane.c z l
  euler (z u) :
    |A.raw.e (A.T z).cov (A.T u).cov - A.lane.model β z u| ≤ ε * A.lane.errorScale z u
  upper (F) : A.h.FinReg F → A.tr F ≤ ε * OAI.NumberTheory.HeckeWeil.AR.size F
  lower : -(ε * Real.sqrt A.n) ≤ A.tr A.P.F
  grid : A.grid.Valid
  integral : A.grid.Integral A.raw.words
  grid_lane (l) : (A.grid.letter.lane {l}).arr = A.P.X.inc l ⊚ A.P.X.pr l
  zone (f t) : (A.grid.letter.zone f).arr.map (A.P.F.atCut t) ≤ A.P.F.atCut t
  shift (a t) : (A.grid.letter.σ a).arr.map (A.P.F.atCut t) ≤ A.P.F.atCut t

structure ValidSeq (β : Beta) (l : Filter ℕ) (A : ℕ → StageA C) : Prop where
  large : Tendsto (fun i => (A i).n) l atTop
  valid : ∃ (K γ : ℝ) (ε : ℕ → ℝ), 1 ≤ K ∧ 0 < γ ∧
    Tendsto ε l (𝓝 0) ∧ ∀ i, 0 ≤ ε i ∧ (A i).Valid β K γ (ε i)

theorem ValidSeq.mono {β : Beta} {l l' : Filter ℕ} {A : ℕ → StageA C}
    (h : ValidSeq β l A) (hl : l' ≤ l) : ValidSeq β l' A where
  large := h.large.mono_left hl
  valid := by
    obtain ⟨K, γ, ε, hK, hγ, hε, hv⟩ := h.valid
    exact ⟨K, γ, ε, hK, hγ, hε.mono_left hl, hv⟩

end StageA
end OAI.NumberTheory.BSD.RADCOM.C11
