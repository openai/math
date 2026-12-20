module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.State
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.StateBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.API
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.StdOps
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Map
import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Basic

/-!
# Systems on all windows, without permutation action

These are used for the seeds; we track the estimates as well.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Seed

open Sheet

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

/-- Install permutation data. -/
def install (q : PacketRF W P E)
    (f : FPerm → HMat ℕ → (W.R P).Arr) : State W P E where
  ob := q.X
  arrow
    | .wall p => q.d p
    | .perm σ => f σ
  cut := q.cut

/-- A packet system on all windows, with estimates. -/
structure Chorus (q : PacketRF W P E) (c K : ℝ) : Prop where
  nonneg : 0 ≤ c
  full (s) : (q.shift (-HMat.diagId s)).Full s c K
  triangle (s) : (q.shift (-HMat.diagId s)).Triangle s

/-- Just the typing of each wall arrow. -/
def WallTyped (q : PacketRF W P E) : Prop :=
  ∀ ⦃p A⦄, Allowed p → Width A → q.d p A :ₒ q.X A ⟶ q.X (A + p.wt)

namespace Chorus
variable {q q' : PacketRF W P E} {c c' K : ℝ}

theorem windows (h : Chorus q c K) (f) : (install q f).Windows c :=
  ⟨h.nonneg, fun s => (h.full s).toBasic, h.triangle⟩

theorem typed (h : Chorus q c K) : WallTyped q :=
  fun _ _ hp hA => (h.windows (fun _ A => (q.X A).id)).on_wall hp hA

theorem preRen_shift (q : PacketRF W P E) (A) (f : ℕ → ℕ) :
    (q.preRen f).shift A = (q.shift (A.ren f)).preRen f := by
  refine PacketRF.ext ?_ ?_ ?_
  · funext B
    exact congrArg q.X (HMat.ren_add ..)
  · funext p B
    exact congrArg (q.d (p.ren f)) (HMat.ren_add ..)
  · funext B R w v
    exact congrArg (fun X => q.cut X R w (v.renR f)) (HMat.ren_add ..)

private theorem plus_shift (q q' : PacketRF W P E) (A) :
    (q.plus q').shift A = (q.shift A).plus (q'.shift A) := rfl

variable [PacketRF.Transport]

theorem plus (h : Chorus q c K) (h' : Chorus q' c' K) :
    Chorus (q.plus q') (c+c') K where
  nonneg := add_nonneg h.nonneg h'.nonneg
  full s := by rw [plus_shift]; exact (h.full s).plus (h'.full s)
  triangle s := by
    rw [plus_shift]
    exact (h.triangle s).plus (rw := false) (h'.triangle s)
      (h.full s).typed.wall (h'.full s).typed.wall

theorem right (h : Chorus q c K) (Y : W.N.Ob) :
    Chorus (q.right Y) (c * Y.rk) K where
  nonneg := mul_nonneg h.nonneg Y.rk_nonneg
  full s := (h.full s).right Y
  triangle s := (h.triangle s).map ((W.ract P).right Y)

theorem preRen (h : Chorus q c K) {f : ℕ → ℕ} (hf : Function.Injective f) :
    Chorus (q.preRen f) c K where
  nonneg := h.nonneg
  full s := by
    rw [preRen_shift, HMat.ren_neg, HMat.ren_diagId hf.injOn]
    exact (h.full _).preRen (ren_bijOn hf s)
  triangle s := by
    rw [preRen_shift, HMat.ren_neg, HMat.ren_diagId hf.injOn]
    exact (h.triangle _).preRen (ren_bijOn hf s)

end Chorus
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Seed
