module

public import OAI.NumberTheory.BSD.C04.Packet.Sys
public import OAI.NumberTheory.BSD.C04.Packet.SliceMode
public import OAI.NumberTheory.BSD.C04.Wall.MarkerSlice

/-!
# Slicing packets
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.PacketSys

open ShaFiniteness Stage RankCircuits.EC

variable [RFClosed] {S : ArithSys} {E : Geo} {ι κ σ : Type} [Finite ι] [Finite κ] [Finite σ]
variable (X : PacketSys S E κ) (s : Herm.Slice ι κ ℚ)

/-- Restrict all data to a slice. -/
@[implicit_reducible] def slice : PacketSys S E ι where
  W A := X.W (s.w A)
  D := X.D.slice s
  Y A B w v := X.Y (s.w A) B w (v.pad s.e)

theorem slice_W (A) : (X.slice s).W A = X.W (s.w A) := rfl

theorem slice_D : (X.slice s).D = X.D.slice s := rfl

theorem slice_Y (A B w v) :
    (X.slice s).Y A B w v = X.Y (s.w A) B w (v.pad s.e) := rfl

theorem slice_refl : X.slice (.refl _ _) = X := by
  unfold slice
  rw [WallAct.slice_refl]
  simp
  rfl

theorem slice_slice (t : Herm.Slice σ ι ℚ) : (X.slice s).slice t = X.slice (t.trans s) := by
  simp only [slice, WallAct.slice_slice, Col.pad_pad]
  rfl

variable {X s} {k : ℚ} {m : PktMode} {c K : ℝ}

theorem Respects.slice {A C} {f : X.W (s.w A) ⟶ₒ X.W (s.w C)}
    (h : X.Respects f) : (X.slice s).Respects (A := A) (C := C) f :=
  fun B w v g d => h B w (v.pad s.e) g d

theorem Complement.slice {A B w} {v : Col ι}
    (h : X.Complement (s.w A) B w (v.pad s.e)) (hs : s.Ok k) :
    (X.slice s).Complement A B w v := by
  intro r hr j g C hc
  have hc' : s.w C + r.val • (v.pad s.e).sq ℚ = s.w A := by
    rw [Col.sq_pad, ← Herm.pad_smul, ← s.add, hc]
  have p := h r (by rwa [hs.span_col]) j g (s.w C) hc'
  rw [hs.span_col] at p
  rw [slice_D, WallAct.slice_single_run, Wall.pad_wall]
  exact p

theorem Base.slice (h : X.Base m c) (hs : s.Good k) :
    (X.slice s).Base m (c * k) where
  wall := h.wall.slice hs
  triangle hm := (h.triangle hm).slice hs.toOk
  respects p A C := by
    rw [slice_D, WallAct.slice_run]
    exact (h.respects _ _ _).slice
  off hv A B w g d := h.off ((m.column_pad s.e).not.mpr hv) _ _ _ _ _
  neg A B w v g d := by rw [slice_Y, slice_Y, Col.pad_neg, h.neg]
  packets hv := by
    have p := h.packets (hs.frame m hv)
    simp only [hs.toOk.span_col] at p
    exact p
  complement ha _ hv B w :=
    (h.complement ((hs.modePD m _).mpr ha) ((m.column_pad s.e).mpr hv) B w).slice hs.toOk
  mix hm _ ha hd B w _ _ hij g g' _ _ h₁ h₂ := by
    rw [slice_Y, slice_Y, slice_Y, SignedAxis.pad_col, SignedAxis.pad_col, SignedAxis.pad_pair]
    exact h.mix hm ((hs.pd _).mpr ha) ((hs.diag _).mpr hd) B w (s.e.injective.ne hij) g g' h₁ h₂

theorem Valid.slice (h : X.Valid m c K) (hs : s.Good k) :
    (X.slice s).Valid m (c * k) K where
  toBase := h.toBase.slice hs
  nonneg := h.nonneg
  degree A := h.degree _
  grid hv B := by
    have p := h.grid (hs.frame m hv) B
    simp only [hs.toOk.span_col] at p
    exact p
  diagonal ha _ hv B w C hC := by
    have p := h.diagonal ((hs.modePD m _).mpr ha) ((m.column_pad s.e).mpr hv) B w C hC
    rw [hs.toOk.span_col] at p
    exact p

theorem MarkValid.slice {M : MarkAlg} {μ : X.Mark M} (h : X.MarkValid μ) (hs : s.Ok k) :
    (X.slice s).MarkValid (μ.slice s) where
  linear := h.linear.slice s
  commutes := h.commutes.slice s
  cover := h.cover.slice hs
  respects a A C := by
    rw [MarkerAct.slice_run]
    exact (h.respects _ _ _).slice

end OAI.NumberTheory.BSD.PacketSys
