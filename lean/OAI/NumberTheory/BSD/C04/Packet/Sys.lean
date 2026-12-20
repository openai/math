module
public import OAI.NumberTheory.BSD.C04.Packet.Relabel
public import OAI.NumberTheory.BSD.C04.Packet.Mode
public import OAI.NumberTheory.BSD.C04.RF.Closure
public import OAI.NumberTheory.BSD.C04.RF.Scalars
public import OAI.NumberTheory.BSD.C04.Wall.Marker
public import OAI.NumberTheory.BSD.C04.Slot.Nodes
public import OAI.NumberTheory.BSD.C14.Dual.Basic
public import OAI.NumberTheory.BSD.C07.Pair.BandStable
public import OAI.NumberTheory.BSD.C07.Horiz.Unary
public import OAI.NumberTheory.BSD.C04.Diagonal.Bound

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual OAI.NumberTheory.RankCircuits.EC
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD

section Grid

variable {T : AC} {α : Type*}

def pktCell {C : Stage} [C.Full] {U : C.Obj} (a : α → ℝ)
    (y : α → Dyad → ℝ → U.DCut) (n : ℕ) (g : α → Dyad) : U.DCut :=
  ⨅ i, y i (g i) (a i / 4^n)

def Box.gridBudget [Fintype α] (B : Box) (K : ℝ) (a : α → ℝ) (n : ℕ) : ℝ :=
  K * B.band.lower * n * (B.h / B.band.ell + ∑ i, a i / 4^n)

/-- Grid bound in individual-cell form, proportional to cell length. -/
def PacketGrid [Fintype α] (K : ℝ) (B : Box) (U : T.Bundle)
    (a : α → ℝ) (y : α → Dyad → ℝ → U.DCut) : Prop :=
  ∀ ⦃n : ℕ⦄, 0 < n → ∀ g : α → Dyad, (∀ i, (2^n : ℕ) • g i = 0) →
    U.fee (pktCell a y n g) ≤ len (pktCell a y n g) * B.gridBudget K a n

variable [Fintype α] {K L : ℝ} {a : α → ℝ}

theorem Box.gridBudget_mono (B : Box) (ha : ∀ i, 0 ≤ a i) (h : K ≤ L) (n : ℕ) :
    B.gridBudget K a n ≤ B.gridBudget L a n := by
  unfold gridBudget
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h B.band.lower_pos.le) (Nat.cast_nonneg _))
    (add_nonneg (div_nonneg B.pos.le B.band.ell_pos.le)
      (Finset.sum_nonneg fun i _ => div_nonneg (ha i) (by positivity)))

theorem Box.gridBudget_nonneg (B : Box) (ha : ∀ i, 0 ≤ a i) (h : 0 ≤ K) (n : ℕ) :
    0 ≤ B.gridBudget K a n := by
  simpa [gridBudget] using B.gridBudget_mono ha h n

theorem PacketGrid.mono {B : Box} {U : T.Bundle} {y}
    (p : PacketGrid K B U a y) (ha : ∀ i, 0 ≤ a i) (h : K ≤ L) :
    PacketGrid L B U a y :=
  fun _ hn g hg => (p hn g hg).trans
    (mul_le_mul_of_nonneg_left (B.gridBudget_mono ha h _) (len_nonneg _))

end Grid

variable [RFClosed]

abbrev ArithSys.R (S : ArithSys) (E : Geo) : Stage := rfStage (S.goodEnv E)

abbrev ArithSys.kRF (S : ArithSys) (E : Geo) : (S.R E).Scalars Kalg :=
  S.k.rf _

variable {S : ArithSys} {E : Geo} {ι κ : Type} [Finite ι]

/-- Packet system data. Use in either full or axial mode. -/
structure PacketSys (S : ArithSys) (E : Geo) (ι : Type) [Finite ι] where
  W : Herm ι ℚ → (S.R E).Obj
  D : WallAct WallPos.weight W
  Y (A : Herm ι ℚ) : PacketData (Col ι) (W A).rf

namespace PacketSys

variable (X : PacketSys S E ι)

abbrev R (A : Herm ι ℚ) := (X.W A).rf

abbrev slot (A : Herm ι ℚ) (B : Box) (w : ℝ) := (X.R A).slot B w

/-- Test a hom from one width to another (all columns). -/
def Respects {A C : Herm ι ℚ} (f : X.W A ⟶ₒ X.W C) : Prop :=
  ∀ B w v g d, (f.rf.slot B w).fiber.map (ofDual (X.Y A B w v g d)) ≤
    ofDual (X.Y C B w v g d)

/-- Binary complement condition: in primal orientation the vanishing cut is
disjoint from the image of the complementary wall; also locally. -/
def Complement (A : Herm ι ℚ) (B : Box) (w : ℝ) (v : Col ι) : Prop :=
  ∀ (s : Thick ℚ), s.val ≤ A.span (v.vec ℚ) → ∀ (j : ℤ) (g : Dyad),
    ∀ C, C + s.val • v.sq ℚ = A →
    let u := ofDual (X.Y A B w v g ((A.span (v.vec ℚ) : ℝ) - (s.val : ℝ)))
    let f := ((X.D.single (v.wall j) s).run C A).rf.slot B w
    u ⊓ f.fiber.range = ⊥ ∧
    ∀ p {t : ℝ}, 0 < t →
      let x := (S.goodEnv E).place p
      x.spec t (X.slot A B w) u ⊓ (f.red x t).range = ⊥

structure Base (m : PktMode) (c : ℝ) : Prop where
  wall : m.WallOK X.D c
  triangle (h : m = .full) : X.D.Triangle
  respects (p) (A C) : X.Respects ((X.D p).run A C)
  off {v} (hv : ¬m.Column v) (A B w g d) : X.Y A B w v g d = ⊥
  neg (A B w v g d) : X.Y A B w (-v) (-g) d = X.Y A B w v g d
  packets {α : Type} {A : Herm ι ℚ} {v : α → Col ι} (hv : m.Frame A v) :
    PacketLaw (S.goodEnv E) (S.relabel E) α (X.R A)
      (fun i => (A.span ((v i).vec ℚ) : ℝ)) (fun B w i => X.Y A B w (v i))
  complement {A : Herm ι ℚ} (hA : m.PD A) {v} (hv : m.Column v) (B w) : X.Complement A B w v
  mix (h : m = .full) {A : Herm ι ℚ} (ha : A.PD) (hd : A.IsDiag)
    (B w) {i j : SignedAxis ι} (hne : i.idx ≠ j.idx)
    (g g' : Dyad) {d d' : ℝ} (h₁ : 0 ≤ d) (h₂ : 0 ≤ d') :
    X.Y A B w i.col g d ⊓ X.Y A B w j.col g' d' ≤
      X.Y A B w (i.pair j) (g+g') (d+d')

structure Valid (m : PktMode) (c K : ℝ) : Prop extends X.Base m c where
  nonneg : 0 ≤ K
  degree (A) : (X.R A).DegreeBound K
  grid {α : Type} [Fintype α] [Nonempty α] {A : Herm ι ℚ}
    {v : α → Col ι} (hv : m.Frame A v) (B : Box) :
    PacketGrid K B (X.slot A B B.m) (fun i => (A.span ((v i).vec ℚ) : ℝ))
      (fun i => X.Y A B B.m (v i))
  diagonal {A : Herm ι ℚ} (hA : m.PD A) {v} (hv : m.Column v) (B w) (C : ℚ) (hC : 0 < C) :
    Diagonal.Bound B (A.span (v.vec ℚ)) C (ageCut B ((X.R A).slotCut B w))
      (X.Y A B w v) (fun g => Horiz.pkt S.coord E C g)

/-- A full marker action. -/
abbrev Mark (M : MarkAlg) := MarkerAct M (.id _) X.W

/-- Validity of a marker action (also for actions on fewer axes).
Preservation is required unconditionally; outside the scope of the
packet mode, it is automatic by zero objects and zero packets. -/
structure MarkValid [Finite κ] {M : MarkAlg} {inc : Herm κ ℚ →+ Herm ι ℚ}
    (m : MarkerAct M inc X.W) : Prop where
  linear : m.Linear (S.kRF E)
  commutes : m.Commutes X.D
  cover : m.Cover
  respects (a A C) : X.Respects ((m a).run A C)

theorem full (A : Herm ι ℚ) : (X.R A).Full (S.goodEnv E) := (X.W A).rfFull

theorem pre (A : Herm ι ℚ) : (X.R A).Pre (S.goodEnv E) := (X.W A).rfPre

namespace Base

variable {X} {m : PktMode} {c : ℝ} (h : X.Base m c)
    {A : Herm ι ℚ} {v : Col ι}

include h

def sys (h : X.Base .full c) : WallSys ι ℚ (S.R E) c := h.wall.sys

theorem vol (A) : (X.W A).vol = c * (m.delta A : ℝ) := h.wall.vol A

theorem rho (A) : (X.R A).rho = c * (m.delta A : ℝ) :=
  (X.W A).rf_rho.trans (h.vol A)

theorem rank (A B w) : (X.slot A B w).rank = c * (m.delta A : ℝ) * B.m := by
  rw [← h.vol]; exact (X.W A).rf_rank _

theorem rank_zero (hA : ¬m.PD A) (B w) : (X.slot A B w).rank = 0 := by
  simp [h.rank, PktMode.delta_non_pd hA]

theorem subslot (hA : ¬m.PD A) (B w) : Subsingleton (X.slot A B w).DCut := by
  have ho : (⊥ : (X.slot A B w).fiber.Cut) = ⊤ :=
    eq_of_len_eq bot_le (Cut.len_bot.trans (h.rank_zero hA B w).symm)
  exact subsingleton_of_top_eq_bot ho

theorem packet (hA : m.PD A) (hv : m.Column v) :
    PacketLawOne (S.goodEnv E) (S.relabel E) (X.R A) (A.span (v.vec ℚ))
      (fun B w => X.Y A B w v) :=
  (h.packets (.single hA hv)).one ()

theorem law (hA : m.PD A) (hv : m.Column v) (B w) :
    LocalPanel (S.goodEnv E) (X.slot A B w) (A.span (v.vec ℚ)) (X.Y A B w v) :=
  (h.packet hA hv).law B w

theorem len_Y (hv : m.Column v) (A B w g d) :
    len (X.Y A B w v g d) =
      (X.slot A B w).rank * min 1 (max d 0 / (A.span (v.vec ℚ) : ℝ)) := by
  by_cases hA : m.PD A
  · exact (h.law hA hv B w).len_pkt g d
  rw [(h.subslot hA B w).elim (X.Y A B w v g d) ⊥, len_bot, h.rank_zero hA, zero_mul]

theorem good (A B w v g d) : (X.slot A B w).DGood (X.Y A B w v g d) := by
  by_cases hv : m.Column v
  swap; · rw [h.off hv]; exact (X.slot A B w).good_top
  by_cases hA : m.PD A
  · exact (h.law hA hv B w).good g d
  rw [(h.subslot hA B w).elim (X.Y A B w v g d) ⊥]
  exact (X.slot A B w).good_top

theorem mono (A B w v g) : Monotone (X.Y A B w v g) := by
  by_cases hv : m.Column v
  swap; · intro d e _; rw [h.off hv]; exact bot_le
  by_cases hA : m.PD A
  · exact (h.law hA hv B w).mono _
  exact fun _ _ _ => ((h.subslot hA B w).elim ..).le

end Base

theorem Valid.mono {X : PacketSys S E ι} {m c K L}
    (h : X.Valid m c K) (hle : K ≤ L) : X.Valid m c L :=
  { h with
    nonneg := h.nonneg.trans hle
    degree := fun A => (h.degree A).mono hle
    grid := fun hv B => (h.grid hv B).mono (fun i => ((h.packets hv).pos i).le) hle }

end PacketSys
end OAI.NumberTheory.BSD
