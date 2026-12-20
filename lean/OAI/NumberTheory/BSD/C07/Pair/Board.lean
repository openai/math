module

public import OAI.NumberTheory.BSD.C03.TensorMaps
public import OAI.NumberTheory.BSD.C04.Packet.Sys
public import OAI.NumberTheory.BSD.C04.Slot.Nodes
public import OAI.NumberTheory.BSD.C07.Pair.Base
public import OAI.NumberTheory.BSD.C07.Pair.Horiz
public import OAI.NumberTheory.BSD.C14.Box.PointDefs

@[expose] public noncomputable section
open OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.C07

variable [_root_.OAI.NumberTheory.BSD.RFClosed]

/-- A fixed board for pairing geometry. -/
structure Board (S : ArithSys) (E : Geo) (κ η : Type) [Finite κ] [Finite η] where
  X : PacketSys S E κ
  B : Box
  w : ℝ
  a : Herm κ ℚ
  c : η → ℚ

variable {S : ArithSys} {E : Geo} {κ η : Type} [Finite κ] [Finite η]

abbrev _root_.OAI.NumberTheory.BSD.PacketSys.board (X : PacketSys S E κ) (B : Box) (w : ℝ)
    (a : Herm κ ℚ) (c : η → ℚ) : Board S E κ η := ⟨X, B, w, a, c⟩

namespace Board
variable (T : Board S E κ η)

/-- Theories of paired cones are used after constructing valid packets. -/
structure Valid (m : PktMode) : Prop where
  packets : ∃ d K, T.X.Valid m d K
  pd : m.PD T.a
  pos (j) : 0 < T.c j

abbrev vert := T.X.slot T.a T.B T.w
abbrev horiz := horizObj S.coord T.c
abbrev obj := T.vert ⊗ᵦ T.horiz

def span (u : Col κ) : ℝ := T.a.span (u.vec ℚ)

def crit (u : Col κ) (i : η) : ℝ :=
  harm (T.B.band.lower * T.span u) (T.c i)

def slot (b : Box) : T.obj.DCut :=
  (T.X.R T.a).slotCut T.B T.w b ⊗ᵈ (⊤ : T.horiz.DCut)

def v (u : Col κ) (g : Dyad) (d : ℝ) : T.obj.DCut :=
  T.X.Y T.a T.B T.w u g d ⊗ᵈ (⊤ : T.horiz.DCut)

def h (i : η) (g : Dyad) (k : ℝ) : T.obj.DCut :=
  (⊤ : T.vert.DCut) ⊗ᵈ horizPkt S.coord E T.c i g k

variable (P : S.A.Point) {ι : Type}

def slotAt (b : Box) := P.dspec T.obj (T.slot b)
def vAt (u : Col κ) (g : Dyad) (d : ℝ) := P.dspec T.obj (T.v u g d)
def hAt (i : η) (g : Dyad) (k : ℝ) := P.dspec T.obj (T.h i g k)

def rectAt (u : Col κ) (i : η) (τ g : Dyad) (d k : ℝ) :=
  T.vAt P u g d ⊓ T.hAt P i (g + τ) k

def diagAt (u : Col κ) (i : η) (τ : Dyad) (l e : ℝ) :=
  diagCut T.B (T.slotAt P) (T.rectAt P u i τ) l e

def coneAt [Fintype ι] (u : ι → Col κ) (j : ι → η) (τ : ι → Dyad) (l e : ℝ) :=
  coneCut T.B (T.slotAt P) (fun i => T.rectAt P (u i) (j i) (τ i)) l e

def diagsAt (u : ι → Col κ) (j : ι → η) (τ : ι → Dyad) (l e : ι → ℝ) :=
  ⨅ i, T.diagAt P (u i) (j i) (τ i) (l i) (e i)

-- Abbreviations at genPoint.

theorem slot_gen : T.slotAt S.A.genPoint = T.slot := rfl
theorem v_gen : T.vAt S.A.genPoint = T.v := rfl
theorem h_gen : T.hAt S.A.genPoint = T.h := rfl

abbrev rect (u : Col κ) (i : η) (τ g : Dyad) (d k : ℝ) : T.obj.DCut :=
  T.rectAt S.A.genPoint u i τ g d k

abbrev diag (u : Col κ) (i : η) (τ : Dyad) (l e : ℝ) : T.obj.DCut :=
  T.diagAt S.A.genPoint u i τ l e

abbrev cone [Fintype ι] (u : ι → Col κ) (j : ι → η) (τ : ι → Dyad) (l e : ℝ) : T.obj.DCut :=
  T.coneAt S.A.genPoint u j τ l e

abbrev diags (u : ι → Col κ) (j : ι → η) (τ : ι → Dyad) (l e : ι → ℝ) : T.obj.DCut :=
  T.diagsAt S.A.genPoint u j τ l e

theorem rect_def (u : Col κ) (i : η) (τ g : Dyad) (d k : ℝ) :
    T.rect u i τ g d k = T.v u g d ⊓ T.h i (g + τ) k := rfl

theorem diag_def (u : Col κ) (i : η) (τ : Dyad) (l e : ℝ) :
    T.diag u i τ l e = diagCut T.B T.slot (T.rect u i τ) l e := rfl

theorem cone_def [Fintype ι] (u : ι → Col κ) (j : ι → η) (τ : ι → Dyad) (l e : ℝ) :
    T.cone u j τ l e = coneCut T.B T.slot (fun i => T.rect (u i) (j i) (τ i)) l e := rfl

theorem diags_def (u : ι → Col κ) (j : ι → η) (τ : ι → Dyad) (l e : ι → ℝ) :
    T.diags u j τ l e = ⨅ i, T.diag (u i) (j i) (τ i) (l i) (e i) := rfl

abbrev sub (b : Box) : Board S E κ η := {T with B := b}

def res {b : Box} (hb : b ≤ T.B) : T.obj ⟶ᵦ (T.sub b).obj :=
  (T.X.R T.a).res hb T.w ⊗ₕᵦ T.horiz.id

variable {α : Type} [Finite α]

abbrev take (f : α → η) : Board S E κ α := {T with c := T.c ∘ f}

variable {T} {m : PktMode}

theorem Valid.sub (ht : T.Valid m) (b : Box) : (T.sub b).Valid m :=
  ⟨ht.packets, ht.pd, ht.pos⟩

theorem Valid.take (ht : T.Valid m) (f : α → η) : (T.take f).Valid m :=
  ⟨ht.packets, ht.pd, fun i => ht.pos (f i)⟩

namespace Valid

variable (ht : T.Valid m) {u : Col κ}
include ht

theorem frame {u : ι → Col κ} (hu : m.Frame T.a u) :
    PacketLaw (S.goodEnv E) (S.relabel E) ι (T.X.R T.a)
      (fun i => T.span (u i)) (fun b w i => T.X.Y T.a b w (u i)) := by
  obtain ⟨_,_,hv⟩ := ht.packets
  exact hv.packets hu

theorem packet (hu : m.Column u) :
    PacketLawOne (S.goodEnv E) (S.relabel E) (T.X.R T.a)
      (T.span u) (fun b w => T.X.Y T.a b w u) :=
  (ht.frame (.single ht.pd hu)).one ()

theorem vertLocal (hu : m.Column u) :
    LocalPanel (S.goodEnv E) T.vert (T.span u) (T.X.Y T.a T.B T.w u) :=
  (ht.packet hu).law T.B T.w

theorem span_pos (hu : m.Column u) : 0 < T.span u := (ht.vertLocal hu).pos

theorem c_pos (j : η) : 0 < (T.c j : ℝ) := Rat.cast_pos.mpr (ht.pos j)

theorem crit_pos (hu : m.Column u) (j : η) : 0 < T.crit u j :=
  harm_pos (mul_pos T.B.band.lower_pos (ht.span_pos hu)) (ht.c_pos j)

theorem crit_mono (hu : m.Column u) (j : η) {b : Box} (hb : b ≤ T.B) :
    T.crit u j ≤ (T.sub b).crit u j :=
  harm_mono (mul_pos T.B.band.lower_pos (ht.span_pos hu)) (ht.c_pos j)
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb.1.1) (ht.span_pos hu).le) le_rfl

end Valid

end Board
end OAI.NumberTheory.BSD.C07
