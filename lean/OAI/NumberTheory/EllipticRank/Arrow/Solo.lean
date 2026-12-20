module
public import OAI.NumberTheory.EllipticRank.Arrow.Alto
public import OAI.NumberTheory.EllipticRank.Arrow.Hall
public import OAI.NumberTheory.EllipticRank.Arrow.Audition
public import OAI.NumberTheory.EllipticRank.Arrow.Broadcast

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

open HX Obj
set_option allowUnsafeReducibility true
attribute [local reducible] Knobs.prod FQ.Input.pair FQ.Input.pairShape FQ.Input.reg padWire note

variable (z : Performance) [z.Airy] (m : FQ.Mill z.input)

/-- Posted rate gives total dimension; Voice graph gives full rank
on first projection at good worlds, through negligible `s`.
So we have a graph! -/
theorem gate_isGraph {a} (ha : z.Valid a) :
    (z.line m (z.gate a)).IsGraph ⊤ := by
  apply Chime.isGraph
  · rw [← Sub.dim_zone, dim_hall]
    have := z.dim_line m (z.gate a)
    rw [rate_gate] at this
    rtrop
  · rw [dim_hall, zone_line]
    apply m.le_dim_image (z.fine_note _)
    intro w hw
    have : z.volume ≤ z.input.feeMap (z.note (z.gate a)) (Chime.fst (V:=z.hall m)) w + z.s := by
      change z.volume ≤ z.input.feeMap (z.note (z.gate a)) (@Knobs.fst z.input.knobs z.padWire z.padWire) w + z.s
      pstd with hw ha
      exact ((P.voice hw).graph a ha).2
    rtrop

open scoped Classical

/-- Gate action on hall, zero for invalids. -/
def play (a : z.Table) : z.hall m ⟶ₕ z.hall m :=
  if h : z.Valid a then (z.line m (z.gate a)).toHom (z.gate_isGraph m h) else 0

@[legal] theorem legal_play : Legal (z.play m) := by unfold play; legal

theorem graph_play {a} (ha : z.Valid a) :
    (z.play m a).graph = z.line m (z.gate a) := by simp [play,ha]

theorem play_invalid {a} (ha : ¬ z.Valid a) : z.play m a = 0 := dite_eq_right ha

/-- Kernel-dimension bound at readiness. -/
theorem play_active {a tol} (h : z.Ready tol a) (nn : 0 ≤ tol) (mod : z.G.Mod tol) :
    (z.play m a).ker.dim ≤ z.G.res tol * (z.hall m).dim := by
  apply Chime.active
  rw [z.graph_play m (z.ready_valid h), zone_line, dim_hall]
  rw [← sub_le_iff_le_add]
  apply m.le_dim_image (z.fine_note _)
  intro w hw
  have : z.volume ≤ z.input.feeMap (z.note (z.gate a)) (Chime.snd (V:=z.hall m)) w +
      (tol * z.volume + z.s) := by
    change z.volume ≤ z.input.feeMap (z.note (z.gate a)) (@Knobs.snd z.input.knobs z.padWire z.padWire) w + _
    pstd with h nn hw
    exact (P.voice hw).active a tol nn h
  rw [← Scale.res_mul mod (by trop)]
  rtrop

/-- Scalar action on hall, zero for invalids. -/
def button (s : z.Scalar) : z.hall m ⟶ₕ z.hall m :=
  if z.Admits s then (z.hall m).byMap (z.hall m) (z.slot s) else 0

@[legal] theorem legal_button : Legal (z.button m) := by unfold button; legal

theorem button_eq {s} (hs : z.Admits s) :
    z.button m s = (z.hall m).byMap (z.hall m) (z.slot s) := ite_eq_left hs

theorem button_invalid {s} (hs : ¬ z.Admits s) : z.button m s = 0 := ite_eq_right hs

end OAI.NumberTheory.EllipticRank.Casting.Performance
