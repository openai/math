module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista.Rereduce
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista.Pad

/-!
# Pad in air, washed reduction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista
open Filter LatticeModifications
open scoped Ac

open High

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}]
variable {I : Type} {U : UFrame I}
  {A B : I → Cloud} [∀ i, QLinear (A i).C] [∀ i, QLinear (B i).C]
  {W w : I → Width}

abbrev raw (m : Sky A U W) (X Y : Stems A) (f : ∀ i, Mor (X i) (Y i)) :=
  edge X Y m (fun i => (A i).bench.F.map (f i))

/-- Family of pads, with stems bundled. -/
structure Depot (A : I → Cloud) [∀ i, QLinear (A i).C] where
  wall : Stems A
  wire : Stems A
  slot : ∀ i, Pad (wall i) (wire i)

namespace Depot

variable (p : Depot A) (m : Sky A U W)

/-- Pad arrows in air for a family of packets. Its subobject lift
is computed year by year (`lift_sub`). -/
def trace : Pad (air p.wall m) (air p.wire m) where
  pad := raw m _ _ fun i => (p.slot i).pad
  read := raw m _ _ fun i => (p.slot i).read

def lift := (p.trace m).lift
def top := (p.trace m).pad.range

lemma lift_le (s) : p.lift m s ≤ p.top m := inf_le_left

lemma lift_top : p.lift m ⊤ = p.top m := by
  rw [lift, Pad.lift, Mor.pull_top, inf_top_eq]
  rfl

abbrev here (i) := (p.slot i).map (Lamps A W i).eval

theorem top_eq : p.top m =
    m.plan.sub _ (fun i => ((p.here (W := W) i).pad).range) :=
  (m.plan.sub_range ..).symm

theorem lift_sub (s) :
    p.lift m (m.plan.sub _ s) =
      m.plan.sub _ (fun i => (p.here (W := W) i).lift (s i)) := by
  rw [lift, Pad.lift]
  dsimp only [trace, raw, edge]
  rw [← ULPlan.sub_range, ← ULPlan.sub_pull, ← ULPlan.sub_inf]
  rfl

variable {m} {n : Sky A U w} (h : High m n)

theorem compress : h.Compress p.wall (p.top m) (p.top n) := by
  rw [compress_iff, top, top, h.travels.exact_ride.sub_range, ← Mor.range_seq]
  dsimp only [trace, raw]
  rw [h.natural, Mor.range_seq, (h.epic p.wall).range, Mor.push_top]

theorem lift_reach (s) :
    p.lift m (h.reach p.wire s) =
      p.top m ⊓ h.reach p.wall (p.lift n s) := by
  change p.top m ⊓ _ = _ ⊓ h.reach p.wall (p.top n ⊓ _)
  have he : p.top m ≤ h.reach p.wall (p.top n) :=
    le_sup_left.trans_eq (p.compress h)
  dsimp only [trace, raw]
  rw [h.reach_inf, h.reach_pull, ← inf_assoc, inf_eq_left.mpr he]

end Depot

namespace High.Compress

variable {m : Sky A U W} {n : Sky A U w} {h : High m n}
  {X : Stems A} {s : Sb (air X m)} {t : Sb (air X n)}

theorem push (g : h.Compress X s t) :
    (h.reduction X).push s = h.travels.ride.sub t :=
  (compress_iff ..).mp g

theorem le (g : h.Compress X s t) : s ≤ h.reach X t :=
  le_sup_left.trans_eq g

theorem inf (g : h.Compress X s t) (u) :
    h.Compress X (s ⊓ h.reach X u) (t ⊓ u) := by
  rw [compress_iff, reach, Mor.push_inf_pull, g.push, h.travels.exact_ride.sub_inf]

theorem cut (g : h.Compress X s t) {u} (hu : u ≤ t) :
    h.Compress X (s ⊓ h.reach X u) u :=
  by simpa only [inf_eq_right.mpr hu] using g.inf u

end High.Compress

namespace Depot

variable (p : Depot A)
  {m : Sky A U W} {n : Sky A U w} (h : High m n)

theorem compress_lift (s) :
    h.Compress p.wall (p.lift m (h.reach p.wire s)) (p.lift n s) := by
  rw [p.lift_reach]
  exact (p.compress h).cut (p.lift_le ..)

variable {m' : Sky B U W} {n' : Sky B U w} (h' : High m' n')
  {F : ∀ i, AF (A i).N (B i).N}
  (s : ∀ i, (A i).Spree (B i) (F i))
  (b : m.Rises m' (fun i => (s i).scale))
  (a : n.Rises n' (fun i => (s i).scale))

/-- Wash of the ceiling (the very top cut in the mount). -/
abbrev ceiling := (flush s b p.wall).down (p.top m)

/-- Wash after lifting along the pad. -/
abbrev display (u) := (flush s b p.wall).down (p.lift m u)

theorem display_le (u) : p.display s b u ≤ p.ceiling s b :=
  (flush s b p.wall).mono (p.lift_le m u)

/-- Narrowing preserves the mounted interval. -/
def Fixed : Prop :=
  (flush s b p.wall).Diamond (p.top m) (h.reduction p.wall).ker

/-- As in `compress_flush_iff`, fixation equivalent to surjectivity
on the washed ceiling under width reduction. -/
theorem fixed_iff :
    p.Fixed h s b ↔ h'.Compress _ (p.ceiling s b) (p.ceiling s a) :=
  (compress_flush_iff h h' s b a p.wall (p.compress h)).symm

namespace Fixed

variable {p h s b}

theorem compress (k : p.Fixed h s b) :
    h'.Compress _ (p.ceiling s b) (p.ceiling s a) :=
  (fixed_iff ..).mp k

/-- With fixation, down-pull in gear carries over to down-pull of displays,
relative to ceilings. Together with surjectivity on the ceilings, this
guarantees isomorphism on ratios for any pair of such cuts. -/
theorem reach (k : p.Fixed h s b) (u) :
    p.display s b (h.reach p.wire u) =
      p.ceiling s b ⊓ h'.reach _ (p.display s a u) := by
  rw [display, p.lift_reach]
  exact flush_packet h h' s b a p.wall (p.compress h) k _ (p.lift_le ..)

theorem compress_display (k : p.Fixed h s b) (u) :
    h'.Compress _
      (p.display s b (h.reach p.wire u)) (p.display s a u) := by
  rw [k.reach h' a]
  exact (k.compress h' a).cut (p.display_le ..)

end Fixed
end Depot
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista
