module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailBase
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.KeelPair

/-!
# Exact cost of inserting one vertical cup via square overlap
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "A" => W.stage.slots
local notation "J" => Chart G Early

namespace Sail

variable {b : W.Booth T} {i : Bool} {S : b.Sail i}
  {P Q : Chart (C.G k) Early}

open PairProbe _root_.Filter _root_.Topology

variable {ι : Type} [Fintype ι]

namespace Manifest

variable [b.F.Sound] [BasicAPI] [AxisAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
  [Fintype T.Bad] (h : Heat W.Ext) (mtr : (b.cart h).Meter)

variable [W.slots.DetectionLaws] [W.stage.slots.DetectionLaws]
  [W.stage.slots.ArrowLaws]

variable {x : Cloth (C.G k) W.Ext ι} {Y : Trayful b.F (!i)}
  (sM : S.Manifest x Y)

open Classical

variable (law : Motif.Law W.stage 0)

include sM mtr law

variable {Z : Trayful b.F i} {H : b.Keel i}
  (kH : H.Carries Z) {p : T.Bad} (e : Z p = b.emptyTray i p)

include kH e

theorem insert (z : Cup b.F i p) (R : b.Keel i) (r : R.model = z.model) :
    Tendsto (S.overlap H R) net
      (𝓝 (x.bill (b.cart h) (post (Trayful.notes (Function.update Z p z)) Y.notes) -
        x.bill (b.cart h) (post Z.notes Y.notes) + R.weight * S.aim)) := by
  let Z' : Trayful b.F i := Function.update Z p z
  have top : S.model ≤ b.F.free := inf_le_right.trans S.H.path.glass.upper
  have g : ∀ M, M ≤ S.model ⊓ H.model ↔ M ≤ S.model ∧ ∀ p, M ≤ (Z p).model := by
    intro M
    rw [le_inf_iff, kH, ← and_assoc, and_iff_left_of_imp (fun a : M ≤ S.model => a.trans top)]
  have a := sM.sail_course h mtr law Z g
  have wp : Z'.weight = Z.weight + R.weight := by
    have w : R.weight = z.weight := by rw [Keel.weight,r,Cup.weight]
    rw [w,Trayful.weight,Trayful.weight,
      ← Finset.univ.add_sum_erase _ (Finset.mem_univ p)]
    rw [← Finset.univ.add_sum_erase (fun j => (Z j).weight) (Finset.mem_univ p)]
    rw [e,emptyTray,salt_weight,zero_add,add_comm _ z.weight]
    rw [show Z' p = z by simp [Z'], add_right_inj]
    exact Finset.sum_congr rfl fun j hj => by simp [Z',(Finset.mem_erase.mp hj).1]
  have g' : ∀ M, M ≤ S.model ⊓ H.model ⊓ R.model ↔
      M ≤ S.model ∧ ∀ p, M ≤ (Z' p).model := by
    intro M
    rw [le_inf_iff,g,r]
    constructor
    · rintro ⟨⟨m,n⟩,l⟩
      refine ⟨m,fun j => ?_⟩
      by_cases jp : j = p
      · subst j; simpa [Z']
      simpa [Z',jp] using n j
    · rintro ⟨m,n⟩
      refine ⟨⟨m,fun j => ?_⟩,by simpa [Z'] using n p⟩
      by_cases jp : j = p
      · subst j; rw [e,emptyTray_model]; exact m.trans top
      simpa [Z',jp] using n j
  have c := sM.sail_course h mtr law Z' g'
  rw [wp] at c
  convert (Tendsto.sub a c).congr' (f₂ := S.overlap H R) ?_ using 2
  · dsimp [Z']; ring
  filter_upwards [S.overlap_eq H R] with q t
  rw [t]; ring
theorem brine_overlap {d} (n : 0 ≤ d) :
    Tendsto (S.overlap H (b.brine i p n)) net (𝓝 (d * S.aim)) := by
  have t := sM.insert h mtr law kH e (b.salt i p n) (b.brine i p n) rfl
  have eq : Trayful.notes (Function.update Z p (b.salt i p n)) = Z.notes := by
    funext j
    unfold Trayful.notes
    by_cases jp : j = p
    · subst j; simp [e,emptyTray]
    simp [jp]
  have w : (b.brine i p n).weight = d := b.salt_weight i p n
  rwa [eq,w,sub_self,zero_add] at t

end Manifest
end Sail
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
