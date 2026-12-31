module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Jaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Wash

/-!
The invariant-vessel adapter, Y side (bell).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open scoped Ac
open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Cuisine Jewel Filter

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}]
  {I : Type} {U : UFrame I} {M : Type}

namespace Press

structure Bell (s : Stage σ S) [QLinear s.D.C] (I : Type) where
  g : Script
  V : Vessel s g
  seed : S.Region
  U : UFrame I
  m : (show Theme I from fun _ => g).Records
  t : Stereo.Twin
  z : t.fy → ℂ
  zone : z ∈ (Lab.orthant t.fy).tube
  schedule : ℕ → ℕ
  ζ : Qty

namespace Bell
variable (b : Bell s I)

abbrev town : Theme I := fun _ => b.g

abbrev year (w : Win) := b.V.year b.seed w

abbrev x : CloudYears K b.town (fun _ => s.D) where
  gear _ := (b.year W₁).gear
  rolesSeed _ := (b.year W₁).rolesSeed
  rolesTest _ := (b.year W₁).rolesTest
  regionSeed _ := (b.year W₁).regionSeed
  regionTest _ := (b.year W₁).regionTest
  stampAux _ := (b.year W₁).stampAux
  wires _ := (b.year W₁).wires
  τ _ w := (b.year w).lamp.τ
  factor _ w := (b.year w).lamp.factor
  pos _ w := (b.year w).lamp.pos

abbrev yard : Yard s := ⟨b.g, b.seed, fun _ => b.V, b.t.fy, .direct, b.z, b.zone, b.schedule⟩
abbrev q : Quay b.yard := ⟨I,b.U,b.m⟩

abbrev hedge := b.x.noon.noonHedge b.m b.U b.t.fy
abbrev seeds := b.x.noon.noonSeeds b.m b.U b.t.fy

abbrev gen (w : Win) : b.seeds.Rep (b.q.pier w).C.Obj :=
  Cache.Stand.gen (b.x.years w) b.U b.t.fy b.m

abbrev Moon := {a : Aglet I // b.hedge.Grown (a.root _)}

abbrev pilot (a : b.Moon) (w : Win) : Pilot (b.q.captain w) :=
  ⟨⟨a.1.w,a.1.width,0⟩,a.2.usage,a.2.width⟩

/-- A pilot of any yaw (of course, zero). -/
abbrev sat (w : Win) (u : Pilot (b.q.captain w)) : b.Moon :=
  ⟨⟨u.v.w,u.v.width⟩,u.live.usage,u.live.width,(tUnit b.q.wire).2⟩

lemma price_sat (w : Win) (u : Pilot (b.q.captain w)) :
    u.seat (tUnit _) = (b.gen w).obj (⟨_,(b.sat w u).2⟩,0) := by
  change (b.gen w).obj (⟨_,(b.sat w u).2⟩,u.v.yaw) = _
  rw [show u.v.yaw = 0 from Subsingleton.elim _ _]

open Topology

abbrev wire (v : b.seeds.Obj) : b.q.wire := ⟨v.1.val.aux, v.1.2.bound⟩
abbrev play (v : b.seeds.Obj) (w) : Pilot (b.q.captain w) :=
  ⟨⟨v.1.val.w,v.1.val.width,v.2⟩,v.1.2.usage,v.1.2.width⟩

lemma fleeting (u : b.q.Fee)
    (quiet : ∀ (P : b.q.wire) (δ : ℝ), 0 < δ → ∃ ε : ℝ, 0 < ε ∧
      ∀ w : Win, w.val < ε → ∀ a : Pilot (b.q.captain w), a.v.width = b.ζ →
        |u w (a.seat P)| < δ)
    (v : b.seeds.Obj) (width : v.1.val.width = b.ζ) :
    Tendsto (fun w => u w ((b.gen w).obj v)) small (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨ε,pos,a⟩ := quiet (b.wire v) δ hδ
  refine (tendsto_comap.eventually (gt_mem_nhds pos)).mono ?_
  intro w lt
  rw [Real.dist_eq, sub_zero]
  exact a w lt (b.play v w) width

variable [Brew]

abbrev cup := b.U.brew (fun _ => s.D)

lemma rank_purse (P : K) : b.cup.W.rank (b.q.purse P) = σ.mass P := by
  rw [← s.rank_root P]
  exact tendsto_nhds_unique (b.U.tendsto_brew_rank (fun _ => s.D) (b.q.purse P)) tendsto_const_nhds

end Bell

end Press
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
