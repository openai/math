module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Dilute
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Packet
import OAI.NumberTheory.Langlands.LatticeModifications.Rezone
import OAI.NumberTheory.Langlands.LatticeModifications.RulerGo

/-!
# Shift a cup from a smaller layout

The inserting lading gets roles disjoint from all old tester packets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
open LatticeModifications Emission PIT Supply Probe _root_.CategoryTheory

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U} {T : Theme I}
  {p : Port x T} {m : T.Records} {F : Face} {L : Layout S}
  {σ : Type} [Fintype σ] {s : Lab.Stencil σ F} {d : σ → ℕ} {a : Cup p m F s d}

open Filter
open scoped Ac
variable {L' : Layout S} {r : Set ℕ}

namespace Bow

variable (z : Bow x) (v : z.Lad F r)

/-- The sheet to be inserted by a lading shift. -/
@[instance_reducible]
def dropSheet : Sheet z.M.N Idle :=
  (z.grain v (tUnit _)).sheet 0

theorem drop_ok (j : r ⊆ L.rolesTest) :
    (z.edict F L).program.ok (z.dropSheet v) := by
  apply (z.edict F L).ok_iff.mpr
  have h : (z.hedge F { L with rolesSeed := L.rolesTest }).Grown (z.grain v (tUnit _)) :=
    ⟨(v.enlarge j).usage, v.has, (tUnit x.Spool).2⟩
  exact h.parcel 0

@[instance_reducible]
def drip (j : r ⊆ L.rolesTest) : (z.edict F L).Packet :=
  ⟨_, z.drop_ok v j⟩

theorem drip_rank (j : r ⊆ L.rolesTest) :
    (z.edict F L).program.test.rank (z.drip v j) = 1 := by
  apply Tendsto.limUnder_eq
  convert (tendsto_const_nhds (x := (1 : ℝ)) (f := (z.edict F L).loom.U.f)) using 1
  funext i
  exact ((z.grain v (tUnit _)).weight_box (M := z.M) i).trans ((z.M.bench i).rank_unit)

theorem drip_fresh (j : r ⊆ L'.rolesTest) (k : Disjoint r L.rolesTest)
    (h : L.TestInc L') : (h.enlarges z F).Fresh (z.drip v j) := by
  intro q
  apply (Edict.compatible _ _ _).mpr
  change ∀ᶠ i in U.f,
    Disjoint ((z.grain v (tUnit _)).box.use i) (q.val.box.use i)
  rw [Grain.box_use]
  exact (v.usage.roles.and ((z.edict F L).packet_parcel q).usage.roles).mono
    (fun _ i => Finset.disjoint_left.mpr
      (fun c u a => Set.disjoint_left.mp k (i.1 c u) (i.2 c a)))

end Bow

omit [Fintype σ] in
theorem Aperture.Passive.shift {z : Bow x}
    {A : Aperture z F d} (g : A.Passive) (v : z.Lad F r) : (A.shift v).Passive := by
  intro t u f
  refine (g f).mono (fun i h => ?_)
  let b := ((A.reel.map f).val i ())
  have w : (Bench.Zone.passive (z.M.bench i)).Has b b := h
  exact w.wl ((z.dropSheet v).box i)

namespace Cup
local notation "z" => p.bow m

@[instance_reducible]
def shift (a : Cup p m F s d) (v : (z).Lad F r) :
    Cup p m F { s with origin := F.pack v.width + s.origin } d where
  ruler := {
    reel := (a.aperture.shift v).reel
    tag t := ((z).dropSheet v).tag + a.ruler.tag t
  }

variable (v : (p.bow m).Lad F r)

omit [Fintype σ] in
theorem aperture_shift : (a.shift v).aperture = a.aperture.shift v := rfl

local notation "E" => Bow.edict (p.bow m) F L'

set_option backward.isDefEq.respectTransparency.types false in
theorem Good.shift (h : L.TestInc L')
    (j : r ⊆ L'.rolesTest) (k : Disjoint r L.rolesTest)
    (g : a.Good L) :
    (a.shift v).Good L' where
  passive := Aperture.Passive.shift g.passive v
  width t := ((a.aperture.label_shift v t).trans
    (congrArg (v.width + ·) (g.width t).symm)).symm
  calibrated := by
    let i := h.enlarges z F
    let w := (z).drip v j
    have c : i.Fresh w := (z).drip_fresh v j k h
    refine Ruler.of_pencil g.calibrated.pencil (i.tiled.acted c).morphism
      (fun t => c (g.tick t)) ?_ rfl ?_ ?_ ?_
    · intro t u f
      exact Program.Go.wl (i.packet (g.tick t)).ok (i.packet (g.tick u)).ok w.ok
        (i.go (g.calibrated.go f))
    · apply heq_of_eq
      funext t u f
      symm
      have k' := i.map_arrow (p := g.tick t) (q := g.tick u) (g.calibrated.go f)
      exact (congrArg (Program.whisk (c _) (c _)) k').trans
        (Program.whisk_arrow (c _) (c _) (i.go (g.calibrated.go f)))
    · intro x
      let q := i.inc.obj (g.tick (bundle d x))
      have k' := ((E).packet_parcel w).rank_mul ((E).packet_parcel q)
      exact k'.trans ((congrArg₂ (· * ·) ((z).drip_rank v j)
        (g.calibrated.rank x)).trans (one_mul _))
    · intro x
      change F.pack v.width + _ = (F.pack v.width + s.origin) + s.mat x
      rw [add_assoc]
      exact congrArg (F.pack v.width + ·) (g.calibrated.label x)

end Cup
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
