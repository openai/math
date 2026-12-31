module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.Station

/-!
# Interface for local report

Antenna observation criterion, expressed back on patch caps. No sky
dependence outside FIN; here we assemble the local solver into the
global cable result, keeping report data independent of principal parts.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
open Board

namespace Bench

variable {Q : Bench A p I} {ok : Holes → Holes → Prop}

abbrev Cool.near (g : Q.Cool ok) := Mode.close g.hp
abbrev Cool.night (g : Q.Cool ok) := Mode.night p g.infinity

def ClearAway (g : Q.Cool ok) : Prop :=
  ∀ v : Q.Places, v ≠ g.near → Q.ClearAir v

/-- Component maps. We use x-axis on both easts and wests here. -/
abbrev restored (Q : Bench A p I) (v : Q.Places) (x) :
    Q.bank v (Q.vm x) →ₗ[A.E.R] Q.bank v (Q.vx x) :=
  ((Q.restore x Q.cold).tail v.u x).L p

abbrev exposed (Q : Bench A p I) (v : Q.Places) (e : Edge Q.J) :=
  LinearMap.range (((Q.east e Q.cold).tail v.u e.x).L p) ⊔
    LinearMap.range (((Q.west e Q.cold Q.cold).tail v.u e.x).L p)

/-- T nominal parameter. -/
structure Report (g : Q.Cool ok) (T : Ob A.E.R) where
  near : Q.Antenna g.near
  period (e) : T →ₗ[A.E.R] Q.bank g.near (Q.y e)

variable {T : Ob A.E.R} {g : Q.Cool ok}

namespace Report

open scoped Classical

variable (r : Report g T)


def antenna (v) : Q.Antenna v :=
  if e : g.near = v then e ▸ r.near else Q.loud v

lemma here : r.antenna g.near = r.near := by simp [antenna]

lemma there {v} (hv : v ≠ g.near) : r.antenna v = Q.loud v := by simp [antenna,hv.symm]

abbrev cable (P : Q.Principal) := (P.sky r.antenna).cable
def sent (P : Q.Principal) : T →ₗ[A.E.R] (P.sky r.antenna).Q :=
  LinearMap.pi fun e => P.iy g.near e ∘ₗ r.period e

structure Works : Prop where
  host : Hosts g r.near
  unread (x) : LinearMap.range (Q.restored g.near x) ≤ r.near.vertex x
  unveils (e) : Q.exposed g.near e ≤ r.near.edge e
  solution {P : Q.Principal} {h} :
    P.Complete g h → (P.sky r.antenna).Field h →
      (r.cable P).Twist g.near (r.sent P)

/-- In the strict (Tate) comparison both inclusions reverse near p. -/
structure Strict : Prop where
  vertex (x) : r.near.vertex x ≤ LinearMap.range (Q.restored g.near x)
  edge (e) : r.near.edge e ≤ Q.exposed g.near e

namespace Works

variable {r} (w : r.Works)
include w

lemma read (v x) :
    LinearMap.range (Q.restored v x) ≤ (r.antenna v).vertex x := by
  by_cases h : v=g.near
  · subst v; rw [here]; exact w.unread x
  rw [there _ h]
  exact le_top


lemma reveals (v e) :
    Q.exposed v e ≤ (r.antenna v).edge e := by
  by_cases h : v=g.near
  · subst v; rw [here]; exact w.unveils e
  rw [there _ h]
  exact le_top

variable {P : Q.Principal} {h} (c : P.Complete g h) (air : ClearAway g)
include c air

lemma field : (P.sky r.antenna).Field h := by
  apply c.field
  intro v
  by_cases hv : v=g.near
  · subst v; rw [here]; exact w.host.crosses
  rw [there _ hv]
  exact ((air v hv).loud_hosts g).crosses

theorem settled :
    (r.cable P).Settled (r.sent P) := by
  have fld := w.field c air
  refine (r.cable P).settled (v := g.near) (w.solution c fld) (fun v hv => ?_) ?_
  · exact (c.plain (air v hv) (r.there hv)).works fld
  · intro z hz sum v
    funext e
    refine c.independent (.long e) (fun i => z i e) (fun i => ?_)
      (by simpa [Finset.sum_apply] using! congrFun sum e) v
    exact fld.subsurface i e (hz i e (Set.mem_univ _))

end Works

lemma Strict.restored {r : Report g T} (s : r.Strict) (air : ClearAway g) (v x) :
    (r.antenna v).vertex x ≤ LinearMap.range (Q.restored v x) := by
  by_cases h : v=g.near
  · subst v; rw [here]; exact s.vertex x
  intro z _
  exact (Tower.Hom.L_bijective _ _ ((air v h).restore x)).2 z

end Report
end Bench

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
