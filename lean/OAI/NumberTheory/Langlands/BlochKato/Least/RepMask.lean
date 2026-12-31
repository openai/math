module

public import OAI.NumberTheory.Langlands.BlochKato.Least.RepPulse
public import OAI.NumberTheory.Langlands.BlochKato.EngineReplica
import OAI.NumberTheory.Langlands.BlochKato.InkAPI
import OAI.NumberTheory.Langlands.BlochKato.ReplicaBasic

/-!
# Masks along a replica. The scaling principle for both tests
of the preliminary descent law.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
open Lab EN Filter Topology

namespace Least

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {L : Type} [Fintype L]
  {B : Surface G} {E : Engine B} {S : Stencil G L}
  {Y Z : ALab finiteKit} {p : Pulse G L Y Z}

def Relabel (E : Engine B) : Prop :=
  ∀ {A A' : Lab finiteKit} (e : Gate A A') {m : Act E.remote A}, m.Valid →
    E.pay ⟨Script.pull e.symm m.s, E.remote.push e m.rig⟩ = E.pay m

def twinPrice (E : Engine B) (S : Stencil G L) (p : Pulse G L Y Z)
    (r : E.remote.Refs ((Y.prod Z).lab.prod (Y.prod Z).lab)) : ℝ :=
  let s := S.ink B p.mask
  E.pay ⟨s.product s,r⟩

abbrev double (A : Lab finiteKit) := A.prod A

theorem valid_mask (B : Surface G) (hp : S.Slot p.age) :
    (S.ink B p.mask).Valid :=
  S.valid_ink B hp.nonneg hp.narrow

theorem valid_twin (B : Surface G) (hp : S.Slot p.age) :
    ((S.ink B p.mask).product (S.ink B p.mask)).Valid := by
  have h := S.good_relInk B hp.nonneg hp.narrow fun l => (p.mask.tone_chime l).good
  rw [Stencil.ink,Stencil.relInk,Pulse.age_mask,Script.product_chart h h]
  exact (h.product h).valid

variable {d : PosReal}

theorem rep_pay
    (rel : Relabel E) (pay : E.Pays d)
    {A} {U : ℕ → Lab finiteKit} (e : ∀ n, Gate (U n) (rep n A))
    (m : Act (E.repl d).remote A) (hm : m.Valid)
    (v : ∀ n, Act E.remote (U n)) (hv : ∀ n, (v n).Valid)
    (he : ∀ n, m.s.copies n = Script.pull (e n).symm (v n).s)
    (rep : E.remote.RepRefs (fun n => E.remote.push (e n) (v n).rig) m.rig) :
    Tendsto (fun n => repScale d n ^ 2 * E.pay (v n)) UFrame.omega.f
      (𝓝 ((E.repl d).pay m)) := by
  refine (pay m hm rep).congr fun n => ?_
  simp only [Act.below,he]
  rw [rel (e n) (hv n)]

variable [ReplicaAPI]

theorem rep_mask (rel : Relabel E) (pay : E.Pays d)
    (hp : S.Slot p.age)
    {v : ∀ n, E.remote.Refs (rep n Y.lab)}
    {q} (h : E.remote.RepRefs v (d := d) q) :
    Tendsto (fun n => repScale d n ^ 2 * E.priceMask S (duplicate n p) (v n))
      UFrame.omega.f (𝓝 ((E.repl d).priceMask S p q)) := by
  refine rep_pay rel pay (fun n => pack n Y Z)
    ⟨_,_⟩ (valid_mask B hp)
    (fun n => ⟨S.ink B (duplicate n p).mask,E.remote.tens (v n) 0⟩)
    (fun n => valid_mask B (p := duplicate n p) hp)
    (fun n => ink_copies n p B hp)
    ?_
  intro i s
  exact (h i s).tens (repTo_zero ..)

omit [ReplicaAPI] in
theorem rep_twin (rel : Relabel E) (pay : E.Pays d)
    (hp : S.Slot p.age)
    {v : ∀ n, E.remote.Refs (double ((rep n Y.lab).prod (rep n Z.lab)))}
    {q} (h : E.remote.RepRefs (fun n => E.remote.push (repack n Y Z) (v n)) (d := d) q) :
    Tendsto (fun n => repScale d n ^ 2 * twinPrice E S (duplicate n p) (v n))
      UFrame.omega.f (𝓝 (twinPrice (E.repl d) S p q)) :=
  rep_pay rel pay (fun n => repack n Y Z)
    ⟨_,q⟩ (valid_twin B hp)
    (fun n =>
      let s := S.ink B (duplicate n p).mask
      ⟨s.product s,v n⟩)
    (fun n => valid_twin B (p := duplicate n p) hp)
    (fun n => ink_twin_copies n p B hp) h

omit [Fintype L] in
theorem rep_face (E : Engine B) (d : PosReal) (n) (p : Pulse G L Y Z) :
    repScale d n ^ 2 * E.face (duplicate n p).age (many n Z).lab =
      (E.repl d).face p.age Z.lab := by
  rw [Engine.face,Engine.face,duplicate_age,rate_eq,rate_eq]
  change _ = _ * dist (anchor (replica d E.X) _ 1) 0 ^ 2
  rw [← repEmbed_anchor d E.X Z.lab n, ← repEmbed_zero d E.X Z.lab n, dist_repEmbed]
  ring!

end Least

end OAI.NumberTheory.Langlands.BlochKato
