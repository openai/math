module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Dispatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Crossing

/-!
# Extension from the first edge
-/

public section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
open P2 Log Plus SharedCat

variable {α I K : Type} [Fintype I] [LinearOrder I]
    {b : Budget α} {N : Net b} {s : Audience N}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {A : Walls α K} {B : Walls α (Plus I)} {Z : Walls α Unit}

theorem Lane.extension
    {x : I} {X : Focus s}
    {T F D : N.Weft (Plus I)} {S : Cut (OTb b.bump (Plus I))}
    {H L r : Duration b.bump}
    (c : Lane (ends x) S H L r T F D X)
    {p : N.Ferry} {w : N.Fabric I}
    (h : Ready C B (p.withNew w))
    (base : ∃ W, Ready C W w)
    (k : w.keys ⊆ {x})
    (t : Tier N Φ A B)
    {m : Cost b I} {e : Amount b}
    (bg : PaidFor M w m)
    (rate : p.Rate e)
    (output : ∀ i, Room i.v (ends x).set (F i) (i.profile (append m e)))
    (space : Space M B Z)
    {E : Edge b.bump.u} {v : Amount b}
    (deal : Deal R b t.n p.word E)
    (near : E.Near (v + 2*L.val + 1))
    (runway : Runway x X m e D E v)
    (seed : SpareSeed Φ C Z p v L r) :
    c.Opens h t (p.withNew_keys_le k) := by
  apply c.of_spool h k t bg rate output runway
  obtain ⟨_,base⟩ := base
  obtain ⟨_,_,cab⟩ := space
  have u : Harbor C t cab new {old x} (X.mark (old x)) (X.mark (old (old x)))
      (w.reaxis old) (append m 0) p e E :=
    { pennant := .focus c.tidy (old_ne_new x)
      ready := base.extend cab.allowsA old
      keys := (Set.image_mono k).trans Set.image_singleton.subset
      paid := bg.oldAxes
      rate := rate
      deal := deal }
  exact u.trek runway.entry seed runway.slack runway.leave runway.flow runway.sum_hours
    (runway.awake c.small c.stops_le near)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
