module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Cell
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Join
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Evolution

/-!
# Edge propagation through blocks

Three uses:

* Ordinary smooth convergence through a fixed block.
* Through a weak shell: stretched evolution tends smoothly to the identity
  on fronts. Also the end front in unstretched coordinates tends to
  exactly the incident limit.
* Exact concatenation.

Compare `Block.EvolutionAPI` for the field side of the first two,
and `Block.JoinAPI` for the last.

Here front convergence is only needed *at* each parameter in K (but in
joint variables); there needn't be any convergence in a whole neighborhood.
Propagation success uses germs in parameters, and doesn't require controlling
the size of such neighborhoods uniformly through concatenations. This
works because we state convergence for the fronts we transfer,
not requiring they be the end fronts for the entire concatenated cell
except as germs. The same applies to the final track through the slice.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Block

class CellAPI : Prop where
  joined {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} {a b c : Cell P} {d e : Cue P} {f g h : P → Front}
    (ha : a.Rides d K f g) (hb : b.Rides e K g h)
    (hd : d.Good K) (he : e.Good K) (hm : d.finish = e.start)
    {n : ℕ} {x y : P → Face} (hn : 3 ≤ n)
    (hc : c.Valid n K (d.concat e) x y)
    (hj : c.Joined a b K d e) :
      c.Rides (d.concat e) K f h ∧
      ∀ᶠ p in 𝓝ˢ K, ∀ v ∈ Icc (0:ℝ) e.T,
        c.front 1 (d.concat e) p (f p) (d.T + v) = b.front 1 e p (g p) v

  stable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    {l : Filter ι} {K : Set P} (hK : IsCompact K)
    {C : ι → Cell P} {c : Cell P} {d : Cue P}
    (hc : Cell.Strong n K d l C c)
    (htop : ∀ᶠ i in l, (C i).top = c.top)
    {F : ι → P → Front} {f : P → Front}
    (hf : ∀ p ∈ K, Front.Tends k l F f p)
    (hf' : ∀ᶠ i in l, ∀ᶠ p in 𝓝ˢ K, (F i p).OnSphere)
    {m : ℕ} {x y : P → Face} (hv : c.Valid m K d x y)
    {g : P → Front} (hr : c.Rides d K f g) :
      let G i := (C i).finish d (F i)
      (∀ᶠ i in l, (C i).Rides d K (F i) (G i)) ∧
      (∀ p ∈ K, Front.Tends k l G g p) ∧
      (∀ p ∈ K, ∀ t ∈ Icc (0:ℝ) d.T, Front.Tends k l
        (fun i z => (C i).front 1 d z.1 (F i z.1) z.2)
        (fun z => c.front 1 d z.1 (f z.1) z.2)
        (p,t))

  pulse {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    {l : Filter ι} {K : Set P} (hK : IsCompact K)
    {C : ι → Cell P} {c : Cell P} {d : Cue P}
    (hc : Cell.Strong n K d l C c)
    (htop : ∀ᶠ i in l, (C i).top = c.top)
    {F : ι → P → Front} {f : P → Front}
    (hf : ∀ p ∈ K, Front.Tends k l F f p)
    (hf' : ∀ᶠ i in l, ∀ᶠ p in 𝓝ˢ K, (F i p).OnSphere)
    {m : ℕ} {x y : P → Face} (hv : c.Plays m K 0 (d.amp 0) x y)
    (hp : c.Planar)
    (hr : ∀ p ∈ K, (f p).Regular)
    (hw : ∀ p ∈ K, ∀ y, (f p y).2.1 ∈ Ioo 1.8 2.2 ∧
      ∀ t ∈ Icc (0:ℝ) d.T, (f p y).2.1⁻¹ < c.top t)
    {r : ι → ℝ} (he : Tendsto r l (𝓝[≠] 0)) :
      ∃ G : ι → P → Front,
        (∀ᶠ i in l, ((C i).squeeze (r i)).Rides (d.pulse (r i)) K (F i) (G i)) ∧
        (∀ p ∈ K, Front.Tends k l G f p)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge
