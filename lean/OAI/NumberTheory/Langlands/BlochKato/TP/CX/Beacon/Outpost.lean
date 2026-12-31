module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Permit
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Escort
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fare

/-!
# Working over a fanout

The cuts at an outpost consist of a fanout from x, avoiding
the fixed y, z. Such a site is suitable for testing because we can
attach a trial seam from x to z; and suitable for attaching a cable
to either fanout, for the joint presentation.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G] [Stabilizers G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [HasContact G]
variable {I : Batch}

structure Outpost (p : Panel G) (x y z : ℕ) (T : Finset ℕ) (K : Set (HD I G)) :
    Prop extends Room x y z where
  fan : Fanout p x y T K
  free : z ∉ T

open _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path
variable {p : Panel G} {S : Finset (Place ℚ)} {π : I.Blocks}
variable {E : Point} {U P X : Hull E I G} {D ι : Type}
variable {x x' y z : ℕ} {T : Finset ℕ} {K : Set (HD I G)}
variable {l : Lantern U P X D ι} {c : Cable I G}
local notation "s" => c.fuse S x y z
variable {H : HS I G}

section
omit [Stabilizers G] [SecondCountableTopology G] [HasContact G]

theorem Outpost.test (o : Outpost p x y z T K) (trial : Trial p.P H) :
    Fanout p x y (insert z T) ((inspect S x z H).add K) :=
  o.fan.leaf o.xz o.yz o.free trial.flat trial.familiar

theorem inspect_ok (ne : x ≠ z) (trial : Trial p.P H) :
    (inspect S x z H).Ok (Envoy S) :=
  trial.familiar.envoy ne (pow_le_pow_right₀ HB.natScale_ge_one (by decide))

theorem isolated (xy : x ≠ y) (f : Fanout p x y T K) :
    y ∉ insert x T := by simp [xy.symm, f.not_y]

end

namespace Outpost

variable {R : Type} [Ring R] {F : Fabric R (HD I G)}

theorem good (o : Outpost p x y z T K) (u : p.Use F) (hc : c.OK p) :
    (s).Good F K :=
  hc.good S u o.fan.tree (Finset.mem_insert_self ..)
    (isolated o.xy o.fan) (by simp [o.xz.symm, o.free]) o.toRoom

theorem test_good (o : Outpost p x y z T K) (u : p.Use F)
    (hc : c.OK p) (trial : Trial p.P H) (rings : Rings π S p x z c H) :
    (s).Good F ((inspect S x z H).add K) :=
  let f := o.test (S := S) trial
  let out := isolated o.xy f
  ⟨hc.clearB S u f.tree o.xy out,
   rings.clear hc u (hc.treeB S f.tree (Finset.mem_insert_self ..) out z)
    o.xz trial (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) y⟩

end Outpost

variable [Fintype ι] [Fintype D] [DecidableEq D] [DecidableEq ι]

namespace Permit

theorem here (r : Permit p S π y l) (f : Fanout p x y T K) :
    l.Here K := by
  constructor
  · rw [r.leap]; exact (tall r.ok y).here f.tree r.nat.pUse.loom
  · rw [r.leap]; exact (tall r.ok y).here f.tree r.nat.xUse.loom

theorem fit (r : Permit p S π y l) (o : Outpost p x y z T K) (hc : c.OK p) :
    l.Fit S s K :=
  ⟨(hc.thickB S o.xy z).ok, (hc.thickG S o.xz y).ok,
   o.good r.nat.uUse hc, o.good r.nat.pUse hc, o.good r.nat.xUse hc⟩

theorem test_fit [HitchAPI G] (r : Permit p S π y l)
    (o : Outpost p x y z T K) (hc : c.OK p) (trial : Trial p.P H) :
    l.Fit S s ((inspect S x z H).add K) :=
  let rooms := r.fit o hc
  let rings := hc.rings o.xz trial r.broad r.long
  ⟨rooms.b, rooms.g,
   o.test_good r.nat.uUse hc trial rings,
   o.test_good r.nat.pUse hc trial rings,
   o.test_good r.nat.xUse hc trial rings⟩

theorem step [PaletteAPI G] (r : Permit p S π y l)
    {c' : Cable I G} {e : Seam G} (h : Hop p e c c')
    (ne : x' ≠ x) (left : Room x y z) (right : Room x' y z)
    (k : K = edge x' x e) :
    l.Step S s (c'.fuse S x' y z) (truck S x' x e) K where
  budget := h.budget S ne left right
  mem := k.symm ▸ (show seam x' x (HS.const I e) ∈ edge x' x e from rfl)
  pop := h.pop
  dose := by
    change HTriad (turn (turn c.g)) _ _
    rw [turn_turn]
    exact h.dose.swap
  u := h.cross S r.nat.uUse ne left right k
  p := h.cross S r.nat.pUse ne left right k
  x := h.cross S r.nat.xUse ne left right k

end Permit
end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
