module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Session
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Ticks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Rails: regularity in a Station session

`Regular w r` bundles liftability, regularity testing width `w` and extra
probes `r` for arc-analyticity. Here are basic rules for regularity
and motion tests, and terrain nesting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

variable [Zoom] {w w' : ℝ} {r r' : Probes}
variable {E R : Type} [Reps E R] [Arcs E] {f g : KV 4 → E}

/-- The tests in a `Regular` condition. -/
def Rail (w : ℝ) (r : Probes) (a : K → KV 4) : Prop :=
  (Arc a ∧ ∃ x, Set.MapsTo a delta (disc w x)) ∨
  ∃ b ∈ r, a = fun t => (b t).2

namespace Regular

theorem arc (hf : Regular w r f) {a : K → KV 4} (ha : Rail w r a) :
    Arc (fun t => f (a t)) := by
  rcases ha with ⟨ha, x, hx⟩|⟨b, hb, rfl⟩
  · exact (hf.hol x).arc ha hx
  · exact hf.watches b hb

theorem by_rail (hf : Lifts f) (arc : ∀ a, Rail w r a → Arc (fun t => f (a t))) :
    Regular w r f where
  lifts := hf
  hol x _ ha hx := arc _ (.inl ⟨ha,x,hx⟩)
  watches a ha := arc _ (.inr ⟨a,ha,rfl⟩)

theorem atZ (hf : Regular w r f) (x : KV 4) : HolAt f x :=
  (hf.hol x).at_disc (mem_disc_self ..)

theorem mono (hf : Regular w r f) (hw : w ≤ w') (hr : r' ⊆ r) :
    Regular w' r' f where
  lifts := hf.lifts
  hol x := (hf.hol x).mono (disc_anti hw)
  watches a ha := hf.watches a (hr ha)

theorem const (z : E) : Regular w r (fun _ => z) :=
  by_rail (.const z) (fun _ _ => .const _)

section
variable {ι : Type} {F : KV 4 → ι → E}

theorem apply (hf : Regular w r F) (i : ι) : Regular w r (fun x => F x i) :=
  by_rail (hf.lifts.apply i) (fun _ ha => (hf.arc ha).apply i)

theorem pi (hf : ∀ i, Regular w r (fun x => F x i)) : Regular w r F :=
  by_rail (.pi fun i => (hf i).lifts) (fun _ ha => arc_pi_iff.mpr fun i => (hf i).arc ha)
end

section
variable {m n : Type} {F : KV 4 → Matrix m n E}

theorem entry (hf : Regular w r F) (i : m) (j : n) : Regular w r (fun x => F x i j) :=
  by_rail (hf.lifts.entry i j) (fun _ ha => (hf.arc ha).entry i j)

theorem matrix (hf : ∀ i j, Regular w r (fun x => F x i j)) : Regular w r F :=
  by_rail (.matrix fun i j => (hf i j).lifts)
    (fun _ ha => arc_matrix_iff.mpr fun i j => (hf i j).arc ha)
end

section Algebra
variable [AddCommGroup E] [Module K E] [Prices E] [Cart E]

theorem smul [SMul ℝ R] [RepsSMul K ℝ E R] {a : KV 4 → K}
    (ha : Regular w r a) (hf : Regular w r f) :
    Regular w r (a • f) :=
  by_rail (ha.lifts.smul hf.lifts) (fun _ hb => (ha.arc hb).smul (hf.arc hb))

variable [AddCommGroup R] [RepsGroup E R]

theorem neg (hf : Regular w r f) : Regular w r (-f) :=
  by_rail hf.lifts.neg (fun _ ha => (hf.arc ha).neg)

theorem add (hf : Regular w r f) (hg : Regular w r g) : Regular w r (f + g) :=
  by_rail (hf.lifts.add hg.lifts) (fun _ ha => (hf.arc ha).add (hg.arc ha))

theorem sub (hf : Regular w r f) (hg : Regular w r g) : Regular w r (f - g) :=
  by_rail (hf.lifts.sub hg.lifts) (fun _ ha => (hf.arc ha).sub (hg.arc ha))

theorem sum {ι : Type} (s : Finset ι) {F : KV 4 → ι → E}
    (hf : ∀ i ∈ s, Regular w r (fun x => F x i)) :
    Regular w r (fun x => ∑ i ∈ s, F x i) :=
  by_rail (.sum fun i hi => (hf i hi).lifts)
    (fun _ ha => .sum fun i hi => (hf i hi).arc ha)

end Algebra

theorem mul {a b : KV 4 → K} (ha : Regular w r a) (hb : Regular w r b) :
    Regular w r (a * b) :=
  ha.smul hb

theorem inv [ArcTheory] {a : KV 4 → K} (ha : Regular w r a) {p : ℝ}
    (hp : ∀ x, ExactPrice p (a x)) : Regular w r a⁻¹ :=
  by_rail (ha.lifts.inv fun x _ => (hp x).ne_zero)
    (fun _ hb => (ha.arc hb).inv (fun _ _ => (hp _).price) (hp _).low)

end Regular

theorem Warm.mono {g : Cloth K} (hg : Warm w r g) (hw : w ≤ w') (hr : r' ⊆ r) :
    Warm w' r' g :=
  { hg with toRegular := hg.toRegular.mono hw hr }

/-! ### Extending motion tests -/

open Ell
variable {h : K}

namespace Extension
variable {a : K → K × KV 4} {p : ℝ} {V : K → KV 4 → KV 4}
omit [Reps E R]

theorem arc (e : Extension h r a p V) : Arc (fun t => (a t).2) := by
  have hv : Arc (fun t => V t (a 0).2) :=
    e.hol.arc (Arc.id.pair (.const _)) (fun _ ht => ⟨ht, mem_disc_self ..⟩)
  exact ((Arc.const _).add hv).congr (fun t ht => (e.center t ht).symm)

theorem mem_disc [ArcTheory] (e : Extension h r a p V) {t : K} (ht : t ∈ delta) :
    (a t).2 ∈ disc p (a 0).2 :=
  e.arc.high_sub_zero (by
    intro u hu
    rw [e.center u hu, add_sub_cancel_left]
    exact e.price u hu _ (mem_disc_self ..)) ht

theorem moves (e : Extension h r a p V) (hf : ∀ b ∈ r, Arc (fun t => f (b t).2)) :
    Moves p (a 0).2 V f := by
  intro y hy
  obtain ⟨b, hb, hby⟩ := e.extend y hy
  exact (hf b hb).congr (fun t ht => congrArg f (hby t ht))

theorem by_moves (e : Extension h r a p V) (hf : Moves p (a 0).2 V f) :
    Arc (fun t => f (a t).2) :=
  (hf _ (mem_disc_self ..)).congr (fun t ht => congrArg f (e.center t ht).symm)

end Extension

theorem Trackable.reg (hr : Trackable h r) : Regular w r (fun x => x) where
  lifts := .id
  hol _ := .id
  watches a ha := by
    obtain ⟨_,_,e⟩ := hr a ha
    exact e.arc

theorem Rail.arc {a : K → KV 4} (ha : Rail w r a) (hr : Trackable h r) : Arc a :=
  hr.reg.arc ha

theorem Rail.mem_disc [ArcTheory] {a : K → KV 4} (ha : Rail w r a)
    (hw : 0 ≤ w) (hr : Trackable h r) {t : K} (ht : t ∈ delta) :
    a t ∈ disc 0 (a 0) := by
  rcases ha with ⟨_,x,hx⟩|⟨b,hb,rfl⟩
  · rw [disc_eq (disc_anti hw (hx zero_mem_delta))]
    exact disc_anti hw (hx ht)
  · obtain ⟨_,_,e⟩ := hr b hb
    exact disc_anti e.nonneg (e.mem_disc ht)

/-! ### Through the terrain -/

theorem Stable.compl {Z : Set (KV 4)} (hZ : Stable w Z) :
    Stable w Zᶜ := by
  intro x hx y hy hy'
  exact hx (hZ y hy' (by rw [disc_eq hy]; exact mem_disc_self ..))

theorem miss_shadow {W : Hy (Set (V 4))} {x : KV 4} (hx : x ∉ shadowSet W) :
    x ∈ shadowSet (fun [_] => (W : Set (V 4))ᶜ) :=
  ⟨_, Reads.rep x, ev_not.mpr (fun hm => hx ⟨_, Reads.rep x, hm⟩)⟩

variable [Request] [Design] [Forecast] {d : Dial} {A : Arena}
variable {G : Hy (Ground ℝ)} {θ : Hy ℝ} {e : ℝ} {i j : ℕ}

namespace Channel
variable (C : Channel d A h G θ e i) {x : KV 4}

theorem deep (hx : C.c x ≠ 0) : x ∈ A.deep i :=
  C.vanishes (show C.c₀ x ≠ 0 by rw [C.order x hx]; exact one_ne_zero)

theorem off (hx : x ∉ shadowSet C.W) : C.c x = 1 :=
  C.reaches x (miss_shadow hx) x (mem_disc_self ..)

theorem away (hx : x ∈ A.deep (i+1)) : x ∉ shadowSet C.W :=
  C.disjoint.notMem_of_mem_right hx

theorem full (hx : x ∈ A.deep (i+1)) : C.c x = 1 :=
  C.off (C.away hx)

include C in
theorem back (hx : x ∈ A.deep (i+1)) : x ∈ A.deep i :=
  C.deep (by rw [C.full hx]; exact one_ne_zero)

end Channel

namespace Terrain
variable (t : Terrain d A h G θ e)
include t

theorem deep (hij : i ≤ j) (hj : j ≤ d.N) : A.deep j ⊆ A.deep i := by
  induction j, hij using Nat.le_induction with
  | base => exact .rfl
  | succ j _ ih =>
    obtain ⟨C⟩ := t.channel j hj
    exact fun _ hx => ih (Nat.le_of_succ_le hj) (C.back hx)

theorem probe (hij : i ≤ j) (hj : j ≤ d.N + 1) : A.probe j ⊆ A.probe i := by
  induction j, hij using Nat.le_induction with
  | base => exact .rfl
  | succ j _ ih =>
    exact (t.probes j (Nat.le_of_succ_le_succ hj)).trans (ih (Nat.le_of_succ_le hj))

theorem reg (hij : i ≤ j) (hj : j ≤ d.N + 1)
    (hf : Regular (d.width i) (A.probe i) f) :
    Regular (d.width j) (A.probe j) f :=
  hf.mono (d.width_mono.monotone hij) (t.probe hij hj)

theorem eligible {seed g : Cloth K} (hij : i ≤ j) (hj : j ≤ d.N + 1)
    (hg : Eligible d A seed i g) :
    Eligible d A seed j g :=
  ⟨hg.toWarm.mono (d.width_mono.monotone hij) (t.probe hij hj), hg.close⟩

end Terrain

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station
