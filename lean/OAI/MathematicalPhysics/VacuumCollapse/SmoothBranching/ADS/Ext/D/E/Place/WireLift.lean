module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Wire

/-!
# Auxiliary operations on E hard labels

Kernel of helper lemmas for lifting operations. In particular,
`WireLift.lifts_wire` and `WireLift.lifts_*shift` are **joint** versions
of the (weaker, curried) facts from `Wiring.Discrete`. They compose
with other Lifts(On) in each argument. None of the lifts require wiring laws.

Also contains a rule for restricting digits: `Code.slice_wire`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section
section
namespace WireLift

open ZoomCalc

/-- Choose between liftable operations by a liftable standard index. -/
lemma by_index {A B R S D : Type} [Reps A R] [Reps B S] [Reps D D] [StandardZ D]
    {U : Set A} {f : A → D} {g : D → A → B} (h : LiftsOn f U) (k : ∀ i, LiftsOn (g i) U) :
    LiftsOn (fun a => g (f a) a) U := by
  exact ⟨fun x => (k (h.model x)).model x, fun a ha x hx =>
    ((k (f a)).models ha hx).congr ((h.models ha hx).ev_standard.mono fun e =>
      congrArg (fun i => (k i).model x) e.symm)⟩

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}

lemma lifts_wire : Lifts fun p : K × Slate m K => wire p.1 p.2 :=
  (LiftsOn.id.snd.linear rect).pair (LiftsOn.id.fst.smul (LiftsOn.id.snd.linear rect))

section

variable {A R : Type} [Reps A R] {U : Set A}
    {d : A → Date m} {src : A → Dot} {v : A → Tag → K}
    {h : A → Job m → Tag → K} {x : A → Chit m K} {r : A → Ray m}

lemma cap (hr : LiftsOn r U) (hx : LiftsOn x U) :
    LiftsOn (fun a => (r a).cap (x a)) U :=
  by_index (g := fun s a => s.cap (x a)) hr fun s =>
    hx.linear { s.cap with map_smul' := s.cap_smul }

lemma put (hr : LiftsOn r U) (hx : LiftsOn x U) :
    LiftsOn (fun a => (r a).put (x a)) U :=
  by_index (g := fun s a => s.put (x a)) hr fun s =>
    hx.linear { s.put with map_smul' := s.put_smul }

lemma bump (hd : LiftsOn d U) (hs : LiftsOn src U) (hv : LiftsOn v U) (hx : LiftsOn x U) :
    LiftsOn (fun a => Chit.bump (d a) (src a) (v a) (x a)) U := by
  refine by_index (g := fun i a => Chit.bump i.1 i.2 (v a) (x a)) (hd.pair hs) ?_
  intro i
  refine LiftsOn.pi fun j => ?_
  change LiftsOn (fun a => (tagAt i.1 j).elim 0 (fun t => v a t * x a i)) U
  cases tagAt i.1 j with
  | none => exact LiftsOn.const _
  | some t => exact (hv.apply t).mul (hx.apply i)

lemma chit_shift (hd : LiftsOn d U) (hs : LiftsOn src U) (hv : LiftsOn v U) (hx : LiftsOn x U) :
    LiftsOn (fun a => Chit.shift (d a) (src a) (v a) (x a)) U :=
  hx.add (bump hd hs hv hx)

lemma ray_shift (hr : LiftsOn r U) (hd : LiftsOn d U) (hs : LiftsOn src U)
    (hv : LiftsOn v U) (hx : LiftsOn x U) :
    LiftsOn (fun a => (r a).shift (d a) (src a) (v a) (x a)) U :=
  hx.add (cap hr (bump hd hs hv hx))

lemma slate_shift {y : A → Slate m K}
    (hd : LiftsOn d U) (hs : LiftsOn src U) (hh : LiftsOn h U) (hy : LiftsOn y U) :
    LiftsOn (fun a => Slate.shift (d a) (src a) (h a) (y a)) U :=
  LiftsOn.pi fun s => ray_shift (.const s) hd hs (hh.apply s.node.job) (hy.apply s)

lemma code_shift {e : A → Code m K}
    (hd : LiftsOn d U) (hs : LiftsOn src U) (hh : LiftsOn h U) (he : LiftsOn e U) :
    LiftsOn (fun a => Code.shift (d a) (src a) (h a) (e a)) U :=
  let block {y : A → Slate m K} (hy : LiftsOn y U) :=
    hy.add (((slate_shift hd hs hh hy).sub hy).linear rect)
  (block he.fst).pair (block he.snd)

end

open ZoomCalc.LiftsOn

lemma lifts_chit_shift : Lifts fun p : Date m × Dot × (Tag → K) × Chit m K =>
    Chit.shift p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  chit_shift id.fst id.snd.fst id.snd.snd.fst id.snd.snd.snd

lemma lifts_ray_shift : Lifts fun p : Ray m × Date m × Dot × (Tag → K) × Chit m K =>
    p.1.shift p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  ray_shift id.fst id.snd.fst id.snd.snd.fst id.snd.snd.snd.fst id.snd.snd.snd.snd

lemma lifts_slate_shift : Lifts fun p : Date m × Dot × (Job m → Tag → K) × Slate m K =>
    Slate.shift p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  slate_shift id.fst id.snd.fst id.snd.snd.fst id.snd.snd.snd

lemma lifts_shift : Lifts fun p : Date m × Dot × (Job m → Tag → K) × Code m K =>
    Code.shift p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  code_shift id.fst id.snd.fst id.snd.snd.fst id.snd.snd.snd

end WireLift
end

/-! ## Restrict to any digit set -/

open ZoomCalc
open scoped Classical
variable [Request] [Design] [Forecast] [Zoom] {m : Menu}

@[expose] def Chit.slice (s : Set (Index m)) : Chit m K →ₗ[K] Chit m K where
  toFun := s.indicator
  map_add' := s.indicator_add
  map_smul' c x := by funext i; by_cases h : i ∈ s <;> simp [h]

@[expose] def Slate.slice (s : Set (Index m)) : Slate m K →ₗ[K] Slate m K where
  toFun y r := Chit.slice s (y r)
  map_add' _ _ := by funext; simp
  map_smul' _ _ := by funext; simp

@[expose] def Code.slice (s : Set (Index m)) : Code m K →ₗ[K] Code m K :=
  LinearMap.prodMap (Slate.slice s) (Slate.slice s)

lemma Chit.slice_apply (s : Set (Index m)) (x : Chit m K) :
    Chit.slice s x = s.indicator x := rfl

lemma Slate.slice_apply (s : Set (Index m)) (y : Slate m K) (r : Ray m) :
    Slate.slice s y r = Chit.slice s (y r) := rfl

lemma Slate.slice_put (s : Set (Index m)) (r : Ray m) (x : Chit m K) :
    Slate.slice s (r.put x) = r.put (Chit.slice s x) := by
  funext r'
  rw [slice_apply, Ray.put_apply, Ray.put_apply]
  split
  · funext i; by_cases h : i ∈ s <;> simp [Chit.slice_apply, h, Ray.cap_at]
  · exact map_zero _

variable [Wire]

/-- Digit locality of rectification. -/
lemma rect_at {y z : Slate m K} {i : Index m} (h : ∀ r, y r i = z r i) (r : Ray m) :
    rect y r i = rect z r i := by
  let F : Fund m := fun j => if j = i then ⊥ else ⊤
  have hf : F.Backs (y-z) := by
    intro v j
    by_cases e : j = i <;> simp [F, e, h]
  simpa [F, sub_eq_zero] using Wire.law.funded_rect hf r i

lemma Slate.slice_rect (s : Set (Index m)) (y : Slate m K) :
    Slate.slice s (rect y) = rect (Slate.slice s y) := by
  funext r i
  rw [slice_apply, Chit.slice_apply]
  by_cases h : i ∈ s
  · rw [Set.indicator_of_mem h]
    exact rect_at (fun _ => by simp [slice_apply, Chit.slice_apply, h]) r
  · rw [Set.indicator_of_notMem h]
    simpa using rect_at (y := 0) (z := Slate.slice s y) (i := i)
      (fun _ => by simp [slice_apply, Chit.slice_apply, h]) r

lemma Code.slice_wire (s : Set (Index m)) (k : K) (y : Slate m K) :
    Code.slice s (wire k y) = wire k (Slate.slice s y) := by
  simp only [wire_eq, slice, LinearMap.prodMap_apply, map_smul, Slate.slice_rect]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
