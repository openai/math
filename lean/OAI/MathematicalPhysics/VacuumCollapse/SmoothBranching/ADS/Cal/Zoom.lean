module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Time
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex

/-!
# Local calculus over the zoom field

Use the arc calculus for `nice` (`HolAt`) and `D` (`difZ` on basis vectors). In
particular, one may apply a generic local identity over this field in exactly the
same way as over ℝ. This doesn't involve quantitative widths or uniformity;
for those questions one needs more structure than just `nice`.

The laws are available with `[Cal.ZoomTheory]`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

section

variable [Zoom]

instance : Streets K where
  hood := nhdsZ
  rt a := K.sqrt |a|

instance {E : Type} [Sub E] [SMul K E] [Prices E] [Arcs E] : Spots K E where
  nice := HolAt
  D i f x := difZ f x (Pi.single i 1)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem hood_zoom (x : ι → K) : hood x = nhdsZ x := rfl

section

variable {E : Type} [Sub E] [SMul K E] [Prices E] [Arcs E]

theorem nice_zoom {f : (ι → K) → E} {x : ι → K} :
    nice f x ↔ HolAt f x := Iff.rfl

theorem D_zoom (i : ι) (f : (ι → K) → E) (x : ι → K) :
    D i f x = difZ f x (Pi.single i 1) := rfl

theorem dot_zoom (f : K → E) (t : K) :
    dot f t = difZ f t 1 := rfl

end

private theorem disc_unit {p : ℝ} {s : Unit → K} {t : K} :
    s ∈ disc p (fun _ => t) ↔ s () ∈ disc p t :=
  high_pi_iff.trans ⟨fun h => h (), fun h _ => h⟩

omit [DecidableEq ι] in
private theorem disc_stamp {p : ℝ} {u : Option ι → K} {t : K} {x : ι → K} :
    u ∈ disc p (stamp t x) ↔ (u none, rest u) ∈ disc p (t, x) := by
  rw [mem_disc, mem_disc, high_pi_iff, high_prod_iff, high_pi_iff]
  constructor
  · exact fun h => ⟨h none, fun i => h (some i)⟩
  · rintro ⟨h, g⟩ (_ | i)
    · exact h
    · exact g i

theorem hoodAt_zoom (t : K) : hoodAt t = nhdsZ t := by
  ext s
  constructor
  · rintro ⟨p, h⟩
    exact ⟨p, fun r hr => @h (fun _ => r) (disc_unit.mpr hr)⟩
  · rintro ⟨p, h⟩
    exact ⟨p, fun _ hr => h (disc_unit.mp hr)⟩

theorem hoodJoint_zoom (t : K) (x : ι → K) : hoodJoint t x = nhdsZ (t, x) := by
  ext s
  constructor
  · rintro ⟨p, h⟩
    exact ⟨p, fun v hv => @h (stamp v.1 v.2) (disc_stamp.mpr hv)⟩
  · rintro ⟨p, h⟩
    exact ⟨p, fun _ hu => h (disc_stamp.mp hu)⟩

variable {E : Type} [Arcs E]
  {α β : Type} [Finite α] [Finite β] {t : K} {x : ι → K}

private theorem hol_pi {X : Type} [Sub X] [Prices X] [Arcs X] {f : X → α → E} {x : X} :
    HolAt f x ↔ ∀ i, HolAt (fun y => f y i) x := by
  constructor
  · rintro ⟨p, h⟩ i
    exact ⟨p, fun _ ha hs => h ha hs i⟩
  · intro h
    unfold HolAt at h
    choose q g using h
    obtain ⟨p, hp⟩ := (Set.finite_range q).bddAbove
    exact ⟨p, fun _ ha hs i => g i ha (fun _ ht => disc_anti (hp ⟨i, rfl⟩) (hs ht))⟩

private theorem hol_matrix {X : Type} [Sub X] [Prices X] [Arcs X]
    {f : X → Matrix α β E} {x : X} :
    HolAt f x ↔ ∀ i j, HolAt (fun y => f y i j) x :=
  (hol_pi (f := fun y i j => f y i j)).trans (forall_congr' fun _ => hol_pi)

variable [Sub E] [SMul K E] [Prices E]

theorem niceAt_zoom {f : K → E} : niceAt f t ↔ HolAt f t := by
  constructor
  · rintro ⟨p, h⟩
    exact ⟨p, fun g ha hs => @h (fun s _ => g s) (fun _ => ha)
      (fun _ ht => disc_unit.mpr (hs ht))⟩
  · rintro ⟨p, h⟩
    exact ⟨p, fun _ ha hs => h (ha ()) (fun _ ht => disc_unit.mp (hs ht))⟩

theorem niceJoint_zoom {f : K → (ι → K) → E} :
    niceJoint f t x ↔ HolAt (Function.uncurry f) (t, x) := by
  constructor
  · rintro ⟨p, h⟩
    refine ⟨p, fun g ha hs => @h (fun s => stamp (g s).1 (g s).2) ?_
      (fun _ ht => disc_stamp.mpr (hs ht))⟩
    rintro (_ | i)
    · exact ha.1
    · exact ha.2 i
  · rintro ⟨p, h⟩
    exact ⟨p, fun g ha hs => @h (fun s => (g s none, rest (g s)))
      ⟨ha none, fun i => ha (some i)⟩ (fun _ ht => disc_stamp.mp (hs ht))⟩

theorem niceV_zoom {f : (ι → K) → α → E} :
    niceV f x ↔ HolAt f x := by
  rw [hol_pi]
  exact forall_congr' fun _ => nice_zoom

theorem niceM_zoom {f : (ι → K) → Matrix α β E} :
    niceM f x ↔ HolAt f x := by
  rw [hol_matrix]
  exact forall_congr' fun _ => forall_congr' fun _ => nice_zoom

theorem niceAtV_zoom {f : K → α → E} :
    niceAtV f t ↔ HolAt f t := by
  rw [hol_pi]
  exact forall_congr' fun _ => niceAt_zoom

theorem niceAtM_zoom {f : K → Matrix α β E} :
    niceAtM f t ↔ HolAt f t := by
  rw [hol_matrix]
  exact forall_congr' fun _ => forall_congr' fun _ => niceAt_zoom

theorem niceJointV_zoom {f : K → (ι → K) → α → E} :
    niceJointV f t x ↔ HolAt (Function.uncurry f) (t, x) := by
  rw [hol_pi]
  exact forall_congr' fun _ => niceJoint_zoom

theorem niceJointM_zoom {f : K → (ι → K) → Matrix α β E} :
    niceJointM f t x ↔ HolAt (Function.uncurry f) (t, x) := by
  rw [hol_matrix]
  exact forall_congr' fun _ => forall_congr' fun _ => niceJoint_zoom

end

/-- Local calculus API over the zoom field. -/
class ZoomTheory : Prop where
  city [Zoom] : City K
  laws [Zoom] : Laws K K
  factor [Zoom] : Factor K K
  lawsC [Zoom] : Laws K KC
  factorC [Zoom] : Factor K KC
  difZ_eq_sum_D [Zoom] {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
      {ι : Type} [Fintype ι] [DecidableEq ι]
      {f : (ι → K) → E} {x : ι → K} :
    nice f x → ∀ v, difZ f x v = ∑ i, v i • D i f x
  D_pi [Zoom] {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
      {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type} [Finite α]
      {f : (ι → K) → α → E} {x : ι → K} :
    niceV f x → ∀ i j, D i f x j = D i (fun y => f y j) x

attribute [instance] ZoomTheory.city ZoomTheory.laws ZoomTheory.factor
  ZoomTheory.lawsC ZoomTheory.factorC

export ZoomTheory (difZ_eq_sum_D)

variable [ZoomTheory] [Zoom]
  {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  {ι α β : Type} [Fintype ι] [DecidableEq ι] [Finite α] [Finite β]
  {x : ι → K} {t : K}

theorem niceV.difZ_D {f : (ι → K) → α → E} (hf : niceV f x) (i : ι) (j : α) :
    difZ f x (Pi.single i 1) j = D i (fun y => f y j) x :=
  ZoomTheory.D_pi hf i j

theorem niceM.difZ_D {f : (ι → K) → Matrix α β E} (hf : niceM f x)
    (i : ι) (j : α) (k : β) :
    difZ f x (Pi.single i 1) j k = D i (fun y => f y j k) x :=
  (congrFun (ZoomTheory.D_pi (f := fun y j k => f y j k)
    (x := x) (fun j => niceV_zoom.mp (hf j)) i j) k).trans (ZoomTheory.D_pi (hf j) i k)

theorem dotV_zoom {f : K → α → E} (hf : niceAtV f t) :
    dotV f t = difZ f t 1 := by
  funext j
  exact (ZoomTheory.D_pi (f := fun s => f (s ())) (x := fun _ => t) hf () j).symm

theorem dotM_zoom {f : K → Matrix α β E} (hf : niceAtM f t) :
    dotM f t = difZ f t 1 := by
  ext j k
  exact (niceM.difZ_D (f := fun s => f (s ())) (x := fun _ => t) hf () j k).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal
