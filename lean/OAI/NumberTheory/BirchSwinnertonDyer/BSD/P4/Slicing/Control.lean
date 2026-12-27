module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.OpenSub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct

/-!
# Controlled arrays and their extension to scheme points

A Control is a predicate on arrays (and their anchors) like a notion
of convergence, compatible with ring operations and inversion at units.
The induced relation on arrays of scheme points, Tracks, is functorial
and, for local-ring arrays, Zariski-local. We use this for simultaneous bounds on scalar
families and power series families.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.P4.Slicing


variable {k I A : Type} [CommRing k] [CommRing A]

/-- Control on arrays of ring elements. -/
structure Control (F : Filter I) (η : k →+* A) where
  Good (a : A) (x : I → A) : Prop
  congr' {a : A} {x y : I → A} : Good a x → x =ᶠ[F] y → Good a y
  const (c : k) : Good (η c) (fun _ => η c)
  add' {a b : A} {x y : I → A} : Good a x → Good b y → Good (a + b) (fun i => x i + y i)
  mul' {a b : A} {x y : I → A} : Good a x → Good b y → Good (a * b) (fun i => x i * y i)
  inv' {a : A} {x : I → A} : Good a x → IsUnit a →
    (∀ᶠ i in F, IsUnit (x i)) ∧ Good (Ring.inverse a) (fun i => Ring.inverse (x i))

namespace Control

variable {F : Filter I} {η : k →+* A} (C : Control F η)

lemma zero : C.Good 0 (fun _ => 0) := by simpa using C.const 0

lemma one : C.Good 1 (fun _ => 1) := by simpa using C.const 1

lemma natCast (n : ℕ) : C.Good n (fun _ => n) := by simpa using C.const n

namespace Good

variable {C} {a b : A} {x y : I → A}

lemma congr (h : C.Good a x) (e : x =ᶠ[F] y) : C.Good a y := C.congr' h e


lemma add (h : C.Good a x) (k : C.Good b y) : C.Good (a + b) (fun i => x i + y i) :=
  C.add' h k

lemma mul (h : C.Good a x) (k : C.Good b y) : C.Good (a * b) (fun i => x i * y i) :=
  C.mul' h k

lemma neg (h : C.Good a x) : C.Good (-a) (fun i => -x i) := by
  simpa using (C.const (-1)).mul h

lemma sub (h : C.Good a x) (k : C.Good b y) : C.Good (a - b) (fun i => x i - y i) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma pow (h : C.Good a x) (n : ℕ) : C.Good (a ^ n) (fun i => x i ^ n) := by
  induction n with
  | zero => simpa using C.one
  | succ n ih => simpa only [pow_succ] using ih.mul h

lemma eventually_isUnit (h : C.Good a x) (ha : IsUnit a) : ∀ᶠ i in F, IsUnit (x i) :=
  (C.inv' h ha).1

lemma inverse (h : C.Good a x) (ha : IsUnit a) :
    C.Good (Ring.inverse a) (fun i => Ring.inverse (x i)) :=
  (C.inv' h ha).2

end Good

variable {J : Type*} {C}

lemma sum {s : Finset J} {a : J → A} {x : I → J → A}
    (h : ∀ j ∈ s, C.Good (a j) (fun i => x i j)) :
    C.Good (∑ j ∈ s, a j) (fun i => ∑ j ∈ s, x i j) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using C.zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun _ k => h _ (Finset.mem_insert_of_mem k))

lemma prod {s : Finset J} {a : J → A} {x : I → J → A}
    (h : ∀ j ∈ s, C.Good (a j) (fun i => x i j)) :
    C.Good (∏ j ∈ s, a j) (fun i => ∏ j ∈ s, x i j) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using C.one
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (h j (by simp)).mul (ih fun _ k => h _ (Finset.mem_insert_of_mem k))

variable (C)

/-- The ring of controlled scalar arrays together with their anchors. -/
def run : Subring (A × (I → A)) where
  carrier := {z | C.Good z.1 z.2}
  zero_mem' := C.zero
  one_mem' := C.one
  add_mem' := C.add'
  mul_mem' := C.mul'
  neg_mem' := Good.neg

def anchor : C.run →+* A := (RingHom.fst ..).comp C.run.subtype

def read (i : I) : C.run →+* A :=
  (Pi.evalRingHom _ i).comp ((RingHom.snd ..).comp C.run.subtype)

variable {B : Type} [CommRing B]

def lift (a : B →+* A) (x : I → B →+* A) (h : ∀ b, C.Good (a b) (fun i => x i b)) :
    B →+* C.run :=
  (a.prod (RingHom.pi x)).codRestrict C.run h

def base : k →+* C.run := C.lift η (fun _ => η) C.const


lemma good (z : C.run) : C.Good (C.anchor z) (fun i => C.read i z) := z.2

lemma ext {z w : C.run} (h : C.anchor z = C.anchor w)
    (k : ∀ i, C.read i z = C.read i w) : z = w :=
  Subtype.ext (Prod.ext h (funext k))

lemma anchor_base : C.anchor.comp C.base = η := rfl

lemma read_base (i : I) : (C.read i).comp C.base = η := rfl

lemma isUnit {z : C.run} (h : IsUnit (C.anchor z)) (k : ∀ i, IsUnit (C.read i z)) :
    IsUnit z := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨⟨_, _⟩, (C.good z).inverse h⟩, C.ext ?_ ?_⟩
  · exact Ring.mul_inverse_cancel _ h
  · exact fun i => Ring.mul_inverse_cancel _ (k i)

/-- Modify the running indices outside a large set, by the anchor.
This avoids filter germs in our definition of Tracks. -/
lemma exists_patch {s : Set I} (hs : s ∈ F) :
    ∃ φ : C.run →+* C.run,
      φ.comp C.base = C.base ∧ C.anchor.comp φ = C.anchor ∧
      (∀ i ∈ s, (C.read i).comp φ = C.read i) ∧
      (∀ i ∉ s, (C.read i).comp φ = C.anchor) := by
  classical
  let r i := if i ∈ s then C.read i else C.anchor
  let φ := C.lift C.anchor r fun z => (C.good z).congr (by
    filter_upwards [hs] with i hi
    simp [r, hi])
  refine ⟨φ, ?_, rfl, fun i hi => _root_.ite_eq_left hi, fun i hi => _root_.ite_eq_right hi⟩
  apply RingHom.ext; intro x
  refine C.ext rfl fun i => ?_
  change r i (C.base x) = _
  unfold r
  split <;> rfl

lemma patch_isUnit {z : C.run} (h : IsUnit (C.anchor z)) :
    ∃ φ : C.run →+* C.run, φ.comp C.base = C.base ∧ C.anchor.comp φ = C.anchor ∧
      (∀ᶠ i in F, (C.read i).comp φ = C.read i) ∧ IsUnit (φ z) := by
  have hs : {i | IsUnit (C.read i z)} ∈ F := (C.good z).eventually_isUnit h
  obtain ⟨φ, b, a, y, n⟩ := C.exists_patch hs
  refine ⟨φ, b, a, eventually_of_mem hs y, C.isUnit ?_ (fun i => ?_)⟩
  · rw [← RingHom.comp_apply, a]
    exact h
  rw [← RingHom.comp_apply]
  by_cases hi : IsUnit (C.read i z)
  · rw [y i hi]; exact hi
  · rw [n i hi]; exact h

/-- The predicate on array points: the anchor and (eventually) the array
are represented simultaneously by a point with values in the run ring.
This formulation gives both functoriality and, for A local, Zariski locality. -/
def Tracks (X : Sch k) (x : X.pt η) (y : I → X.pt η) : Prop :=
  ∃ z : X.pt C.base, X.map _ C.anchor_base z = x ∧
    (fun i => X.map _ (C.read_base i) z) =ᶠ[F] y

variable {X Y : Sch k} {C}

lemma tracks (C : Control F η) (z : X.pt C.base) :
    C.Tracks X (X.map _ C.anchor_base z) (fun i => X.map _ (C.read_base i) z) :=
  ⟨z, rfl, EventuallyEq.rfl⟩


lemma Tracks.congr {x : X.pt η} {y y' : I → X.pt η} (h : C.Tracks X x y)
    (e : y =ᶠ[F] y') : C.Tracks X x y' := by
  obtain ⟨z, a, b⟩ := h
  exact ⟨z, a, b.trans e⟩

lemma Tracks.map {x : X.pt η} {y : I → X.pt η} (h : C.Tracks X x y) (f : X ⟶ Y) :
    C.Tracks Y (f.app η x) (fun i => f.app η (y i)) := by
  obtain ⟨z, rfl, b⟩ := h
  refine ⟨f.app C.base z, (f.naturality ..).symm, ?_⟩
  filter_upwards [b] with i hi
  rw [← f.naturality, hi]

lemma Tracks.prod {x : X.pt η} {x' : Y.pt η} {y : I → X.pt η} {y' : I → Y.pt η}
    (h : C.Tracks X x y) (h' : C.Tracks Y x' y') :
    C.Tracks (X.prod Y) (x, x') (fun i => (y i, y' i)) := by
  obtain ⟨z, rfl, b⟩ := h
  obtain ⟨w, rfl, c⟩ := h'
  refine ⟨(z, w), rfl, ?_⟩
  filter_upwards [b, c] with i h₁ h₂
  exact Prod.ext h₁ h₂


lemma tracks_pi {J : Type} [Finite J] (X : J → Sch k)
    {x : (Sch.pi X).pt η} {y : I → (Sch.pi X).pt η}
    (h : ∀ j, C.Tracks (X j) (x j) (fun i => y i j)) : C.Tracks (Sch.pi X) x y := by
  choose z a b using h
  refine ⟨z, funext a, ?_⟩
  filter_upwards [eventually_all.mpr b] with i hi
  exact funext hi

lemma tracks_const (C : Control F η) (X : Sch k) (x : X.pt (.id k)) :
    C.Tracks X (X.map η (g := η) rfl x) (fun _ => X.map η (g := η) rfl x) := by
  refine ⟨X.map C.base (g := C.base) rfl x, ?_, .of_forall (fun i => ?_)⟩
  · rw [X.map_map]; exact X.map_congr C.anchor_base _
  dsimp only
  rw [X.map_map]; exact X.map_congr (C.read_base i) _

lemma tracks_ga (a : A) (x : I → A) :
    C.Tracks (GS.Ga k).space a x ↔ C.Good a x := by
  constructor
  · rintro ⟨z, rfl, b⟩
    exact (C.good z).congr b
  · intro h
    exact C.tracks (X := (GS.Ga k).space) (⟨⟨a, x⟩, h⟩ : C.run)


lemma tracks_spec (p : k →+* B) (x : (Sch.spec p).pt η) (y : I → (Sch.spec p).pt η) :
    C.Tracks (Sch.spec p) x y ↔ ∀ b, C.Good (x.1 b) (fun i => (y i).1 b) := by
  constructor
  · rintro ⟨z, rfl, h⟩ b
    exact (C.good (z.1 b)).congr (h.fun_comp (fun t => t.1 b))
  · intro h
    let φ := C.lift x.1 (fun i => (y i).1) h
    have hφ : φ.comp p = C.base := by
      apply RingHom.ext; intro c
      exact C.ext (RingHom.congr_fun x.2 c) (fun i => RingHom.congr_fun (y i).2 c)
    exact ⟨⟨φ, hφ⟩, rfl, .of_forall (fun _ => rfl)⟩

/-- Compatibility under coefficient map. -/
lemma Tracks.push {x : X.pt η} {y : I → X.pt η} (h : C.Tracks X x y)
    {θ : k →+* B} {D : Control F θ}
    (p : A →+* B) (hp : p.comp η = θ)
    (h_good : ∀ {a t}, C.Good a t → D.Good (p a) (fun i => p (t i))) :
    D.Tracks X (X.map p hp x) (fun i => X.map p hp (y i)) := by
  obtain ⟨z, rfl, b⟩ := h
  let φ := D.lift (p.comp C.anchor) (fun i => p.comp (C.read i)) (fun t => h_good (C.good t))
  have hφ : φ.comp C.base = D.base := by
    apply RingHom.ext; intro c
    exact D.ext (RingHom.congr_fun hp c) (fun _ => RingHom.congr_fun hp c)

  refine ⟨X.map φ hφ z, ?_, ?_⟩
  · rw [X.map_map, X.map_map]; rfl
  filter_upwards [b] with i hi
  rw [← hi, X.map_map, X.map_map]; rfl


variable [IsLocalRing A]

/-- If the anchor is in an open, we can arrange the run-ring point to be there. -/
lemma Tracks.exists_open {x : X.pt η} {y : I → X.pt η} (h : C.Tracks X x y)
    (U : X.scheme.left.Opens) (hu : X.support x ∈ U) :
    ∃ z : X.pt C.base, Set.range (X.probe z) ⊆ U ∧ X.map _ C.anchor_base z = x ∧
      (fun i => X.map _ (C.read_base i) z) =ᶠ[F] y := by
  obtain ⟨z, rfl, e⟩ := h
  rw [Sch.support, Sch.probe_map] at hu
  let V : Set (PrimeSpectrum C.run) := X.probe z ⁻¹' U
  have hopen : IsOpen V := U.isOpen.preimage (X.probe z).continuous
  have hh : PrimeSpectrum.comap C.anchor (IsLocalRing.closedPoint A) ∈ V := hu
  obtain ⟨_, ⟨d, rfl⟩, hd, hd'⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hh hopen
  obtain ⟨φ, hφ, ha, hr, hu⟩ := C.patch_isUnit
    (show IsUnit (C.anchor d) from IsLocalRing.notMem_maximalIdeal.mp hd)
  refine ⟨X.map φ hφ z, ?_, ?_, ?_⟩
  · rw [Sch.probe_map]
    rintro _ ⟨p, rfl⟩
    apply hd' (a := PrimeSpectrum.comap φ p)
    change φ d ∉ p.asIdeal
    exact fun hm => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hu)
  · rw [X.map_map]
    exact X.map_congr ha z
  · refine .trans ?_ e
    filter_upwards [hr] with i hi
    rw [X.map_map]
    exact X.map_congr hi z

lemma Tracks.eventually_open {x : X.pt η} {y : I → X.pt η} (h : C.Tracks X x y)
    (U : X.OpenSub) (hu : U.contains x) : ∀ᶠ i in F, U.contains (y i) := by
  obtain ⟨z, hz, -, e⟩ := h.exists_open _ ((U.contains_local x).mp hu)
  filter_upwards [e] with i hi
  rw [← hi]
  exact U.contains_map ((U.contains_iff _).mpr hz) ..

/-- Lift through an open. -/
lemma tracks_lift (j : Y ⟶ X) [IsOpenImmersion j.scheme.left]
    {x : Y.pt η} {y : I → X.pt η} (h : C.Tracks X (j.app _ x) y) :
    ∃ t, C.Tracks Y x t ∧ (fun i => j.app η (t i)) =ᶠ[F] y := by
  obtain ⟨z, hz, a, e⟩ := h.exists_open _ ((j.range_app_local _).mp ⟨x, rfl⟩)
  obtain ⟨w, rfl⟩ := (j.range_app_of_open _).mpr hz
  rw [← j.naturality] at a
  rw [← j.app_injective_of_mono _ a]
  refine ⟨_, C.tracks w, .trans ?_ e⟩
  exact .of_forall (fun i => j.naturality ..)

lemma tracks_of_open (j : Y ⟶ X) [IsOpenImmersion j.scheme.left]
    {x : Y.pt η} {t : I → Y.pt η}
    (h : C.Tracks X (j.app _ x) (fun i => j.app η (t i))) :
    C.Tracks Y x t := by
  obtain ⟨_, ht, e⟩ := tracks_lift j h
  refine ht.congr ?_
  filter_upwards [e] with i hi
  exact j.app_injective_of_mono _ hi


/-- Read off coordinate control on any fixed chart. -/
lemma Tracks.chart {x : X.pt η} {y : I → X.pt η} (h : C.Tracks X x y)
    (c : X.AffChart) (hx : c.contains x) :
    ∃ (φ : I → c.S →+* A) (hφ : ∀ i, (φ i).comp c.a = η),
      (∀ b, C.Good (c.lift hx b) (fun i => φ i b)) ∧
        (fun i => X.map (φ i) (hφ i) c.pt) =ᶠ[F] y := by
  let z : (Sch.spec c.a).pt η := ⟨_, c.lift_a hx⟩
  have hz : c.hom.app η z = x := c.map_lift hx
  obtain ⟨t, ht, e⟩ := tracks_lift c.hom (x := z) (by rw [hz]; exact h : C.Tracks X _ y)
  exact ⟨_, fun i => (t i).2, (tracks_spec ..).mp ht, e⟩

end Control
end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
