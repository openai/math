module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Pages
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream.Leg

/-!
# The adiabatic equalizer

Analog of TP Step-3 / EXACT raw solution space. Matching at each pair
uses all eligible short postcards and cofinal polynomial-depth prefixes.
This is not a Banach space construction.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX CX.Stream

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

def Short (η : ℝ) (e : Seam K) : Prop :=
  Postcard e ∧ ∃ r ≤ η, ∃ c h, e.Sash (c-r) (c+r) h

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
lemma short_full {e : Seam K} : Short 0.06 e ↔ Postcard e :=
  ⟨And.left, fun h => ⟨h,_,le_rfl,h⟩⟩

variable [Fintype J]

/-- Matching at a single edge. For every relay and depth, the two routes
agree whenever affordable. Fees rectangular; relay paid at source cost. -/
def Ride (S : Finset (Place ℚ)) (M : Roll F J) (d : Shift (HD I K))
    (x y : ℕ) (e : Seam K)
    (α : file F J ∅ (nest S d x)) (β : file F J ∅ (nest S d y)) : Prop :=
  ∀ (n m : ℕ) {r : HD I K} (f : F.Op F (edge x y e) r),
    f.Relay (depth S y n) → r.2 = 0 →
    Leg S M x y e (nest S d x m) f (α n) (β n)

structure Fair (S : Finset (Place ℚ)) (η : ℝ) (A : Set ℕ)
    (M : Roll F J) (spin : F.Spin) (d : Shift (HD I K))
    (u : pages S F J d) : Prop where
  outside (x) : x ∉ A → u x = 0
  keeps (x) : Keeps (u x)
  dot (x n j) : u x n j ∈ spin.dot ∅ (nest S d x n) 1
  ride (x y e) : x ∈ A → y ∈ A → x ≠ y → Short η e →
    Ride S M d x y e (u x) (u y)

def volume (S : Finset (Place ℚ)) (η : ℝ) (A : Set ℕ)
    (M : Roll F J) (spin : F.Spin) (d : Shift (HD I K)) :
    Submodule R (pages S F J d) where
  carrier := {u | Fair S η A M spin d u}
  zero_mem' := {
    outside := fun _ _ => rfl
    keeps := fun _ => (port ..).zero_mem
    dot := fun _ _ _ => Submodule.zero_mem _
    ride := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => Leg.zero
  }
  add_mem' hu hv := {
    outside := fun x h => by rw [Pi.add_apply, hu.outside x h, hv.outside x h, add_zero]
    keeps := fun x => (port ..).add_mem (hu.keeps x) (hv.keeps x)
    dot := fun x n j => Submodule.add_mem _ (hu.dot ..) (hv.dot ..)
    ride := fun x y e hx hy h k n m _ f hf g =>
      Leg.add (hu.ride x y e hx hy h k n m f hf g) (hv.ride x y e hx hy h k n m f hf g)
  }
  smul_mem' r _ hu := {
    outside := fun x h => by rw [Pi.smul_apply, hu.outside x h, smul_zero]
    keeps := fun x => (port ..).smul_mem r (hu.keeps x)
    dot := fun x n j => Submodule.smul_mem _ r (hu.dot ..)
    ride := fun x y e hx hy h k n m _ f hf g =>
      Leg.smul (hu.ride x y e hx hy h k n m f hf g) r
  }

abbrev Volume (S : Finset (Place ℚ)) (η : ℝ) (A : Set ℕ)
    (M : Roll F J) (spin : F.Spin) (d : Shift (HD I K)) :=
  ↥(volume S η A M spin d)

variable {η : ℝ} {A : Set ℕ} {M : Roll F J} {spin : F.Spin}

lemma mem_volume {u : pages S F J d} :
    u ∈ volume S η A M spin d ↔ Fair S η A M spin d u := Iff.rfl

lemma Volume.fair (u : Volume S η A M spin d) :
    Fair S η A M spin d u.val := u.property

def view (x δ) :
    Volume S η A M spin d →ₗ[R] J → (F.slot ∅ (glimpse S d x δ)).H 1 :=
  read x δ ∘ₗ (volume ..).subtype

lemma view_apply (x δ) (u : Volume S η A M spin d) :
    view x δ u = read x δ u.val := rfl

lemma ker_view (x) :
    Antitone (fun a => (view x a : Volume S η A M spin d →ₗ[R] _).ker) :=
  fun _ _ h u hu => ker_read x h (show u.val ∈ _ from hu)

def post : Volume S η A M spin 0 →ₗ[R] Arc.Ship F J S :=
  submit ∘ₗ (volume ..).subtype

lemma read_post (x δ) (u : Volume S η A M spin 0) :
    Arc.read x δ (post u) = view x δ u := rfl

lemma more_relay {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
    {G : Fabric R D} {k : Set D} {r a b : D} {f : G.Op G k r}
    (hf : f.Relay a) (h : a ≤ b) :
    f.Relay b :=
  ⟨hf.nonneg.trans h, hf.cost.trans h, congrArg (fun g => g.pay h) hf.pay⟩

lemma fare_le (S : Finset (Place ℚ)) (y) : fare S y ≤ (depth S y 14 : HD I K) :=
  pike_mono _ _ (sub_le_self _ (pow_nonneg HB.natScale_nonneg _))

lemma surface_post (u : Volume S 0.06 A M spin 0) {active : ℕ → Prop}
    (h : ∀ x, active x → x ∈ A) :
    Surface S active M spin (post u) := by
  refine ⟨fun x => u.val x 14, funext fun x => ?_, ?_⟩
  · exact funext (u.fair.keeps x (nest_anti S 0 x (show 6 ≤ 14 by decide)))
  apply Jolt.ofLeg
  · exact fun x _ j => u.fair.dot x 14 j
  · intro x y e hx hy xy he f hf
    exact u.fair.ride x y e (h x hx) (h y hy) xy (short_full.mpr he) 14 6 f
      (more_relay hf (fare_le ..)) (by simp [fare, haul, pike])

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
