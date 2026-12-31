module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Port
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream.Jolt
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Ticket

/-!
# Vertex pages of the adiabatic equalizer

At an active axis, cycles modulo boundaries at each of a sequence of
prefix depths, with readers for the finite-depth observations of CX.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

section

variable {D : Type} [AddCommGroup D]

/-- Bundled translation, to allow the identity definitionally at base. -/
structure Shift (D : Type) [AddCommGroup D] where
  fn : D → D
  eqn : ∀ a, fn 0 + a = fn a

instance : Zero (Shift D) := ⟨⟨id, zero_add⟩⟩
instance : CoeFun (Shift D) (fun _ => D → D) := ⟨Shift.fn⟩

@[simp] lemma shift_zero (a : D) : (0 : Shift D) a = a := rfl

def shift (d : D) : Shift D :=
  ⟨(d + ·), by simp⟩

@[simp] lemma shift_apply (d a : D) : shift d a = d + a := rfl

namespace Shift

variable {d e : Shift D}

@[ext] lemma ext (h : d 0 = e 0) : d = e := by
  have : d.fn = e.fn := funext (fun a => by rw [← d.eqn, h, e.eqn])
  cases d; cases e; cases this; rfl

@[simp] lemma mk_zero : shift (0 : D) = 0 := ext (zero_add _)

lemma plus (d : Shift D) (a b : D) : d a + b = d (a + b) := by
  rw [← d.eqn, add_assoc, d.eqn]

variable [PartialOrder D] [IsOrderedAddMonoid D]

lemma mono (d : Shift D) : Monotone d :=
  fun a b h => (d.eqn a) ▸ (d.eqn b) ▸ add_le_add_right h (d 0)

end Shift
end

open Scale Studio CX CX.Stream

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

abbrev depth (S : Finset (Place ℚ)) (x n : ℕ) : HD I K :=
  pike S x (HB.natScale ^ (n+1))

abbrev nest (S : Finset (Place ℚ)) (d : Shift (HD I K)) (x n : ℕ) : HD I K :=
  d (-depth S x n)

lemma depth_mono (S : Finset (Place ℚ)) (x) : Monotone (depth S x : ℕ → HD I K) :=
  fun _ _ h => pike_mono _ _ (pow_le_pow_right₀ HB.natScale_ge_one (Nat.succ_le_succ h))

lemma nest_anti (S : Finset (Place ℚ)) (d : Shift (HD I K)) (x) : Antitone (nest S d x) :=
  fun _ _ h => d.mono (neg_le_neg (depth_mono _ _ h))

abbrev pages (S : Finset (Place ℚ)) (F : Fabric R (HD I K)) (J : Type) (d : Shift (HD I K)) :=
  ∀ x, file F J ∅ (nest S d x)

/-- Baseline map to the ships of CX. -/
def submit : pages S F J 0 →ₗ[R] Arc.Ship F J S :=
  LinearMap.pi fun x => LinearMap.proj 6 ∘ₗ LinearMap.proj x

lemma submit_apply (u : pages S F J 0) (x) : submit u x = u x 6 := rfl

abbrev glimpse (S : Finset (Place ℚ)) (d : Shift (HD I K)) (x : ℕ) (δ : ℝ) :=
  d (Arc.float S x δ 0)

lemma seen (S : Finset (Place ℚ)) (d : Shift (HD I K)) (x δ) :
    nest S d x 6 ≤ glimpse S d x δ :=
  d.mono (Arc.port_le_float ..)

def read (x : ℕ) (δ : ℝ) : pages S F J d →ₗ[R] J → (F.slot ∅ (glimpse S d x δ)).H 1 :=
  LinearMap.pi fun j => (F.up ∅ (seen S d x δ)).H 1 ∘ₗ
    LinearMap.proj j ∘ₗ LinearMap.proj 6 ∘ₗ LinearMap.proj x

lemma read_apply (x δ) (u : pages S F J d) (j) :
    read x δ u j = (F.up ∅ (seen S d x δ)).H 1 (u x 6 j) := rfl

lemma read_submit (x δ) (u : pages S F J 0) :
    Arc.read x δ (submit u) = read x δ u := rfl

lemma glimpse_anti (S : Finset (Place ℚ)) (d : Shift (HD I K)) (x) :
    Antitone (glimpse S d x) := by
  intro a b h
  apply d.mono
  exact ((Arc.draw_float ..).le (Arc.draw_float ..)).mpr
    (Filter.Eventually.of_forall fun _ _ => Arc.slipway_le S x h le_rfl)

lemma up_read {a b : ℝ} (x) (h : a ≤ b) (u : pages S F J d) (j) :
    (F.up ∅ (glimpse_anti S d x h)).H 1 (read x b u j) = read x a u j :=
  up_comp _ _ _

lemma ker_read (x) :
    Antitone (fun a => (read x a : pages S F J d →ₗ[R] _).ker) := by
  intro a b h u hu
  simp only [LinearMap.mem_ker] at *
  funext j
  rw [← up_read x h, hu, Pi.zero_apply, Pi.zero_apply, map_zero]

section

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {G : Fabric R D} {k : Set D} {e : ℕ → D}

lemma Keeps.of_anti (anti : Antitone e) {u : file G J k e}
    (h : ∀ n m (p : m ≤ n) j, (G.up k (anti p)).H 1 (u n j) = u m j) :
    Keeps u := by
  intro n m p j
  rcases le_total m n with hm|hn
  · exact h n m hm j
  · rw [← h m n hn j, up_comp, h m m le_rfl j]

end

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
