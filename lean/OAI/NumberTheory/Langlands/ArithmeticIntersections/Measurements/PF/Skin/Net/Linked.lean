module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Net.Market
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Web.Matching
import OAI.NumberTheory.Langlands.Mean.Upper

/-!
# Linked packs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin

namespace Net

open Filter
open scoped Topology

variable {N L K : Type} [Finite L] [Finite K]
variable {B : Samples N} (G : Net B)

theorem one : G.Linked (L := L) 1 1 := fun p i => (G.web p i).one

variable {G}

section
variable {x x' : G.samples.Pack L} {y y' : B.Pack L} {E : Finset Nat.Primes}

theorem Linked.mul (h : G.Linked x y) (k : G.Linked x' y') :
    G.Linked (x * x') (y * y') :=
  fun p i => (h p i).mul (k p i)

theorem Linked.pull (h : G.Linked x y) (f : K → L) :
    G.Linked (G.samples.pull f x) (B.pull f y) :=
  fun p i => (h p i).pull _

theorem Linked.push (h : G.Linked x y) (f : L → K) :
    G.Linked (G.samples.push f x) (B.push f y) :=
  fun p i => (h p i).push _

theorem Linked.vert (h : G.Linked x y) (u : ℝ) :
    G.Linked (G.samples.vert u x) (B.vert u y) :=
  fun p i => (h p i).vert _

theorem Linked.price (h : G.Linked x y) : G.samples.price x = B.price y :=
  iSup_congr fun p => iSup_congr fun i => (h p i).price

theorem Linked.av (h : G.Linked x y) (p) : G.samples.av p x = B.av p y :=
  congrArg (B.upper p) (funext fun i => (h p i).price)

theorem Linked.below (h : G.Linked x y) : G.Below E y x :=
  fun p _ i => ⟨_, le_rfl, h p i⟩

theorem Below.sum (h : G.Below E y x) :
    ∑ p ∈ E, B.av p y ≤ ∑ p ∈ E, G.samples.av p x :=
  Finset.sum_le_sum fun p hp => (B.mean p).upper_mono fun i => by
    obtain ⟨z,hz,m⟩ := h p hp i
    exact m.price.ge.trans (Probe.price_mono hz)

theorem Below.mul (h : G.Below E y x) (k : G.Below E y' x') :
    G.Below E (y * y') (x * x') := by
  intro p hp i
  obtain ⟨z,hz,m⟩ := h p hp i
  obtain ⟨u,hu,r⟩ := k p hp i
  exact ⟨_, mul_le_mul' hz hu, m.mul r⟩

theorem Below.mono (h : G.Below E y x) (k : ∀ p ∈ E, x p ≤ x' p) :
    G.Below E y x' := by
  intro p hp i
  obtain ⟨z,hz,m⟩ := h p hp i
  exact ⟨_, hz.trans (k p hp i), m⟩

theorem Below.pull (h : G.Below E y x) (f : K → L) :
    G.Below E (B.pull f y) (G.samples.pull f x) := by
  intro p hp i
  obtain ⟨z,hz,m⟩ := h p hp i
  exact ⟨_, Probe.pull_mono _ hz, m.pull _⟩

theorem Below.push (h : G.Below E y x) (f : L → K) :
    G.Below E (B.push f y) (G.samples.push f x) := by
  intro p hp i
  obtain ⟨z,hz,m⟩ := h p hp i
  exact ⟨_, Probe.push_mono _ hz, m.push _⟩

theorem Below.vert (h : G.Below E y x) (v : Nat.Primes → ℝ) :
    G.Below E (B.mix fun p => B.vert (v p) y)
      (G.samples.mix fun p => G.samples.vert (v p) x) := by
  intro p hp i
  obtain ⟨z,hz,m⟩ := h p hp i
  exact ⟨_, Scene.vert_mono _ _ hz, m.vert _⟩

end

theorem bary_mul {ι : Type} [Finite ι] (w : Weight ι) (s : ι → ℝ) (u : ℝ) :
    w.bary (fun i => s i * u) = w.bary s * u :=
  (w.bary_map s (LinearMap.lsmul ℝ ℝ |>.flip u)).symm

variable {x x' : ℝ → G.samples.Pack L} {y y' : ℝ → B.Pack L}

theorem Tracks.mul (h : G.Tracks x y) (k : G.Tracks x' y') :
    G.Tracks (fun t => x t * x' t) (fun t => y t * y' t) :=
  ⟨fun w s hs => (h.1 w s hs).mul (k.1 w s hs),
    fun t ht => (h.2 t ht).mul (k.2 t ht)⟩

theorem Tracks.pull (h : G.Tracks x y) (f : K → L) :
    G.Tracks (fun t => G.samples.pull f (x t)) (fun t => B.pull f (y t)) :=
  ⟨fun w s hs => (h.1 w s hs).pull _, fun t ht => (h.2 t ht).pull _⟩

theorem Tracks.push (h : G.Tracks x y) (f : L → K) :
    G.Tracks (fun t => G.samples.push f (x t)) (fun t => B.push f (y t)) :=
  ⟨fun w s hs => (h.1 w s hs).push _, fun t ht => (h.2 t ht).push _⟩

theorem Tracks.vert (h : G.Tracks x y) (v : ℝ) :
    G.Tracks (fun t => G.samples.vert (t * v) (x t)) (fun t => B.vert (t * v) (y t)) :=
  ⟨fun w s hs => (h.1 w s hs).vert (bary_mul ..).symm, fun t ht => (h.2 t ht).vert _⟩

theorem Tracks.reparam (h : G.Tracks x y) {u : ℝ} (hu : 0 ≤ u) :
    G.Tracks (fun t => x (t * u)) (fun t => y (t * u)) := by
  refine ⟨fun w s hs => ?_,fun _ ht => h.2 _ (mul_nonneg ht hu)⟩
  simpa only [bary_mul] using h.1 w _ (fun i => mul_nonneg (hs i) hu)

theorem Tracks.congr (h : G.Tracks x y) (e : ∀ t, 0 ≤ t → x t = x' t) : G.Tracks x' y := by
  refine ⟨fun w s hs => ?_, fun t ht => e t ht ▸ h.2 t ht⟩
  exact (h.1 w s hs).mono (e _ ((w.bary_const 0).ge.trans (w.bary_mono hs))).ge fun i => (e _ (hs i)).le

end Net
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin
