module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Value

/-!
# Cocycle values on arcs

One-cocycles yield values in each slot for a monochrome arc. The triangle
condition on these values is used both in the remote-poles argument and
in the final peeling of a cocycle. This file isolates this data/condition
(Accord), and gives the global slot interface (Stitches).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars Raw P2 P4 _root_.CategoryTheory CategoryTheory Limits SharedCat FM
open scoped NNReal

variable {C : Context} {n : Node} {F : Level}

/-- Arc readings. -/
def Readings (B : Block C) (D : Sheet C) (M : FAb) (see : Sees n F) :=
  ∀ (i j : B.J) (γ : F.G) {w} (s : Short n w), Val D (B.arc i j see γ s) M

variable {B : Block C} {D E : Sheet C} {M : FAb} {see : Sees n F}
variable {p q u w : Window} {i j k : B.J} {γ η ζ : F.G}

def Trim (z : Readings B D M see) : Prop :=
  ∀ ⦃p q : Window⦄ ⦃i j : B.J⦄, i ≠ j →
    ∀ (γ : F.G) (hp : Short n p) (hq : Short n q) (h : p ≤ q),
      step (trim h) (z i j γ hq) = z i j γ hp

/-- Arc cocycle. `ρ γ` is the transport to the root when the leaf/root colour is γ. -/
structure Accord (ρ : F.G → (M ⟶ M)) (z : Readings B D M see) : Prop where
  trim : Trim z
  reverse {i j : B.J} {γ η : F.G} {p q} {hp : Short n p} {hq : Short n q} (ij : i ≠ j)
      (e : B.arc j i see η hq ≤ B.arc i j see γ hp) :
      z i j γ hp = -coeff (ρ γ) (step e (z j i η hq))
  triangle {i j k : B.J} {γ η ζ : F.G} {p q u} {hp : Short n p} {hq : Short n q} {hu : Short n u}
      {a : Wheel C n} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (root : a.val.root = i.val)
      (l : B.arc i j see γ hp ≤ a)
      (r : B.arc i k see ζ hq ≤ a)
      (t : B.arc j k see η hu ≤ a) :
      step r (z i k ζ hq) = step l (z i j γ hp) + coeff (ρ γ) (step t (z j k η hu))

variable {ρ : F.G → (M ⟶ M)} {z : Readings B D M see}

def Readings.up (z : Readings B D M see) (d : D ≤ E) : Readings B E M see :=
  fun i j γ _ s => grow d (z i j γ s)

lemma Trim.up (h : Trim z) (d : D ≤ E) : Trim (z.up d) := by
  intro _ _ i j ij γ hp hq e
  unfold Readings.up
  rw [step_grow,h ij γ hp hq e]

lemma Accord.up (h : Accord ρ z) (d : D ≤ E) : Accord ρ (z.up d) where
  trim := Trim.up h.trim d
  reverse ij e := by
    unfold Readings.up
    rw [step_grow, coeff_grow, h.reverse ij e, map_neg]
  triangle ij ik jk root l r t := by
    unfold Readings.up
    rw [step_grow, step_grow, step_grow, coeff_grow, h.triangle ij ik jk root l r t, map_add]

lemma flip_succ {hp : Short n p.transpose} {s : Short n p} (ij : i ≠ j) :
    B.arc j i see γ⁻¹ s ≤ B.arc i j see γ hp := by
  have h := edge_le_reverse (different ij).symm (u:=Spoke.single F γ⁻¹ p)
  rw [Spoke.transpose_single,inv_inv] at h
  exact h

lemma covers_triangle (cover : Covers p q u)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (e : η*γ=ζ) :
    edge j k (Spoke.single F η u) ≤ triangle i j k (Spoke.single F γ p) (Spoke.single F ζ q) :=
  e ▸ cover.triangle (different ij) (different ik) (different jk)

/-! ## Triangle for wires -/

/-- Wires imaged on arcs. -/
def Threads (z : Readings B D M see) (y : B.J → B.J → F.G → Thread D M) (s : Short n w) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → ∀ γ, tap _ (y i j γ) = z i j γ s

variable {y : B.J → B.J → F.G → Thread D M} {s : Short n w}

lemma move_tap {a b : Wheel C n} (le : a ≤ b)
    (h : Function.Injective (tap a (D:=D) (M:=M)))
    (k : Function.Injective (step le (D:=D) (M:=M))) :
    Function.Injective (tap b (D:=D) (M:=M)) := by
  intro _ _ e
  apply h; apply k
  rw [step_tap,step_tap,e]

lemma tap_arc (ij : i ≠ j)
    (h : Function.Injective (tap (B.vertex (n:=n) i) (D:=D) (M:=M)))
    (mass : D.width j < (Spoke.single F γ w).mass) :
    Function.Injective (tap (B.arc i j see γ s) (D:=D) (M:=M)) :=
  move_tap (toe ..) h (injective_step (planted_edge (different ij) mass))

lemma threads_trim (ty : Threads z y s) (tz : Trim z) (pw : p ≤ w) :
    Threads z y (s.of_le pw) := by
  intro i j ij γ
  rw [← tz ij γ _ s pw, ← ty ij γ, step_tap]

lemma triangle_threads (ty : Threads z y s) (tz : Accord ρ z) (rich : Rich F (B.bound D) w)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (detect : Function.Injective (tap (B.vertex (n:=n) i) (D:=D) (M:=M)))
    (mul : η * γ = ζ) :
    y i k ζ = y i j γ + dye (ρ γ) (y j k η) := by
  obtain ⟨p,pw,cover,mass⟩ := rich
  have hp := s.of_le pw
  let a := B.tri i j k (hp.single see (γ:=γ)) (hp.single see (γ:=ζ))
  have l : B.arc i j see γ hp ≤ a := triangle_left (different jk)
  have r : B.arc i k see ζ hp ≤ a := triangle_right
  have t : B.arc j k see η s ≤ a := covers_triangle cover ij ik jk mul
  have e := tz.triangle ij ik jk rfl l r t
  apply move_tap r (tap_arc ik detect ((B.le_bound D k).trans_lt (mass _)))
    (injective_step (planted_right (different ij) (different jk) ((B.le_bound D j).trans_lt (mass _))))
  rw [← threads_trim ty tz.trim pw ik, ← threads_trim ty tz.trim pw ij, ← ty jk,
    step_tap, step_tap,step_tap, coeff_tap] at e
  rw [map_add,e]

/-! ## Tolerance -/

variable {v : Place ℚ}

abbrev LocalReadings (B : Block C) (D : Sheet C) (M : FAb) (F : Level) (v : Place ℚ) :=
  Readings B D M (sees_local (F:=F) (v:=v))

def AllDeep (z : LocalReadings B D M F v) (p : Window) (d : ℝ) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → ∀ γ, Deep d (z i j γ (w:=p) short_local)

/-! ## Global lifting

Interface `Stitches` to slot frame arguments: vertical at vertex;
powerful window bijection.
-/

abbrev Horizon := Finset Nat.Primes

variable {S : Horizon}

def Regular {a : Wheel C (.glob S)} (x : Val D a M) : Prop :=
  ∀ v ∈ Common.Splaces ℚ S, Deep 0 (send (Node.toLaur S v) x)

lemma Span.reached {L} (s : Span L p) (le : L ≤ Node.reach S) : Short (.glob S) p :=
  s.mono le

/-- Regular arc readings on one color up to span L. -/
structure Ray (D : Sheet C) (M : FAb) (i j : B.J) (see : Sees (.glob S) F) (γ : F.G)
    {L : ℝ} (le : L ≤ Node.reach S) where
  val : ∀ {w} (s : Span L w), Val D (B.arc i j see γ (s.reached le)) M
  reg : ∀ {w} (s : Span L w), Regular (val s)
  compat : ∀ {p q} (h : p ≤ q) (s : Span L q), step (trim h) (val s) = val (s.of_le h)

structure Stitches (C : Context) : Prop where
  pixel : ∀ {S} {B : Block C} {D : Sheet C} {M : FAb} (i : B.J),
    let f := tap (B.vertex (n:=.glob S) i) (D:=D) (M:=M)
    Function.Injective f ∧ ∀ x, Regular x ↔ x ∈ f.range
  strong : ∀ {S} {B : Block C} {D : Sheet C} {M : FAb}
    {i j : B.J} {F : Level} {γ : F.G} {w} (see : Sees (.glob S) F) (s : Short (.glob S) w),
    i ≠ j → Powerful (B.bound D) (ink γ w) →
    let f := tap (B.arc i j see γ s) (D:=D) (M:=M)
    Function.Injective f ∧ ∀ x, Regular x ↔ x ∈ f.range

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
