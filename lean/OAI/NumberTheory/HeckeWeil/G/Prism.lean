module
public import OAI.NumberTheory.HeckeWeil.G.Latitude
public import OAI.NumberTheory.HeckeWeil.AR.Bnd

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G.Optics

open Filter Topology AR

variable {F : Frame} {W : Web F} [Lat W] {A B : F}

/-- Gate action on bounded points. -/
def cappedAct (g : A ⟶ᵍ B) (x : Bnd (W A)) : Bnd (W B) :=
  ⟨g ▷ᵍ x.val, (Bnd.capped x).gact g⟩

/-- Tensor on bounded points. -/
def cappedTen (x : Bnd (W A)) (y : Bnd (W B)) : Bnd (W (A ▣ B)) :=
  ⟨x.val ⊗ᵍ y.val, (Bnd.capped x).gten (Bnd.capped y)⟩

@[simp] lemma cappedAct_val (g : A ⟶ᵍ B) (x : Bnd (W A)) :
    (cappedAct g x).val = g ▷ᵍ x.val := rfl

@[simp] lemma cappedTen_val (x : Bnd (W A)) (y : Bnd (W B)) :
    (cappedTen x y).val = x.val ⊗ᵍ y.val := rfl

variable (W) in
/-- Candidate lengths on bounded points. -/
abbrev Hue := (A : F) → Bnd (W A) → ℝ

/-- Revaluation, at variable rate (nonnegative by monotonicity). -/
structure Node (φ : Hue W) (r : ℝ) : Prop where
  mono (A : F) : Monotone (φ A)
  modular {A : F} (x y) : φ A (x ⊓ y) + φ A (x ⊔ y) = φ A x + φ A y
  zero (A : F) : φ A 0 = 0
  shift {A : F} (x t) : φ A (shift x t) = φ A x + r * t
  act {A B : F} (g : A ⟶ᵍ B) (x) : φ B (cappedAct g x) = φ A x
  ten {A B : F} (x y) : φ _ (cappedTen x y) = φ A x + φ B y

namespace Node

variable {φ ψ : Hue W} {r s : ℝ}

lemma add (h : Node φ r) (k : Node ψ s) : Node (φ + ψ) (r + s) where
  mono A := (h.mono A).add (k.mono A)
  modular := by
    intro A x y
    simp only [Pi.add_apply]
    rw [add_add_add_comm, h.modular, k.modular]; ring
  zero := by intro; simp [h.zero, k.zero]
  shift := by intros; simp only [Pi.add_apply, h.shift, k.shift]; ring
  act := by intros; simp only [Pi.add_apply, h.act, k.act]
  ten := by intros; simp only [Pi.add_apply, h.ten, k.ten]; ring

lemma smul (h : Node φ r) (hs : 0 ≤ s) : Node (s • φ) (s * r) where
  mono A _ _ hx := mul_le_mul_of_nonneg_left (h.mono A hx) hs
  modular := by intros; simp only [Pi.smul_apply, ← smul_add, h.modular]
  zero := by intro; simp [h.zero]
  shift := by intros; simp only [Pi.smul_apply, smul_eq_mul, h.shift, mul_add, mul_assoc]
  act := by intros; simp only [Pi.smul_apply, h.act]
  ten := by intros; simp only [Pi.smul_apply, h.ten, smul_add]

lemma anchor (h : Node φ r) (A : F) (t) : φ A (AR.anchor t) = r * t := by
  rw [AR.anchor, h.shift, h.zero, zero_add]

lemma range (h : Node φ r) {a b} {x : Bnd (W A)} (hx : InCap a b x) :
    φ A x ∈ Set.Icc (r * a) (r * b) := by
  rw [← h.anchor A, ← h.anchor A]
  exact ⟨h.mono A hx.1, h.mono A hx.2⟩

lemma eq_zero (h : Node φ 0) : φ = 0 := by
  ext A x
  obtain ⟨_, _, hx⟩ := Region.capped_val.mp (Bnd.capped x)
  simpa using h.range hx

end Node

variable (W)

/-- Compact convex base of unit-rate valuations. -/
def prism : Set (Hue W) := {φ | Node φ 1}

/-- Original length node. -/
def original : prism W :=
  ⟨fun _ => len, {
    mono := fun _ => len_mono
    modular := fun x y => len_val x y
    zero := fun A => len_zero (X := W A)
    shift := by
      intro A x t
      change len (shift x.val t) = len x.val + _
      rw [len_shift, Lat.rate_one]
    act := fun g x => len_act g x.val
    ten := fun x y => len_ten x.val y.val
  }⟩

lemma node {W : Web F} [Lat W] (p : prism W) : Node p.val 1 := p.prop

lemma convex_prism : Convex ℝ (prism W) := by
  rintro φ (h : Node φ 1) ψ (k : Node ψ 1) a b ha hb e
  simpa [prism, e] using (h.smul ha).add (k.smul hb)

lemma closed_prism : IsClosed (prism W) := by
  rw [isClosed_iff_forall_filter]
  intro φ l hl m t
  have hp : ∀ᶠ ψ in l, Node ψ 1 := le_principal_iff.mp m
  have u (A : F) (x) : Tendsto (fun ψ : Hue W => ψ A x) l (𝓝 (φ A x)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (show Tendsto id _ _ from t) A) x
  exact {
    mono := fun A _ _ hx => le_of_tendsto_of_tendsto (u ..) (u ..)
      (hp.mono fun _ h => h.mono A hx)
    modular := fun x y => tendsto_nhds_unique_of_eventuallyEq
      ((u ..).add (u ..)) ((u ..).add (u ..)) (hp.mono fun _ h => h.modular x y)
    zero := fun A => tendsto_nhds_unique_of_eventuallyEq
      (u ..) tendsto_const_nhds (hp.mono fun _ h => h.zero A)
    shift := fun x t => tendsto_nhds_unique_of_eventuallyEq
      (u ..) ((u ..).add tendsto_const_nhds) (hp.mono fun _ h => h.shift x t)
    act := fun g x => tendsto_nhds_unique_of_eventuallyEq
      (u ..) (u ..) (hp.mono fun _ h => h.act g x)
    ten := fun x y => tendsto_nhds_unique_of_eventuallyEq
      (u ..) ((u ..).add (u ..)) (hp.mono fun _ h => h.ten x y)
  }

lemma compact_prism : IsCompact (prism W) := by
  choose a b h using fun A (x : Bnd (W A)) => Region.capped_val.mp (Bnd.capped x)
  refine (isCompact_pi_infinite fun A => isCompact_pi_infinite fun x =>
    isCompact_Icc (a := 1 * a A x) (b := 1 * b A x)).of_isClosed_subset (closed_prism W) ?_
  rintro φ (n : Node φ 1) A x
  exact n.range (h A x)

instance : CompactSpace (prism W) := isCompact_iff_compactSpace.mp (compact_prism W)

end OAI.NumberTheory.HeckeWeil.G.Optics
