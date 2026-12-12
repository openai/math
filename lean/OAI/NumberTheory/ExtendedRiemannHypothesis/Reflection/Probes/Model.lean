module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Forced
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Depth

/-!
# A model for probe depth

The main lemma `exists_depth` constructs a depth algebra for forced
bounds, i.e., whose depth claims on genuine signals are exactly
`Forced`.

We need an algebra containing all necessary splits. To do this we
take all split requests `Slot` as indeterminates at once. We force as
before but now with annotated worlds providing a substitution for
these indeterminates. To force a depth claim, for each desired output
precision we can select some finite set of splits and assume that the
substitution correctly implements these splits to some input precision.
This is conservative by the filling lemma.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} {E I J : Type} {T : View Plane E} {X : Batch q E}

namespace Model

abbrev Poly (T : View Plane E) (X : Batch q E) :=
  MvPolynomial (Slot T X) (E → ZMod q)

abbrev Eval (T : View Plane E) (X : Batch q E) (I : Type) :=
  Poly T X →ₐ[ZMod q] Signal (ZMod q) E I

/-! ## Worlds with evaluation -/

/-- World and evaluation are valid with respect to some finite
constraints, up to ε. -/
structure Valid (W : Bose (ZMod q) E I) (φ : Eval T X I)
    (σ : Finset (Slot T X)) (ε : ℝ) : Prop where
  based : Based T X W ε
  constant (x) : φ (MvPolynomial.C x) = Signal.C x
  fill (s) : s ∈ σ → s.Filled W (φ (MvPolynomial.X s)) ε

variable {W : Bose (ZMod q) E I} {V : Bose (ZMod q) E J}
  {φ : Eval T X I} {σ τ : Finset (Slot T X)} {ε δ : ℝ}

theorem Valid.relax (h : Valid W φ σ ε) (hσ : τ ⊆ σ) (hle : ε ≤ δ) :
    Valid W φ τ δ :=
  ⟨h.based.relax hle, h.constant, fun s hs ↦ (h.fill s (hσ hs)).relax hle⟩

theorem Valid.future (h : Valid W φ σ ε) {e : I → J} (he : Future W V e) :
    Valid V ((Signal.rename e).comp φ) σ ε := by
  refine ⟨h.based.future he, fun x ↦ ?_, fun s hs ↦ (h.fill s hs).rename he⟩
  rw [AlgHom.comp_apply, h.constant, Signal.rename_C]

theorem valid_of_filled (h : Based T X W ε) (hσ : ∀ s ∈ σ, ∃ y, s.Filled W y ε) :
    ∃ φ, Valid W φ σ ε := by
  choose! z hz using hσ
  refine ⟨MvPolynomial.aevalTower Signal.C z, h, MvPolynomial.aevalTower_C _ _,
    fun s hs ↦ ?_⟩
  rw [MvPolynomial.aevalTower_X]
  exact hz s hs

/-! ## Forcing -/

abbrev Claim (T : View Plane E) (X : Batch q E) :=
  {I : Type} → Bose (ZMod q) E I → Eval T X I → Prop

/-- A claim can always be realized in some future provided enough
constraints and accuracy. -/
def Can (P : Claim T X) : Prop :=
  ∃ σ, ∃ ε > 0, ∀ {I : Type} (W : Bose (ZMod q) E I) (φ : Eval T X I),
    Valid W φ σ ε →
      ∃ (J : Type) (V : Bose (ZMod q) E J) (e : I → J),
        Future W V e ∧ P V ((Signal.rename e).comp φ)

variable {P Q : Claim T X}

theorem comp_comp {K : Type} (φ : Eval T X I) (e : I → J) (d : J → K) :
    (Signal.rename (d ∘ e)).comp φ = (Signal.rename d).comp ((Signal.rename e).comp φ) :=
  AlgHom.ext fun _ ↦ (Signal.rename_rename ..).symm

theorem Can.now (σ : Finset (Slot T X)) (hε : 0 < ε)
    (h : ∀ {I} (W : Bose (ZMod q) E I) (φ : Eval T X I), Valid W φ σ ε → P W φ) :
    Can P :=
  ⟨σ, ε, hε, fun W _ hv ↦ ⟨_, W, id, .refl W, h W _ (hv.future (.refl W))⟩⟩

theorem Can.imp (hp : Can P)
    (h : ∀ {I} (W : Bose (ZMod q) E I) (φ : Eval T X I), P W φ → Q W φ) :
    Can Q := by
  obtain ⟨σ, ε, hε, hp⟩ := hp
  refine ⟨σ, ε, hε, ?_⟩
  intro I W φ hv
  obtain ⟨J, V, e, he, hP⟩ := hp W φ hv
  exact ⟨J, V, e, he, h V _ hP⟩

variable {p r : Poly T X} {f g k : Plane → ℝ}

/-- Starred forcing on the full polynomial algebra. -/
def Deep (p : Poly T X) (f : Plane → ℝ) : Prop :=
  ∀ δ > 0, Can (fun W φ ↦ Reach W (φ p) f δ)

/-- Realize two depth claims simultaneously. We can first realize one,
then realize the other starting from the world we found for the first:
the validity and reach conditions persist. -/
theorem Deep.both (hp : Deep p f) (hr : Deep r g) (hδ : 0 < δ) :
    Can (fun W φ ↦ Reach W (φ p) f δ ∧ Reach W (φ r) g δ) := by
  classical
  obtain ⟨σ, ε, hε, hp⟩ := hp δ hδ
  obtain ⟨τ, η, hη, hr⟩ := hr δ hδ
  refine ⟨σ ∪ τ, min ε η, lt_min hε hη, ?_⟩
  intro I W φ hv
  obtain ⟨J, V, e, he, h₁⟩ := hp W φ
    (hv.relax Finset.subset_union_left (min_le_left ..))
  obtain ⟨K, U, d, hd, h₂⟩ := hr V _
    ((hv.future he).relax Finset.subset_union_right (min_le_right ..))
  refine ⟨K, U, _, he.trans hd, ?_⟩
  rw [comp_comp]
  exact ⟨h₁.rename hd.embeds, h₂⟩

/-- Conservativity. For a genuine signal, starred forcing is exactly
ordinary forcing, because we can realize any required finite set
of slot constraints in advance. -/
theorem deep_C_iff {x : E → ZMod q} :
    Deep (T := T) (X := X) (MvPolynomial.C x) f ↔ Forced T X x f := by
  constructor
  · intro h δ hδ
    obtain ⟨σ, ε, hε, hc⟩ := h δ hδ
    obtain ⟨η, hη, hfill⟩ := fill_many σ hε
    refine ⟨min ε η, lt_min hε hη, ?_⟩
    intro I W hW
    obtain ⟨J, V, e, he, hσ⟩ := hfill W (hW.relax (min_le_right ..))
    obtain ⟨φ, hv⟩ := valid_of_filled ((hW.future he).relax (min_le_left ..)) hσ
    obtain ⟨K, U, d, hd, hr⟩ := hc V φ hv
    rw [(hv.future hd).constant] at hr
    exact ⟨K, U, _, he.trans hd, hr⟩
  · intro h δ hδ
    obtain ⟨ε, hε, hx⟩ := h δ hδ
    refine ⟨∅, ε, hε, ?_⟩
    intro I W φ hv
    obtain ⟨J, V, e, he, hr⟩ := hx W hv.based
    refine ⟨J, V, e, he, ?_⟩
    dsimp only
    rwa [(hv.future he).constant]

/-! ## Depth rules -/

theorem Deep.zero : Deep (0 : Poly T X) f := by
  intro δ hδ
  refine Can.now ∅ hδ fun W φ _ ↦ ?_
  rw [map_zero]
  exact Reach.zero

theorem Deep.lower (hp : Deep p f) (h : ∀ P, g P ≤ max (f P) 0) : Deep p g :=
  fun δ hδ ↦ (hp δ hδ).imp fun _ _ h₁ ↦ h₁.lower h

theorem Deep.mono (hp : Deep p f) (h : ∀ P, g P ≤ f P) : Deep p g :=
  hp.lower fun P ↦ le_max_of_le_left (h P)

theorem Deep.sup (hf : Deep p f) (hg : Deep p g) : Deep p (f ⊔ g) :=
  fun _ hδ ↦ (hf.both hg hδ).imp fun _ _ h ↦ h.1.sup h.2

theorem Deep.smul (hp : Deep p f) (c : ZMod q) : Deep (c • p) f := by
  intro δ hδ
  refine (hp δ hδ).imp fun W φ h ↦ ?_
  rw [map_smul]
  exact h.smul c

theorem Deep.add_same (hp : Deep p f) (hr : Deep r f) : Deep (p + r) f := by
  intro δ hδ
  refine (hp.both hr hδ).imp fun W φ h ↦ ?_
  rw [map_add]
  exact h.1.add_same h.2

theorem Deep.add (hp : Deep p f) (hr : Deep r g) : Deep (p + r) (f ⊓ g) :=
  (hp.mono (fun _ ↦ inf_le_left)).add_same (hr.mono (fun _ ↦ inf_le_right))

theorem Deep.frob [Fact q.Prime] (hp : Deep p f) (j : ℕ) :
    Deep (p ^ q ^ j) (fun P ↦ (q : ℝ) ^ j * f (((q : ℝ) ^ j)⁻¹ • P)) := by
  have hq := (Fact.out : q.Prime).pos
  have h : 0 < (q : ℝ) ^ j := by positivity
  intro δ hδ
  refine (hp _ (div_pos hδ h)).imp fun W φ hr ↦ ?_
  rw [map_pow]
  simpa only [mul_div_cancel₀ _ h.ne'] using hr.frob q j

theorem Deep.mul (hp : Deep p f) (hr : Deep r g)
    (h : ∀ P Q, k (P + Q) ≤ f P + g Q) : Deep (p * r) k := by
  intro δ hδ
  obtain ⟨η, hη, hηδ⟩ := exists_between (half_pos hδ)
  obtain ⟨σ, ε, hε, hc⟩ := hp.both hr hη
  refine ⟨σ, ε, hε, ?_⟩
  intro I W φ hv
  obtain ⟨J, V, e, he, h₁, h₂⟩ := hc W φ hv
  obtain ⟨K, U, d, hd, h₃⟩ := h₁.mul h₂ hηδ h
  refine ⟨K, U, _, he.trans hd, ?_⟩
  dsimp only
  rw [comp_comp, AlgHom.comp_apply, map_mul ((Signal.rename e).comp φ)]
  exact h₃

/-- Each indeterminate and complementary split half have the desired
bounds: require this slot for forcing. -/
theorem deep_X (s : Slot T X) :
    Deep (MvPolynomial.X s) (fun P ↦ s.f P + s.left P) ∧
    Deep (MvPolynomial.C s.x - MvPolynomial.X s) (fun P ↦ s.f P + s.right P) := by
  constructor
  · exact fun _ hδ ↦ Can.now {s} hδ fun _ _ hv ↦ (hv.fill _ (by simp)).1
  · intro δ hδ
    refine Can.now {s} hδ fun W φ hv ↦ ?_
    rw [map_sub, hv.constant]
    exact (hv.fill _ (by simp)).2

theorem Deep.split {x : E → ZMod q} (h : Deep (T := T) (X := X) (MvPolynomial.C x) f)
    (l r : PL) (hd : ∀ P, min (l P) (r P) ≤ 0) :
    ∃ y : Poly T X, Deep y (fun P ↦ f P + l P) ∧
      Deep (MvPolynomial.C x - y) (fun P ↦ f P + r P) :=
  ⟨_, deep_X ⟨x, f, deep_C_iff.mp h, l, r, hd⟩⟩

theorem Deep.bottom [Finite E] (p : Poly T X) : Deep p 0 := by
  induction p using MvPolynomial.induction_on with
  | C x => exact deep_C_iff.mpr (Forced.bottom T X x)
  | add _ _ hp hr => exact hp.add_same hr
  | mul_X p s hp =>
    have hs : Deep (MvPolynomial.X s) 0 :=
      (deep_X s).1.lower fun _ ↦ le_max_right ..
    exact hp.mul hs (by simp)

end Model

open Model

/-- A depth algebra realizing exactly forced bounds on genuine signals. -/
public theorem exists_depth [Fact q.Prime] [Finite E] [Nonempty E]
    (T : View Plane E) (X : Batch q E) :
    ∃ D : Depth q E, ∀ x f, D.Has (D.ι x) f ↔ Forced T X x f :=
  ⟨{ A := Poly T X
     ι := IsScalarTower.toAlgHom _ _ _
     Has := Deep
     zero _ := Deep.zero
     bottom := Deep.bottom
     mono := Deep.mono
     sup := Deep.sup
     add := Deep.add
     smul := Deep.smul
     mul := Deep.mul
     pow := Deep.frob
     split := Deep.split }, fun _ _ ↦ deep_C_iff⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
