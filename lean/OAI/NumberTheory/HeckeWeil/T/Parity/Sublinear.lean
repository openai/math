module
public import OAI.NumberTheory.HeckeWeil.T.Parity.Tilt
public import OAI.NumberTheory.HeckeWeil.T.Core

/-!
# Exact price sublinearity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

namespace ExactPrice

variable (H : ExactPrice E K) {I X : Type} [Finite X]

/-- Sparse exact quote (with 0 default). -/
def heightReal (V : View E X) (T : X → K) :=
  (H.book.vval V T).unbotD 0

lemma coe_heightReal {V : View E X} (hv : V.Separates) {T : X → K} (hT : T ≠ 0) :
    ↑(H.heightReal V T) = H.book.vval V T := by
  rw [heightReal]
  generalize hh : H.book.vval V T = b
  cases b with
  | bot => exact (H.rules.vval_ne hv hT hh).elim
  | coe => rfl

lemma transl_height (V : View E X) (T : X → K) (e : E) :
    H.heightReal (V.map (· + e)) T = H.heightReal V T := by
  rw [heightReal, H.rules.vval_map]
  exact congrArg (WithBot.unbotD 0) (H.transl _ _ e)

lemma hom_height (V : View E X) (T : X → K) {r : ℝ} (hr : 0 < r) :
    H.heightReal (V.map (r • ·)) T = r * H.heightReal V T := by
  rw [heightReal, H.rules.vval_map]
  change (H.val (V.layout.map _) (V.expand T)).unbotD 0 =
    r * (H.val V.layout (V.expand T)).unbotD 0
  rw [H.hom _ _ hr]
  cases H.val V.layout (V.expand T) <;> simp [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe]

lemma height_zero (V : View I X) (T : X → K) :
    H.heightReal (V.map 0) T = 0 := by
  have h := H.hom_height (V.map 0) T (r := 2) (by norm_num)
  rw [View.map_map, show (fun x : E => (2 : ℝ) • x) ∘ (0 : I → E) = 0 by ext; simp] at h
  linarith

lemma height_ghz [Nonempty X] {s : Finset E} (hs : s.Nonempty) :
    H.heightReal (ghzView s X) 1 = width s * Real.log (Nat.card X) := by
  change (H.book.ghz s X).unbotD 0 = _
  rw [H.rules.ghz_eq hs, (H.split hs).rate H.rules]
  simp

lemma height_sublinear [NumberField K] (ha : Anchor H) (V : View I X) (T : X → K) :
    Sublinear (fun x => H.heightReal (V.map x) T) where
  add x y := by
    simp only [heightReal, H.rules.vval_map]
    exact ha.subadd _ _ x y
  smul n x := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [H.height_zero]
    rw [← H.hom_height _ _ (by positivity), View.map_map]
    congr 2; ext; simp [Nat.cast_smul_eq_nsmul]

end ExactPrice

namespace Parity

variable {I B Z : Type} [Fintype I] [Finite B] [Finite Z]
variable {J : I → Type} [∀ i, Fintype (J i)]
variable (H : ExactPrice E K) (r : ∀ i, Z ≃ (J i → B))

/-- Read independent bit coordinates within each of I coordinate systems. -/
def wires : View (Sigma J) Z where
  rel a x y := r a.1 x a.2 = r a.1 y a.2
  equivalence _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  fin := Set.toFinite _

/-- Wires in all systems, placed. -/
def wired (x : ∀ i, J i → E) : View E Z :=
  (wires r).map (fun a => x a.1 a.2)

omit [Finite B] [Finite Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] in
lemma rel_wired (x : ∀ i, J i → E) (a z z') :
    (wired r x).rel a z z' ↔ ∀ i j, x i j = a → r i z j = r i z' j := by
  simp [wired, wires, Sigma.forall]

/-- One tag known everywhere. -/
def tags (I B : Type) [Fintype I] : View I B where
  rel _ := Eq
  equivalence _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  fin := Set.toFinite _

omit [Finite B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] in
lemma tags_map [DecidableEq E] (x : I → E) :
    (tags I B).map x = ghzView (Finset.univ.image x) B := by
  ext
  simp [tags, ghzView]

variable [Nonempty I] [Nonempty B]

lemma rotation (x : ∀ i, J i → E) (z : I → E) (i : I) :
    H.heightReal (wired r (focus x z i)) 1 =
      ∑ j, H.heightReal ((tags I B).map (z - Pi.single i (x i j))) 1 := by
  let V (j : J i) := (tags I B).map (z - Pi.single i (x i j))
  have rel (a b c) :
      (wired r (focus x z i)).rel a b c ↔ (View.pi V).rel a (r i b) (r i c) := by
    rw [rel_wired]
    simp only [View.rel_pi, V, View.rel_map, tags, Pi.sub_apply]
    constructor
    · intro h j k hk
      by_cases he : k = i
      · subst k
        apply h
        simpa [focus] using hk
      · have bc : b = c := (r k).injective (funext fun j => h k j (by simpa [focus, he] using hk))
        exact bc ▸ rfl
    · intro h k j hj
      by_cases he : k = i
      · subst k
        exact h j i (by simpa [focus] using hj)
      · have bc : b = c := (r i).injective (funext fun j => h j k (by simpa [focus, he] using hj))
        exact bc ▸ rfl
  have sep (j) : (V j).Separates := by
    rw [show V j = _ from tags_map _]
    exact ghz_sep (Finset.univ_nonempty.image _)
  rw [ExactPrice.heightReal, H.rules.vval_iso (U := tpi fun _ => 1) (r i) rel (by simp),
    H.rules.vval_pi]
  simp_rw [← H.coe_heightReal (sep _) one_ne_zero]
  rw [← WithBot.coe_sum]
  rfl

variable [NumberField K]

/-- Readout lower bound by price at summed positions. -/
lemma readout (ha : Anchor H) (x : ∀ i, J i → E) :
    H.heightReal ((tags I B).map (fun i => ∑ j, x i j)) 1 ≤
      H.heightReal (wired r x) 1 := by
  refine sublinear_groups (f := fun y => H.heightReal (wired r y) 1) ?_
    (H.height_sublinear ha (tags I B) 1) (rotation H r) x
  let g (x : ∀ i, J i → E) (a : Sigma J) := x a.1 a.2
  have k := H.height_sublinear ha (wires r) 1
  exact ⟨fun x y => k.add (g x) (g y), fun n x => k.smul n (g x)⟩

omit [Finite B] [Nonempty B] [Finite Z] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma wired_sep (x : ∀ i, J i → E) : (wired r x).Separates := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro b c h
  exact (r i).injective (funext fun j => (rel_wired ..).mp (h _) i j rfl)

lemma wired_bound (ha : Anchor H) [DecidableEq E] (z : I → E)
    (x : ∀ i, J i → E) (m : ℕ) (v : E) (hx : ∀ i, ∑ j, x i j = m • z i + v) :
    ↑(m * (width (Finset.univ.image z) * Real.log (Nat.card B))) ≤
      H.book.vval (wired r x) 1 := by
  have : Nonempty Z := (r Classical.ofNonempty).nonempty
  rw [← H.coe_heightReal (wired_sep r x) one_ne_zero, WithBot.coe_le_coe]
  refine le_trans ?_ (readout H r ha x)
  rw [show (fun i => ∑ j, x i j) = (· + v) ∘ (m • z) by ext; exact hx _,
    ← View.map_map, H.transl_height, (H.height_sublinear ha (tags I B) 1).smul m z,
    tags_map, H.height_ghz (Finset.univ_nonempty.image _)]

end Parity

end OAI.NumberTheory.HeckeWeil.T
