module

public import OAI.NumberTheory.Langlands.ED.Code.Deck
public import OAI.NumberTheory.Langlands.ED.Code.Unary

/-!
# Theta codes in several variables

We impose the unary section condition on restrictions to integral lines
(in all translations). No higher-dimensional geometry is needed here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

variable [Phases] [Division] [TorsionData] {m n : Type} [Fintype n]

/-- Multivariate theta code for symmetric width `B`. -/
def multiCode (B : Matrix n n ℤ) (u : n → P) : Submodule K0 ((n → P) → K0) where
  carrier := {f | ∀ p a, (fun s => f (along p a s)) ∈ code (deg B p) (twist B u p a)}
  zero_mem' := fun _ _ => Submodule.zero_mem _
  add_mem' := fun hf hg p a => Submodule.add_mem _ (hf p a) (hg p a)
  smul_mem' := fun r _ hf p a => Submodule.smul_mem _ r (hf p a)

lemma mem_multiCode {B : Matrix n n ℤ} {u f} :
    f ∈ multiCode B u ↔ ∀ p a, (fun s => f (along p a s)) ∈ code (deg B p) (twist B u p a) :=
  Iff.rfl

lemma multi_shift {B : Matrix n n ℤ} {u f} (hf : f ∈ multiCode B u) (z) :
    (fun x => f (x+z)) ∈ multiCode B (u + mp B *ᵥ z) := by
  intro p a
  have hw : twist B (u + mp B *ᵥ z) p a = twist B u p (a + z) := by
    rw [twist, twist, mulVec_add, add_assoc, add_comm u]
  have hv (s) : along p a s + z = along p (a+z) s := add_right_comm ..
  simp_rw [hv, hw]
  exact hf p _

lemma multi_pull [Fintype m] {B : Matrix n n ℤ} {u f} (hf : f ∈ multiCode B u)
    (S : Matrix n m ℤ) :
    (fun x => f (mp S *ᵥ x)) ∈ multiCode (Sᵀ * B * S) ((mp S)ᵀ *ᵥ u) := by
  intro p a
  simp_rw [along_pull, deg_pull, twist_pull]
  exact hf _ _

lemma multi_deck [PhaseLaws] {B : Matrix n n ℤ} (h : B.IsSymm)
    {u f} (hf : f ∈ multiCode B u) (x) {l} (hl : Periods l) :
    f (x+l) = deck B u l x * f x := by
  have hs (x : n → P) (r) (hr : Period r) (p : n → ℤ) :
      f (x + r • vp p) = deck B u (r • vp p) x * f x := by
    have hh := (mem_code.mp (hf p x)).1 0 r hr
    rw [← deck_along _ _ _ _ hr, along_zero, zero_add] at hh
    change f (along p x r) = _
    simpa only [along_zero] using hh
  obtain ⟨a,b,rfl⟩ := hl.decompose
  have ha := (Periods.of_vp a).smul period_one
  have hb := (Periods.of_vp b).smul period_I
  rw [deck_add h u ha hb, add_comm ((1:P) • vp a), ← add_assoc,
    hs _ _ period_one, hs _ _ period_I, mul_assoc]

variable [UnaryLaws]

lemma multi_mul {B C : Matrix n n ℤ} {u v f g}
    (hf : f ∈ multiCode B u) (hg : g ∈ multiCode C v) :
    f * g ∈ multiCode (B+C) (u+v) := by
  intro p a
  rw [deg_add, twist_add]
  exact code_add_mul (hf p a) (hg p a)

lemma multi_direction {d u f} (hf : f ∈ code d u) (q : n → ℤ) :
    (fun x => f (vp q ⬝ᵥ x)) ∈ multiCode (d • vecMulVec q q) (u • vp q) := by
  intro p a
  have hm : mp (d • vecMulVec q q) = (d : P) • vecMulVec (vp q) (vp q) := by
    ext i j : 1
    simp [vecMulVec, zsmul_eq_mul]
  have hd : deg (d • vecMulVec q q) p = (q ⬝ᵥ p)^2*d := by
    rw [deg, smul_mulVec, vecMulVec_mulVec, dotProduct_smul, dotProduct_smul, dotProduct_comm p]
    simp only [smul_eq_mul, op_smul_eq_mul]
    ring
  have ht : twist (d • vecMulVec q q) (u • vp q) p a =
      (↑(q ⬝ᵥ p) : P) * (u + d * (vp q ⬝ᵥ a)) := by
    rw [twist, hm, smul_mulVec, vecMulVec_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, cast_dot, dotProduct_comm (vp p)]
    simp only [smul_eq_mul, op_smul_eq_mul]
    ring
  have he (s) : vp q ⬝ᵥ along p a s = (q ⬝ᵥ p : ℤ) * s + vp q ⬝ᵥ a := by
    rw [along, dotProduct_add, dotProduct_smul, cast_dot, smul_eq_mul]
    ring
  simp_rw [he, hd, ht]
  exact code_scale (code_shift hf _) _

lemma multi_theta (q : n → ℤ) (u : P) :
    (fun x => thetaFn (vp q ⬝ᵥ x + u)) ∈ multiCode (vecMulVec q q) (u • vp q) := by
  simpa only [one_smul] using multi_direction (theta_shift u) q

lemma multi_zero_of_deg_neg {B : Matrix n n ℤ} {p} (h : deg B p < 0) (u) :
    multiCode B u = ⊥ := by
  apply bot_unique
  intro f hf
  simp only [Submodule.mem_bot]
  funext x
  have hx := mem_multiCode.mp hf p x
  rw [code_neg h, Submodule.mem_bot] at hx
  simpa [along_zero] using congrFun hx 0

lemma multi_phase [PhaseLaws] {B : Matrix n n ℤ} {u f} (hf : f ∈ multiCode B u)
    {l} (hl : Periods l) :
    f * pairing l ∈ multiCode B (u+l) := by
  intro p a
  have ht : twist B (u+l) p a = twist B u p a + vp p ⬝ᵥ l := by
    rw [twist, twist, ← add_assoc, dotProduct_add]
  rw [ht]
  convert Submodule.smul_mem _ (pairing l a)
    (code_phase (hf p a) ((Periods.of_vp p).dot hl)) using 1
  funext s
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [along, pairing_add_right, pairing_smul_vp_right]
  ring

lemma multi_grid_zero {B : Matrix n n ℤ} {u f} (hf : f ∈ multiCode B u)
    [DecidableEq n] {ι : n → Type} [∀ i, Fintype (ι i)] {x : ∀ i, ι i → P}
    (hx : ∀ i, Function.Injective (red ∘ x i))
    (hsize : ∀ i, deg B (Pi.single i 1) < Fintype.card (ι i))
    (hzero : ∀ t : ∀ i, ι i, f (fun i => x i (t i)) = 0) :
    f = 0 := by
  have h (s : Finset n) (a : n → P) (ha : ∀ i, i ∉ s → a i ∈ Set.range (x i)) :
      f a = 0 := by
    induction s using Finset.induction_on generalizing a with
    | empty =>
      choose t ht using fun i => ha i (by simp)
      rw [← funext ht]
      exact hzero _
    | @insert j s _ ih =>
      let b := Function.update a j 0
      let p : n → ℤ := Pi.single j 1
      let g : code (deg B p) (twist B u p b) :=
        ⟨_, mem_multiCode.mp hf p b⟩
      have he (r : P) : along p b r = Function.update a j r := by
        funext i
        by_cases h : i = j <;> simp [along,p,b,h]
      have hg : g = 0 := by
        apply eval_injective _ (hx j) (hsize j)
        rw [map_zero]
        funext k
        change f (along p b (x j k)) = 0
        rw [he]
        apply ih
        intro i hi
        by_cases hij : i = j
        · subst i; exact ⟨k,by simp⟩
        · simpa [hij] using ha i (by simp [hij,hi])
      have hv : f (along p b (a j)) = 0 := congrFun (congrArg Subtype.val hg) (a j)
      rwa [he, Function.update_eq_self] at hv
  funext a
  exact h Finset.univ a (by simp)

instance multi_finite (B : Matrix n n ℤ) (u) : FiniteDimensional K0 (multiCode B u) := by
  classical
  let ι := fun i => Fin ((deg B (Pi.single i 1)).toNat + 1)
  have hi : ∀ i, ∃ x : ι i → P, Function.Injective (red ∘ x) := by
    intro i
    let z : ι i ↪ DeckMod := (Fin.valEmbedding).trans (Infinite.natEmbedding DeckMod)
    choose x hx using fun j => red_surjective (z j)
    exact ⟨x, by rw [show red ∘ x = z from funext hx]; exact z.injective⟩
  choose x hx using hi
  let E : multiCode B u →ₗ[K0] ((∀ i, ι i) → K0) :=
    ⟨⟨fun f t => f.val (fun i => x i (t i)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  apply FiniteDimensional.of_injective E
  apply (injective_iff_map_eq_zero E).mpr
  intro f hf
  exact Subtype.ext (multi_grid_zero f.property hx
    (fun i => by simp only [ι, Fintype.card_fin]; omega)
    (fun t => congrFun hf t))

end OAI.NumberTheory.Langlands.ED.Code
