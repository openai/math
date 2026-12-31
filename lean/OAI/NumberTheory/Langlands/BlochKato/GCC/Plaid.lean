module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.TiltAPI

/-!
Balanced lattice on a bipartite graph.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

structure Plaid (S : Type) where
  edge : S → S → Prop
  pos : S → Prop
  opp : ∀ {x y}, edge x y → (pos y ↔ ¬pos x)
  exists' : ∃ x y, edge x y

namespace Plaid

variable {S : Type} (D : Plaid S)

def Fits (z : S → ℤ) : Prop := ∃ w, ∀ x y, D.edge x y → z x + z y = w

def Pres (f : S ≃ S) : Prop :=
  (∀ x y, D.edge (f x) (f y) ↔ D.edge x y) ∧ (∀ x, D.pos (f x) ↔ D.pos x)

abbrev Orbit := Quot D.edge
abbrev Index := Option D.Orbit

def slot := Quot.mk D.edge

open Classical in
def color (n : D.Index → ℤ) (x : S) : ℤ :=
  if D.pos x then n (some (D.slot x)) else n none - n (some (D.slot x))

lemma color_pair (n : D.Index → ℤ) {x y} (h : D.edge x y) :
    D.color n x + D.color n y = n none := by
  have e : D.slot x = D.slot y := Quot.sound h
  unfold color
  rw [D.opp h, e]
  split_ifs <;> omega

lemma fits_color (n : D.Index → ℤ) : D.Fits (D.color n) :=
  ⟨_, fun _ _ => D.color_pair n⟩

lemma exists_color {z} (h : D.Fits z) : ∃ n, D.color n = z := by
  classical
  obtain ⟨w, h⟩ := h
  let m x := if D.pos x then z x else w - z x
  have hm x y (e : D.edge x y) : m x = m y := by
    unfold m
    rw [D.opp e]
    have := h x y e
    split_ifs <;> omega
  refine ⟨(Option.elim · w (Quot.lift m hm)), ?_⟩
  funext x
  unfold color
  split_ifs with p
  · exact ite_eq_left p
  · change w - m x = _
    simp [m, p]

lemma color_injective : Function.Injective D.color := by
  intro n m e
  obtain ⟨x, y, h⟩ := D.exists'
  have w : n none = m none := by rw [← D.color_pair n h, e, D.color_pair _ h]
  funext i
  cases i with
  | none => exact w
  | some i =>
    induction i using Quot.ind with
    | _ x =>
      have := congrFun e x
      unfold color at this
      change n (some (D.slot x)) = m (some (D.slot x))
      split_ifs at this <;> omega

lemma color_add (n m : D.Index → ℤ) : D.color (n + m) = D.color n + D.color m := by
  funext x
  simp only [color, Pi.add_apply]
  split_ifs <;> omega

lemma perm {f : S ≃ S} (h : D.Pres f) :
    ∃ σ : D.Index ≃ D.Index, ∀ n, D.color n ∘ f = D.color (n ∘ σ) := by
  refine ⟨(Quot.congr f (fun x y => (h.1 x y).symm)).optionCongr, fun n => ?_⟩
  funext x
  simp only [Function.comp_apply, color]
  rw [h.2 x]
  rfl

variable {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G}

/-- A correspondence between labels and characters at this level. -/
structure Book (s : Set (H →ₜ* Circle)) where
  ink : (H →ₜ* Circle) → (S → ℤ) → Prop
  hit : ∀ χ ∈ s, ∃ z, ink χ z ∧ D.Fits z
  fill : ∀ z, D.Fits z → ∃ χ, ink χ z
  sep : {χ ψ : H →ₜ* Circle} → {z w : S → ℤ} → ink χ z → ink ψ w → (χ = ψ ↔ z = w)
  mul : {χ ψ : H →ₜ* Circle} → {z w : S → ℤ} → ink χ z → ink ψ w → ink (χ * ψ) (z + w)
  move : ∀ g : G, ∃ f : S ≃ S, D.Pres f ∧ ∀ χ z, ink χ z → ∃ ψ, ink ψ (z ∘ f) ∧
    ∀ (h k : H), (k : G) = g * h * g⁻¹ → ψ k = χ h

theorem filtered (h : ∀ s : Set (H →ₜ* Circle), s.Finite →
    ∃ (S : Type) (_ : Finite S) (D : Plaid S), Nonempty (D.Book s)) : FilteredLine H := by
  classical
  intro s fs
  obtain ⟨S, _, D, ⟨B⟩⟩ := h s fs
  let : Fintype D.Index := Fintype.ofFinite _
  choose c hc using (fun n => B.fill _ (D.fits_color n))
  have inj : Function.Injective c :=
    fun _ _ e => D.color_injective ((B.sep (hc _) (hc _)).mp e)
  have mul n m : c (n + m) = c n * c m := (B.sep (hc _) (B.mul (hc _) (hc _))).mpr (D.color_add _ _)
  have zero : c 0 = 1 := mul_right_cancel (by rw [← mul 0 0, one_mul, zero_add])
  let p : D.Index → D.Index → ℤ := fun i => Pi.single i 1
  have formula (n : D.Index → ℤ) : c n = ∏ i, (c (p i)) ^ (n i) := by
    let a : (D.Index → ℤ) →+ Additive (H →ₜ* Circle) :=
      { toFun := Additive.ofMul ∘ c, map_zero' := zero, map_add' := mul }
    have e : n = ∑ i, n i • p i := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [p]
      · intro i _ ne; simp [p, ne.symm]
      · simp
    apply Additive.ofMul.injective
    change a n = _
    nth_rw 1 [e]
    rw [map_sum]
    simp_rw [map_zsmul]
    rw [ofMul_prod]
    rfl
  refine ⟨D.Index, _, c ∘ p, ?_, fun n e => inj (by rw [formula n, zero]; exact e), ?_⟩
  · intro χ hx
    obtain ⟨z, m, h⟩ := B.hit χ hx
    obtain ⟨n, rfl⟩ := D.exists_color h
    exact ⟨n, ((B.sep m (hc n)).mpr rfl).trans (formula _)⟩
  · intro g
    obtain ⟨f, hf, m⟩ := B.move g
    obtain ⟨σ, e⟩ := D.perm hf
    refine ⟨σ.symm, fun i => ?_⟩
    obtain ⟨ψ, hψ, eq⟩ := m _ _ (hc (p i))
    have pi : p i ∘ σ = p (σ.symm i) := by
      funext j
      simp [p, Pi.single_apply, ← Equiv.eq_symm_apply]
    rw [e, pi] at hψ
    have := (B.sep hψ (hc _)).mpr rfl
    subst ψ
    exact eq

end Plaid
end OAI.NumberTheory.Langlands.BlochKato.GCC
