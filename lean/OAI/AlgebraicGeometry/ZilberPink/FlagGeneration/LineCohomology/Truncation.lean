module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.FiniteComplex

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Cutting to windows
-/
open LaurentPolynomial
open Polynomial hiding C eval₂
variable {R S : Type} [CommRing R] [CommRing S]
open Matrix
variable {n : Type}

variable {x : Col n R} {b : ℤ} {m : ℕ}

lemma cut_top (hx : From x b) : cut (Set.Ici b) x = x := by
  funext i; apply cf_ext; intro j
  by_cases h : b ≤ j
  · exact cf_trim_mem (s := Set.Ici b) h _
  · rw [cut_apply, cf_trim_notMem (s := Set.Ici b) h, hx i j (by change j < b; omega)]

lemma cut_zero {k : ℤ} (hx : UpTo x k) (h : k < b) : cut (Set.Ici b) x = 0 :=
  (show From (cut (Set.Ici b) x) b from Caps.cut_le fun _ _ h => h).eq_zero
    (hx.cut _) (fun _ => h)

lemma window_zero_low {k : ℤ} (hx : UpTo x k) (h : k < b) :
    window b m x = 0 :=
  window_eq_zero.mpr fun i j hj _ => hx i j (by change k < j; omega)

lemma window_zero_high {k : ℤ} (hx : From x k) (h : b+m ≤ k) :
    window b m x = 0 :=
  window_eq_zero.mpr fun i j _ hj => hx i j (by change j < k; omega)

lemma deep_of_window_zero {M : ℕ} (hw : window (-(M:ℤ)) M x = 0) :
    UpTo (cut (Set.Ici 0) x - x) (-M-1) := by
  intro i j hj; change -(M:ℤ)-1 < j at hj
  rw [Pi.sub_apply, cut_apply, map_sub, sub_eq_zero]
  by_cases h : 0 ≤ j
  · exact cf_trim_mem (s := Set.Ici 0) h _
  · rw [cf_trim_notMem (s := Set.Ici 0) h, window_eq_zero.mp hw i j (by omega) (by omega)]

variable {e : n → ℤ} {p : ℤ}

lemma draw_cut (h : x ∈ std e p) (b : ℤ) :
    ∃ y ∈ std e p, From y b ∧ UpTo (x-y) (b-1) ∧
      ∀ k, UpTo x k → UpTo y k :=
  ⟨_, cut_mem_std h (Set.Ici b), Caps.cut_le (fun _ _ hk => hk), by
    rw [← cut_compl]
    exact Caps.cut_le fun _ k hk => by change ¬ b ≤ k at hk; change k ≤ b-1; omega,
    fun _ hk => hk.cut _⟩

lemma draw_pack [DecidableEq n] [Fintype n] (h : x ∈ std e p)
    (b : ℤ) (m : ℕ) (hx : UpTo x (b+m-1)) :
    ∃ v : Idx n m → R, UpTo (x - shade e p (pack b v)) (b-1) := by
  obtain ⟨y,hy,lo,he,k⟩ := draw_cut h b
  exact ⟨window b m y, by rw [pack_window lo (k _ hx), shade_fix hy]; exact he⟩

namespace LaurentComplex
variable [DecidableEq n] [Fintype n] {d : ℕ} (U : LaurentComplex R d n) {M : ℕ}

/-- Restrict the readout to slots. -/
def listen (M : ℕ) (p : ℤ) : Col n R →ₗ[R] (U.Slots M p → R) :=
  (LinearMap.funLeft R R Subtype.val).comp (window (-(M:ℤ)) M)

lemma listen_zero (h : x ∈ std U.grade (p-1)) (hz : U.listen M p x = 0) :
    window (-(M:ℤ)) M x = 0 := by
  funext i
  by_cases hi : p-1 ≤ U.grade i.2
  · exact congrFun hz ⟨i,hi⟩
  · rw [window_apply, mem_std.mp h i.2 (by omega), map_zero, Pi.zero_apply]

lemma exists_listen (y : U.Slots M p → R) :
    ∃ x ∈ std U.grade (p-1), U.listen M p x = y := by
  let v (i : Idx n M) := if h : p-1 ≤ U.grade i.2 then y ⟨i,h⟩ else 0
  refine ⟨_, shade_mem _ _ (pack (-(M:ℤ)) v), ?_⟩
  funext i
  change cf _ (shade _ _ _ _) = _
  rw [shade_apply, ite_eq_right (not_lt.mpr i.2), cf_pack]
  exact dite_eq_left i.2

lemma cycleConstraints_listen (x) :
    U.cycleConstraints M p x = U.listen M p (U.slotsRaw M p x) := rfl
