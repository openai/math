module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Rects
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Border amplification

A cost-δ injective operator maps each input tile into the enlarged tile.
If it commutes with translations and preserves sizes, the cokernel
there is filled by the four border strips. See the spike argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

variable {K X : Type} [CommRing K] [AddCommGroup X] [Module K X]

/-- Size-preserving additive actor. -/
def Keeps (a : Carpet K X) (u : X →+ X) : Prop :=
  ∀ ⦃S : AddSubgroup X⦄, a.Nice S → a.Nice (S.map u) ∧ a.size (S.map u) = a.size S

/-- Amplification hypotheses for D. -/
structure Amplifies (a : Carpet K X) (W : Box → AddSubgroup X)
    (D : X →+ X) (t : Place) (δ : ℝ) : Prop where
  film : Film a W 1
  nonneg : 0 ≤ δ
  sends (p : Box) : (W p).map D ≤ W (p + tile t (both δ))
  keeps : Keeps a D
  translate (r : Place) :
    ∃ u : X →+ X, Keeps a u ∧ u.comp D = D.comp u ∧
      ∀ p, (W p).map u = W (p + tile r 0)

namespace Border

/-- Strip width δ; orthogonal width that of parent. -/
def rest (w : Place) (δ : ℝ) (i : Bool) := w + both δ - nudge i (w i)

def skin (t w : Place) (δ : ℝ) (i e : Bool) :=
  tile (t + if e then nudge i (w i) else 0) (rest w δ i)

def noise (t w : Place) (δ : ℝ) : Noise :=
  [skin t w δ false false, skin t w δ false true, skin t w δ true false, skin t w δ true true]

lemma rest_nonneg {w : Place} (hw : 0 ≤ w) {δ : ℝ} (hδ : 0 ≤ δ) (i : Bool) :
    0 ≤ rest w δ i :=
  sub_nonneg.mpr ((nudge_le hw le_rfl).trans (le_add_of_nonneg_right (both_nonneg hδ)))

lemma skin_vol (t : Place) {w : Place} (hw : 0 ≤ w) {δ : ℝ} (hδ : 0 ≤ δ) (i e : Bool) :
    Poles.vol (skin t w δ i e) = δ * (w (!i) + δ) := by
  rw [skin, vol_tile _ (rest_nonneg hw hδ _) i]
  simp [rest]

lemma cost (t : Place) {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) :
    Noise.cost (noise t (both r) δ) = 4 * δ * (r + δ) := by
  simp [noise, Noise.cost, skin_vol _ (both_nonneg hr) hδ]
  ring

variable (W : Box → AddSubgroup X)

def band (t w : Place) (δ : ℝ) := Noise.wire W (noise t w δ)

lemma band_le (t w : Place) (δ : ℝ) (S : AddSubgroup X) :
    band W t w δ ≤ S ↔ ∀ i e, W (skin t w δ i e) ≤ S := by
  simp [band, noise, Noise.wire, Bool.forall_bool, and_assoc]

lemma skin_le_band (t w : Place) (δ : ℝ) (i e : Bool) :
    W (skin t w δ i e) ≤ band W t w δ :=
  (band_le ..).mp le_rfl i e

lemma band_map {u : X →+ X} {r : Place}
    (hu : ∀ p, (W p).map u = W (p + tile r 0)) (t w : Place) (δ : ℝ) :
    (band W t w δ).map u = band W (t+r) w δ := by
  have e i j : skin t w δ i j + tile r 0 = skin (t+r) w δ i j := by
    rw [skin, skin, tile_add, add_zero]
    congr 1
    exact add_right_comm ..
  simp [band, noise, Noise.wire, AddSubgroup.map_sup, hu, e]

variable {W} {a : Carpet K X} (h : Film a W 1)
include h

lemma band_le_full (t : Place) {w : Place} (hw : 0 ≤ w) (δ : ℝ) :
    band W t w δ ≤ W (tile t (w + both δ)) := by
  rw [band_le]
  intro i e
  apply h.mono
  rw [skin, rest, tile_le]
  have hn := nudge_nonneg i (hw i)
  split
  · exact ⟨le_add_of_nonneg_right hn, by rw [add_assoc, add_sub_cancel]⟩
  · rw [add_zero]
    exact ⟨le_rfl, add_le_add le_rfl (sub_le_self _ hn)⟩

lemma band_twice (t : Place) {w : Place} (hw : 0 ≤ w) {δ : ℝ} (hδ : 0 ≤ δ) (i : Bool) :
    band W t (twice w i) δ ≤ band W t w δ ⊔ band W (t + nudge i (w i)) w δ := by
  rw [band_le]
  intro j e
  by_cases hji : j = i
  · subst j
    have hn : nudge i (twice w i i) = nudge i (w i) + nudge i (w i) := by
      funext k
      simp [twice, nudge]; split <;> simp
    have er : rest (twice w i) δ i = rest w δ i := by
      rw [rest, hn, twice, rest]
      funext k; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [skin, hn, er]
    cases e
    · exact le_sup_of_le_left (skin_le_band _ _ _ _ i false)
    · simp only [↓reduceIte, ←add_assoc]
      exact le_sup_of_le_right (skin_le_band _ _ _ _ i true)
  · have hj : twice w i j = w j := by simp [twice, nudge, hji]
    have er : rest (twice w i) δ j = rest w δ j + nudge i (w i) := by
      rw [rest, hj, twice, rest]
      funext k; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have hl : w i ≤ rest w δ j i := by simp [rest, nudge, Ne.symm hji, hδ]
    rw [skin, hj, er, h.bisect _ (rest_nonneg hw hδ _) i (hw i) hl,
      add_right_comm t _ (nudge i _)]
    exact sup_le_sup (skin_le_band _ _ _ _ j e) (skin_le_band _ _ _ _ j e)

end Border

namespace Amplifies
open Border

variable {a : Carpet K X} {W : Box → AddSubgroup X}
  {D : X →+ X} {t : Place} {δ : ℝ} (h : Amplifies a W D t δ)

def fill (_h : Amplifies a W D t δ) (u w : Place) :=
  (W (tile u w)).map D ⊔ band W (t+u) w δ

lemma nice (u w : Place) : a.Nice (h.fill u w) :=
  (h.keeps (h.film.nice _)).1.sup (h.film.wire_nice _)

lemma invariant (u w : Place) : a.size (h.fill u w) = a.size (h.fill 0 w) := by
  obtain ⟨v, hv, hD, hW⟩ := h.translate u
  rw [← (hv (h.nice 0 w)).2]
  congr 1
  rw [fill, fill, AddSubgroup.map_sup, AddSubgroup.map_map, hD, ←AddSubgroup.map_map,
    hW, band_map W hW, tile_add, zero_add, add_zero, add_zero]

def deficit (w : Place) :=
  Poles.vol (tile t (w+both δ)) - a.size (h.fill 0 w)

lemma upper {s : ℝ} (hs : 0 ≤ s) :
    h.deficit (both s) ≤ 2*δ*s + δ^2 := by
  have hs0 := both_nonneg hs
  have e := (h.keeps (h.film.nice (tile 0 (both s)))).1.mono (h.nice 0 (both s)) le_sup_left
  rw [(h.keeps (h.film.nice _)).2, h.film.size, vol_square _ hs, mul_one] at e
  rw [deficit, vol_tile _ (add_nonneg hs0 (both_nonneg h.nonneg)) false]
  simp
  linarith

lemma twice_ge {w : Place} (hw : 0 ≤ w) (i : Bool) :
    2 * h.deficit w ≤ h.deficit (twice w i) := by
  let r := nudge i (w i)
  have cover : h.fill 0 (twice w i) ≤ h.fill 0 w ⊔ h.fill r w := by
    unfold fill
    rw [add_zero, twice, h.film.bisect _ hw i (hw i) le_rfl, zero_add, AddSubgroup.map_sup,
      sup_sup_sup_comm ((W _).map D) (band _ _ _ _) _ (band _ _ _ _)]
    exact sup_le_sup le_rfl (band_twice h.film t hw h.nonneg i)
  have overlap : W (skin t w δ i true) ≤ h.fill 0 w ⊓ h.fill r w := by
    unfold fill
    rw [add_zero]
    refine le_inf (le_sup_of_le_right (skin_le_band ..)) (le_sup_of_le_right ?_)
    simpa [skin, r] using skin_le_band W (t+r) w δ i false
  have l := add_le_add
    ((h.nice _ _).mono ((h.nice _ _).sup (h.nice _ _)) cover)
    ((h.film.nice _).mono ((h.nice _ _).inf (h.nice _ _)) overlap)
  rw [(h.nice _ _).modular (h.nice _ _), h.invariant r, h.film.size,
    Border.skin_vol _ hw h.nonneg] at l
  unfold deficit
  rw [vol_tile _ (add_nonneg hw (both_nonneg h.nonneg)) i,
      vol_tile _ (add_nonneg (twice_nonneg hw i) (both_nonneg h.nonneg)) i]
  simp only [twice, Pi.add_apply, nudge_self, nudge_other, both_apply] at l ⊢
  linarith

lemma nonpos {s : ℝ} (hs : 0 ≤ s) : h.deficit (both s) ≤ 0 := by
  have step (n : ℕ) :
      h.deficit (both s) * 2^n * 2^n ≤ h.deficit (both (s*2^n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hx := both_nonneg (mul_nonneg hs (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n))
      rw [pow_succ, ←mul_assoc s, ←twice_pair]
      linarith only [ih, h.twice_ge hx false, h.twice_ge (twice_nonneg hx false) true]
  by_contra! hh
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((2*δ*s + δ^2) / h.deficit (both s))
    (by norm_num : (1:ℝ) < 2)
  have hnon : (0:ℝ) < 2^n := pow_pos (by norm_num) n
  have h1 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ hh).mp hn) hnon,
    mul_le_mul_of_nonneg_left h1 (sq_nonneg δ),
    step n, h.upper (mul_nonneg hs hnon.le)]

include h in
lemma covers {s : ℝ} (hs : 0 ≤ s) :
    W (tile t (both (s+δ))) ≤
      (W (tile 0 (both s))).map D ⊔ Noise.wire W (Border.noise t (both s) δ) := by
  have cover : h.fill 0 (both s) ≤ W (tile t (both s + both δ)) := by
    rw [fill, add_zero]
    exact sup_le (by simpa using h.sends (tile 0 (both s)))
      (band_le_full h.film _ (both_nonneg hs) _)
  have he := (h.nice _ _).eq (h.film.nice _) cover (by
    rw [h.film.size, mul_one]; exact sub_nonpos.mp (h.nonpos hs))
  rw [fill, add_zero] at he
  exact he.ge

end Amplifies
end OAI.NumberTheory.Langlands.BlochKato.TP.Spike
