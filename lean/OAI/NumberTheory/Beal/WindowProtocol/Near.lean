module

public import OAI.NumberTheory.Beal.Asymptotic

/-!
# ε-close to a real constant
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Asymptotic
open Filter

variable {I : Type} {U : Ultrafilter I} {x y b : Asymptotic U} {r s ε : ℝ}

def Near (x : Asymptotic U) (r ε : ℝ) : Prop :=
  |x - const U r| ≤ const U ε

lemma Near.lower (h : Near x r ε) : const U (r-ε) ≤ x := by
  rw [map_sub, sub_le_comm]
  exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact h)

lemma Near.upper (h : Near x r ε) : x ≤ const U (r+ε) := by
  rw [map_add, ← sub_le_iff_le_add']
  exact (le_abs_self _).trans h

lemma Near.sub (h : Near x r (ε/2)) (h' : Near y s (ε/2)) :
    Near (x-y) (r-s) ε := by
  rw [Near, map_sub, sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add h h').trans_eq (by rw [← map_add, add_halves]))

lemma Near.diff (h : Near (x-b) r (ε/2)) (h' : Near (y-b) s (ε/2)) :
    Near (x-y) (r-s) ε := by simpa using h.sub h'

lemma Near.smul {g : ℝ} (hg : 0 < g) (h : Near x r (ε/g)) : Near (g • x) (g*r) ε := by
  rw [Near, const_mul, ← smul_sub]
  rcases abs_le.mp h with ⟨a,b⟩
  apply abs_le.mpr
  rw [show const U ε = g • const U (ε/g) by rw [← const_mul, mul_div_cancel₀ _ hg.ne'],
    ← smul_neg]
  exact ⟨smul_le_smul_of_nonneg_left a hg.le, smul_le_smul_of_nonneg_left b hg.le⟩

/-- Approaches a finite limit. -/
def Tracks (f : ℝ → Asymptotic U) (r : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ t in atTop, Near (f t) r ε

namespace Tracks
variable {f g c : ℝ → Asymptotic U}

lemma diff (h : Tracks (fun t => f t - c t) r) (h' : Tracks (fun t => g t - c t) s) :
    Tracks (fun t => f t - g t) (r-s) := by
  intro ε hε
  exact ((h _ (half_pos hε)).and (h' _ (half_pos hε))).mono fun _ p => p.1.diff p.2

lemma smul {a : ℝ} (h : Tracks f r) (ha : 0 < a) : Tracks (fun t => a • f t) (a*r) :=
  fun _ hε => (h _ (div_pos hε ha)).mono fun _ => Near.smul ha

lemma le (h : Tracks f r) (h' : Tracks g s) (hle : ∀ t, f t ≤ g t) : r ≤ s := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t, ht, ht'⟩ := ((h _ (half_pos hε)).and (h' _ (half_pos hε))).exists
  rw [← add_halves ε, ← add_assoc, ← sub_le_iff_le_add]
  exact const_le.mp (ht.lower.trans ((hle t).trans ht'.upper))

lemma eq (h : Tracks f r) (h' : Tracks g s) (he : ∀ t, f t = g t) : r = s :=
  le_antisymm (h.le h' fun t => (he t).le) (h'.le h fun t => (he t).ge)

end Tracks
end OAI.NumberTheory.Beal.Asymptotic
