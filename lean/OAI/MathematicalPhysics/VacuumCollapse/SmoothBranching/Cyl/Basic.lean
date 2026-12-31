module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierGaugeDefs

/-!
# Basic properties of the `loc` gauge
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

set_option autoImplicit false

public section

open Micro

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem loc_valid (w : Wt (Λ n)) : (loc (E := E) w).Valid where
  nonneg _ _ h := (torGauge_valid _).nonneg (h.bound 0)
  mono _ _ _ h hrs := ⟨h.at_zero, fun j => (h.bound j).mono hrs⟩
  closed _ _ h := ⟨(h _ (lt_add_one _)).at_zero,
    fun j => (torGauge_valid _).closed fun _ hs => (h _ hs).bound j⟩
  zero := ⟨rfl, fun _ => by rw [map_zero]; exact TorBall.zero⟩
  add _ _ _ _ h h' :=
    ⟨by rw [Pi.add_apply, h.at_zero, h'.at_zero, add_zero],
     fun j => by rw [map_add]; exact (h.bound j).add (h'.bound j)⟩
  smul a _ _ h :=
    ⟨by rw [Pi.smul_apply, h.at_zero, smul_zero],
     fun j => by rw [map_smul]; exact (h.bound j).smul a⟩

variable {w w' : Wt (Λ n)} {f g : V n → E} {r s c : ℝ}

theorem loc_ball : loc w f r ↔ LocBall w f r := .rfl

theorem LocBall.nonneg (hf : LocBall w f r) : 0 ≤ r :=
  (loc_valid w).nonneg hf

theorem LocBall.mono (hf : LocBall w f r) (h : r ≤ s) : LocBall w f s :=
  (loc_valid w).mono hf h

theorem LocBall.zero : LocBall w (0 : V n → E) 0 :=
  (loc_valid w).zero

theorem LocBall.zero_of_nonneg (hr : 0 ≤ r) : LocBall w (0 : V n → E) r :=
  (loc_valid w).zero_of_nonneg hr

theorem LocBall.add (hf : LocBall w f r) (hg : LocBall w g s) :
    LocBall w (f + g) (r + s) :=
  (loc_valid w).add hf hg

theorem LocBall.neg (hf : LocBall w f r) : LocBall w (-f) r :=
  (loc_valid w).neg hf

theorem LocBall.sub (hf : LocBall w f r) (hg : LocBall w g s) :
    LocBall w (f - g) (r + s) :=
  (loc_valid w).sub hf hg

theorem LocBall.smul (hf : LocBall w f r) (a : ℝ) :
    LocBall w (a • f) (|a| * r) :=
  (loc_valid w).smul a hf

theorem LocBall.sum {ι : Type*} {t : Finset ι} {f : ι → V n → E} {a : ι → ℝ}
    (h : ∀ i ∈ t, LocBall w (f i) (a i)) :
    LocBall w (∑ i ∈ t, f i) (∑ i ∈ t, a i) :=
  (loc_valid w).sum h

theorem LocBall.wmono (hf : LocBall w f r) (h : w' ≤ w) : LocBall w' f r :=
  ⟨hf.at_zero, fun j => (hf.bound j).wmono h⟩

theorem LocBall.wmono_mul (hf : LocBall w f r) (hc : 0 ≤ c)
    (h : ∀ k, w' k ≤ c * w k) : LocBall w' f (c * r) :=
  ⟨hf.at_zero, fun j => (hf.bound j).wmono_mul hc h⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl
