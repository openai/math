module

public import OAI.NumberTheory.BSD.C03.Core

@[expose] public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.BSD

/-- A single ultrafilter into the positive end of log space. We work with
this one throughout: all families, cuts and neutral bundles use it. -/
def Rot.up : Ultrafilter ℝ := Ultrafilter.of atTop

theorem Rot.up_le : (Rot.up : Filter ℝ) ≤ atTop :=
  Ultrafilter.of_le atTop

namespace AC.Bundle

variable {A : AC} (B : A.Bundle)

/-- `B.Cheap X`: up to vanishing rank distance, `X` rolls out toward
vanishing cost (for use on neutral `B`). -/
def Cheap (X : ℝ → B.Cut) : Prop :=
  ∀ ε > 0, ∀ᶠ n in Rot.up, ∃ Y : B.Cut,
    B.Good Y ∧ dist (X n) Y < ε ∧ -ε < B.price Y

variable {B} {X : ℝ → B.Cut}

namespace Cheap

theorem of_price
    (h : ∀ ε > 0, ∀ᶠ n in Rot.up, B.Good (X n) ∧ -ε ≤ B.price (X n)) :
    B.Cheap X := by
  intro ε hε
  filter_upwards [h (ε/2) (half_pos hε)] with n hn
  exact ⟨X n, hn.1, by rwa [dist_self],
    (neg_lt_neg (half_lt_self hε)).trans_le hn.2⟩

theorem of_deg
    (h : ∀ ε > 0, ∀ᶠ n in Rot.up, ↑(-ε : ℝ) ≤ B.deg (X n)) :
    B.Cheap X := by
  apply of_price
  intro ε hε
  filter_upwards [h ε hε] with n hn
  have hx := (B.deg_ne_bot _).mp ((WithBot.bot_lt_coe _).trans_le hn).ne'
  rw [B.deg_eq hx] at hn
  exact ⟨hx, WithBot.coe_le_coe.mp hn⟩

/-- Rank closure. The approximating cheap sequences may be chosen
individually for each accuracy requirement. -/
theorem of_approx
    (h : ∀ ε > 0, ∃ Y : ℝ → B.Cut, B.Cheap Y ∧
      ∀ᶠ n in Rot.up, dist (X n) (Y n) ≤ ε) :
    B.Cheap X := by
  intro ε hε
  obtain ⟨Y, hy, hd⟩ := h (ε/2) (half_pos hε)
  filter_upwards [hy (ε/2) (half_pos hε), hd] with n hn hd
  obtain ⟨Z, hz, hdz, hpz⟩ := hn
  exact ⟨Z, hz, (dist_triangle _ (Y n) _).trans_lt
    ((add_lt_add_of_le_of_lt hd hdz).trans_eq (add_halves _)),
    (neg_lt_neg (half_lt_self hε)).trans hpz⟩

theorem of_dist {Y : ℝ → B.Cut} (hY : B.Cheap Y)
    (hd : Tendsto (fun n => dist (X n) (Y n)) Rot.up (𝓝 0)) :
    B.Cheap X :=
  of_approx fun _ hε => ⟨_, hY, hd.eventually (ge_mem_nhds hε)⟩

theorem congr {Y : ℝ → B.Cut} (hX : B.Cheap X) (h : X =ᶠ[Rot.up] Y) :
    B.Cheap Y := by
  intro ε hε
  filter_upwards [hX ε hε, h] with n hn hxy
  rwa [← hxy]

/-- Transport under a cut map with Lipschitz and price bounds. -/
theorem map {A' : AC} {B' : A'.Bundle} (hX : B.Cheap X) (f : B.Cut → B'.Cut)
    {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ x y, dist (f x) (f y) ≤ C * dist x y)
    (hp : ∀ x, B.Good x → B'.Good (f x) ∧ C * B.price x ≤ B'.price (f x)) :
    B'.Cheap (fun n => f (X n)) := by
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, C * δ < ε := by
    rcases hC.eq_or_lt with h|h
    · exact ⟨1, zero_lt_one, by rwa [← h, zero_mul]⟩
    · obtain ⟨δ, hδ, hδε⟩ := exists_between (div_pos hε h)
      exact ⟨δ, hδ, (lt_div_iff₀' h).mp hδε⟩
  filter_upwards [hX δ hδ] with n hn
  obtain ⟨x, hx, hdx, hpx⟩ := hn
  obtain ⟨hf, hpf⟩ := hp x hx
  refine ⟨f x, hf, (hd _ _).trans_lt
    ((mul_le_mul_of_nonneg_left hdx.le hC).trans_lt hδε), ?_⟩
  rw [← neg_lt_neg_iff, neg_neg]
  refine (neg_le_neg hpf).trans_lt ?_
  rw [← mul_neg]
  exact (mul_le_mul_of_nonneg_left (neg_lt.mp hpx).le hC).trans_lt hδε

end Cheap

end AC.Bundle
end OAI.NumberTheory.BSD
