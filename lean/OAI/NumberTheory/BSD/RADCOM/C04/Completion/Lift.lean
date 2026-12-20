module

public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Along

/-!
# Slot radial and restriction arrows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Completion
open Sheet Coh Filter Topology

variable {W : Coh} [W.Here]

namespace Seed
variable {s : Seed W} {B A D : Box} {u v v' w x : ℝ} {p q r : Nat.Primes}
open Arr (comp_assoc comp_id id_comp)

variable [W.FormComplete]

omit [W.FormComplete] in
/-- Morphism input at stage n. -/
structure Layer (s : Seed W) (B : Box) (u : ℝ) (A : Box) (v : ℝ)
    (lead back : ℕ → W.C.Arr) (n : ℕ) : Prop where
  on : lead n :ₒ s.U B (σ u n) ⟶ s.U A (σ v n)
  rad (p : Nat.Primes) :
    s.rad A p (σ v n) (τ v n) ⊚ lead n = back n ⊚ s.rad B p (σ u n) (τ u n)
  step :
    s.rad A s.a (σ v n) (σ v (n+1)) ⊚ lead n =
      lead (n+1) ⊚ s.rad B s.a (σ u n) (σ u (n+1))

theorem exists_along {L M : ℕ → W.C.Arr}
    (h : ∀ᶠ n in atTop, s.Layer B u A v L M n) :
    ∃ f, s.Along B u A v L f := by
  let a n := L n ⊚ (s.pad B u n).l
  let b n := L n ⊚ (s.pad B u n).r
  let k n := (s.pad A v n).lift (a n) (b n)
  have kl : ∀ᶠ n in atTop, (s.pad A v n).Lifts (s.pad B u n).V (a n) (b n) (k n) := by
    filter_upwards [h] with n f
    apply (s.pad A v n).lifts (f.on.comp (s.pad B u n).l_on) (f.on.comp (s.pad B u n).r_on)
    rw [← comp_assoc, f.rad, comp_assoc,(s.pad B u n).comm,
      ← comp_assoc,← f.rad,comp_assoc]
  have compat : ∀ᶠ n in atTop, k (n+1) ⊚ s.rise B u n = s.rise A v n ⊚ k n := by
    have t : Tendsto (· + 1 : ℕ → ℕ) atTop atTop :=
      tendsto_atTop_mono (fun _ ↦ Nat.le_succ _) tendsto_id
    filter_upwards [h,kl,t.eventually kl,s.ready B u,s.ready A v] with n f ln ls lu lv
    have ru := rise_spec lu
    have rv := rise_spec lv
    apply (lv.mono (σ_succ ..)).pad_reg.left.mono.cancel (by wt) (by wt)
    conv_lhs =>
      rw [← comp_assoc,ls.left]
      unfold a
      rw [comp_assoc,ru.left]
    rw [← comp_assoc _ (s.rise A v n),rv.left,comp_assoc _ _ (k n),ln.left]
    unfold a
    rw [← comp_assoc,← f.step,comp_assoc]
  obtain ⟨f,on,e⟩ := (s.cone B u).induce (s.cone A v) k
    ((kl.mono fun _ l ↦ l.on).and compat)
  refine ⟨f,on,?_⟩
  filter_upwards [h,kl,e] with n l m en
  exact ⟨l.on,k n,m.on,m.left,m.right,en⟩

theorem radial_exists (s : Seed W) (B) (p) (u v) :
    ∃ f, s.Along B u B v (fun n ↦ s.rad B p (σ u n) (σ v n)) f := by
  apply exists_along (M := fun n ↦ s.rad B p (τ u n) (τ v n))
  filter_upwards [(tendsto_σ u).eventually (s.good B),(tendsto_σ v).eventually (s.good B)] with n gu gv
  refine ⟨s.rad_on ..,
    fun q ↦ rad_comm gu gv (gu.mono (le_τ ..)) (gv.mono (le_τ ..)) _ _ ?_,
    rad_comm gu gv (gu.mono (σ_succ ..)) (gv.mono (σ_succ ..)) _ _ ?_⟩
  · unfold τ; ring
  · unfold σ; ring

theorem restriction_exists (s : Seed W) (B A) (u) :
    ∃ f, s.Along B u A u (fun n ↦ s.res B A (σ u n)) f := by
  apply exists_along (M := fun n ↦ s.res B A (τ u n))
  have t : Tendsto (· + 1 : ℕ → ℕ) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ Nat.le_succ _) tendsto_id
  have g := (tendsto_σ u).eventually (s.step B A)
  filter_upwards [g,(tendsto_τ u).eventually (s.step B A),t.eventually g] with n g₁ g₂ g₃
  exact ⟨s.res_on ..,fun _ ↦ (res_rad g₁ g₂ _).symm,(res_rad g₁ g₃ _).symm⟩

end Seed
end OAI.NumberTheory.BSD.RADCOM.Completion
