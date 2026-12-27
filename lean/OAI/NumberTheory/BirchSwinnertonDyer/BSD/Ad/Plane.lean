module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Fourier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Template
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Output


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row _root_.Filter Filter Topology
open scoped Classical


open CAT Cross

variable {A B : Slot} [Live A] [Live B] {l u : ℝ}

namespace Ambient

variable (a : Ambient) [∀ i, AddCommGroup (A i)]

theorem plane_of_le (h : l ≤ u) : a.plane A l u = a.ghz A l u := by
  simp [plane, h]

@[simp] theorem plane_self (A : Slot) [Live A] [∀ i, AddCommGroup (A i)] (t : ℝ) :
    a.plane A t t = a.q A t :=
  a.plane_of_le le_rfl

private theorem perm_act [∀ i, AddCommGroup (B i)]
    (F : Spectrum A) (G : Spectrum B)
    (σ : Reindex A B) (h : ∀ i x y, σ i (x+y) = σ i x + σ i y) (l u : ℝ) :
    σ ◂ₛ ((a.ghz A l u).act F.gate) =
      (a.ghz B l u).act G.gate := by
  obtain ⟨τ,hτ⟩ := F.reindex G σ h
  have h : F.gate.trans (Gate.perm (e:=a.env) σ) = (Gate.perm τ).trans G.gate :=
    Gate.ext (congrArg BasisChange.mat hτ)
  rw [Core.perm, ← Core.act_trans, h, Core.act_trans]
  congr 1
  exact a.perm_ghz τ l u

theorem plane_of_ge (F : Spectrum A) (h : u ≤ l) :
    a.plane A l u = (a.ghz A u l).act F.gate := by
  rcases h.eq_or_lt with rfl|h
  · rw [plane_self, ghz_self, a.unitary_q F.gate F.unitary]
  rw [plane, _root_.ite_eq_right (not_le.mpr h)]
  simpa only [Core.perm_refl] using a.perm_act default F (.refl _) (fun _ _ _ => rfl) u l

theorem perm_plane [∀ i, AddCommGroup (B i)]
    (σ : Reindex A B) (h : ∀ i x y, σ i (x+y) = σ i x + σ i y) (l u : ℝ) :
    σ ◂ₛ (a.plane A l u) = a.plane B l u := by
  unfold plane
  split
  · exact a.perm_ghz ..
  · exact a.perm_act _ _ _ h ..

@[simp] theorem neg_plane (l u : ℝ) :
    neg A ◂ₛ (a.plane A l u) = a.plane A l u :=
  a.perm_plane _ (fun _ _ _ => neg_add ..) _ _

variable (A)

theorem dist_plane_sq (l u r s : ℝ) :
    dist (a.plane A l u) (a.plane A r s) ^ 2 =
      a.rate A / 2 * ((l-r)^2 + (u-s)^2) := by exact impl_dist_plane_sq A a l u r s

theorem mix_plane (l u r s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    mix t (a.plane A l u) (a.plane A r s) =
      a.plane A ((1-t)*l+t*r) ((1-t)*u+t*s) := by
  have t0 := ht.1
  have t1 := sub_nonneg.mpr ht.2
  refine (IsMix.eq_mix ⟨?_,?_⟩ ht).symm <;>
    apply le_of_sq_le_sq _ (mul_nonneg (by assumption) dist_nonneg)
  all_goals
    rw [mul_pow, dist_plane_sq, dist_plane_sq]
    exact le_of_eq (by ring)

/-- Shear midpoint. -/
theorem mid_reflY (h : l ≤ u) :
    mid (a.q A l ⊗ₛ a.q A u) (reflY A ◂ₛ (a.q A l ⊗ₛ a.q A u)) =
      a.ghz A l ((l+u)/2) ⊗ₛ a.plane A u ((l+u)/2) := by exact impl_mid_reflY A a h

theorem mid_XP (h : l ≤ u) :
    mid (a.q A l ⊗ₛ a.q A u) (XP A ◂ₛ (a.q A l ⊗ₛ a.q A u)) =
      a.ghz A l ((l+u)/2) ⊗ₛ a.plane A u ((l+u)/2) := by
  simpa [reflY_eq, Core.perm_trans, Core.perm_mul] using a.mid_reflY A h

end Ambient

namespace Core.Taps

variable {a : Ambient} [∀ i, AddCommGroup (B i)]
variable {x : Core a.env A} {t : ℝ}

/-- A tap suffices to control translations of a Fourier interval
meeting that tap. -/
theorem translation (h : x.Taps t t) (hb : a.Rated B)
    (hu : u ≤ t) (hl : t ≤ l)
    (f : ∀ i, A i → B i)
    (σ : Reindex (A * B) (A * B))
    (hσ : ∀ i p, σ i p = (p.1,p.2 + f i p.1)) :
    σ ◂ₛ (x ⊗ₛ a.plane B l u) = x ⊗ₛ a.plane B l u := by
  let F : Spectrum B := default
  obtain ⟨d,ud,hk,hd⟩ := F.control f σ hσ
  let k := (Gate.refl (e:=a.env) A).kron F.gate
  let D : Gate a.env _ _ := ⟨d,.unitary ud⟩
  have he : k.trans (.perm σ) = D.trans k := Gate.ext (congrArg BasisChange.mat hk)
  have tap := h.ten ((Core.Taps.ghz hb (hu.trans hl)).atTemp hu hl)
  have inv := tap.diagonal D ud (by
    change ∀ i p q, p ≠ q → d.mat i p q = 0
    rw [hd]
    intro i p q hp
    exact Matrix.diagonal_apply_ne _ hp)
  have e : x ⊗ₛ a.plane B l u = (x ⊗ₛ a.ghz B u l).act k := by
    rw [a.plane_of_ge F (hu.trans hl)]
    simp [k, act_kron]
  rw [e, Core.perm, ← act_trans, he, act_trans, inv]

theorem translationL (h : x.Taps t t) (hb : a.Rated B)
    (hu : u ≤ t) (hl : t ≤ l)
    (f : ∀ i, A i → B i)
    (σ : Reindex (B * A) (B * A))
    (hσ : ∀ i p, σ i p = (p.1 + f i p.2,p.2)) :
    σ ◂ₛ (a.plane B l u ⊗ₛ x) = a.plane B l u ⊗ₛ x := by
  apply (isometry_perm (.swap B A)).injective
  rw [ten_swap, ← ten_swap x, ← perm_trans, ← perm_trans]
  refine h.translation hb hu hl f _ (fun i p => ?_)
  change (σ i (p.2,p.1)).swap = _
  rw [hσ]
  rfl

theorem minusL (h : x.Taps t t) (hb : a.Rated B)
    (hu : u ≤ t) (hl : t ≤ l)
    (f : ∀ i, A i → B i)
    (σ : Reindex (B * A) (B * A))
    (hσ : ∀ i p, σ i p = (f i p.2 - p.1,p.2)) :
    σ ◂ₛ (a.plane B l u ⊗ₛ x) = a.plane B l u ⊗ₛ x := by
  have he := h.translationL hb hu hl f (((neg B).mul (.refl A)).trans σ)
    (fun i p => by
      change σ i (-p.1,p.2) = _
      rw [hσ]
      simp [add_comm])
  simpa [perm_trans, perm_mul] using he

end Core.Taps
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
