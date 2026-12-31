module

public import OAI.NumberTheory.Langlands.Carta.Spectrum
public import OAI.NumberTheory.Langlands.SatakeLaw
import OAI.NumberTheory.Langlands.Satake.Lattice
import OAI.NumberTheory.Langlands.Newton
import OAI.NumberTheory.Langlands.FlathBasic
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# Satake dictionary
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Carta

open Filter _root_.MeasureTheory Topology _root_.NumberField
open scoped Matrix InnerProductSpace

set_option autoImplicit false


namespace Atlas

open Extensions

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {A : Atlas F n}

variable {v : Place F} {σ τ : Local n v}

lemma Spherical.iso (h : A.Spherical v σ) (e : σ.IsIso τ) : A.Spherical v τ := by
  obtain ⟨x, hx, hf⟩ := h
  obtain ⟨T, hT⟩ := e
  exact ⟨T x, (map_ne_zero_iff T T.injective).mpr hx, fun k hk => by rw [← hT, hf k hk]⟩

lemma Hecke.eq {v : FinPlace F} {σ} {s t}
    (hs : A.Hecke v σ s) (ht : A.Hecke v σ t) : s = t := by
  obtain ⟨x, hx, hf⟩ := hs.spherical
  refine s.eq_of_esymm_eq t (hs.card.trans ht.card.symm) ?_
  intro r _ hr
  rw [hs.card] at hr
  have h := hs.eigen r hr x hf
  rw [ht.eigen r hr x hf] at h
  have := v.q_pos
  exact mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))) (smul_left_injective ℂ hx h.symm)

end Atlas


variable (F : Type) [Field F] [NumberField F] (n : ℕ)
local notation "A" => atlas F n

theorem atlas_charts : (A).Charts :=
  charts F n fun _ {_} W => W.colLattice_rep


lemma spherical_iff (v : Place F) (τ : HilbDual (MGL n v.Comp)) :
    (A).Spherical v τ.rep ↔ τ.Spherical :=
  (exists_congr fun _ => and_comm).trans (Submodule.ne_bot_iff (τ.rep.fixed (MGL.maxK n v.Comp))).symm

variable [HasFlath] [Satake.Law] (P : UCusp F n) {π : Global F n}
  (e : π.IsIso P.rep)
include e

lemma hecke (v : FinPlace F) (σ) (hc : (A).Component π v σ)
    (hs : (A).Spherical v σ) :
    (P.loc v).Spherical ∧ (A).Hecke v σ (P.satake v) := by
  have i := (component F n P e _ _).mp hc
  have p := (spherical_iff F n _ (P.loc v)).mp (hs.iso i)
  refine ⟨p, hs, p.laws.card, ?_⟩
  obtain ⟨T, hT⟩ := i
  intro r hr x hf
  apply T.injective
  rw [← v.resCard_comp, map_sum, map_smul]
  simp_rw [hT _ _]
  exact p.laws.hasSatake.hecke _ hr fun k hk => by rw [← hT, hf k hk]

theorem satake (v : FinPlace F) (r) :
    (A).SatakeMatch π v r ↔ (P.loc v).Spherical ∧ r = P.satake v := by
  constructor
  · rintro ⟨σ, hc, h⟩
    have s := hecke F n P e _ _ hc h.spherical
    exact ⟨s.1, h.eq s.2⟩
  · rintro ⟨s, rfl⟩
    have hc := (component F n P e v _).mpr (.refl _)
    exact ⟨_, hc, (hecke F n P e _ _ hc ((spherical_iff F n _ _).mpr s)).2⟩


theorem regular
    (unit : ∀ (v : FinPlace F), (P.loc v).Spherical → ∀ z ∈ P.satake v, ‖z‖ = 1)
    (arch : ∀ v, ∃ s, (A).ArchMatch π v s) :
    (A).Regular π where
  components v := ⟨_, component F n P e v⟩
  cofinite := by
    filter_upwards [Place.eventually_iff_finite.mp P.base.eventually_loc_spherical] with v hv
    exact ⟨_, (satake F n P e v _).mpr ⟨hv, rfl⟩⟩
  eigen v σ hc hs := by
    obtain ⟨p, h⟩ := hecke F n P e _ _ hc hs
    refine ⟨_, unit v p, fun s => ⟨fun g => g.eq h, ?_⟩, fun s => ?_⟩
    · rintro rfl; exact h
    · rw [satake F n P e, and_iff_right p]
  infinity := arch

end OAI.NumberTheory.Langlands.Carta
