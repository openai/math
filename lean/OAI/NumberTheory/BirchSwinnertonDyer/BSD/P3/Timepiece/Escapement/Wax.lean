module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Snow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Ratchet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Pigment
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationAbsolute

/-!
# Thickening laws

Wrap thickness in tightening profiles on inertia. Check the incidence
inequalities etc. required to pass from ice to tick.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open Cyc Hub Filter BSDSpec.Timepiece.Comb
open scoped Classical

variable {p : Nat.Primes}

@[expose] public section

abbrev Glaze (p : Nat.Primes) := Fur (enamel p)

namespace Glaze

def wool (m : Glaze p) : Wool p := m.toLocallyConstant

@[simp] lemma wool_apply (m : Glaze p) (σ : J p) : m.wool σ = m σ := rfl

def vol (m : Glaze p) := ww m.wool

def pack (m : Glaze p) := snow m.wool

lemma tight (m : Glaze p) : Tight m.pack m.vol :=
  snow_tight _ m.nonneg

variable {m m' : Glaze p}

lemma spec (m : Glaze p) : ∀ᶠ n in atTop, Wrap m.wool n (m.pack n) :=
  snow_spec m.wool

lemma mono (h : ∀ σ, m σ ≤ m' σ) :
    ∀ᶠ n in atTop, m.pack n ≤ m'.pack n := by
  filter_upwards [m.spec, m'.spec] with n h₁ h₂ x
  beta_reduce
  by_cases hx : onK n x
  · obtain ⟨σ, y, hy, rfl⟩ := onK_split hx
    rw [h₁.at_mul _ _ hy, h₂.at_mul _ _ hy]
    exact mul_le_mul_of_nonneg_left (h σ) (phiP_pos p n).le
  · rw [h₁.off _ hx, h₂.off _ hx]

lemma reverse (h : ∀ σ, m' σ = m σ⁻¹) :
    ∀ᶠ n in atTop, ∀ x, m'.pack n x⁻¹ = m.pack n x := by
  filter_upwards [m.spec, m'.spec] with n h₁ h₂ x
  by_cases hx : onK n x
  · obtain ⟨σ, y, hy, rfl⟩ := onK_split hx
    have hyi := (inferInstance : (inert.upper p n).Normal).conj_mem _
      ((inert.upper p n).inv_mem hy) (lap σ)
    rw [h₁.at_mul _ _ hy, show (lap σ * y)⁻¹ = lap σ⁻¹ * (lap σ * y⁻¹ * (lap σ)⁻¹) by
      rw [map_inv]; group, h₂.at_mul _ _ hyi]
    rw [wool_apply, wool_apply, h, inv_inv]
  · rw [h₁.off _ hx, h₂.off _ (mt (mute p n).inv_mem_iff.mp hx)]

lemma covers {m₁ m₂ : Glaze p} (h : m.Covers m₁ m₂) :
    ∀ᶠ n in atTop, ∀ x y, 0 < m₁.pack n x → 0 < m₂.pack n y →
      m₁.pack n x + m₂.pack n y ≤ m.pack n (x * y) := by
  filter_upwards [m.spec, m₁.spec, m₂.spec] with n h₀ h₁ h₂ x y hx hy
  obtain ⟨σ, a, ha, rfl⟩ := onK_split (by_contra fun e => hx.ne' (h₁.off x e))
  obtain ⟨τ, b, hb, rfl⟩ := onK_split (by_contra fun e => hy.ne' (h₂.off y e))
  have eq : lap σ * a * (lap τ * b) = lap (σ * τ) * ((lap τ)⁻¹ * a * lap τ * b) := by
    rw [map_mul]; group
  have mem := (inert.upper p n).mul_mem
    ((inferInstance : (inert.upper p n).Normal).conj_mem' a ha (lap τ)) hb
  rw [h₁.at_mul _ _ ha] at hx ⊢
  rw [h₂.at_mul _ _ hb] at hy ⊢
  rw [eq, h₀.at_mul _ _ mem, ← mul_add]
  have hn := phiP_pos p n
  exact mul_le_mul_of_nonneg_left
    (h σ τ (pos_of_mul_pos_right hx hn.le) (pos_of_mul_pos_right hy hn.le)) hn.le

private lemma in_pair {g g' : WeilGroup p} (h : g⁻¹ * g' ∈ J p)
    {n : ℕ} {x y : inert p} (hx : onK n x) (e : y.val = g⁻¹ * x.val * g') :
    ∃ σ τ : J p, τ.val = g⁻¹ * σ.val * g' ∧ ∃ a ∈ inert.upper p n,
      ∃ b ∈ inert.upper p n, x = lap σ * a ∧ y = lap τ * b := by
  obtain ⟨σ, a, ha, rfl⟩ := onK_split hx
  have t : g⁻¹ * σ.val * g' ∈ J p := by
    rw [show g⁻¹ * σ.val * g' = (g⁻¹ * σ.val * g) * (g⁻¹ * g') by group]
    exact (J p).mul_mem ((inferInstance : (J p).Normal).conj_mem' _ σ.2 g) h
  let b : inert p := ⟨g'⁻¹ * a.val * g',
    (inferInstance : (inert p).Normal).conj_mem' _ a.2 g'⟩
  refine ⟨σ, ⟨_, t⟩, rfl, a, ha, b, ?_, rfl, Subtype.ext ?_⟩
  · change WeilGroup.gal (g'⁻¹ * a.val * g') ∈ localUpper ℚ_[p] n
    rw [map_mul, map_mul, map_inv]
    exact (inferInstance : (localUpper ℚ_[p] n).Normal).conj_mem' _ ha _
  · rw [e]
    change g⁻¹ * (σ.val * a.val) * g' = g⁻¹ * σ.val * g' * (g'⁻¹ * a.val * g')
    group

lemma relabel {g g' : WeilGroup p} (h : g⁻¹ * g' ∈ J p) (r : ℝ)
    (f : ∀ σ τ : J p, τ.val = g⁻¹ * σ.val * g' → m' τ = r * m σ) :
    ∀ᶠ n in atTop, ∀ x y : inert p, y.val = g⁻¹ * x.val * g' →
      m'.pack n y = r * m.pack n x := by
  filter_upwards [m.spec, m'.spec] with n h₁ h₂ x y e
  by_cases hx : onK n x
  · obtain ⟨σ, τ, eq, a, ha, b, hb, rfl, rfl⟩ := in_pair h hx e
    rw [h₁.at_mul _ _ ha, h₂.at_mul _ _ hb, wool_apply, wool_apply, f σ τ eq]
    ring
  · have hy : ¬onK n y := by
      intro hy
      have h' : g⁻¹⁻¹ * g'⁻¹ ∈ J p := by
        rw [show g⁻¹⁻¹ * g'⁻¹ = g * (g⁻¹ * g')⁻¹ * g⁻¹ by group]
        exact (inferInstance : (J p).Normal).conj_mem _ ((J p).inv_mem h) _
      obtain ⟨_, _, _, _, _, _, hb, _, rfl⟩ := in_pair h' hy (y := x) (by rw [e]; group)
      exact hx (onK_mul _ hb)
    rw [h₁.off _ hx, h₂.off _ hy, mul_zero]

section

variable {I : Type} [Fintype I] {b : I → Glaze p}

lemma sum_pack (eq : ∀ σ, (∑ i, b i σ) = m σ) :
    (∑ i, (b i).pack) =ᶠ[atTop] m.pack := by
  filter_upwards [m.spec, eventually_all.mpr fun i => (b i).spec] with n hm hb
  ext x
  let e : Prof p →+ ℝ := ⟨⟨fun f => f x, rfl⟩, fun _ _ => rfl⟩
  rw [Finset.sum_apply]
  refine (map_sum e _ _).trans ?_
  change (∑ i, (b i).pack n x) = _
  by_cases hx : onK n x
  · obtain ⟨σ, y, hy, rfl⟩ := onK_split hx
    simp_rw [fun i => (hb i).at_mul σ y hy]
    rw [← Finset.mul_sum, hm.at_mul σ y hy]
    congr 1
    exact eq σ
  · simp_rw [fun i => (hb i).off x hx]
    rw [Finset.sum_const_zero, hm.off x hx]

lemma flurry (h : m.Branches b) :
    ∃ M E, Flurry (fun i => (b i).pack) (fun i => (b i).vol) M E := by
  refine (Flurry.of_disjoint (fun i => (b i).tight) (fun i j ne => ?_)).exists
  apply Eventually.frequently
  filter_upwards [(b i).spec, (b j).spec] with n hi hj x
  by_cases hx : onK n x
  · obtain ⟨σ, y, hy, rfl⟩ := onK_split hx
    rw [hi.at_mul _ _ hy, hj.at_mul _ _ hy, wool_apply, wool_apply]
    simp only [mul_eq_zero, (phiP_pos p n).ne', false_or]
    by_contra! h'
    exact ne ((h σ).2 i j (((b i).nonneg σ).lt_of_ne (Ne.symm h'.1))
      (((b j).nonneg σ).lt_of_ne (Ne.symm h'.2)))
  · exact .inl (hi.off _ hx)

end

lemma pigment {H K : Level p} {ψ : J p → ZMod p} {B : ℕ}
    (w : (enamel p).Wild H K ψ B) {r : ℝ} (hr : 0 < r) {b : ZMod p → Glaze p}
    (h : m.Spot H (r * H.toSubgroup.index))
    (hb : ∀ i τ, b i τ = if ψ τ = i then m τ else 0) :
    m.vol = r ∧ (∀ i, (b i).vol = r / p) ∧ (∑ i, (b i).pack) =ᶠ[atTop] m.pack ∧
      Flurry (fun i => (b i).pack) (fun i => (b i).vol) (B + 1)
        (fun _ _ => (B + 1) * (r/p) * (r/p)) := by
  obtain ⟨mv, bv, price⟩ := pigment_prices H K ψ B w r hr m.wool (fun i => (b i).wool) h hb
  exact ⟨mv, bv, sum_pack (fun τ => by simp [hb]),
    fun i => (b i).tight, by simp, price _ _⟩

end Glaze
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
