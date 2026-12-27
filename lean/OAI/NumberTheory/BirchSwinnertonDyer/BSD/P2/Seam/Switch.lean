module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Pad

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-!
# Cheap segment switches

Use positive panel representatives of the packets of `p` and `-p`. By changing
panel one gets a second switch disjoint from the first. This gives an allowance;
via `padBound` it can be made arbitrarily small at one end. Alternatively the
central switch yields an allowance bounded at both ends by a fixed-level decay
norm. These switches can be taken pointwise on controlled families.
-/

open Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound P1.Room
namespace Seam

def swIndex (b : Bool) : Fin 3 := if b then 2 else 1

variable (p : Seam) (T : ℝ) (v : Bool)

def switchPanel : SwitchPair Seam where
  plus b := p.panel T (swIndex b) v
  minus b := (-p).panel T (swIndex b) v

lemma switchPanel_plus (b) :
    (p.switchPanel T v).plus b = p.panel T (swIndex b) v := rfl

lemma switchPanel_minus (b) :
    (p.switchPanel T v).minus b = (-p).panel T (swIndex b) v := rfl

lemma switchPanel_part (b) :
    (p.switchPanel T v).part b =
      p.panel T (swIndex b) v + (-p).panel T (swIndex b) v := rfl

lemma switchPanel_total_atLevel {F : Level} (hp : p.AtLevel F) :
    (p.switchPanel T v).total.AtLevel F :=
  ((panel_atLevel hp T _ v).add (panel_atLevel (p := -p) hp.neg T _ v)).add
    ((panel_atLevel hp T _ v).add (panel_atLevel (p := -p) hp.neg T _ v))

private lemma ne_support {a b : Seam} {z : TimeAxis} (h : (a+b) z ≠ 0) :
    a z ≠ 0 ∨ b z ≠ 0 := by
  by_contra! h'
  exact h (by simp [h'.1, h'.2])

variable {p T v} {z : TimeAxis}

lemma switchPanel_part_support {b : Bool} (h : (p.switchPanel T v).part b z ≠ 0) :
    z.t ∈ bank T (swIndex b) v := by
  rw [switchPanel_part] at h
  exact (ne_support h).elim panel_support panel_support

lemma switchPanel_support (h : (p.switchPanel T v).total z ≠ 0) :
    ∃ b, z.t ∈ bank T (swIndex b) v := by
  unfold SwitchPair.total at h
  rcases ne_support h with h | h <;> exact ⟨_, switchPanel_part_support h⟩

lemma switchPanel_far (h : (p.switchPanel T v).total z ≠ 0) : |T|/2 + 1 ≤ |z.t| := by
  obtain ⟨_,hb⟩ := switchPanel_support h
  exact (bank_near hb).2

lemma switchPanel_above (h : (p.switchPanel T false).total z ≠ 0) : T + 1 ≤ z.t := by
  obtain ⟨_,hb⟩ := switchPanel_support h
  exact (bank_near hb).1

lemma switchPanel_below (h : (p.switchPanel T true).total z ≠ 0) : z.t ≤ T - 1 := by
  obtain ⟨_,hb⟩ := switchPanel_support h
  exact (bank_near hb).1

variable (p T v)

lemma switchPanel_fits : (p.switchPanel T v).Fits p where
  plus_nonneg b := panel_nonneg p T (swIndex b) v
  minus_nonneg b := panel_nonneg (-p) T (swIndex b) v
  plus_packet b := panel_nulls p T (swIndex b) v
  minus_packet b := by simpa [switchPanel_minus] using panel_nulls (-p) T (swIndex b) v
  apart_parts z := by
    by_contra! h
    have := bank_sep (by decide) (switchPanel_part_support h.1) (switchPanel_part_support h.2)
    norm_num at this

lemma switchPanel_allowance :
    Allowance p (p.switchPanel T v).total.mu (p.switchPanel T v).total.nu :=
  ⟨_, switchPanel_fits p T v, rfl, mass_rev _⟩

instance : SeamSite Seam where
  rev_mem_nulls _ := rev_mem_nulls.mpr
  apart_rev _ _ := apart_rev
  switch p := ⟨_, p.switchPanel_fits 0 false⟩

private lemma four_bound (f : Profile →ₗ[ℝ] ℝ) {x : ℝ}
    (h : ∀ i, f (p.panel T i v) ≤ x ∧ f ((-p).panel T i v) ≤ x) :
    f (p.switchPanel T v).total ≤ 4 * x := by
  rw [SwitchPair.total, switchPanel_part, switchPanel_part]
  simp only [toProfile_add, map_add]
  rw [show 4*x = x + x + (x + x) by ring]
  exact add_le_add (add_le_add (h _).1 (h _).2) (add_le_add (h _).1 (h _).2)

lemma switchPanel_mass (F : Level) :
    ∃ k : ℕ, ∃ M > 0, ∀ (p : Seam), p.AtLevel F → ∀ T v,
      (p.switchPanel T v).total.mu ≤ M * exp (|T|/4 - T/2) * p.decayNorm (1/4) k ∧
      (p.switchPanel T v).total.nu ≤ M * exp (|T|/4 + T/2) * p.decayNorm (1/4) k := by
  obtain ⟨k,M,hM,b⟩ := panel_mass F
  refine ⟨k,4*M,by positivity, fun p hp T v => ?_⟩
  have hn : (-p).decayNorm (1/4) k ≤ p.decayNorm (1/4) k :=
    (p.smooth.hasDecay (by norm_num)).norm_neg k
  constructor
  · rw [mul_assoc 4, mul_assoc 4]
    exact four_bound p T v Profile.muLinear
      (fun i => ⟨(b p hp T i v).1, (b (-p) hp.neg T i v).1.trans
        (mul_le_mul_of_nonneg_left hn (by positivity))⟩)
  · rw [mul_assoc 4, mul_assoc 4]
    exact four_bound p T v Profile.nuLinear
      (fun i => ⟨(b p hp T i v).2, (b (-p) hp.neg T i v).2.trans
        (mul_le_mul_of_nonneg_left hn (by positivity))⟩)

/-- An allowance bounded at both ends by a weak decay norm. -/
lemma exists_allowance_le (F : Level) :
    ∃ k : ℕ, ∃ M > 0, ∀ (p : Seam), p.AtLevel F →
      ∃ a b, Allowance p a b ∧
        a ≤ M * p.decayNorm (1/4) k ∧ b ≤ M * p.decayNorm (1/4) k := by
  obtain ⟨k,M,hM,b⟩ := switchPanel_mass F
  refine ⟨k,M,hM, fun p hp => ⟨_, _, p.switchPanel_allowance 0 false, ?_⟩⟩
  simpa using b p hp 0 false

lemma switchPanel_mu {d L : ℝ} (hd : 0 < d) (ht : p.padBound d L ≤ T) :
    (p.switchPanel T v).total.mu ≤ d :=
  (four_bound p T v Profile.muLinear
    (fun i => ⟨(p.padBound_mass d L hd ht i v).1, (p.padBound_mass d L hd ht i v).2.1⟩)).trans
    (by linarith)

lemma switchPanel_nu {d L : ℝ} (hd : 0 < d) (ht : p.padBound d L ≤ T) :
    (p.switchPanel (-T) v).total.nu ≤ d :=
  (four_bound p (-T) v Profile.nuLinear (fun i => (p.padBound_mass d L hd ht i v).2.2)).trans
    (by linarith)

lemma switchPanel_of_nulls (hp : p ∈ nulls Seam) :
    p.switchPanel T v = ⟨fun _ => 0, fun _ => 0⟩ := by
  unfold switchPanel
  simp [panel_zero_of_nulls p _ _ _ hp, panel_zero_of_nulls (-p) _ _ _ ((nulls Seam).neg_mem hp)]

/-- Switch pair of first cost at most d, supported below a controlled bound. -/
def allow (d : ℝ) : SwitchPair Seam := p.switchPanel (p.padBound d 0) true

lemma allow_fits (d) : (p.allow d).Fits p := p.switchPanel_fits _ _

lemma allow_allowance (d) : Allowance p (p.allow d).total.mu (p.allow d).total.nu :=
  p.switchPanel_allowance _ _

lemma allow_mu {d : ℝ} (hd : 0 < d) : (p.allow d).total.mu ≤ d :=
  p.switchPanel_mu _ true hd le_rfl

lemma allow_support {d : ℝ} (h : (p.allow d).total z ≠ 0) :
    z.t ≤ p.padBound d 0 - 1 :=
  switchPanel_below h

lemma allow_of_nulls (hp : p ∈ nulls Seam) (d : ℝ) :
    p.allow d = ⟨fun _ => 0, fun _ => 0⟩ :=
  p.switchPanel_of_nulls _ _ hp

end Seam
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
