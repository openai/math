module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Basic

/-!
Cusp charts for the two small Hecke indices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green

open Function Filter Topology Asymptotics
open Lift _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular UpperHalfPlane
open scoped ComplexConjugate Real MatrixGroups
local notation "ii" => Complex.I

open Hecke Hecke.Delta

variable {m : ℕ}

/-- Factor on imaginary part for triangular representatives. -/
def speed : Idx m → ℝ
  | none => m
  | some _ => (m:ℝ)⁻¹

lemma speed_pos [NeZero m] (i : Idx m) : 0 < speed i := by
  have hm := NeZero.pos m
  cases i <;> simp only [speed] <;> positivity

lemma card_idx [NeZero m] : Fintype.card (Idx m) = m + 1 := by
  rw [Fintype.card_option, ZMod.card]

/-- A Hecke fan in coordinates at a cusp γ. Carries a fixed matching to
the standard fan at the points γz. -/
structure Fan (m : ℕ) [NeZero m] (γ : SL(2,ℤ)) where
  send : Idx m → ℍ → ℍ
  matchTo : Equiv.Perm (Idx m)
  meet (i z) : Lands (γ • send i z) (nbr (matchTo i) (γ • z))
  im (i z) : (send i z).im = speed i * z.im

private lemma solve32 : ∀ c : ZMod 32, ∃ x : ZMod 32, c^2*x = 4*c := by decide

private lemma cop_key (h : Key m) : Nat.Coprime 32 m := by
  rcases h with rfl|rfl <;> decide

private lemma offset (A B D k : ZMod 32) (h : A-D = 4*k) (hd : IsUnit D) (c d : ZMod 32) :
    ∃ n : ℤ, (A-D)*c*d = c^2*(B+n*D) := by
  obtain ⟨r,hr⟩ := solve32 c
  obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp hd
  obtain ⟨n,hn⟩ := ZMod.intCast_surjective ((r*k*d-B)*s)
  refine ⟨n, ?_⟩
  rw [hn,h]
  linear_combination -c^2 * (r*k*d-B) * hs - k*d * hr

private lemma offset_borel (γ : SL(2,ℤ)) (R : Delta m)
    (h₀ : R.1 1 0 = 0)
    (hk : ∃ k : ZMod 32, R.1 0 0 - R.1 1 1 = 4*k)
    (hd : IsUnit (R.1 1 1 : ZMod 32)) :
    ∃ n : ℤ, Borel 32 ((γ * ModularGroup.T ^ n) • right R γ⁻¹) := by
  obtain ⟨k,hk⟩ := hk
  obtain ⟨n,hn⟩ := offset _ (R.1 0 1) _ _ hk hd (γ 1 0) (γ 1 1)
  refine ⟨n, ?_⟩
  simp [Borel, val_smul, val_right, Matrix.adjugate_fin_two, ModularGroup.coe_T_zpow,
    Matrix.mul_apply, Fin.sum_univ_two, h₀]
  linear_combination hn

private lemma offsets (h : Key m) (γ : SL(2,ℤ)) (i : Idx m) :
    ∃ n : ℤ, Borel 32 ((γ * ModularGroup.T ^ n) • right (rep i) γ⁻¹) := by
  apply offset_borel
  · cases i <;> simp [rep]
  · obtain ⟨k,hk⟩ : ∃ k : ZMod 32, m - 1 = 4*k := by
      rcases h with rfl|rfl
      · exact ⟨1,by decide⟩
      · exact ⟨3,by decide⟩
    cases i with
    | none => exact ⟨k, by simpa [rep]⟩
    | some j =>
      refine ⟨-k, ?_⟩
      simpa [rep] using congrArg Neg.neg hk
  · cases i
    · simp [rep]
    · simpa [rep] using (ZMod.isUnit_iff_coprime m 32).mpr (cop_key h).symm

open Auto

variable [NeZero m]

lemma im_nbr (i : Idx m) (z : ℍ) : (nbr i z).im = speed i * z.im := by
  cases i
  · simp [← coe_im, nbr_none, speed]
  · rw [← coe_im, nbr_some, speed]
    generalize ZMod.val _ = n
    have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp [div_eq_inv_mul]
    field_simp
    exact .inl trivial

private lemma pair_nbr (i j : Idx m) (γ δ : SL(2,ℤ))
    (he : right (rep i) γ = δ • rep j) (z : ℍ) :
    nbr i (γ • z) = δ • nbr j z := by
  have h := congrArg (fun A => (rat A).real • z) he
  rw [rat_smul, rat_right, map_mul, map_mul, GQ.real_int, GQ.real_int,
    mul_smul, mul_smul] at h
  exact h

lemma lands_nbr (h : Key m) {z w} (hz : Lands z w) :
    ∃ σ : Equiv.Perm (Idx m), ∀ i, Lands (nbr i w) (nbr (σ i) z) := by
  obtain ⟨γ,hγ,rfl⟩ := hz
  let : Fact m.Prime := ⟨h.prime⟩
  obtain ⟨σ,hs⟩ := perm (ℓ := m) γ
  refine ⟨σ, fun i => ?_⟩
  obtain ⟨δ,he⟩ := hs i
  have hδ : δ ∈ grp :=
    ((borel_rep _ _).smul_iff (cop_key h)).mp (he ▸ (borel_rep _ i).right hγ)
  exact Lands.symm ⟨δ,hδ,(pair_nbr _ _ _ _ he z).symm⟩

lemma exists_fan (h : Key m) (γ : SL(2,ℤ)) : Nonempty (Fan m γ) := by
  let : Fact m.Prime := ⟨h.prime⟩
  obtain ⟨σ,hs⟩ := perm (ℓ := m) γ⁻¹
  choose n hn using offsets h γ
  let δ (i) := ModularGroup.T ^ n i
  refine ⟨⟨fun i z => δ i • nbr i z, σ, ?_, ?_⟩⟩
  · intro i z
    obtain ⟨ε,he⟩ := hs i
    have hε := hn i
    rw [he, ← mul_smul] at hε
    apply Lands.symm
    refine ⟨γ * δ i * ε,
      ((borel_rep _ _).smul_iff (cop_key h)).mp hε, ?_⟩
    rw [mul_smul, ← pair_nbr _ _ _ _ he, inv_smul_smul, mul_smul]
  · intro i z
    rw [ModularGroup.im_T_zpow_smul, im_nbr]

lemma tendsto_speed {f : ℍ → ℍ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ z, (f z).im = c*z.im) : Tendsto f atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  simp only [comp_def, hf]
  exact tendsto_comap.const_mul_atTop hc

lemma Fan.tendsto {γ} (F : Fan m γ) (i) : Tendsto (F.send i) atImInfty atImInfty :=
  tendsto_speed (speed_pos i) (F.im i)

lemma tendsto_nbr (i : Idx m) : Tendsto (nbr i) atImInfty atImInfty :=
  tendsto_speed (speed_pos i) (im_nbr i)

lemma nbr_analytic (i : Idx m) {f : ℍ → ℂ} (z : ℍ)
    (hf : AnalyticAt ℂ (f ∘ ofComplex) (nbr i z)) :
    AnalyticAt ℂ ((f ∘ nbr i) ∘ ofComplex) z := by
  have hg : ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ ∀ v : ℍ, g v = nbr i v := by
    cases i with
    | none =>
      exact ⟨fun x => m*x, by fun_prop, fun _ => (nbr_none _).symm⟩
    | some j =>
      exact ⟨fun x => (x+j.val)/m, by fun_prop, fun _ => (nbr_some _ _).symm⟩
  obtain ⟨g,hg,he⟩ := hg
  rw [← he] at hf
  refine (hf.comp hg).congr ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
    (show (0:ℝ) < (z:ℂ).im from z.2)] with w hw
  lift w to ℍ using hw
  simp [he]

lemma sum_echo (h : Key m) (z : ℍ) :
    ∑ i : Idx m, (Periodic.qParam 1 (nbr i z))⁻¹ = echo m z := by
  let c := 2 * (π:ℂ) * ii / m
  let ω := (Complex.exp c)⁻¹
  have hp : IsPrimitiveRoot ω m := (Complex.isPrimitiveRoot_exp m (NeZero.ne m)).inv
  have gs : (∑ j : ZMod m, ω ^ j.val) = 0 := by
    rw [show (∑ j : ZMod m, ω ^ j.val) = ∑ j ∈ Finset.range m, ω ^ j by
      refine Finset.sum_bij (fun j _ => j.val) (fun j _ => Finset.mem_range.mpr j.val_lt)
        (fun _ _ _ _ h => ZMod.val_injective m h)
        (fun j hj => ⟨j, Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
        (fun _ _ => rfl),
      geom_sum_eq (hp.ne_one h.prime.one_lt), hp.pow_eq_one, sub_self, zero_div]
  have he (j : ZMod m) :
      (Periodic.qParam 1 (nbr (some j) z))⁻¹ = (Complex.exp (c * z))⁻¹ * ω ^ j.val := by
    rw [Periodic.qParam, nbr_some, Complex.ofReal_one, div_one]
    dsimp only [ω, c]
    rw [inv_pow, ← Complex.exp_nat_mul, ← mul_inv, ← Complex.exp_add]
    congr 2
    ring
  rw [Fintype.sum_option, nbr_none]
  simp_rw [he]
  rw [← Finset.mul_sum, gs, mul_zero, add_zero, echo,
    Periodic.qParam, Periodic.qParam, ← Complex.exp_nat_mul]
  congr 2
  ring

lemma trace_lands (h : Key m) {A : Type*} [AddCommMonoid A] {z w : ℍ}
    (hz : Lands z w) (f : ℍ → ℍ → A)
    (hf : ∀ s t, Lands s t → f z s = f w t) :
    ∑ i : Idx m, f z (nbr i z) = ∑ i : Idx m, f w (nbr i w) := by
  obtain ⟨σ,hs⟩ := lands_nbr h hz.symm
  exact Fintype.sum_equiv σ _ _ fun i => hf _ _ (hs i)

lemma Fan.trace {γ} (F : Fan m γ) {A : Type*} [AddCommMonoid A] (z : ℍ)
    (f : ℍ → A) (hf : ∀ s t, Lands s t → f s = f t) :
    ∑ i : Idx m, f (nbr i (γ • z)) = ∑ i, f (γ • F.send i z) :=
  (Fintype.sum_equiv F.matchTo _ _ fun i => hf _ _ (F.meet i z)).symm

def basicFan : Fan m 1 where
  send := nbr
  matchTo := Equiv.refl _
  meet := by intros; simpa using Lands.refl _
  im := im_nbr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green
