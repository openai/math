module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Coat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.ThinLocal

/-!
# The twisted and dual tours
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD Common

namespace BSD.P6.Patch

open Nat (Primes)
open Topology Filter Brand
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

variable {p : Primes} {S : Finset Primes} {m n : Finset Tape} {q r : Tape}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open MvPowerSeries

section
variable (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p)

def sail (m : Finset Tape) : RepMat G ι (Board p m) :=
  twistM (coat τ m) (pushM (algebraMap ℤ_[p] _) (blurM ρ))

abbrev aft (m : Finset Tape) : RepMat G ι (Board p m) :=
  twin p (sail ρ τ m)

def cost (m : Finset Tape) (q : Tape) : Board p m :=
  (1 - aft ρ τ m (frob q)⁻¹).det

theorem sail_apply (m g) :
    sail ρ τ m g = coat τ m g • (ρ (blur g)).map (algebraMap ℤ_[p] _) := rfl

theorem aft_apply (m g) :
    aft ρ τ m g = coat τ m g⁻¹ • (arithDual ρ (blur g)).map (algebraMap ℤ_[p] _) := by
  rw [aft, twin_apply, sail_apply, arithDual, starM_apply]
  ext i j : 1
  simp only [Matrix.smul_apply, Matrix.transpose_apply, Matrix.map_apply, smul_eq_mul, map_mul,
    map_inv]
  exact mul_left_comm ..

theorem cost_eq (m q) :
    cost ρ τ m q =
      (1 - coat τ m (frob q) •
        (arithDual ρ (blur (frob q))⁻¹).map (algebraMap ℤ_[p] (Board p m))).det := by
  rw [cost, aft_apply, inv_inv, map_inv]

theorem trimTo_sail (m) :
    pushM (trimTo p m) (sail ρ τ m) = blurM (lead ρ τ) := by
  ext g i j : 2
  simp [pushM_apply, sail_apply, blurM_apply, lead_apply, wind_apply]

theorem trimTo_aft (m) :
    pushM (trimTo p m) (aft ρ τ m) = twin p (blurM (lead ρ τ)) := by
  rw [aft, pushM_twin, trimTo_sail]

theorem trimTo_due (S P m) :
    trimTo p m (due S P τ m) =
      product S P (algebraMap ℤ_[p] (Λ p)) (wind τ) := by
  simp [due_eq, product, wind_apply]

theorem dropTo_sail (h : n ⊆ m) :
    pushM (dropTo p h) (sail ρ τ m) = sail ρ τ n := by
  ext g i j : 2
  simp [pushM_apply,sail_apply]

theorem dropTo_aft (h : n ⊆ m) :
    pushM (dropTo p h) (aft ρ τ m) = aft ρ τ n := by
  ext g i j : 2
  simp [pushM_apply,aft_apply]

@[simp] theorem dropTo_cost (h : n ⊆ m) (q) :
    dropTo p h (cost ρ τ m q) = cost ρ τ n q := by
  rw [cost,cost,RingHom.map_det,map_sub,map_one]
  congr 2
  exact DFunLike.congr_fun (dropTo_aft ρ τ h) _

variable {g : G}

theorem sail_fixed (m) (v : ι → ℤ_[p])
    (hv : (sign τ : ℤ_[p]) • act (ρ qbarConj) v = v) :
    act (sail ρ τ m mirror) (algebraMap ℤ_[p] (Board p m) ∘ v) =
      algebraMap ℤ_[p] (Board p m) ∘ v := by
  rw [sail_apply,coat_mirror,blur_mirror]
  exact fixed_twist τ _ v hv

theorem sail_scalar (m) (hg : blur g = 1) :
    sail ρ τ m g = coat τ m g • 1 := by
  rw [sail_apply,hg,map_one,
    show Matrix.map 1 _ = _ from (algebraMap ℤ_[p] (Board p m)).mapMatrix.map_one]

theorem aft_scalar (m) (hg : blur g = 1) :
    aft ρ τ m g = coat τ m g⁻¹ • 1 := by
  rw [aft_apply,hg,map_one,
    show Matrix.map 1 _ = _ from (algebraMap ℤ_[p] (Board p m)).mapMatrix.map_one]

theorem Returning.dial_tau (hq : Returning p q) : dial p q (tau p q) = 1 :=
  dial_rotor hq

theorem Mobile.coat_tau (hm : Mobile p m) (hq : q ∈ m) :
    coat τ m (tau p q) = 1 + key p m q := by
  rw [hm.coat_inertia τ hq (tau_inertia ..),(hm.ret hq).dial_tau,helix_one]

theorem Mobile.sail_tau (hm : Mobile p m) (hq : q ∈ m) :
    sail ρ τ m (tau p q) = (1 + key p m q) • 1 := by
  rw [sail_scalar _ _ _ ((tau_inertia ..).blur_eq_one (hm.ret hq).moving), hm.coat_tau τ hq]

theorem Mobile.aft_inv_tau (hm : Mobile p m) (hq : q ∈ m) :
    aft ρ τ m (tau p q)⁻¹ = (1 + key p m q) • 1 := by
  rw [aft_scalar _ _ _ ((tau_inertia ..).inv.blur_eq_one (hm.ret hq).moving), inv_inv,
    hm.coat_tau τ hq]

theorem Mobile.sail_static (hm : Mobile p m) {x} (hne : x ≠ p) (hg : Inertia (tape x) g) :
    sail ρ τ m g = (ρ (blur g)).map (algebraMap ℤ_[p] _) := by
  rw [sail_apply,hm.coat_static τ hne hg,one_smul]

theorem Mobile.aft_static (hm : Mobile p m) {x} (hne : x ≠ p) (hg : Inertia (tape x) g) :
    aft ρ τ m g = (arithDual ρ (blur g)).map (algebraMap ℤ_[p] _) := by
  rw [aft_apply,hm.coat_static τ hne hg.inv,one_smul]

open IsLocalRing

variable [Tight (Board p m)]

set_option backward.isDefEq.respectTransparency true in
theorem Mobile.thin_coat (hm : Mobile p m) : Thin (Board p m) (coat τ m) := by
  let w (i : ℕ) (g : Γ) : Board p m := C (wind τ g) *
    ∏ q ∈ m, helix p m q (teeth p (q i) g)
  have hc : Continuous (C ∘ wind τ : Γ → Board p m) :=
    WithPiTopology.continuous_C.comp (continuous_wind τ)
  refine Thin.of_tendsto (w := w) (.of_forall fun i => hc.mul ?_) fun g => ?_
  · exact continuous_finsetProd _ fun q _ =>
      ((lc_teeth p (q i)).comp (fun n => helix p m q n)).continuous
  · rw [coat_apply]
    exact (hc.continuousAt.tendsto.comp (tendsto_blur g)).mul
      (tendsto_finsetProd _ fun _ hq =>
        (continuous_helix ..).continuousAt.tendsto.comp (tendsto_dial (hm.ret hq) g))

set_option backward.isDefEq.respectTransparency true in
theorem Mobile.light_sail (hm : Mobile p m) (hρ : Continuous ρ) : Light (sail ρ τ m) := by
  refine ((Light.blurM hρ).push (algebraMap ℤ_[p] (Board p m))).twist (hm.thin_coat τ) ?_
  let χ := pushC C (wind τ) (R := Λ p) (S := Board p m)
  let R := ResidueField (Board p m)
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hc : Continuous χ := WithPiTopology.continuous_C.comp (continuous_wind τ)
  refine ⟨pushC (residue _) χ, (IsLocallyConstant.iff_continuous _).mpr
    ((Tight.continuous_finite (residue _)).comp hc), ?_⟩
  apply MonoidHom.ext
  intro g
  rw [pushC_apply, MonoidHom.comp_apply, pushC_apply, ← sub_eq_zero, ← map_sub,
    residue_eq_zero_iff]
  exact killed_max (φ := trimTo p m) (by simp [χ,pushC_apply,wind_apply])

theorem Mobile.tour_sail (hm : Mobile p m) (hp : p ∈ S) (h : Ready S ρ) :
    Tour p (arena S m) (sail ρ τ m) := by
  refine ⟨hm.valid hp, hm.light_sail ρ τ h.continuous, ?_⟩
  intro q hq g hg
  rw [sail_apply,quietOn_coat τ m hp q hq g hg, one_smul]
  have h1 : ρ (blur g) = 1 := h.quiet.blur q (hq.mono (grid_sub_arena ..)) g hg
  rw [h1]
  exact (algebraMap ℤ_[p] (Board p m)).mapMatrix.map_one

end

/-! ## First tape -/

theorem returning_first {g : Γ} (h : κ p g = 1) :
    ∃ q, Returning p q ∧ ∃ u, u * blur (frob q) * u⁻¹ = g := by
  have e : cycG p (still g) = 1 := by rw [cycG_apply,blur_still]; exact h
  obtain ⟨q,hq,-,u,hu⟩ := returning_frob e (fine_blur (still g)) ∅
  exact ⟨q,hq,blur u,by simpa using hu⟩

theorem Returning.cost_eq (hq : Returning p q)
    (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p) (m) :
    cost ρ τ m q = (1 - sail ρ τ m (frob q)).det := by
  have e := (Frob.frob q).cycG_eq_one hq
  have d : cycG p (frob q)⁻¹ = 1 := by
    rw [← one_mul (cycG p _), ← e, ← map_mul, mul_inv_cancel, map_one, e]
  rw [cost,aft,twin_apply,d,map_one,one_smul,inv_inv,
    ← Matrix.det_transpose,Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_transpose]

theorem Latch.first {ρ : RepMat Γ ι ℤ_[p]} (h : Latch ρ) (τ : Branch p) :
    ∃ q, Returning p q ∧ cost ρ τ ∅ q ≠ 0 := by
  obtain ⟨g,hg,hd⟩ := h
  obtain ⟨q,hq,u,rfl⟩ := returning_first hg
  rw [map_mul, Matrix.det_one_sub_mul_comm, ← map_mul, inv_mul_cancel_left] at hd
  have hi : Function.Injective (algebraMap ℤ_[p] (Board p ∅)) := by
    intro a b e
    rw [board_alg,board_alg] at e
    exact PowerSeries.C_injective (C_injective e)
  have hn := (map_ne_zero_iff _ hi).mpr hd
  rw [RingHom.map_det,map_sub,map_one] at hn
  refine ⟨q,hq,?_⟩
  rw [hq.cost_eq,sail_apply,coat_one τ ((Frob.frob q).cycG_eq_one hq) (by simp),one_smul]
  exact hn

end BSD.P6.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
