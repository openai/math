module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Tax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Air.Descent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Signs

/-!
# Euler defect for toric slope
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

open Common Common.Hodge
open Module Filter Topology
variable {p : Nat.Primes}

open _root_.CategoryTheory CategoryTheory
open scoped BSD.ModuleTop

variable (χ : Gp p →ₜ* ℤ)

abbrev reed (n : ℤ) := (signLine p χ p).tateTwist p n

variable (n : ℤ)
local notation "Y" => reed χ n


private lemma gal (g : Gp p) (hg : g ∈ localInertia ℚ_[p]) (x : Air p Y) :
    Air.gal p Y g x = (χ g : Snow p) • x := by
  refine (Air.weil_inertia ⟨g,hg⟩ x).symm.trans ?_
  rw [Air.weil_signTwist, WeilP.deg_inertia, mul_zero, zpow_zero, one_mul]
  rfl

private lemma reed_dim :
    (finrank ℚ_[p] (Cris (base p) Y) : ℤ) = ripple χ := by
  have h := LinearMap.finrank_range_of_inj (Air.injective_includeCris p Y)
  rw [Air.range_includeCris, finrank_baseChange] at h
  rw [← h, ripple]
  split
  · next hp =>
      have all : Air.inertia p Y = ⊤ := by
        refine top_unique fun x _ => (Air.mem_inertia _).mpr fun g hg => ?_
        rw [gal _ _ _ hg, hp g hg, Int.cast_one, one_smul]
      rw [all, finrank_top, signLine_twist_dim, Int.natCast_one]
  · next hn =>
      have none : Air.inertia p Y = ⊥ := by
        unfold calm at hn
        push Not at hn
        obtain ⟨g,hg,hg'⟩ := hn
        refine bot_unique fun x hx => ?_
        have e := (gal χ n g hg x).symm.trans ((Air.mem_inertia _).mp hx g hg)
        nth_rw 2 [← one_smul (Snow p) x] at e
        exact by_contra fun h => hg' (by exact_mod_cast smul_left_injective (Snow p) h e)
      rw [none, finrank_bot, Int.natCast_zero]

private def beat (n : ℤ) : ℚ_[p] :=
  (p : ℚ_[p]) ^ (-n) * (χ ((WeilP.frob p)⁻¹).gal : ℚ_[p])

private lemma reed_euler (a : ℚ_[p]) :
    (euler Y).eval a = (1 - a * beat χ n) ^ ripple χ := by
  have phi : Cris.phi (base p) Y = beat χ n • (1 : End ℚ_[p] (Cris (base p) Y)) := by
    refine LinearMap.ext fun x => Air.ofCris_injective Y (base p) ?_
    rw [← Air.weil_geo_ofCris, LinearMap.smul_apply, End.one_apply,
      Air.weil_signTwist, WeilP.deg_inv, WeilP.deg_frob, mul_neg_one]
    refine Eq.trans ?_ (map_smul (Air.ofCris Y (base p)) (beat χ n) x).symm
    rw [← IsScalarTower.algebraMap_smul (Snow p) (beat χ n),
      beat, map_mul, map_zpow₀, map_natCast, map_intCast]
    rfl
  rw [eval_euler, phi, smul_smul, ← reed_dim χ n, zpow_natCast]
  have h : 1 - (a * beat χ n) • (1 : End ℚ_[p] (Cris (base p) Y)) =
      (1 - a * beat χ n) • (1 : End ℚ_[p] (Cris (base p) Y)) := by
    rw [sub_smul, one_smul]
  rw [h, LinearMap.det_smul, map_one, mul_one]

private lemma signs (g : Gp p) : χ g = 1 ∨ χ g = -1 :=
  Int.isUnit_iff.mp ((Group.isUnit g).map χ)

private lemma sign_inv (g : Gp p) : χ g⁻¹ = χ g := by
  have h : χ g⁻¹ * χ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  rcases signs χ g with e | e <;> rw [e] at h ⊢ <;> omega


private def reedDual (m : ℤ) (hm : n + m = 1) : (Y).tateDual p ≅ reed χ m :=
  CRep.isoOfRepEquiv {
    LinearMap.ringLmapEquivSelf ℚ_[p] ℚ_[p] ℚ_[p] with
      isIntertwining' := fun g => LinearMap.ext fun x => by
        change ((Y).tateDual p).ρ g x 1 = (reed χ m).ρ g (x 1)
        rw [CRep.tateDual_ρ, CRep.tateTwist_ρ, CRep.tateTwist_ρ,
          signLine_ρ, signLine_ρ, sign_inv]
        rw [← smul_eq_mul (χ g : ℚ_[p]) (1 : ℚ_[p]), map_smul, map_smul]
        rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
        congr 1
        rw [← hm, add_comm n, tateChar_add, mul_assoc, ← map_mul,
          mul_inv_cancel, map_one, mul_one] }


private lemma reed_ratio (a : ℚ_[p]) (ha : a ≠ 0)
    (h : Regular Y a) :
    Padic.valuation ((euler Y).eval a) =
      ripple χ * (Padic.valuation a + Padic.valuation (-beat χ n)) +
        Padic.valuation ((euler (reed χ (-n))).eval a⁻¹) := by
  have hpin : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have hb : beat χ n * beat χ (-n) = 1 := by
    unfold beat
    rw [mul_mul_mul_comm, ← zpow_add₀ hpin, add_neg_cancel, zpow_zero, one_mul]
    rcases signs χ ((WeilP.frob p)⁻¹).gal with e | e <;> rw [e] <;> simp
  have hb' : -beat χ n ≠ 0 := by
    rw [neg_ne_zero]
    intro e
    rw [e, zero_mul] at hb
    exact zero_ne_one hb
  have eq : (euler Y).eval a = (a * -beat χ n) ^ ripple χ *
      (euler (reed χ (-n))).eval a⁻¹ := by
    rw [reed_euler, reed_euler, ← mul_zpow]
    congr 1
    rw [mul_sub, mul_one, mul_mul_mul_comm a _ a⁻¹, mul_inv_cancel₀ ha,
      neg_mul, hb, mul_neg]
    ring
  have hne := h.1
  rw [eq, mul_ne_zero_iff] at hne
  rw [eq, Padic.valuation_mul hne.1 hne.2, Padic.valuation_zpow,
    Padic.valuation_mul ha hb']


variable (V : CRep ℚ_[p] (Gp p)) [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
variable (i : reed χ 1 ⟶ V) (f : V ⟶ signLine p χ p)
variable (hd : finrank (Snow p) (Air p V) = 1) (hi : Function.Injective i.hom)
variable (he : Function.Exact i.hom f.hom) (hf : Function.Surjective f.hom)
variable (du : (V.tateTwist p n).tateDual p ≅ V.tateTwist p (-n))

private abbrev iTwist : reed χ (1+n) ⟶ V.tateTwist p n :=
  ((signLine p χ p).tateTwistIso p 1 n _ rfl).inv ≫ i.tateTwist p n

include hd hi in
private lemma toric_euler : euler (V.tateTwist p n) = euler (reed χ (1+n)) := by
  have hb : Function.Bijective (Air.map p (iTwist χ n V i)) := by
    have ha : Function.Injective (Air.map p (iTwist χ n V i)) :=
      Air.map_injective hi
    refine ⟨ha,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp ha⟩
    rw [← (Air.twist p V n).finrank_eq, hd, signLine_twist_dim]
  exact congrArg Polynomial.reverse (charpoly_same _ _
    (LinearEquiv.ofBijective _ (Air.bijective_Cris hb)) (Cris.phi_map _ _)).symm


include hd hi he hf du in
lemma toric_slope (S : Slope p) (hv : Positive (V.tateTwist p n))
    (hl : Positive (reed χ (1+n))) (hr : Positive Y) :
    S.s (V.tateTwist p n) - S.s (reed χ (1+n)) - S.s Y = ripple χ := by
  rw [← neg_neg ((ripple χ : ℤ) : ℝ), ← Int.cast_neg]
  refine S.seq (iTwist χ n V i) (f.tateTwist p n) hi he hf hl hv hr _
    (-ripple χ * Padic.valuation (-beat χ n)) ?_
  intro a ha _ _ h
  rw [delta, delta, delta, euler_iso du, toric_euler χ _ V i hd hi,
    toric_euler χ _ V i hd hi,
    euler_iso (reedDual χ (1+n) (-n) (by abel)),
    euler_iso (reedDual χ n (1 + -n) (by abel)), reed_ratio χ n a ha h]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
