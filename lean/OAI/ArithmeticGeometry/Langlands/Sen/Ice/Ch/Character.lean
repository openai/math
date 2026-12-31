module

public import OAI.ArithmeticGeometry.Langlands.Sen.Ice.Rounds
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.Ice.Ch

open NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Gp p)} {n : ℕ}
variable (c : Ch H n)

/-- Reduction of an approximate additive character. -/
def zi (g : H) : ℤ_[p] := ⟨c.q g, deep_zero_iff.mp (c.deep g)⟩

lemma mod_eq (x y : ℤ_[p]) :
    x.toZModPow n = y.toZModPow n ↔ Deep p ((x:ℚ_[p]) - y) n := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, Deep, pRad, Real.rpow_neg (by positivity),
    Real.rpow_natCast, zpow_neg, zpow_natCast]
  rfl

def chi : H →ₜ* Multiplicative (ZMod (p^n)) where
  toFun g := Multiplicative.ofAdd ((c.zi g).toZModPow n)
  map_one' := by
    change (c.zi 1).toZModPow n = 0
    rw [← map_zero (PadicInt.toZModPow n), mod_eq]
    simpa [zi] using (c.add 1 1).neg
  map_mul' g h := by
    change (c.zi (g*h)).toZModPow n = (c.zi g).toZModPow n + (c.zi h).toZModPow n
    rw [← map_add, mod_eq]
    exact c.add g h
  continuous_toFun := by
    rw [continuous_def]
    intro s _
    refine isOpen_iff_mem_nhds.mpr fun g hg => ?_
    filter_upwards [(c.cont.continuousAt (x := g)).eventually
      (Metric.closedBall_mem_nhds _ (pRad_pos p n))] with h hh
    have e := (mod_eq (n:=n) (c.zi h) (c.zi g)).mpr (by rw [dist_eq_norm] at hh; exact hh)
    simpa only [Set.mem_preimage, e] using hg

lemma chi_one (g) : c.chi g = 1 ↔ Deep p (c.q g) n := by
  change ((c.zi g).toZModPow n = 0) ↔ _
  rw [← map_zero (PadicInt.toZModPow n), mod_eq, PadicInt.coe_zero, sub_zero]
  rfl

lemma chi_pow (g h) (m : ℕ) (e : c.chi h = c.chi g ^ m) :
    Deep p (c.q h - m*c.q g) n := by
  change (c.zi h).toZModPow n = m • (c.zi g).toZModPow n at e
  rw [← map_nsmul, mod_eq, nsmul_eq_mul, PadicInt.coe_mul, PadicInt.coe_natCast] at e
  exact e

lemma depth_unit (g h) (hn : 0 < n) (hg : Depth p (c.q g) 0)
    {m : ℕ} (hm : p.Coprime m) (e : c.chi h = c.chi g ^ m) : Depth p (c.q h) 0 := by
  have t : Depth p (m*c.q g) 0 := by
    rw [depth_zero_iff, norm_mul, Padic.norm_natCast_eq_one_iff.mpr hm, depth_zero_iff.mp hg, one_mul]
  exact t.of_sub (c.chi_pow g h m e) (by positivity)

lemma depth_shift (g h) (hg : Depth p (c.q g) 0)
    {m : ℕ} (hm : m < n) (e : c.chi h = c.chi g ^ (p^m)) : Depth p (c.q h) m := by
  have t : Depth p ((p^m : ℕ)*c.q g) m := by
    simpa using (depth_p_pow p m).mul hg
  exact t.of_sub (c.chi_pow g h _ e) (by exact_mod_cast hm)

/-- A near-period can be taken in the cyclic extension cut out by the character,
at depth loss two. -/
lemma algebraic [AxAPI] (o : Open H) {D : ℝ} (near : c.Near D) :
    ∃ z : QpBar p, (∀ g, c.chi g = 1 → g • z = z) ∧
      ∀ g : H, Deep p (g • z - z - algebraMap _ (QpBar p) (c.q g)) (n + min D 0 - 2) := by
  let K := c.chi.toMonoidHom.ker.map H.subtype
  have ko : Open K :=
    (IsOpen.isOpenEmbedding_subtypeVal o).isOpenMap _
      ((isOpen_discrete ({1} : Set (Multiplicative (ZMod (p^n))))).preimage c.chi.continuous)
  let L := IntermediateField.fixedField K
  have lk : L.fixingSubgroup = K :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨K,K.isClosed_of_isOpen ko⟩
  obtain ⟨x,hx⟩ := near
  let d := (n:ℝ) + min D 0
  have hD : d ≤ n + D := add_le_add le_rfl (min_le_left ..)
  have inv (g : K) : Deep p (g • x - x) d := by
    rcases g with ⟨_,h,kh,rfl⟩
    have k : Deep p (algebraMap _ (Cp p) (c.q h)) n :=
      ((c.chi_one _).mp kh).of_norm_le (norm_algebraMap' ..).le
    change Deep p (h • x - x) d
    simpa only [sub_add_cancel] using ((hx h).mono hD).add
      (k.mono (by simp [d]))

  obtain ⟨z,hz⟩ := ax L (x := x) (d := d) (by rwa [lk])
  let y := algebraMap (QpBar p) (Cp p) z
  change Deep p (x-y) _ at hz
  refine ⟨z, fun g e => z.2 ⟨_,g,e,rfl⟩, fun g => ?_⟩
  rw [Deep, ← norm_algebraMap' (Cp p), map_sub, map_sub,
    ← IsScalarTower.algebraMap_apply]
  erw [← Cp.smul_algebraMap p g]
  have hy : Deep p (g • (y-x)) (d-2) :=
    hz.symm.of_norm_le (by
      change ‖(g : Gp p) • (y-x)‖ ≤ _
      simpa using
        ((isometry_smul (Cp p) (g : Gp p)).dist_eq (y-x) 0).le)
  have t := (hy.add hz).add ((hx g).mono (show d - 2 ≤ _ by linarith))
  rw [smul_sub, show g • y - g • x + (x-y) + (g • x - x - algebraMap _ (Cp p) (c.q g)) =
    g • y - y - algebraMap _ (Cp p) (c.q g) by abel] at t
  exact t

end OAI.ArithmeticGeometry.Langlands.Sen.Ice.Ch
