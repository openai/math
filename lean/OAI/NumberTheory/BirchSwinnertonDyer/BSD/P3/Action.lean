module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Valuation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.AInfTop

/-!
# Local Galois action on finite Witt coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open Common.Hodge Filter Topology

variable {p : Nat.Primes} {n m : ℕ}

namespace WInt

def gaction (g : Gp p) : WInt p n →+* WInt p n :=
  lift ((map p n).comp (MulSemiringAction.toRingHom _ _ g)) p_pow_zero

theorem gaction_map (g : Gp p) (x : AInf p) :
    gaction g (map p n x) = map p n (g • x) := lift_map _ _ _

instance : MulSemiringAction (Gp p) (WInt p n) where
  smul g := gaction g
  one_smul x := by
    change gaction 1 x = _
    obtain ⟨x, rfl⟩ := map_surjective x
    rw [gaction_map, one_smul]
  mul_smul g h x := by
    change gaction (g * h) x = gaction g (gaction h x)
    obtain ⟨x, rfl⟩ := map_surjective x
    simp [gaction_map, mul_smul]
  smul_zero g := map_zero (gaction (n := n) g)
  smul_one g := map_one (gaction (n := n) g)
  smul_add g _ _ := map_add (gaction (n := n) g) _ _
  smul_mul g _ _ := map_mul (gaction (n := n) g) _ _


@[simp] theorem smul_map (g : Gp p) (x : AInf p) :
    g • map p n x = map p n (g • x) := gaction_map ..

theorem smul_teich (g : Gp p) (x : TiltInt p) :
    g • teich p n x = teich p n (g • x) := by
  rw [← map_teich, smul_map, ← AInf.teich_smul, map_teich]

theorem red_smul [NeZero n] (g : Gp p) (x : WInt p n) :
    red p n (g • x) = g • red p n x := by
  obtain ⟨x, rfl⟩ := map_surjective x
  simp [AInf.red_smul]

theorem reduce_smul (h : m ≤ n) (g : Gp p) (x : WInt p n) :
    reduce h (g • x) = g • reduce h x := by
  obtain ⟨x, rfl⟩ := map_surjective x
  simp

private theorem pFlat_ne (p : Nat.Primes) : (pFlat p).val ≠ 0 := by
  rw [← valp_lt_top p]
  simpa using (v_pFlat p).trans_lt (by exact WithTop.coe_lt_top 1)

theorem z_dvd_smul_z (g : Gp p) : z p n ∣ g • z p n := by
  rw [← teich_pFlat, smul_teich]
  apply map_dvd
  let x := g • (pFlat p).val
  refine ⟨⟨x / (pFlat p).val, ?_⟩, Subtype.ext (mul_div_cancel₀ _ (pFlat_ne p)).symm⟩
  change ‖x / (pFlat p).val‖ ≤ 1
  rw [norm_div, div_le_one (norm_pos_iff.mpr (pFlat_ne p))]
  simpa [x] using (dist_smul g (pFlat p).val 0).le


theorem z_pow_dvd_smul (k : ℕ) (g : Gp p) (x : WInt p n) :
    z p n ^ k ∣ g • x ↔ z p n ^ k ∣ x := by
  have f (h : Gp p) (y : WInt p n) (hy : z p n ^ k ∣ y) : z p n ^ k ∣ h • y := by
    have hd := map_dvd (gaction h) hy
    rw [map_pow] at hd
    exact (pow_dvd_pow_of_dvd (z_dvd_smul_z h) _).trans hd
  exact ⟨fun hx => by simpa using f g⁻¹ _ hx, f g x⟩

theorem isOpen_comap_z_pow (k : ℕ) :
    IsOpen {x : AInf p | z p n ^ k ∣ map p n x} := by
  let I := (Ideal.span {z p n ^ k}).comap (map p n)
  have he (x) : x ∈ I ↔ z p n ^ k ∣ map p n x := Ideal.mem_span_singleton
  rw [show {x | z p n ^ k ∣ map p n x} = (I : Set _) by ext x; exact (he _).symm]
  apply AInf.isOpen_of_teich_mem I (pow_ne_zero k (fun e => pFlat_ne p (congrArg Subtype.val e))) (n := n)
  · rw [he, map_pow, map_pow, map_teich, teich_pFlat]
  · rw [he, map_pow, map_natCast, p_pow_zero]
    exact dvd_zero _


variable [ContinuousSMul (Gp p) (AInf p)]

theorem eventually_z_pow_dvd (k : ℕ) (x : WInt p n) (g : Gp p) :
    ∀ᶠ h in 𝓝 g, z p n ^ k ∣ h • x - g • x := by
  obtain ⟨x, rfl⟩ := map_surjective x
  simp only [smul_map, ← map_sub]
  exact ((continuous_id.smul continuous_const).sub continuous_const).continuousAt
    ((isOpen_comap_z_pow k).mem_nhds (by simp))


/-- Uniform finite precision condition on a neighborhood of the identity. This
neighborhood may be replaced by any smaller open subgroup etc. -/
theorem uniform_z_pow_dvd (k : ℕ) (x : WInt p n) :
    ∃ U ∈ 𝓝 (1 : Gp p), ∀ g h : Gp p, g⁻¹ * h ∈ U → z p n ^ k ∣ h • x - g • x := by
  refine ⟨_, eventually_z_pow_dvd k x 1, fun g h hmem => (z_pow_dvd_smul k g⁻¹ _).mp ?_⟩
  simpa [mul_smul, smul_sub] using hmem

theorem locallyConstant_smul_mod (k : ℕ) (x : WInt p n) :
    IsLocallyConstant (fun g : Gp p => Ideal.Quotient.mk (Ideal.span {z p n ^ k}) (g • x)) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun g => (eventually_z_pow_dvd k x g).mono fun _ h =>
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h)

end WInt


namespace WLoc

def gaction (g : Gp p) : WLoc p n →+* WLoc p n :=
  lift ((map p n).comp (MulSemiringAction.toRingHom _ _ g)) p_pow_zero (by
    have h : (g • WInt.z p n) ∣ WInt.z p n := by
      have h := map_dvd (WInt.gaction g) (WInt.z_dvd_smul_z (n := n) g⁻¹)
      change (g • WInt.z p n) ∣ g • g⁻¹ • WInt.z p n at h
      simpa using h
    have hi := map_dvd ι h
    rw [ι_z, WInt.z, WInt.smul_map, ι_map] at hi
    exact isUnit_of_dvd_unit hi z_isUnit)

theorem gaction_map (g : Gp p) (x : AInf p) :
    gaction g (map p n x) = map p n (g • x) := lift_map _ _ _ _

instance : MulSemiringAction (Gp p) (WLoc p n) where
  smul g := gaction g
  one_smul x := DFunLike.congr_fun (show gaction 1 = RingHom.id (WLoc p n) from
    ringHom_ext fun x => by simp [gaction_map]) x
  mul_smul g h x := DFunLike.congr_fun
    (show gaction (n := n) (g*h) = (gaction g).comp (gaction h) from
      ringHom_ext fun x => by simp [gaction_map, mul_smul]) x
  smul_zero g := map_zero (gaction (n := n) g)
  smul_one g := map_one (gaction (n := n) g)
  smul_add g := map_add (gaction (n := n) g)
  smul_mul g := map_mul (gaction (n := n) g)


@[simp] theorem smul_map (g : Gp p) (x : AInf p) :
    g • map p n x = map p n (g • x) := gaction_map ..

theorem smul_ι (g : Gp p) (x : WInt p n) : g • ι x = ι (g • x) := by
  obtain ⟨x, rfl⟩ := WInt.map_surjective x
  simp [ι_map]

theorem reduce_smul (h : m ≤ n) (g : Gp p) (x : WLoc p n) :
    reduce h (g • x) = g • reduce h x :=
  DFunLike.congr_fun (show (reduce h).comp (gaction g) = (gaction g).comp (reduce h) from
    ringHom_ext fun x => by simp [gaction_map]) x

theorem red_smul [NeZero n] (g : Gp p) (x : WLoc p n) :
    red p n (g • x) = g • red p n x :=
  DFunLike.congr_fun (show (red p n).comp (gaction g) =
    (MulSemiringAction.toRingHom _ _ g).comp (red p n) from
      ringHom_ext fun x => by simp [gaction_map, AInf.red_smul, TiltInt.coe_smul]) x


/-- Congruence lattice in localized coefficients. -/
def lattice (p : Nat.Primes) (n k : ℕ) : AddSubgroup (WLoc p n) :=
  (Ideal.span {WInt.z p n ^ k}).toAddSubgroup.map ι.toAddMonoidHom

theorem mem_lattice {k : ℕ} {x : WLoc p n} :
    x ∈ lattice p n k ↔ ∃ y : WInt p n, WInt.z p n ^ k ∣ y ∧ ι y = x := by
  simp [lattice, Ideal.mem_span_singleton]

theorem smul_mem_lattice (g : Gp p) {k : ℕ} {x : WLoc p n} (hx : x ∈ lattice p n k) :
    g • x ∈ lattice p n k := by
  obtain ⟨y, hy, rfl⟩ := mem_lattice.mp hx
  exact mem_lattice.mpr ⟨g • y, (WInt.z_pow_dvd_smul _ _ _).mpr hy, (smul_ι _ _).symm⟩

variable [ContinuousSMul (Gp p) (AInf p)]

theorem eventually_smul_mem (k : ℕ) (x : WLoc p n) :
    ∀ᶠ g in 𝓝 (1 : Gp p), g • x - x ∈ lattice p n k := by
  obtain ⟨m,y,e⟩ := exists_int x
  let z := WInt.z p n
  let d := z ^ m
  have hx : x * ι d = ι y := by simpa [d,z,ι_z] using e
  filter_upwards [WInt.eventually_z_pow_dvd (k+m+m) y 1, WInt.eventually_z_pow_dvd (k+m+m) d 1]
    with g hy hd
  rw [one_smul] at hy hd
  have gdd : g • d ∣ d := by
    rw [← map_dvd_iff (MulSemiringAction.toRingEquiv (Gp p) (WInt p n) g⁻¹)]
    change g⁻¹ • g • d ∣ g⁻¹ • d
    rw [inv_smul_smul]
    exact (WInt.z_pow_dvd_smul _ _ _).mpr dvd_rfl
  have hc : z^(k+m+m) ∣ g • y * d - y * (g • d) := by
    rw [show _ - y * (g • d) = (g • y - y) * d - y * (g • d - d) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left hy _) (dvd_mul_of_dvd_right hd _)
  have he : (z^k * (g • d)) * d ∣ z^(k+m+m) := by
    rw [pow_add, pow_add]
    exact mul_dvd_mul (mul_dvd_mul dvd_rfl gdd) dvd_rfl
  obtain ⟨u, hu⟩ := he.trans hc
  refine mem_lattice.mpr ⟨z^k * u, dvd_mul_right .., ?_⟩
  have hd' : IsUnit (ι d) := by simpa [d,z,ι_z] using (z_isUnit (p := p) (n := n)).pow m
  have gd' : IsUnit (ι (g • d)) := (smul_ι ..) ▸ hd'.map (gaction g)
  have hh := congrArg ι hu
  rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, ← smul_ι g y, ← hx,
    smul_mul', smul_ι] at hh
  apply (gd'.mul hd').mul_left_cancel
  rw [map_mul]
  linear_combination -hh


theorem uniform_smul_mem (k : ℕ) (x : WLoc p n) :
    ∃ U ∈ 𝓝 (1 : Gp p), ∀ g h : Gp p, g⁻¹ * h ∈ U → h • x - g • x ∈ lattice p n k := by
  refine ⟨_, eventually_smul_mem k x, fun g h hmem => ?_⟩
  change (g⁻¹ * h) • x - x ∈ lattice p n k at hmem
  simpa [mul_smul, smul_sub] using smul_mem_lattice g hmem

end WLoc
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
