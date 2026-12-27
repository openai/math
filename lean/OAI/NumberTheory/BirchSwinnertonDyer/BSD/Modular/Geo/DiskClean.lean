module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskExpand

/-!
# Point factors, and unramified Kummer theory on the disk
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open LaurentSeries Filter

/-! ### Point factors -/

open scoped PowerSeries

section


variable {k F ι : Type} [Field k] [Field F] [Algebra k F]

lemma laur_order_inv (x : k⸨X⸩) : (x⁻¹).order = -x.order := by
  by_cases hx : x = 0
  · simp [hx]
  exact eq_neg_of_add_eq_zero_left (by
    rw [← HahnSeries.order_mul (inv_ne_zero hx) hx, inv_mul_cancel₀ hx]; simp)

/-- A family of point orders and factors they pick out. -/
structure PointFactors (k F ι : Type) [Field k] [Field F] [Algebra k F] where
  map (i : ι) : F →ₐ[k] k⸨X⸩
  factor (i : ι) : F
  ne (i : ι) : factor i ≠ 0
  self (i : ι) : (map i (factor i)).order = 1
  other {i j : ι} (h : i ≠ j) : (map i (factor j)).order = 0

namespace PointFactors

variable (p : PointFactors k F ι)

/-- Product of point factors with exponents. -/
inductive Prod : F → Prop where
| basic (i : ι) : Prod (p.factor i)
| one : Prod 1
| mul {x y} : Prod x → Prod y → Prod (x*y)
| inv {x} : Prod x → Prod x⁻¹

variable {p} {x y : F}

namespace Prod

lemma ne (h : p.Prod x) : x ≠ 0 := by
  induction h with
  | basic => apply p.ne
  | one => exact one_ne_zero
  | mul _ _ ih jh => exact mul_ne_zero ih jh
  | inv _ ih => exact inv_ne_zero ih

lemma div (h : p.Prod x) (g : p.Prod y) : p.Prod (x/y) :=
  div_eq_mul_inv x y ▸ h.mul g.inv

lemma eventual (h : p.Prod x) :
    ∀ᶠ s : Finset ι in atTop, (∏ i ∈ s, p.factor i ^ (p.map i x).order) = x := by
  classical
  induction h with
  | basic j =>
    filter_upwards [eventually_ge_atTop ({j} : Finset ι)] with s hs
    rw [Finset.prod_eq_single_of_mem j (hs (by simp)),p.self,zpow_one]
    intro i _ h
    rw [p.other h,zpow_zero]
  | one => simp
  | @mul x y hx hy ih jh =>
    filter_upwards [ih,jh] with s ex ey
    conv => rhs; rw [← ex,← ey,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [map_mul,HahnSeries.order_mul ((map_ne_zero _).mpr hx.ne) ((map_ne_zero _).mpr hy.ne),
      zpow_add₀ (p.ne i)]
  | inv _ ih =>
    filter_upwards [ih] with s e
    simp_rw [map_inv₀, laur_order_inv, zpow_neg,Finset.prod_inv_distrib,e]

lemma pow {m : ℕ} (h : p.Prod x) (hd : ∀ i, (m : ℤ) ∣ (p.map i x).order) :
    ∃ u, u^m = x := by
  classical
  choose a ha using hd
  obtain ⟨s,e⟩ := h.eventual.exists
  refine ⟨∏ i ∈ s, p.factor i ^ a i, ?_⟩
  conv => rhs; rw [← e]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [ha,mul_comm,zpow_mul,zpow_natCast]

lemma one_of (h : p.Prod x) (hd : ∀ i, (p.map i x).order = 0) :
    x = 1 := by
  classical
  obtain ⟨_,e⟩ := h.eventual.exists
  simpa only [hd,zpow_zero,Finset.prod_const_one] using e.symm

lemma stable (h : p.Prod x) (σ : F →+* F) (hs : ∀ i, p.Prod (σ (p.factor i))) :
    p.Prod (σ x) := by
  induction h with
  | basic => apply hs
  | one => rw [map_one]; exact one
  | mul _ _ ih jh => rw [map_mul]; exact ih.mul jh
  | inv _ ih => rw [map_inv₀]; exact ih.inv

end Prod
end PointFactors

lemma Kum.Rep.of_mul_left {m : ℕ} {x y : F} {χ : Kum m F} (h : χ.Rep (x*y))
    (hx : ∃ u, u^m = x) : χ.Rep y := by
  obtain ⟨u,rfl⟩ := hx
  have hy := (right_ne_zero_of_mul h.ne).isUnit
  exact ⟨hy,((h.eq_iff (Kum.rep_unit m hy.unit)).mpr ⟨u,rfl⟩).symm⟩

lemma PointFactors.drop {p : PointFactors k F ι} {x y : F}
    {m : ℕ} {χ : Kum m F} (h : p.Prod x) (hy : ∀ i, (p.map i y).order = 0)
    (hc : χ.Clean k) (hr : χ.Rep (x*y)) : χ.Rep y := by
  have hn := right_ne_zero_of_mul hr.ne
  refine hr.of_mul_left (h.pow fun i => ?_)
  have d := hc.order hr (p.map i)
  rwa [map_mul,HahnSeries.order_mul ((map_ne_zero _).mpr h.ne) ((map_ne_zero _).mpr hn), hy,add_zero] at d

lemma Kum.clean_equiv {l : Type} [Field l] [Algebra l F] {m : ℕ}
    (e : k ≃+* l) (he : ∀ a, algebraMap l F (e a) = algebraMap _ _ a) (χ : Kum m F) :
    χ.Clean k ↔ χ.Clean l := by
  constructor
  · intro h
    exact Kum.map_id (RingHom.id F) (fun _ => rfl) χ ▸ h.semilinear (.id F : F →+* F) e (fun a => (he a).symm)
  · intro h
    exact Kum.map_id (RingHom.id F) (fun _ => rfl) χ ▸ h.semilinear (.id F : F →+* F) e.symm
      (fun a => by rw [← he,e.apply_symm_apply]; rfl)

lemma ps_order_nonneg (x : k⟦X⟧) : 0 ≤ ((toLaurent k) x).order := by
  by_contra! e
  suffices h : ((toLaurent k) x).coeff ((toLaurent k) x).order = 0 by
    rw [HahnSeries.coeff_order_eq_zero] at h
    simp [h] at e
  rw [show (toLaurent k) x = (x : k⸨X⸩) from rfl, PowerSeries.coeff_coe]
  exact _root_.ite_eq_left e

lemma ps_order_zero {x : k⟦X⟧} (h : IsUnit x) :
    ((toLaurent k) x).order = 0 := by
  apply le_antisymm _ (ps_order_nonneg _)
  apply HahnSeries.order_le_of_coeff_ne_zero
  rw [show (toLaurent k) x = (x : k⸨X⸩) from rfl, PowerSeries.coeff_coe,
    _root_.ite_eq_right (lt_irrefl _),Int.natAbs_zero,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact (h.map _).ne_zero

lemma ps_order_X : ((toLaurent k) PowerSeries.X).order = 1 := by
  change ((PowerSeries.X : k⟦X⟧) : k⸨X⸩).order = _
  rw [PowerSeries.coe_X,HahnSeries.order_single one_ne_zero]

end

/-! ### Taylor coordinates -/

variable {q : Nat.Primes}

namespace Disk

/-- Taylor expansion centered at a small point. -/
def taylor (a : Cp q) (ha : ‖a‖ < 1) : Disk q →ₐ[Cp q] (Cp q)⟦X⟧ :=
  series.comp (subst
    ⟨DiskPos.X + algebraMap _ _ (smallArg a ha).val,
      DiskPos.center_zero.mp (by
        rw [map_add,DiskPos.center_X,DiskPos.center_algebraMap, zero_add]
        exact redHom_zero.mpr ha)⟩)

variable (a : Cp q) (ha : ‖a‖ < 1)

lemma taylor_X : taylor a ha X = PowerSeries.X + PowerSeries.C a := by
  rw [taylor,AlgHom.comp_apply,subst_X]
  dsimp only
  rw [map_add,DiskPos.toDisk_X,DiskPos.toDisk_algebraMap,map_add,series_X,
    series_algebraMap,coe_smallArg]

lemma taylor_linear (b : Cp q) :
    taylor a ha (linear b) = PowerSeries.X + PowerSeries.C (a - b) := by
  rw [linear, map_sub, taylor_X,AlgHom.commutes,PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self_apply,map_sub, add_sub_assoc]

lemma taylor_injective : Function.Injective (taylor a ha) :=
  injective (taylor a ha).toRingHom (fun b _ h => by
    change taylor _ _ _ = taylor _ _ _ at h
    rw [taylor_X,AlgHom.commutes,PowerSeries.algebraMap_apply] at h
    simpa using congrArg (PowerSeries.coeff 1) h)

lemma taylor_const (f : Disk q) : PowerSeries.constantCoeff (taylor a ha f) = eval a ha f := by
  obtain ⟨z,h⟩ := linear_division a ha f
  have h' := congrArg (taylor a ha) h
  rw [map_sub,AlgHom.commutes,PowerSeries.algebraMap_apply,Algebra.algebraMap_self_apply,
    map_mul,taylor_linear] at h'
  simpa [sub_eq_zero] using congrArg PowerSeries.constantCoeff h'

end Disk

namespace DiskFrac

local notation "ι" => algebraMap (Disk q) (DiskFrac q)

@[no_expose]
def taylor (a : Cp q) (ha : ‖a‖ < 1) : DiskFrac q →ₐ[Cp q] (Cp q)⸨X⸩ :=
  IsFractionRing.liftAlgHom (g := (toLaurent _).comp (Disk.taylor a ha))
    ((toLaurent_injective _).comp (Disk.taylor_injective a ha))

lemma taylor_disk (a : Cp q) (ha : ‖a‖ < 1) (f : Disk q) :
    taylor a ha (ι f) = toLaurent _ (Disk.taylor a ha f) := by
  rw [taylor,IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]; rfl

def factors (q : Nat.Primes) : PointFactors (Cp q) (DiskFrac q) {a : Cp q // ‖a‖ < 1} where
  factor a := algebraMap _ _ (Disk.linear a.val)
  ne a := (map_ne_zero_iff _ injective).mpr (Disk.linear_ne _)
  map a := taylor a.val a.property
  self a := by rw [taylor_disk,Disk.taylor_linear,sub_self,map_zero,add_zero,ps_order_X]
  other {a b} h := by
    rw [taylor_disk, Disk.taylor_linear]
    apply ps_order_zero
    rw [PowerSeries.isUnit_iff_constantCoeff,map_add,PowerSeries.constantCoeff_X,
      PowerSeries.constantCoeff_C,zero_add]
    exact (sub_ne_zero.mpr (mt Subtype.ext h)).isUnit

lemma point_order_unit (u : (Disk q)ˣ) (i) :
    ((factors q).map i (ι u.val)).order = 0 := by
  rw [factors,taylor_disk]
  exact ps_order_zero (u.isUnit.map _)

private lemma map_inv_unit (u : (Disk q)ˣ) :
    ι u⁻¹.val = (ι u.val)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul,Units.inv_mul,map_one])

lemma prod_unit (z : DiskFrac q) (hz : z ≠ 0) :
    ∃ p, (factors q).Prod p ∧ ∃ u : (Disk q)ˣ, z = p * ι u := by
  have pos (f : Disk q) : f ≠ 0 → ∃ p, (factors q).Prod p ∧ ∃ u : (Disk q)ˣ, ι f = p * ι u := by
    refine Disk.induct (P := fun f => ∃ p, (factors q).Prod p ∧ ∃ u : (Disk q)ˣ, ι f = p * ι u)
      (fun _ h => ⟨1,.one,h.unit,by simp⟩) ?_ f
    rintro a ha g _ ⟨p,hp,u,e⟩
    exact ⟨_,.mul (.basic ⟨a,ha⟩) hp,u,by rw [map_mul,e,←mul_assoc]; rfl⟩
  obtain ⟨f,g,_,rfl⟩ := IsFractionRing.div_surjective (Disk q) z
  rw [div_ne_zero_iff] at hz
  obtain ⟨p,hp,u,e⟩ := pos f (mt (fun h => by rw [h,map_zero]) hz.1)
  obtain ⟨s,hs,v,d⟩ := pos g (mt (fun h => by rw [h,map_zero]) hz.2)
  refine ⟨_,hp.div hs,u*v⁻¹,?_⟩
  rw [e,d,mul_div_mul_comm, Units.val_mul,map_mul,map_inv_unit, ← div_eq_mul_inv]

lemma prod_unit_unique {p s} (hp : (factors q).Prod p) (hs : (factors q).Prod s)
    (u v : (Disk q)ˣ) (e : p * ι u = s * ι v) :
    u = v := by
  suffices p / s = 1 by
    have := (div_eq_one_iff_eq hs.ne).mp this
    subst s
    exact Units.ext (injective (mul_left_cancel₀ hp.ne e))
  have he : p / s = ι (v * u⁻¹).val := by
    rw [Units.val_mul,map_mul,map_inv_unit,← div_eq_mul_inv]
    exact (div_eq_div_iff hs.ne (u.isUnit.map _).ne_zero).mpr (e.trans (mul_comm ..))
  apply (hp.div hs).one_of
  rw [he]; exact point_order_unit _

lemma prod_gq {p} (hp : (factors q).Prod p) (σ : Gq q) :
    (factors q).Prod (σ • p) := by
  refine hp.stable (MulSemiringAction.toRingHom _ _ σ) ?_
  intro a
  change (factors q).Prod (σ • ι (Disk.linear a.val))
  rw [gq_disk, Disk.linear_gq]
  exact PointFactors.Prod.basic (p := factors q)
    ⟨σ • a.val,(Geo.norm_gq _ _).trans_lt a.property⟩

lemma prod_unit_fixed {p} (hp : (factors q).Prod p) (u : (Disk q)ˣ)
    (σ : Gq q) (h : σ • (p * ι u) = p * ι u) : σ • u.val = u.val := by
  let v := Units.map (MulSemiringAction.toRingHom _ _ σ).toMonoidHom u
  rw [smul_mul', gq_disk] at h
  exact congrArg Units.val (prod_unit_unique (prod_gq hp σ) hp v u h)

end DiskFrac

/-- The norm on a disk unit specializes to its value in absolute value at zero. -/
lemma Disk.coeff_unit {u : Disk q} (h : IsUnit u) :
    ‖u.coeff 0‖ = ‖u‖ := by
  obtain ⟨a,g,rfl,hg,e⟩ := Disk.normalize_pos u
  rw [Algebra.smul_def] at h
  have hu := DiskPos.isUnit_of_toDisk
    (isUnit_of_mul_isUnit_right h) (DiskPos.side_ne.mp hg)
  have hc : ‖DiskPos.coeff 0 g‖ = 1 := (red_int (DiskPos.coeff 0 g)).norm (by
    rw [← DiskPos.center_eq]; exact DiskPos.center_ne.mpr hu)
  rw [map_smul,norm_smul,DiskPos.coeff_toDisk,show ‖(DiskPos.coeff 0 g : Cp q)‖ = 1 from hc,mul_one]
  exact e

namespace DiskFrac

variable {m : ℕ} {χ : Kum m (DiskFrac q)}

local notation "ι" => algebraMap (Disk q) (DiskFrac q)

/-- Normalize any clean representative to a positive disk unit. Fixed by any Galois
element fixing the original representative. No restriction on m other than positivity. -/
lemma clean_unit (hm : 0 < m) (hc : χ.Clean ℂ) {z} (hz : χ.Rep z) :
    ∃ f : Disk q, ‖f‖ = 1 ∧ Disk.coeff 0 f = 1 ∧ χ.Rep (ι f) ∧
      ∀ σ : Gq q, σ • z = z → σ • f = f := by
  obtain ⟨p,hp,u,rfl⟩ := prod_unit z hz.ne
  have hr : χ.Rep (ι u) :=
    PointFactors.drop hp (point_order_unit u)
      ((Kum.clean_equiv (atPlace q) (from_arch q _) χ).mp hc) hz
  let a := Disk.coeff 0 u.val
  have ae : ‖a‖ = ‖u.val‖ := Disk.coeff_unit u.isUnit
  have hn := ae.trans_ne (norm_ne_zero_iff.mpr u.ne_zero)
  have ha := norm_ne_zero_iff.mp hn
  refine ⟨a⁻¹ • u.val, by rw [norm_smul,norm_inv,← ae, inv_mul_cancel₀ hn],
    by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ ha], ?_, ?_⟩
  · obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a hm
    rw [← smul_inv_smul₀ ha u.val, Algebra.smul_def a,map_mul] at hr
    exact hr.of_mul_left ⟨ι (algebraMap _ _ b),by rw [← map_pow,← map_pow,hb]⟩
  · intro σ h
    have hu := prod_unit_fixed hp u σ h
    have hσ : σ • a = a := by unfold a; rw [← Disk.coeff_gq,hu]
    rw [Algebra.smul_def,smul_mul',hu,Disk.gq_algebraMap,smul_inv'',hσ]

lemma clean_zero (hm : ¬q.val ∣ m) (hc : χ.Clean ℂ) : χ = 0 := by
  have mp : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero _))
  obtain ⟨_,hz⟩ := χ.rep_exists
  obtain ⟨f,hf,h0,hr,_⟩ := clean_unit mp hc hz
  obtain ⟨g,rfl⟩ := DiskPos.range.mpr hf.le
  have h1 : (1 : kq q) ^ m = DiskPos.center g := by
    rw [DiskPos.coeff_toDisk] at h0
    rw [one_pow,DiskPos.center_eq,show g.coeff 0 = 1 from Subtype.ext h0,map_one]
  obtain ⟨u,_,hu⟩ := root_lift DiskPos.center DiskPos.center_surjective g one_ne_zero
    (mt (CharP.cast_eq_zero_iff _ q.val _).mp hm) h1
  exact hr.zero_iff.mpr ⟨ι (algebraMap _ _ u),by rw [← map_pow,← map_pow,hu]⟩

end DiskFrac
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
