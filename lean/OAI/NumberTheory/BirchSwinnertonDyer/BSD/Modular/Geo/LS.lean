module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskClean
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Rational
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Working with Laurent series
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open LaurentSeries PowerSeries

variable {k : Type} [Field k]

lemma Modest.laur (h : Modest k) : Modest k⸨X⸩ :=
  h.arrow.of_injective (f := fun x i => x.coeff i) (fun _ _ e => HahnSeries.ext e)

namespace LS

lemma ps_base (c : k) : algebraMap k k⟦X⟧ c = C c := by simp

lemma map_C (c : k) : toLaurent k (C c) = algebraMap _ _ c :=
  ps_base c ▸ (toLaurent k).commutes c

lemma const_order (c : k) : (algebraMap _ k⸨X⸩ c).order = 0 := by
  by_cases h : c = 0
  · simp [h]
  rw [← map_C]; exact ps_order_zero ((Ne.isUnit h).map C)

lemma of_nonneg {x : k⸨X⸩} (hx : 0 ≤ x.order) : ∃ y, toLaurent k y = x :=
  ⟨_, X_order_mul_powerSeriesPart (Int.natAbs_of_nonneg hx)⟩

lemma dichotomy (x : k⸨X⸩) :
    (∃ y, toLaurent k y = x) ∨ (∃ y, toLaurent k y = x⁻¹ ∧ constantCoeff y = 0) := by
  rcases le_or_gt 0 x.order with h|h
  · exact .inl (of_nonneg h)
  have e : 0 < x⁻¹.order := by rwa [laur_order_inv,neg_pos]
  obtain ⟨y,hy⟩ := of_nonneg e.le
  exact .inr ⟨y, hy, by_contra fun hz => e.ne' (hy ▸ ps_order_zero
    (isUnit_iff_constantCoeff.mpr (Ne.isUnit hz)))⟩

lemma div_unit {x : k⟦X⟧} (hx : x ≠ 0) : IsUnit x.divXPowOrder :=
  isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr (constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hx))

lemma ps_order (x : k⟦X⟧) : (toLaurent k x).order = ↑x.order.toNat := by
  by_cases hx : x = 0
  · simp [hx]
  have hu := div_unit hx
  have n : toLaurent k X ≠ 0 :=
    (map_ne_zero_iff _ (toLaurent_injective _)).mpr X_ne_zero
  conv => lhs; rw [← X_pow_order_mul_divXPowOrder (f := x)]
  rw [map_mul,map_pow,HahnSeries.order_mul (pow_ne_zero _ n) (hu.map _).ne_zero,
    HahnSeries.order_pow,nsmul_eq_mul,ps_order_X,ps_order_zero hu,mul_one,add_zero]

lemma ps_injective {R : Type} [CommRing R] [IsDomain R] (f : k⟦X⟧ →+* R)
    (n : f X ≠ 0) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).mpr (fun x => ?_)
  contrapose
  intro hx
  rw [← X_pow_order_mul_divXPowOrder (f := x),map_mul,map_pow]
  exact mul_ne_zero (pow_ne_zero _ n) ((div_unit hx).map f).ne_zero

lemma ps_subst (x : k⟦X⟧) (hx : constantCoeff x = 0) :
    ∃ f : k⟦X⟧ →ₐ[k] k⟦X⟧, f X = x :=
  ⟨substAlgHom (.of_constantCoeff_zero hx),substAlgHom_X _⟩

lemma extend {L : Type} [Field L] [Algebra k L] (f : k⟦X⟧ →ₐ[k] L) (hf : f X ≠ 0) :
    ∃ j : k⸨X⸩ →ₐ[k] L, ∀ x, j (toLaurent _ x) = f x :=
  let n := ps_injective f.toRingHom hf
  let g : k⸨X⸩ →+* L := IsFractionRing.lift n
  have e : ∀ x, g (toLaurent _ x) = f x := IsFractionRing.lift_algebraMap n
  ⟨{g with commutes' := fun x => ((toLaurent k).commutes x) ▸ (e _).trans (f.commutes x)},e⟩

lemma subst (x : k⟦X⟧) (hx : constantCoeff x = 0) (hn : x ≠ 0) :
    ∃ j : k⸨X⸩ →ₐ[k] k⸨X⸩, j (toLaurent _ X) = toLaurent _ x := by
  obtain ⟨f,ef⟩ := ps_subst x hx
  obtain ⟨j,ej⟩ := extend ((toLaurent k).comp f)
    ((map_ne_zero_iff _ (toLaurent_injective _)).mpr (ef.symm ▸ hn))
  exact ⟨j,(ej X).trans (congrArg (toLaurent k) ef)⟩

lemma div_order {x y : k⸨X⸩} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x/y).order = x.order - y.order := by
  rw [div_eq_mul_inv,HahnSeries.order_mul hx (inv_ne_zero hy),laur_order_inv,sub_eq_add_neg]

lemma subst_order {l : Type} [Field l] (j : k⸨X⸩ →+* l⸨X⸩)
    (hh : ∀ x, 0 ≤ (j (toLaurent _ x)).order) (x : k⸨X⸩) :
    (j x).order = x.order * (j (toLaurent _ X)).order := by
  have hu (a : k⟦X⟧) (ha : IsUnit a) : (j (toLaurent _ a)).order = 0 := by
    refine le_antisymm ?_ (hh a)
    have hi : (j (toLaurent _ a))⁻¹ = j (toLaurent _ ha.unit⁻¹.val) :=
      (eq_inv_of_mul_eq_one_left (by rw [← map_mul,← map_mul,ha.val_inv_mul,map_one,map_one])).symm
    rw [← neg_nonneg,← laur_order_inv,hi]
    apply hh
  have aux (a : k⟦X⟧) (ha : a ≠ 0) :
      (j (toLaurent _ a)).order = (toLaurent _ a).order * (j (toLaurent _ X)).order := by
    rw [ps_order]
    conv => lhs; rw [← X_pow_order_mul_divXPowOrder (f := a)]
    have n : j (toLaurent _ X) ≠ 0 :=
      j.injective.ne ((toLaurent_injective k).ne X_ne_zero) |>.trans_eq (by simp)
    rw [map_mul,map_pow,map_mul,map_pow,HahnSeries.order_mul (pow_ne_zero _ n)
      (((div_unit ha).map _).map _).ne_zero,HahnSeries.order_pow,nsmul_eq_mul,hu _ (div_unit ha),
      add_zero]
  obtain ⟨a,b,-,e⟩ := IsFractionRing.div_surjective k⟦X⟧ x
  change toLaurent _ a / toLaurent _ b = x at e
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨na,nb⟩ := div_ne_zero_iff.mp (e.trans_ne hx)
  rw [← e,map_div₀,div_order ((map_ne_zero j).mpr na) ((map_ne_zero j).mpr nb),div_order na nb,
    aux a ((map_ne_zero_iff _ (toLaurent_injective k)).mp na),
    aux b ((map_ne_zero_iff _ (toLaurent_injective k)).mp nb),sub_mul]

end LS

/-! ### Rational functions -/

namespace RF

variable [IsAlgClosed k]

def germ (a : k) : k⸨X⸩ := toLaurent _ (PowerSeries.X + C a)

lemma trans_germ (a : k) : Transcendental k (germ a) := by
  rw [trans_iff]
  intro b h
  rw [germ,← LS.map_C,(toLaurent_injective k).eq_iff] at h
  simpa using congrArg (coeff 1) h

lemma germ_sub (a b : k) :
    eval (trans_germ a) (RatFunc.X - algebraMap _ _ b) = toLaurent _ (PowerSeries.X + C (a-b)) := by
  rw [map_sub,AlgHom.commutes,X,germ,map_sub,← add_sub_assoc,map_sub,LS.map_C]

def factors (k : Type) [Field k] [IsAlgClosed k] : PointFactors k (RatFunc k) k where
  factor a := RatFunc.X - algebraMap _ _ a
  ne a := sub_ne_zero.mpr (trans_iff.mp RatFunc.transcendental_X a)
  map a := eval (trans_germ a)
  self a := by rw [germ_sub,sub_self,map_zero,add_zero,ps_order_X]
  other {a b} h := by
    rw [germ_sub]; apply ps_order_zero
    rw [isUnit_iff_constantCoeff,map_add,constantCoeff_X,constantCoeff_C,zero_add]
    exact (sub_ne_zero.mpr h).isUnit

lemma fact (r : RatFunc k) :
    ∃ x, (factors k).Prod x ∧ ∃ c : k, r = x * algebraMap _ _ c := by
  induction r using induct with
  | const c => exact ⟨_,.one,c,(one_mul _).symm⟩
  | linear a => exact ⟨_,.basic a,1,by rw [map_one,mul_one]; rfl⟩
  | mul _ _ ih jh =>
    obtain ⟨_,hx,c,rfl⟩ := ih
    obtain ⟨_,hy,d,rfl⟩ := jh
    exact ⟨_,hx.mul hy,c*d,by rw [map_mul,mul_mul_mul_comm]⟩
  | inv _ ih =>
    obtain ⟨_,hx,c,rfl⟩ := ih
    exact ⟨_,hx.inv,c⁻¹,by rw [mul_inv,map_inv₀]⟩

private lemma order_factor {x : RatFunc k} {c : k} (h : x * algebraMap _ _ c ≠ 0)
    (i : k) :
    ((factors k).map i (x * algebraMap _ _ c)).order = ((factors k).map i x).order := by
  rw [map_mul,HahnSeries.order_mul ((map_ne_zero _).mpr (left_ne_zero_of_mul h))
    ((map_ne_zero _).mpr (right_ne_zero_of_mul h)), AlgHom.commutes, LS.const_order, add_zero]

lemma const_order (r : RatFunc k) (h : ∀ j : RatFunc k →ₐ[k] k⸨X⸩, (j r).order = 0) :
    ∃ c : k, r = algebraMap _ _ c := by
  by_cases hr : r = 0
  · exact ⟨0,by simp [hr]⟩
  obtain ⟨_,hx,c,rfl⟩ := fact r
  exact ⟨c,by rw [hx.one_of (fun _ => (order_factor hr _).symm.trans (h _)),one_mul]⟩

lemma pow_order (r : RatFunc k) {m : ℕ} (hm : 0 < m)
    (h : ∀ j : RatFunc k →ₐ[k] k⸨X⸩, (m : ℤ) ∣ (j r).order) :
    ∃ x, x^m = r := by
  by_cases hr : r = 0
  · exact ⟨0,(zero_pow hm.ne').trans hr.symm⟩
  obtain ⟨x,hx,c,rfl⟩ := fact r
  obtain ⟨u,hu⟩ := hx.pow (fun _ => (order_factor hr _) ▸ h _)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq c hm
  exact ⟨u * algebraMap _ _ v, by rw [mul_pow,← map_pow,hu,hv]⟩

end RF

lemma Disk.to_ps {q : Nat.Primes} (x : (Cp q)⟦X⟧) (hx : ‖constantCoeff x‖ < 1) :
    ∃ f : Disk q →ₐ[Cp q] (Cp q)⟦X⟧, f Disk.X = x := by
  obtain ⟨f,e⟩ := LS.ps_subst (x - C (constantCoeff x)) (by simp)
  refine ⟨f.comp (taylor _ hx), ?_⟩
  rw [AlgHom.comp_apply,taylor_X,map_add,e,← LS.ps_base, f.commutes,sub_add_cancel]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
