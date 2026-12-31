module

public import OAI.NumberTheory.Langlands.CFT.Global.Detection
public import OAI.NumberTheory.Langlands.CFT.Global.Upper
public import OAI.NumberTheory.Langlands.CFT.Global.Cyclo
public import OAI.NumberTheory.Langlands.CFT.Global.Eta
public import OAI.NumberTheory.Langlands.CFT.Global.Bound
public import OAI.NumberTheory.Langlands.CFT.Unram
public import OAI.NumberTheory.Langlands.CFT.World.System.Seed
import OAI.NumberTheory.Langlands.OpenNumberField
import OAI.NumberTheory.Langlands.RingHom.ExplicitTower
import OAI.NumberTheory.Langlands.LocalGalois
import OAI.NumberTheory.Langlands.FinitePlace
import OAI.NumberTheory.Langlands.CFT.World.Tower
import OAI.NumberTheory.Langlands.CFT.Arch
import OAI.NumberTheory.Langlands.LocalFieldArch
import OAI.NumberTheory.Langlands.GlobalPrimes

/-!
The local invariants of an idèle class in H² (coefficient group: idèles).
These invariants jointly detect the class, have finite support, and are
compatible with inflation.
-/

open OAI.NumberTheory.Langlands

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Global

open Function

variable {ℓ : Nat.Primes}

variable {K L K' L' : Type}
  [Field K] [NumberField K]
  [Field L] [NumberField L]
  [Field K'] [NumberField K']
  [Field L'] [NumberField L']
  {f : K →+* L}

variable (hf : f.IsGalois) {v : Place K} {w : Place L}

def profile (h : w.restrict f = v) : H2 (ideleAct f) →* Multiplicative QZ :=
  (localInv _).comp (ideleLoc hf h)

theorem ideleSymbol_apply (χ : f.Gal →* Multiplicative QZ) (a) :
    ideleSymbol f χ a = symbol _ χ (Idele.map f a) (fun g => ideleAct_map f g a) := rfl

theorem profile_symbol (h : w.restrict f = v) (χ : f.Gal →* Multiplicative QZ) (a) :
    profile hf h (ideleSymbol f χ a) =
      localInv _ (brSymbol _ (χ.comp (decompGal hf h)) (a v)) := by
  rw [profile, MonoidHom.comp_apply, ideleLoc, ideleSymbol_apply, map_symbol, brSymbol_apply]
  congr 2
  exact Idele.map_apply _ h _

omit [NumberField K] [NumberField K'] in
theorem toClass_res (f' : K' →+* L')
    (i : K →+* K') (j : L →+* L') (sq : j.comp f = f'.comp i)
    (z : H2 (ideleAct f)) :
    toClass f' (ideleRes hf f' i j sq z) = classRes hf f' i j sq (toClass f z) := by
  unfold toClass classRes ideleRes
  rw [H2.map_comp, H2.map_comp]
  exact DFunLike.congr_fun (H2.map_congr _ _ (fun _ => rfl)
    (fun _ => (IdeleClass.map_mk j _).symm) _ _) z

variable [LocalFormation]

theorem profile_infl (h : w.restrict f = v)
    {u : K →+* L'} (hu : u.IsGalois) (j : L →+* L') (sq : j.comp f = u.comp (.id K))
    {w' : Place L'} (hj : w'.restrict j = w) (h' : w'.restrict u = v)
    (z : H2 (ideleAct f)) :
    profile hu h' (ideleRes hf u _ _ sq z) = profile hf h z := by
  have p : (Place.map j hj).comp (Place.map f h) =
      (Place.map u h').comp (.id _) := by
    have he : j.comp f = u := sq
    subst u
    exact (Place.map_comp f h j hj).symm
  have gal := Place.isGalois_map hf h
  have dec (d) :
      hf.restrict _ _ _ sq (decompGal hu h' d) =
      decompGal hf h (gal.restrict _ _ _ p d) := by
    ext x
    apply j.injective
    apply (algebraMap L' w'.Comp).injective
    have e (y) :
        algebraMap L' w'.Comp (j y) = Place.map j hj (algebraMap L w.Comp y) := by simp
    rw [hf.map_restrict, decompGal_apply, e (decompGal _ _ _ _),
      decompGal_apply, gal.map_restrict, e]
  have e : ideleLoc hu h' (ideleRes hf u _ _ sq z) =
      brRes gal _ _ _ p (ideleLoc hf h z) := by
    unfold ideleLoc ideleRes brRes
    rw [H2.map_comp, H2.map_comp]
    refine DFunLike.congr_fun (H2.map_congr _ _ ?_ ?_ _ _) z
    · exact dec
    · exact fun x => Idele.map_apply _ hj x
  rw [profile, MonoidHom.comp_apply, e, LocalFormation.laws.res gal
    (Place.continuous_map ..) (Place.isGalois_map hu h') (Place.continuous_map ..)
    (show Continuous (RingHom.id v.Comp) from continuous_id) (Place.continuous_map j hj),
    RingHom.degree_id, pow_one]
  rfl

theorem profile_eq (h : w.restrict f = v) (x y) :
    profile hf h x = profile hf h y ↔ ideleLoc hf h x = ideleLoc hf h y :=
  (LocalFormation.laws.isInvariant (Place.isGalois_map hf h)
    (Place.continuous_map ..)).injective.eq_iff

theorem profile_ext (x y : H2 (ideleAct f))
    (he : ∀ v : Place K, ∃ (w : Place L) (h : w.restrict f = v),
      profile hf h x = profile hf h y) : x = y := by
  choose w h hw using he
  exact detect hf w h x y (fun v => (profile_eq ..).mp (hw v))

include hf

private theorem mild_one (h : w.restrict f = v)
    (hm : MildAt v w)
    (z : Z2 (unitAct (Place.map f h))) (hz : ∀ g d, z.val g d ∈ w.ringUnits) :
    H2.mk _ z = 1 := by
  obtain ⟨v,w,rfl,rfl,hr⟩ := hm
  have gal := Place.isGalois_map hf h
  have c := Place.continuous_map f h
  have fin := RingHom.finite_of_continuous_local _ c
  obtain ⟨s,hs⟩ := Local.exists_frob c gal
  have := fin.gal
  let := Fintype.ofFinite (Place.map f h).Gal
  have hc : IsCyclic (Place.map f h).Gal :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨s, top_unique fun g _ => hs.gen c gal hr g⟩
  obtain ⟨t,ht⟩ : ∃ t : (Place.map f h).Gal, Generates t :=
    IsCyclic.exists_monoid_generator
  have p := unitNormPair gal fin
  obtain ⟨a,ha⟩ := p.descent _ (cycEval_fixed _ t z)
  have unit : a ∈ v.toPlace.ringUnits := by
    rw [← unit_map h, ha]
    exact Subgroup.prod_mem _ (fun _ _ => hz _ _)
  obtain ⟨b,hb⟩ := (Local.unram_norm_iff c gal hr a).mpr (by
    rw [(v.mem_ringUnits_iff_ordInt a).mp unit]; exact dvd_zero _)
  rw [cyc_mk_eq_one _ ht, ← ha, ← hb]
  exact ⟨b, (p.norm b).symm⟩

open _root_.Filter in
theorem profile_finite (w : Place K → Place L) (h : ∀ v, (w v).restrict f = v)
    (x : H2 (ideleAct f)) :
    ∀ᶠ v in cofinite, profile hf (h v) x = 1 := by
  obtain ⟨z,rfl⟩ := H2.mk_surjective _ x
  have := f.finite_of_numberField.gal
  have hz : ∀ᶠ v in cofinite, ∀ g j, loc (w v) (z.val g j) ∈ (w v).ringUnits :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_unit w h _
  filter_upwards [hz, eventually_mild f] with v hv hm
  rw [← map_one (profile hf (h v)), profile_eq, map_one, ideleLoc, H2.map_mk]
  exact mild_one hf (h v) (hm _ (h v)) _ (fun _ _ => hv _ _)

end OAI.NumberTheory.Langlands.CFT.Global

end
end

/-! Classes marked with mod ℓ symbols. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Global

open Function

variable {ℓ : Nat.Primes}

variable {K L K' L' : Type}
  [Field K] [NumberField K]
  [Field L] [NumberField L]
  [Field K'] [NumberField K']
  [Field L'] [NumberField L']
  {f : K →+* L}

theorem common (f : K →+* L) (f' : K →+* L') :
    ∃ (N : Type) (_ : Field N) (_ : NumberField N)
      (u : K →+* N) (j : L →+* N) (k : L' →+* N),
      u.IsGalois ∧ j.comp f = u.comp (.id _) ∧ k.comp f' = u.comp (.id _) := by
  obtain ⟨N,u,j,k,h,rfl,e⟩ := World.common (emb f) (emb f')
  exact ⟨world.F N, inferInstance, inferInstance, _, j.hom, k.hom, h, rfl, congrArg World.Emb.hom e⟩

theorem class_inj (hb : system.Bound) (hf : f.IsGalois) {u : K →+* L'} (hu : u.IsGalois)
    (j : L →+* L') (sq : j.comp f = u.comp (.id K)) :
    Injective (classRes hf u _ _ sq) := by
  have e : (emb j).comp (emb f) = emb u := World.Emb.ext sq
  exact system.infl_injective (emb j) e hf hu
    (hb _ (World.Emb.tower hu _ _ e))

theorem classSymbol_apply (χ : f.Gal →* Multiplicative QZ) (a) :
    classSymbol f χ a = symbol _ χ (IdeleClass.map f a) (fun g => classAct_map f g a) := rfl

theorem classRes_symbol (hf : f.IsGalois) (f' : K' →+* L')
    (i : K →+* K') (j : L →+* L') (sq : j.comp f = f'.comp i)
    (χ : f.Gal →* Multiplicative QZ) (a) :
    classRes hf f' i j sq (classSymbol f χ a) =
      classSymbol f' (χ.comp (hf.restrict f' i j sq)) (IdeleClass.map i a) := by
  rw [classRes, classSymbol_apply, map_symbol, classSymbol_apply]
  congr 1
  change IdeleClass.map j _ = _
  rw [← IdeleClass.map_comp, sq, IdeleClass.map_comp]

abbrev Delta (ℓ : Nat.Primes) := (ZMod ℓ.val)ˣ

abbrev Char (ℓ : Nat.Primes) := Delta ℓ →* Multiplicative QZ

abbrev sym (f : K →+* L) (h : Roots L ℓ) (χ : Char ℓ) :=
  classSymbol f (χ.comp (exponent f h))

theorem res_sym (hf : f.IsGalois) (f' : K' →+* L')
    (i : K →+* K') (j : L →+* L') (sq : j.comp f = f'.comp i)
    (h : Roots L ℓ) (χ : Char ℓ) (a) :
    classRes hf f' i j sq (sym f h χ a) =
      sym f' (h.map j) χ (IdeleClass.map i a) := by
  unfold sym
  rw [classRes_symbol, MonoidHom.comp_assoc, exponent_restrict]

theorem infl_sym (hf : f.IsGalois) (u : K →+* L')
    (j : L →+* L') (sq : j.comp f = u.comp (.id K))
    (h : Roots L ℓ) (χ : Char ℓ) (a) :
    classRes hf u _ _ sq (sym f h χ a) = sym u (h.map j) χ a := by
  rw [res_sym, IdeleClass.map_id]

def Mark (ℓ : Nat.Primes) (y : H2 (classAct f)) (x : Multiplicative QZ) : Prop :=
  ∃ (h : Roots L ℓ) (χ : Char ℓ) (a : IdeleClass K), y = sym f h χ a ∧ x = χ (eta K ℓ a)

variable {y y' : H2 (classAct f)} {x x' : Multiplicative QZ}

theorem Mark.res (hf : f.IsGalois) (f' : K' →+* L')
    (i : K →+* K') (j : L →+* L') (sq : j.comp f = f'.comp i)
    (h : Mark ℓ y x) : Mark ℓ (classRes hf f' i j sq y) (x ^ i.degree) := by
  obtain ⟨_,_,_,rfl,rfl⟩ := h
  exact ⟨_, _, _, res_sym .., by rw [eta_map, map_pow]⟩

theorem Mark.zpow (h : Mark ℓ y x) (n : ℤ) : Mark ℓ (y ^ n) (x ^ n) := by
  obtain ⟨h,χ,a,rfl,rfl⟩ := h
  exact ⟨h, χ, a ^ n, (map_zpow ..).symm, by rw [map_zpow, map_zpow]⟩

open _root_.Filter in
theorem eta_kills (h : Roots L ℓ) (a : IdeleClass L) :
    eta K ℓ (IdeleClass.norm f a) = 1 := by
  rw [eta_norm]
  apply eta_trivial
  have he : ∀ᶠ v : FinPlace L in cofinite, v.p ≠ ℓ := by
    simpa only [eventually_cofinite, not_not, ne_eq] using FinPlace.finite_over L ℓ
  exact he.mono (fun v hv => ⟨hv,h.mod_eq_one v hv⟩)

theorem Mark.eq_iff (hb : system.Bound) (hs : Surjective (eta K ℓ)) (hf : f.IsGalois)
    (h : Mark ℓ y x) (h' : Mark ℓ y' x') :
    y = y' ↔ x = x' := by
  obtain ⟨M, _, _, r, root, hr, hi⟩ := cyclo K ℓ
  have := r.finite_of_numberField.gal
  let := Fintype.ofFinite r.Gal
  obtain ⟨_, _, I, hinv, he⟩ := (normPair hr).reference (hb (emb r) hr).dvd
    _ hi _ hs (eta_kills root)
  obtain ⟨_,_,_,u,j,k,hu,ej,ek⟩ := common f r
  obtain ⟨_,χ,a,rfl,rfl⟩ := h
  obtain ⟨_,ψ,b,rfl,rfl⟩ := h'
  change ∀ χ a, I (sym r root χ a) = _ at he
  rw [← (class_inj hb hf hu j ej).eq_iff, infl_sym, infl_sym, ← he, ← he,
    hinv.injective.eq_iff, ← (class_inj hb hr hu k ek).eq_iff, infl_sym, infl_sym]

theorem Mark.order (hb : system.Bound) (hs : Surjective (eta K ℓ)) (hf : f.IsGalois)
    (h : Mark ℓ y x) : orderOf y = orderOf x := by
  have e (n : ℕ) : orderOf y ∣ n ↔ orderOf x ∣ n := by
    simp only [orderOf_dvd_iff_pow_eq_one]
    simpa using Mark.eq_iff hb hs hf (h.zpow n) (h.zpow 0)
  exact Nat.dvd_antisymm ((e _).mpr (dvd_refl _)) ((e _).mp (dvd_refl _))

theorem delta_card (ℓ : Nat.Primes) : Nat.card (Delta ℓ) = ℓ.val - 1 := by
  simp [Delta, Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]

theorem character (d : Delta ℓ) (hx : orderOf x ∣ orderOf d) :
    ∃ χ : Char ℓ, χ d = x := by
  obtain ⟨ψ,hψ⟩ := exists_invariant (T := Delta ℓ)
  let i := ψ.comp (Subgroup.zpowers d).subtype
  have hi : Injective i := hψ.injective.comp Subtype.val_injective
  obtain ⟨⟨_,m,rfl⟩, rfl⟩ := ((IsInvariant.of_injective hi).mem_range x).mpr (by
    rw [← orderOf_dvd_iff_pow_eq_one, Nat.card_zpowers]; exact hx)
  exact ⟨ψ ^ m, by simp [i]⟩

theorem mark_exists (f : K →+* L) (hs : Surjective (eta K ℓ)) (h : Roots L ℓ)
    (hx : orderOf x ∣ ℓ.val - 1) :
    ∃ y : H2 (classAct f), Mark ℓ y x := by
  obtain ⟨ψ,hψ⟩ := exists_invariant (T := Delta ℓ)
  obtain ⟨d,rfl⟩ := (hψ.mem_range x).mpr (by
    rw [← orderOf_dvd_iff_pow_eq_one, delta_card]; exact hx)
  obtain ⟨a,rfl⟩ := hs d
  exact ⟨_,h,ψ,a,rfl,rfl⟩

end OAI.NumberTheory.Langlands.CFT.Global

end
end

/-!
Refining marks to profiles supported at one place.

Finite places: away from ℓ, the cyclotomic character is unramified with
explicit Frobenius value.

Archimedean: use detection plus the order of the mark to force the value.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Global

open Analysis.Langlands

open Function

variable {ℓ : Nat.Primes}

variable {K L K' L' : Type}
  [Field K] [NumberField K]
  [Field L] [NumberField L]
  [Field K'] [NumberField K']
  [Field L'] [NumberField L']
  {f : K →+* L}

open _root_.NumberField

variable (hf : f.IsGalois)

/-- Profile equal to `x` at `v`, trivial elsewhere. -/
structure Spot (v : Place K) (x : Multiplicative QZ) (z : H2 (ideleAct f)) : Prop where
  here {w : Place L} (h : w.restrict f = v) : profile hf h z = x
  away {v' : Place K} (hne : v' ≠ v) {w : Place L} (h : w.restrict f = v') :
    profile hf h z = 1

theorem toClass_symbol (χ : f.Gal →* Multiplicative QZ) (a) :
    toClass f (ideleSymbol f χ a) = classSymbol f χ (IdeleClass.mk K a) := by
  rw [toClass, ideleSymbol_apply, map_symbol, classSymbol_apply]
  congr 1
  exact (IdeleClass.map_mk ..).symm

private theorem away (χ : f.Gal →* Multiplicative QZ) (v : Place K) (a)
    {v' : Place K} (hne : v' ≠ v) {w : Place L} (h : w.restrict f = v') :
    profile hf h (ideleSymbol f χ (Idele.single v a)) = 1 := by
  rw [profile_symbol, Idele.single_of_ne hne, map_one, map_one]

theorem UR_exponent (hr : Roots L ℓ) (v : FinPlace K) (hv : v.p ≠ ℓ)
    {a : Delta ℓ} (ha : a.val = v.q)
    (χ : Char ℓ) {w : FinPlace L} (h : w.toPlace.restrict f = v.toPlace) :
    Local.UR ((χ.comp (exponent f hr)).comp (decompGal hf h)) (χ a) := by
  rw [MonoidHom.comp_assoc, decompGal, exponent_restrict]
  intro g n hg
  have hw : w.p ≠ ℓ := by rw [← w.p_restrict f, Place.finite.inj h]; exact hv
  obtain ⟨x,hx⟩ := hr.map (algebraMap L w.Comp)
  have e := hg x (primitive_integral w hx)
  let ht := hr.map (algebraMap L w.Comp)
  rw [exponent_apply ht hx.pow_eq_one, FinPlace.resCard_comp] at e
  have eq := close_pow w hw hx e
  rw [ZMod.natCast_zmod_val, Nat.cast_pow, ← ha] at eq
  rw [MonoidHom.comp_apply, ← map_pow]
  exact congrArg χ (Units.ext (by rw [Units.val_pow_eq_pow_val]; exact eq))

variable [LocalFormation]

theorem finite_spot (hr : Roots L ℓ) (v : FinPlace K) (hv : v.p ≠ ℓ)
    {x : Multiplicative QZ} (hx : orderOf x ∣ orderOf (v.q : ZMod ℓ.val)) :
    ∃ z, Spot hf v.toPlace x z ∧ Mark ℓ (toClass f z) x := by
  let u := Idele.single v.toPlace (uniformizer v.Comp)
  let a := eta K ℓ (IdeleClass.mk K u)
  have ha : a.val = v.q := (eta_finite ℓ v hv _ (m := 1)
    (by rw [ordInt_uniformizer, Nat.cast_one])).trans (pow_one _)
  rw [← ha, orderOf_units] at hx
  obtain ⟨χ,rfl⟩ := character a hx
  refine ⟨ideleSymbol f (χ.comp (exponent f hr)) u,
    ⟨?_, away hf _ _ _⟩, hr, χ, _, toClass_symbol .., rfl⟩
  rintro (w|w) h
  · rw [profile_symbol, Idele.single_same,
      Local.ur_inv (Place.continuous_map ..) (Place.isGalois_map hf h)
        (UR_exponent hf hr v hv ha χ h),
      ordInt_uniformizer, zpow_one]
  · cases h

theorem arch_profile (v : InfinitePlace K) {w : Place L}
    (h : w.restrict f = v.toPlace) (z)
    (hne : profile hf h z ≠ 1) :
    orderOf (profile hf h z) = 2 ∧ absDegree v.Comp = 1 := by
  let i := Place.map f h
  have c := Place.continuous_map f h
  have dvd : orderOf (profile hf h z) ∣ i.degree :=
    orderOf_dvd_of_pow_eq_one
      ((LocalFormation.laws.isInvariant (Place.isGalois_map hf h) c).map_pow_eq_one _)
  have := (i.isArch_iff c).mp inferInstance
  have e : absDegree v.Comp * i.degree = absDegree w.Comp := by
    let := normedAlgebraOfIsometry i (Place.isometry_map _ _)
    exact absDegree_mul_finrank _ _
  have htwo : absDegree v.Comp * i.degree ∣ 2 := by
    rw [e]
    rcases absDegree_arch w.Comp with he|he <;> simp [he]
  have hd := (dvd_mul_left ..).trans htwo
  have hz := ((Nat.dvd_prime Nat.prime_two).mp (dvd.trans hd)).resolve_left
    (fun he => hne (orderOf_eq_one_iff.mp he))
  have hi := Nat.dvd_antisymm hd (hz ▸ dvd)
  have he := Nat.dvd_antisymm htwo (hi ▸ dvd_mul_left i.degree _)
  exact ⟨hz, by rw [hi] at he; omega⟩

omit [LocalFormation] in
private theorem eq_half {x : Multiplicative QZ} (hx : orderOf x = 2) : x = mfrac 2 := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, x = mfrac 2 ^ k :=
    @QZ.eq_zsmul_frac 2 (by decide) x.toAdd (show x ^ 2 = 1 by rw [← hx, pow_orderOf_eq_one])
  rcases Int.even_or_odd k with ⟨m,rfl⟩|⟨m,rfl⟩
  · rw [hk, ← two_mul, zpow_mul, zpow_ofNat, pow_mfrac, one_zpow, orderOf_one] at hx
    contradiction
  · rw [hk, zpow_add, zpow_mul, zpow_ofNat, pow_mfrac, one_zpow, zpow_one, one_mul]

theorem arch_spot (hb : system.Bound) (hs : Surjective (eta K ℓ)) (hr : Roots L ℓ)
    (hℓ : 2 < ℓ.val) (v : InfinitePlace K) (hv : absDegree v.Comp = 1)
    {x : Multiplicative QZ} (hx : orderOf x = 2) :
    ∃ z, Spot hf v.toPlace x z ∧ Mark ℓ (toClass f z) x := by
  let u := Idele.single v.toPlace (-1)
  let a := eta K ℓ (IdeleClass.mk K u)
  have ha : a = -1 := eta_infty ℓ v hv
  have hd : orderOf a = 2 := by
    rw [ha, ← orderOf_units, Units.val_neg, Units.val_one, orderOf_neg_one,
      ringChar.eq _ ℓ.val, ite_eq_right hℓ.ne']
  obtain ⟨χ,rfl⟩ := character a ((hx.trans hd.symm).dvd)
  let z := ideleSymbol f (χ.comp (exponent f hr)) u
  have hm : Mark ℓ (toClass f z) (χ a) := ⟨hr, χ, _, toClass_symbol .., rfl⟩
  refine ⟨z, ⟨?_, away hf _ _ _⟩, hm⟩
  intro w h
  by_cases he : profile hf h z = 1
  · have hz : z = 1 := profile_ext hf _ _ (by
      intro v'
      rcases eq_or_ne v' v.toPlace with rfl|hne
      · exact ⟨_,h,he.trans (map_one _).symm⟩
      · obtain ⟨w',h'⟩ := Place.restrict_surjective f v'
        exact ⟨_,h', (away hf _ _ _ hne h').trans (map_one _).symm⟩)
    rw [← Mark.order hb hs hf hm, hz, map_one, orderOf_one] at hx
    contradiction
  · exact (eq_half (arch_profile hf v h z he).1).trans (eq_half hx).symm

end OAI.NumberTheory.Langlands.CFT.Global

end
end

/-! Global seeds. Compare any two marks at sufficiently good primes by
representing both with a profile Spot at a common auxiliary place. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Global

open Function

variable {ℓ : Nat.Primes}

variable {K L K' L' : Type}
  [Field K] [NumberField K]
  [Field L] [NumberField L]
  [Field K'] [NumberField K']
  [Field L'] [NumberField L']
  {f : K →+* L}

abbrev depth (K : Type) [Field K] [NumberField K] : ℕ :=
  (Module.finrank ℚ K).factorial

structure Fine (K : Type) [Field K] [NumberField K]
    (ℓ : Nat.Primes) (x : Multiplicative QZ) : Prop where
  surj : Surjective (eta K ℓ)
  deep : orderOf x * depth K ∣ ℓ.val - 1

def Seed (y : H2 (classAct f)) (x : Multiplicative QZ) : Prop :=
  ∃ ℓ : Nat.Primes, Fine K ℓ x ∧ Mark ℓ y x

def rel : system.SeedRel := fun {_ _} f => Seed (f := f.hom)

theorem order_pos (x : Multiplicative QZ) : 0 < orderOf x := by
  obtain ⟨n,hn,e⟩ := QZ.torsion x.toAdd
  exact Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one (show x ^ n = 1 from e))
    (Nat.pos_of_ne_zero hn)

open _root_.Filter in
theorem high {n q : ℕ} (hn : 0 < n) (hq : 1 < q) (C : ℕ) {P : Nat.Primes → Prop}
    (hp : ∀ᶠ ℓ in cofinite, P ℓ) :
    ∃ ℓ : Nat.Primes, C < ℓ.val ∧ n ∣ orderOf (q : ZMod ℓ.val) ∧
      n ∣ ℓ.val - 1 ∧ P ℓ := by
  obtain ⟨B,hB⟩ := ((eventually_cofinite.mp hp).image Subtype.val).bddAbove
  obtain ⟨p,hp,hb,_,ho,hd⟩ := high_order hn hq (max C B)
  exact ⟨⟨p,hp⟩, (le_max_left ..).trans_lt hb, ho, hd, by_contra fun h =>
    ((le_max_right ..).trans_lt hb).not_ge (hB ⟨⟨p,hp⟩,h,rfl⟩)⟩

variable {x : Multiplicative QZ}

theorem Fine.dvd (h : Fine K ℓ x) : orderOf x ∣ ℓ.val - 1 :=
  (dvd_mul_right ..).trans h.deep

theorem Fine.high (h : Fine K ℓ x) (v : FinPlace K)
    (ho : orderOf (v.p.val : ZMod ℓ.val) = ℓ.val - 1) :
    orderOf x ∣ orderOf (v.q : ZMod ℓ.val) := by
  have hd : v.resDeg ∣ depth K := Nat.dvd_factorial v.resDeg_pos (by
    refine le_trans ?_ (FinPlace.sum_resDeg_le K v.p)
    exact Finset.single_le_sum (f := FinPlace.resDeg) (fun _ _ => Nat.zero_le _)
      ((v.mem_placesOver _).mpr rfl))
  rw [FinPlace.q_eq, Nat.cast_pow]
  refine (Nat.mul_dvd_mul_iff_left v.resDeg_pos).mp ?_
  refine dvd_trans ?_ (show orderOf (v.p.val : ZMod ℓ.val) ∣ _ from
    orderOf_dvd_of_pow_eq_one (by rw [pow_mul, pow_orderOf_eq_one]))
  rw [ho, mul_comm]
  exact (mul_dvd_mul_left _ hd).trans h.deep

variable [LocalFormation]

theorem fine_exists (K K' : Type)
    [Field K] [NumberField K] [Field K'] [NumberField K']
    (x : Multiplicative QZ) {q : ℕ} (hq : 1 < q) (C : ℕ) :
    ∃ ℓ, Fine K ℓ x ∧ Fine K' ℓ x ∧
      C < ℓ.val ∧ orderOf x ∣ orderOf (q : ZMod ℓ.val) := by
  have d : 0 < orderOf x * depth K * depth K' :=
    mul_pos (mul_pos (order_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  obtain ⟨ℓ,hc,ho,hd,h₁,h₂⟩ := high d hq C ((eta_surj K).and (eta_surj K'))
  refine ⟨ℓ, ⟨h₁,(dvd_mul_right ..).trans hd⟩,
    ⟨h₂,(mul_dvd_mul_right (dvd_mul_right ..) _).trans hd⟩,
    hc, ?_⟩
  rw [mul_assoc] at ho
  exact (dvd_mul_right ..).trans ho

private theorem place_seed (hb : system.Bound) (hf : f.IsGalois)
    (h : Fine K ℓ x) {y : H2 (classAct f)} (hy : Mark ℓ y x)
    (v : FinPlace K) (hv : v.p ≠ ℓ) (ho : orderOf (v.p.val : ZMod ℓ.val) = ℓ.val - 1) :
    ∃ z, Spot hf v.toPlace x z ∧ toClass f z = y := by
  have hr : Roots L ℓ := hy.choose
  obtain ⟨z,hz,hm⟩ := finite_spot hf hr v hv (h.high v ho)
  exact ⟨z,hz,(Mark.eq_iff hb h.surj hf hm hy).mpr rfl⟩

theorem Seed.unique (hb : system.Bound) (hf : f.IsGalois)
    {y y' : H2 (classAct f)} (hy : Seed y x) (hy' : Seed y' x) :
    y = y' := by
  obtain ⟨p,hp,hy⟩ := hy
  obtain ⟨q,hq,hy'⟩ := hy'
  obtain ⟨r,hr,h,ho,ho'⟩ := joint_prime p.property q.property (max p.val q.val)
  obtain ⟨v,hv⟩ := FinPlace.p_surjective (K := K) ⟨r,hr⟩
  have e : v.p.val = r := congrArg Subtype.val hv
  subst r
  obtain ⟨hp',hq'⟩ := max_lt_iff.mp h
  obtain ⟨z,hz,rfl⟩ := place_seed hb hf hp hy v
    (fun e => hp'.ne' (congrArg Subtype.val e)) ho
  obtain ⟨z',hz',rfl⟩ := place_seed hb hf hq hy' v
    (fun e => hq'.ne' (congrArg Subtype.val e)) ho'
  refine congrArg _ (profile_ext hf z z' fun u => ?_)
  obtain ⟨w,hw⟩ := Place.restrict_surjective f u
  refine ⟨_,hw,?_⟩
  rcases eq_or_ne u v.toPlace with rfl|hne
  · rw [hz.here, hz'.here]
  · rw [hz.away hne, hz'.away hne]

omit [LocalFormation] in
theorem Fine.of_dvd (h : Fine K ℓ x) {x' : Multiplicative QZ}
    (hd : orderOf x' ∣ orderOf x) : Fine K ℓ x' :=
  ⟨h.surj,(mul_dvd_mul_right hd _).trans h.deep⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem seeds (hb : system.Bound) : system.Seeds rel where
  zpow _ _ _ h n := by
    obtain ⟨ℓ,hf,hm⟩ := h
    exact ⟨ℓ,hf.of_dvd (orderOf_dvd_of_pow_eq_one (by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        pow_orderOf_eq_one, one_zpow])), hm.zpow n⟩
  order hf _ _ h := by
    obtain ⟨ℓ,h,hm⟩ := h
    exact Mark.order hb h.surj hf hm
  unique hf _ _ _ hy hy' := Seed.unique hb hf hy hy'
  infl {K L M f} hf _ _ h u _ j e := by
    obtain ⟨ℓ,h,hm⟩ := h
    have t := Mark.res hf u.hom (.id _) j.hom (congrArg World.Emb.hom e) hm
    rw [RingHom.degree_id, pow_one] at t
    exact ⟨_, h, t⟩
  abundant {K L K' f} _ i := by
    obtain ⟨ℓ,h,h',_⟩ := fine_exists (world.F K) (world.F K')
      (mfrac f.degree) (q := 2) (by decide) 0
    obtain ⟨M, _, _, u, hr, hu, _⟩ := cyclo (world.F K) ℓ
    obtain ⟨y,hy⟩ := mark_exists u h.surj hr h.dvd
    refine ⟨obj M, emb u, hu, y, ⟨_,h,hy⟩, ?_⟩
    intro N g _ j sq
    exact ⟨_, h'.of_dvd (orderOf_pow_dvd _),
      Mark.res hu g.hom i.hom j.hom (congrArg World.Emb.hom sq) hy⟩

end OAI.NumberTheory.Langlands.CFT.Global
