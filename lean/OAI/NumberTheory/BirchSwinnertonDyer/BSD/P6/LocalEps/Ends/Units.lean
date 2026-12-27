module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompletionIndex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FGP

/-! # Unit index

Log lattice modulo p²; adic completion of the multiplicative group.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends

open Common Hodge Function Module
open scoped LocalIntAlgebra

variable {p : Nat.Primes} (K : Base p)

namespace IntAlg
scoped instance : Algebra ℤ_[p] (LocalInt K) := LocalInt.alg ℚ_[p] K

scoped instance : Module.Finite ℤ_[p] (LocalInt K) :=
  inferInstanceAs (Module.Finite (LocalInt ℚ_[p]) (LocalInt K))

scoped instance : Module.Free ℤ_[p] (LocalInt K) :=
  inferInstanceAs (Module.Free (LocalInt ℚ_[p]) (LocalInt K))
end IntAlg

open scoped IntAlg
open IsLocalRing

private def sq (K : Base p) : Ideal (LocalInt K) := Ideal.span {(p : LocalInt K) ^ 2}

private lemma norm_sq : ‖(p : K)^2‖ < 1/2 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_pow, norm_algebraMap', Padic.norm_p]
  have h : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have : (p.val : ℝ)⁻¹ ≤ 1/2 := by rw [one_div]; gcongr
  exact (pow_le_pow_left₀ (by positivity) this _).trans_lt (by norm_num)

private lemma sq_le : sq K ≤ maximalIdeal (LocalInt K) := by
  rw [sq, Ideal.span_singleton_le_iff_mem, LocalInt.mem_maximalIdeal_iff]
  rw [← LocalInt.norm_coe]
  simpa using (norm_sq K).trans (by norm_num : (1:ℝ)/2 < 1)

private instance : Finite (LocalInt K ⧸ sq K) :=
  LocalInt.finite_quotient (by
    rw [sq, Ne, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero _ (by exact_mod_cast p.property.ne_zero))

private lemma sq_alog :
    alog p (LocalInt K ⧸ sq K) = 2 * finrank ℚ_[p] K := by
  let e := ModPow.equivOfExact p 2 (Ideal.Quotient.mk (sq K)).toAddMonoidHom
    Ideal.Quotient.mk_surjective (by
      intro x
      change Ideal.Quotient.mk _ x = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem,
        sq, Ideal.mem_span_singleton]
      simp only [nsmul_eq_mul, Nat.cast_pow]
      exact exists_congr (fun _ => eq_comm))
  have ft : FGP.tors p 2 (LocalInt K) = ⊥ := by
    apply le_bot_iff.mp
    exact (FGP.tors_le ..).trans_eq (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  rw [alog_congr p e.toEquiv.symm, FGP.alog_modPow, ft, alog_unique, add_zero]
  exact congrArg _ (LocalInt.finrank ℚ_[p] K)

private lemma alog_units {R k : Type*} [CommRing R] [Field k] [Finite R] [Finite k]
    (f : R →+* k) [IsLocalHom f] (hf : Surjective f) (ha : alog p kˣ = 0) :
    alog p Rˣ + alog p k = alog p R := by
  obtain ⟨s,hs⟩ := hf.hasRightInverse
  let g := f.toAddMonoidHom
  let a (x : g.ker × kˣ) : R := x.1.val + s x.2
  have e x : f (a x) = x.2 := by
    unfold a
    rw [map_add, hs, show f x.1.val = 0 from x.1.property, zero_add]
  have u x := isUnit_of_map_unit f (a x) (by rw [e]; exact Units.isUnit _)
  have b : Bijective (fun x => (u x).unit) := by
    constructor
    · rintro ⟨x,r⟩ ⟨y,t⟩ h
      have h' := congrArg (fun z : Rˣ => f z) h
      have : r = t := Units.ext ((e _).symm.trans (h'.trans (e _)))
      subst t
      exact Prod.ext (Subtype.ext (add_right_cancel (show a _ = a _ from Units.ext_iff.mp h))) rfl
    · intro z
      exact ⟨(⟨z.val - s (f z), by change f _ = 0; rw [map_sub, hs, sub_self]⟩,
        (z.isUnit.map f).unit), Units.ext (sub_add_cancel _ _)⟩
  rw [alog_congr p (Equiv.ofBijective _ b).symm, alog_prod, ha, add_zero]
  exact (alog_exact p (show Exact g.ker.subtype g from fun x => by simp)
    Subtype.val_injective hf).symm

private lemma sq_alog_units :
    alog p (LocalInt K ⧸ sq K)ˣ + localDeg ℚ_[p] K = 2 * finrank ℚ_[p] K := by
  let f : LocalInt K ⧸ sq K →+* LocalRes K := Ideal.Quotient.factor (sq_le K)
  have : IsLocalHom f := ⟨by
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact fun h => (isUnit_of_map_unit (residue _) _ h).map _⟩
  have c : Nat.card (LocalRes K) = p.val ^ localDeg ℚ_[p] K := by
    rw [card_localRes_eq_pow ℚ_[p] K, card_localRes_padic]
  rw [← sq_alog, ← alog_of_card p c]
  refine alog_units f (Ideal.Quotient.factor_surjective _) ?_
  apply padicValNat.eq_zero_of_not_dvd
  rw [Nat.card_units, c]
  intro h
  have h' : p.val ∣ p.val ^ localDeg ℚ_[p] K := dvd_pow_self _ (NeZero.ne _)
  exact p.property.not_dvd_one ((Nat.dvd_sub_iff_right
    (Nat.one_le_pow _ _ p.property.pos) h').mp h)

private abbrev U := Additive (LocalInt K)ˣ
private abbrev F := Additive Kˣ
private abbrev Q := Additive (LocalInt K ⧸ sq K)ˣ

private def red : U K →+ Q K :=
  (Units.map (Ideal.Quotient.mk _).toMonoidHom).toAdditive

private lemma red_surj : Surjective (red K) := by
  have : IsLocalHom (Ideal.Quotient.mk (sq K)) := ⟨fun x hx =>
    by apply isUnit_of_map_unit (residue _) _; exact hx.map (Ideal.Quotient.factor (sq_le K))⟩
  exact surjective_units_map_of_local_ringHom _ Ideal.Quotient.mk_surjective this

private def c (x : U K) : K := x.toMul.val

private lemma norm_c (x : U K) : ‖c K x‖ = 1 :=
  LocalInt.isUnit_iff.mp x.toMul.isUnit

private lemma near (x : U K) :
    red K x = 0 ↔ ‖c K x - 1‖ ≤ ‖(p : K)^2‖ := by
  change (red K x).toMul = 1 ↔ _
  rw [Units.ext_iff]
  change Ideal.Quotient.mk _ x.toMul.val = 1 ↔ _
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, sq, Ideal.mem_span_singleton,
    LocalInt.dvd_iff, ← LocalInt.norm_coe, ← LocalInt.norm_coe]
  simp [c]

private def lg : U K →+ K :=
  AddMonoidHom.mk' (fun x => ulog p (c K x)) fun x y =>
    ulog_mul p (isLogUnit_of_norm_one (norm_c K x)) (isLogUnit_of_norm_one (norm_c K y))

private lemma sq_ne : -(p : K)^2 ≠ 0 :=
  neg_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast p.property.ne_zero))

private lemma norm_lg {x : U K} (h : red K x = 0) :
    ‖lg K x‖ = ‖c K x - 1‖ :=
  ulog_norm p (((near K x).mp h).trans_lt (norm_sq K))

private def step : (red K).ker →+ LocalInt K :=
  AddMonoidHom.mk' (fun x => ⟨lg K x.val / -(p : K)^2, by
    change ‖_‖ ≤ 1
    rw [norm_div, div_le_one (norm_pos_iff.mpr (sq_ne K)), norm_neg, norm_lg K x.property]
    exact (near K _).mp x.property⟩) fun x y =>
      Subtype.ext (by
        change lg K (x.val + y.val) / _ = _ / _ + _ / _
        rw [map_add, add_div])

private lemma step_bij : Bijective (step K) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x h
    have h₁ : lg K x.val / -(p : K)^2 = 0 := congrArg Subtype.val h
    rw [div_eq_zero_iff, or_iff_left (sq_ne K), ← norm_eq_zero, norm_lg K x.property,
      norm_eq_zero, sub_eq_zero] at h₁
    exact Subtype.ext (Additive.toMul.injective (Units.ext (Subtype.ext h₁)))
  · intro y
    have h : ‖(y : K) * -(p : K)^2‖ ≤ ‖(p : K)^2‖ := by
      rw [norm_mul, norm_neg]
      exact mul_le_of_le_one_left (norm_nonneg _) y.property
    obtain ⟨x,hx,e⟩ := exists_ulog p (h.trans_lt (norm_sq K))
    have hh : ‖x‖ = 1 := by
      rw [← show ‖(1 : K)‖ = 1 by simp]
      apply LocalFld.norm_eq_of_close
      rw [dist_eq_norm, norm_one, hx]
      exact h.trans_lt ((norm_sq K).trans (by norm_num))
    let x' : LocalInt K := ⟨x,hh.le⟩
    have hx' : IsUnit x' := LocalInt.isUnit_iff.mpr hh
    refine ⟨⟨.ofMul hx'.unit, (near K _).mpr (hx.trans_le h)⟩, Subtype.ext ?_⟩
    exact (div_eq_iff (sq_ne K)).mpr e

private def up : LocalInt K ≃+ (red K).ker :=
  (AddEquiv.ofBijective (step K) (step_bij K)).symm

private lemma up_lg (x : LocalInt K) :
    lg K (up K x).val = (x : K) * -(p : K)^2 :=
  (div_eq_iff (sq_ne K)).mp
    (congrArg Subtype.val ((up K).symm_apply_apply x))

private def ord : F K →+ ℤ := (LocalFld.ord K).toAdditive

private def inclusion : U K →+ F K :=
  (Units.map (algebraMap (LocalInt K) K).toMonoidHom).toAdditive

private lemma inclusion_inj : Injective (inclusion K) := by
  intro x y e
  exact Additive.toMul.injective (Units.ext (Subtype.ext
    (congrArg (fun z : F K => z.toMul.val) e)))

private lemma inclusion_exact : Exact (inclusion K) (ord K) := fun x => by
  change x.toMul ∈ (LocalFld.ord K).ker ↔ _
  rw [LocalFld.ker_ord]
  rfl

private def addPi (π : F K) : U K × ℤ →+ F K :=
  (inclusion K).coprod (zmultiplesHom _ π)

private lemma addPi_bij (π : F K) (hπ : ord K π = 1) : Bijective (addPi K π) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨x,n⟩ (h : inclusion K x + n • π = 0)
    have := congrArg (ord K) h
    rw [map_add, (inclusion_exact K).apply_apply_eq_zero, map_zsmul, hπ, zero_add, zsmul_eq_mul,
      Int.cast_id, mul_one, map_zero] at this
    refine Prod.ext (inclusion_inj K ?_) this
    simpa [this] using h
  · intro y
    obtain ⟨x,h⟩ := (inclusion_exact K (y - ord K y • π)).mp (by simp [hπ])
    exact ⟨(x, ord K y), eq_sub_iff_add_eq.mp h⟩

private def inc (π : F K) : LocalInt K × ℤ →+ F K :=
  (addPi K π).comp (((red K).ker.subtype.comp (up K).toAddMonoidHom).prodMap (.id ℤ))

private lemma pi_index {A U F Q : Type} [AddCommGroup A] [AddCommGroup U] [AddCommGroup F]
    [AddCommGroup Q] (e : U × ℤ ≃+ F) (r : U →+ Q) (hr : Surjective r)
    (b : A → U) (hb : Injective b) (hex : Exact b r)
    (i : A × ℤ →+ F) (hi : ∀ x, i x = e (b x.1, x.2)) :
    Injective i ∧ Nonempty ((F ⧸ i.range) ≃ Q) := by
  let g := r.comp ((AddMonoidHom.fst _ _).comp e.symm.toAddMonoidHom)
  have hg : Surjective g := hr.comp (Prod.fst_surjective.comp e.symm.surjective)
  have h : i.range = g.ker := by
    ext y
    change (∃ x, i x = y) ↔ r (e.symm y).1 = 0
    simp_rw [hi]
    constructor
    · rintro ⟨x,rfl⟩
      rw [e.symm_apply_apply]
      exact hex.apply_apply_eq_zero _
    · intro h
      obtain ⟨x,hx⟩ := (hex _).mp h
      exact ⟨(x, (e.symm y).2), e.eq_symm_apply.mp (Prod.ext hx rfl)⟩
  rw [h]
  refine ⟨fun x y h => ?_, ⟨(QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv⟩⟩
  rw [hi, hi] at h
  have t := e.injective h
  exact Prod.ext (hb (congrArg Prod.fst t)) (Prod.mk.inj t).2

private lemma inc_index (π : F K) (hπ : ord K π = 1) :
    Injective (inc K π) ∧ Finite (F K ⧸ (inc K π).range) ∧
    alog p (F K ⧸ (inc K π).range) + localDeg ℚ_[p] K = 2 * finrank ℚ_[p] K := by
  obtain ⟨h, ⟨a⟩⟩ := pi_index (A := LocalInt K) (F := F K) (Q := Q K) (U := U K)
    (AddEquiv.ofBijective (addPi K π) (addPi_bij K π hπ)) (red K) (red_surj K)
    (fun x => (up K x).val) (Subtype.val_injective.comp (up K).injective) (fun y => by
      constructor
      · intro h
        obtain ⟨x,hx⟩ := (up K).surjective ⟨_,h⟩
        exact ⟨x,congrArg Subtype.val hx⟩
      · rintro ⟨x,rfl⟩; exact (up K x).property)
    (inc K π) (fun _ => rfl)
  rw [alog_congr p a]
  exact ⟨h, Finite.of_equiv _ a.symm, sq_alog_units K⟩

section prod
open PadicCompletion

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

private lemma prod_completion :
    ∃ e : (PadicCompletion p A × PadicCompletion p B) ≃ₗ[ℤ_[p]]
      PadicCompletion p (A × B),
      ∀ a b, e (of p a, of p b) = of p (a, b) := by
  let i := AddMonoidHom.inl A B
  let j := AddMonoidHom.inr A B
  let f := AddMonoidHom.fst A B
  let g := AddMonoidHom.snd A B
  let l := (PadicCompletion.map p i).coprod (PadicCompletion.map p j)
  let r := (PadicCompletion.map p f).prod (PadicCompletion.map p g)
  refine ⟨_root_.LinearEquiv.ofLinearMap l r ?_ ?_, fun a b => ?_⟩
  · have : i.comp f + j.comp g = AddMonoidHom.id _ := by ext <;> simp [i,f,j,g]
    have h := congrArg (PadicCompletion.map p) this
    rw [map_add_hom, map_comp, map_comp, PadicCompletion.map_id] at h
    exact h
  · apply LinearMap.ext
    rintro ⟨x,y⟩
    apply Prod.ext
    · change PadicCompletion.map p f (PadicCompletion.map p i x + PadicCompletion.map p j y) = x
      rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply _ _ y, ← map_comp,
        ← map_comp, show f.comp i = AddMonoidHom.id _ from rfl,
        show f.comp j = 0 from rfl]
      simp
    · change PadicCompletion.map p g (PadicCompletion.map p i x + PadicCompletion.map p j y) = y
      rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply _ _ y, ← map_comp,
        ← map_comp, show g.comp j = AddMonoidHom.id _ from rfl,
        show g.comp i = 0 from rfl]
      simp
  · change PadicCompletion.map p i _ + PadicCompletion.map p j _ = _
    simp [← map_add, i, j]

private lemma int_completion :
    ∃ e : ℤ_[p] ≃ₗ[ℤ_[p]] PadicCompletion p ℤ, ∀ z : ℤ, e z = of p z := by
  let f := LinearEquiv.funUnique Unit ℤ_[p] ℤ_[p]
  let g := LinearEquiv.funUnique Unit ℤ ℤ
  refine ⟨(f.symm.trans (piIntEquiv p Unit)).trans (mapEquiv p g.toAddEquiv), fun z => ?_⟩
  change PadicCompletion.map p _ (piIntEquiv p Unit (fun _ => z)) = _
  rw [piIntEquiv_cast p Unit (fun _ => z), map_of]
  rfl

private lemma free_completion [Module ℤ_[p] A] [Module.Free ℤ_[p] A]
    [Module.Finite ℤ_[p] A] :
    ∃ e : A ≃ₗ[ℤ_[p]] PadicCompletion p A, ∀ x, e x = of p x := by
  let f := (finBasis ℤ_[p] A).equivFun
  let g := LinearEquiv.ofBijective (ofₗ p) (of_pi_padicInt_bijective p (Fin (finrank ℤ_[p] A)))
  refine ⟨(f.trans g).trans (mapEquiv p f.symm.toAddEquiv), fun x => ?_⟩
  change PadicCompletion.map p _ (of p (f x)) = _
  rw [map_of]
  exact congrArg _ (f.symm_apply_apply _)
end prod

open PadicCompletion

theorem chart (π : Additive Kˣ) (hπ : (LocalFld.ord K π.toMul).toAdd = 1) :
    ∃ g : LocalInt K × ℤ_[p] →ₗ[ℤ_[p]] PadicCompletion p (Additive Kˣ),
      Injective g ∧ Finite (_ ⧸ g.range) ∧
      alog p (_ ⧸ g.range) + localDeg ℚ_[p] K = 2 * finrank ℚ_[p] K ∧
      g (0,1) = of p π ∧
      ∀ x : LocalInt K, ∃ y : Additive Kˣ, ‖y.toMul.val‖ = 1 ∧
        ulog p y.toMul.val = x.val * -(p : K)^2 ∧ g (x,0) = of p y := by
  obtain ⟨a,ha⟩ := int_completion (p := p)
  obtain ⟨b,hb⟩ := free_completion (p := p) (A := LocalInt K)
  obtain ⟨c,hc⟩ := prod_completion (p := p) (A := LocalInt K) (B := ℤ)
  let e := (b.prodCongr a).trans c
  let g := (PadicCompletion.map p (inc K π)).comp e.toLinearMap
  obtain ⟨i,j,k⟩ := inc_index K π hπ
  obtain ⟨I,J,L⟩ := index_congr p _ i j e g (fun _ => rfl)
  have hg (x) (z : ℤ) :
      g (x,z) = of p (inclusion K (up K x).val + z • π) := by
    change PadicCompletion.map p _ (c (b _, a _)) = _
    rw [ha, hb, hc, map_of]
    rfl
  refine ⟨g, I, J, by rw [L]; exact k, ?_, fun x => ?_⟩
  · simpa using hg 0 1
  · refine ⟨inclusion K (up K x).val, norm_c K _, up_lg K x, ?_⟩
    simpa using hg x 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends
