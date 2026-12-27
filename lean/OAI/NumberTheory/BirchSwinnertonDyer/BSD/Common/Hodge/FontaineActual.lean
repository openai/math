module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Fontaine.FontaineUnique
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Fundamental

/-!
# Existence in the standalone Fontaine criterion

Here we realize all the pins of the criterion on our chosen rings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open BSDSpec Fontaine Filter Topology

namespace Check

variable (p : Nat.Primes)
def leg (n : ℕ) : AInf p →+* Cp p :=
  (localSubring (Cp p)).subtype.comp (AInf.leg n)

variable {p}

lemma leg_bound (a : AInf p) (n) : ‖leg p n a‖ ≤ 1 :=
  (AInf.leg n a).property

lemma leg_teich (n : ℕ) (x : TiltInt p) :
    leg p n (AInf.teich x) = Tilt.coord n x :=
  AInf.phi_inv_teich_coord n x

lemma compatible_teich (x : TiltInt p) :
    Compatible p (fun n => leg p n (AInf.teich x)) :=
  ⟨leg_bound _ _, fun n => by dsimp only; rw [leg_teich,leg_teich,Tilt.coord_succ_pow]⟩

lemma get_teich (x : ℕ → Cp p) (hx : Compatible p x) :
    ∃ y : TiltInt p, ∀ n, leg p n (AInf.teich y) = x n := by
  obtain ⟨y,hy⟩ := Tilt.exists_coord x hx.2
  have hn : ‖y‖ ≤ 1 := by
    rw [← Tilt.norm_sharp]
    change ‖Tilt.coord 0 y‖ ≤ 1
    rw [hy]; exact hx.1
  exact ⟨⟨y,hn⟩, fun n => (leg_teich ..).trans (hy n)⟩

lemma detect (a : AInf p) (h : ∀ n, ‖leg p n a‖ ≤ ‖(p : Cp p)‖) :
    (p : AInf p) ∣ a := by
  rw [← AInf.red_eq_zero]
  obtain ⟨b,hb⟩ := AInf.teich_mod a
  have hp : ‖(p : Cp p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Cp p)),norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hd (m n : ℕ) : ‖Tilt.coord n (AInf.red a).val‖ ≤ ‖(p : Cp p)‖^(m+1) := by
    induction m generalizing n with
    | zero =>
      rw [zero_add,pow_one,← leg_teich,← sub_sub_self a (AInf.teich _),
        hb,map_sub,map_mul,map_natCast,sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h n) ?_)
      rw [norm_neg,norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (leg_bound ..)
    | succ m ih =>
      rw [← Tilt.coord_succ_pow,norm_pow]
      refine (pow_le_pow_left₀ (norm_nonneg _) (ih (n+1)) _).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (norm_nonneg _) hp.le
        ((show m+1+1 ≤ (m+1)*2 by omega).trans (Nat.mul_le_mul_left _ p.2.two_le))
  apply Subtype.ext
  change (AInf.red a).val = 0
  rw [← norm_le_zero_iff,← Tilt.norm_sharp]
  refine ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp) ?_
  exact Eventually.of_forall fun m => (hd m 0).trans
    (pow_le_pow_of_le_one (norm_nonneg _) hp.le m.le_succ)

variable (p)

def source : Fontaine.Source p where
  C := Cp p
  complete := inferInstance
  emb := algebraMap _ _
  isometry := by
    refine isometry_iff_dist_eq.mpr fun x y => ?_
    rw [dist_eq_norm,← map_sub,norm_algebraMap',dist_eq_norm]
  dense := Cp.denseRange p
  A := AInf p
  adic := inferInstance
  leg := leg p
  integral := leg_bound
  detect := detect
  leg_surj x hx := by
    obtain ⟨a,h⟩ := AInf.leg_surjective p 0 ⟨x,hx⟩
    exact ⟨a, congrArg Subtype.val h⟩
  lift x hx := by
    obtain ⟨_,h⟩ := get_teich x hx
    exact ⟨_,h⟩
  digit a := ⟨_,compatible_teich _,AInf.teich_mod a⟩

open BDR

abbrev plusRing := (BDR.plus p).toSubring
abbrev xip := algebraMap _ (BDRPlus p) (AInf.xi p 0)
abbrev xi := algebraMap _ (BDR p) (AInf.xi p 0)

@[no_expose] def plusIso : BDRPlus p ≃+* plusRing p :=
  let f := (algebraMap (BDRPlus p) (BDR p)).codRestrict (plusRing p) fun x => ⟨x,rfl⟩
  RingEquiv.ofBijective f
    ⟨fun _ _ h => BDRPlus.inj p (congrArg Subtype.val h), fun x => by
      obtain ⟨_,h⟩ := (mem_plus p _).mp x.property
      exact ⟨_,Subtype.ext h⟩⟩

lemma val_plusIso (x) : (plusIso p x).val = algebraMap _ _ x := by rfl

def θ : plusRing p →+* Cp p where
  toFun x := residue x.val
  map_one' := residue_one p
  map_zero' := map_zero residue
  map_mul' x y := residue_mul x.property y.property
  map_add' _ _ := map_add residue _ _

lemma θ_plusIso (x) : θ p (plusIso p x) = BDRPlus.θ x := residue_plus _

def xip' : plusRing p := ⟨xi p, ainf_mem_plus p _⟩

lemma plusIso_xi : plusIso p (xip p) = xip' p := Subtype.ext rfl

lemma ker_θ (x) : θ p x = 0 ↔ xip' p ∣ x := by
  obtain ⟨x,rfl⟩ := (plusIso p).surjective x
  rw [θ_plusIso,← plusIso_xi,map_dvd_iff,← Ideal.mem_span_singleton,
    xip,BDRPlus.span_xi,BDRPlus.mem_maximalIdeal_iff]

lemma complete_plus :
    IsAdicComplete (Ideal.span {xip' p}) (plusRing p) := by
  have h := IsAdicComplete.congr_ringEquiv (Ideal.span {xip p}) (plusIso p)
  rw [Ideal.map_span,Set.image_singleton,plusIso_xi,xip,BDRPlus.span_xi] at h
  exact h.mpr inferInstance

lemma xi_ne : xi p ≠ 0 := by
  rw [xi,Ne,map_eq_zero_iff _ (ainf_injective p)]
  exact AInf.xi_ne_zero p 0

private lemma ratio {x y : BDRPlus p} (h : y ∣ x)
    (hy : algebraMap _ (BDR p) y ≠ 0) :
    algebraMap _ _ x / algebraMap _ _ y ∈ plus p := by
  obtain ⟨z,rfl⟩ := h
  rw [map_mul,mul_div_cancel_left₀ _ hy]
  exact ⟨_,rfl⟩

lemma xi_div_t : xi p / t p ∈ plus p :=
  ratio p (BDRPlus.t_associated_xi p).dvd (t_ne_zero p)

lemma t_div_xi : t p / xi p ∈ plus p :=
  ratio p (BDRPlus.t_associated_xi p).symm.dvd (xi_ne p)

lemma fil_iff (x) (n : ℕ) : x ∈ fil p n ↔ x / xi p ^ n ∈ plus p := by
  rw [mem_fil,zpow_natCast]
  constructor <;> intro h
  · have h' := (plus p).mul_mem h ((plus p).pow_mem (t_div_xi p) n)
    rwa [div_pow,← mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero n (t_ne_zero p))] at h'
  · have h' := (plus p).mul_mem h ((plus p).pow_mem (xi_div_t p) n)
    rwa [div_pow,← mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero n (xi_ne p))] at h'

lemma invert (x : BDR p) : ∃ n : ℕ, xi p ^ n * x ∈ plus p := by
  obtain ⟨i,h⟩ := exists_fil x
  let n := (-i).toNat
  have ht := fil_anti p (show -(n : ℤ) ≤ i by unfold n; omega) h
  rw [mem_fil,zpow_neg,zpow_natCast,div_inv_eq_mul] at ht
  have hd := (plus p).mul_mem ht ((plus p).pow_mem (xi_div_t p) n)
  rw [div_pow,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero n (t_ne_zero p)),mul_comm] at hd
  exact ⟨_,hd⟩

lemma approx (x : BDR p) (hx : x ∈ plus p) (n : ℕ) :
    ∃ (m : ℕ) (a : AInf p), (x - algebraMap _ _ a / p^m) / xi p ^ n ∈ plus p := by
  obtain ⟨x,rfl⟩ := (mem_plus ..).mp hx
  obtain ⟨m,a,y,hy⟩ := BDRPlus.approx x n
  have he := congrArg (algebraMap _ (BDR p)) hy
  rw [map_sub,map_mul,map_pow,map_natCast,map_mul,map_pow,
    ← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,← xi] at he
  have hp : (p : BDR p)^m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero)
  refine ⟨m,a,?_⟩
  rw [← mul_div_cancel_left₀ (algebraMap _ (BDR p) x) hp,
    ← sub_div,he,div_right_comm,mul_div_cancel_left₀ _ (pow_ne_zero n (xi_ne p)),div_eq_mul_inv]
  apply (plus p).mul_mem ⟨_,rfl⟩
  rw [← map_natCast (algebraMap (PadicAlgCl p) (BDR p)),← map_pow,← map_inv₀]
  exact (plus p).algebraMap_mem _

def u := AInf.phi.symm (AInf.u p)

lemma u_pow : u p ^ (p : ℕ) = AInf.u p := by
  rw [u,← map_pow,← AInf.phi_u,RingEquiv.symm_apply_apply]

lemma xi_eq : AInf.xi p 0 = ∑ i ∈ Finset.range p, u p ^ i := by
  rw [AInf.xi,zero_sub,zpow_neg_one,u]
  rfl

lemma leg_u (n) : leg p n (u p) = algebraMap _ (Cp p) (zeta p (n+1)) := by
  rw [← epsilon_coord, ← leg_teich, ← AInf.u]
  change (AInf.leg n _).val = (AInf.leg ((n+1:ℕ):ℤ) _).val
  rw [AInf.leg_apply,AInf.leg_apply,Nat.cast_add,Nat.cast_one,neg_add,zpow_add,zpow_neg_one]
  rfl

private lemma jet {K : Type} [Field K] (x : K) (n : ℕ) :
    logJet (n+1) x = -∑ i ∈ Finset.range n, (1-x)^(i+1)/(i+1 : K) := by
  rw [logJet,Finset.sum_range_succ',Nat.cast_zero,Ring.inverse_zero,mul_zero,zero_mul,
    add_zero,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ _ (i+1),Ring.inverse_eq_inv,Nat.cast_add,Nat.cast_one,
    show 1 - x = (-1)*(x-1) by ring,mul_pow,div_eq_mul_inv]
  ring

lemma log (n : ℕ) :
    (t p + ∑ i ∈ Finset.range n,
      (1 - algebraMap _ (BDR p) (u p) ^ (p : ℕ))^(i+1)/(i+1 : BDR p)) /
      xi p ^ (n+1) ∈ plus p := by
  have h := BDRPlus.log_spec (BDRPlus.θ_u p) (n+1)
  rw [← BDRPlus.t, ← BDRPlus.span_t,Ideal.span_singleton_pow,Ideal.mem_span_singleton,
    ← mem_fil_nat,fil_iff,map_sub,← BDR.t,map_logJet (natUnits ℚ_[p]),
    ← IsScalarTower.algebraMap_apply,jet,sub_neg_eq_add] at h
  simp only [← map_pow _ (u p), u_pow]
  exact h

abbrev dpRing := (divided p).toSubring
abbrev aRing := (acris p).toSubring

lemma aComplete : IsAdicComplete (Ideal.span {(p : aRing p)}) (aRing p) := by
  let f := (algebraMap (ACris p) (BDR p)).codRestrict (aRing p) (ACris.mem p)
  let e := RingEquiv.ofBijective f ⟨fun _ _ h => ACris.inj p (congrArg Subtype.val h),
    fun x => by
      obtain ⟨_,h⟩ := (mem_acris_iff ..).mp x.property
      exact ⟨_,Subtype.ext h⟩⟩
  have h := IsAdicComplete.congr_ringEquiv (Ideal.span {(p : ACris p)}) e
  rw [Ideal.map_span,Set.image_singleton,map_natCast] at h
  exact h.mpr inferInstance

lemma envelope : IsEnvelope p (plusRing p) (algebraMap (AInf p) _)
    (xi p) (dpRing p) (aRing p) where
  divided := by
    have e : Set.range (algebraMap (AInf p) (BDR p)) =
        (algebraMap (AInf p) (BDR p)).range := rfl
    rw [dpRing,divided,Algebra.adjoin_eq_ring_closure,Subring.closure_union,
      e,Subring.closure_eq]
    rfl
  completion := aComplete p
  incl _ hx := divided_le_acris p hx
  density := by
    rw [aRing,dpRing, ← raw_dpExp, ← env_dpExp]
    intro x hx n
    obtain ⟨y,hy,h⟩ := (dpExp p).mem_env.mp hx n
    refine ⟨y,hy,(dpExp p).divide_env ?_ h⟩
    exact ((dpExp p).env p).sub_mem hx ((dpExp p).raw_le_env hy)
  strict := by
    rw [aRing,dpRing,← raw_dpExp, ← env_dpExp]
    intro x hx hd
    have he : p*x / (p : BDR p)^1 = x := by
      rw [pow_one,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr p.2.ne_zero)]
    rw [← he]
    exact (dpExp p).divide_raw hd ((dpExp p).mem_modWide.mpr
      (by rw [he]; exact (dpExp p).env_le_wide hx))
  formula x := by
    change x ∈ acris p ↔ _
    simp only [mem_acris,mem_dpHat,fil_iff]
    rfl

abbrev cRing := (cris p).toSubring

def frob : cRing p →+* cRing p where
  toFun x := ⟨phi x.val, phi_mem_cris x.property⟩
  map_one' := Subtype.ext phi_one
  map_zero' := Subtype.ext (map_zero phi)
  map_add' _ _ := Subtype.ext (map_add phi _ _)
  map_mul' x y := Subtype.ext
    (phi_mul (cris_le_st p x.property) (cris_le_st p y.property))

lemma phi_f (a : AInf p) (h : Compatible p (fun n => leg p n a)) :
    phi (algebraMap _ (BDR p) a) = algebraMap _ _ a ^ (p : ℕ) := by
  obtain ⟨x,hx⟩ := get_teich _ h
  have he : AInf.teich x = a := (source p).leg_injective hx
  rw [phi_ainf,←he,AInf.phi_teich,TiltInt.phi_apply,map_pow,map_pow]

lemma ι_int (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) :
    algebraMap _ (BDR p) (algebraMap _ (PadicAlgCl p) x) ∈
      (algebraMap (AInf p) (BDR p)).range := by
  let y : ℤ_[p] := ⟨x,hx⟩
  refine ⟨algebraMap _ _ y,?_⟩
  rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p]]
  rfl

lemma θ_ι (x : PadicAlgCl p) :
    residue (algebraMap _ (BDR p) x) = algebraMap _ _ x := by
  rw [IsScalarTower.algebraMap_apply _ (BDRPlus p),residue_plus,AlgHom.commutes]

lemma leg_zero (a) : leg p 0 a = (AInf.θ a).val := by
  change (AInf.leg _ a).val = _
  rw [AInf.leg_apply,Nat.cast_zero,neg_zero,zpow_zero]
  rfl

lemma θ_f (a : AInf p) : residue (algebraMap _ (BDR p) a) = leg p 0 a := by
  rw [IsScalarTower.algebraMap_apply _ (BDRPlus p),residue_plus,BDRPlus.θ_ainf, leg_zero]

lemma ker_leg (a) : leg p 0 a = 0 ↔ AInf.xi p 0 ∣ a := by
  rw [leg_zero, ← AInf.θ_eq_zero]
  exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

lemma leg_gal (g : Gp p) (a : AInf p) (n) (x : PadicAlgCl p) :
    dist (leg p n (g • a)) (algebraMap _ _ (g x)) =
      dist (leg p n a) (algebraMap _ _ x) := by
  rw [← Cp.smul_algebraMap]
  have h : leg p n (g • a) = g • leg p n a :=
    congrArg Subtype.val (AInf.leg_smul n g a)
  rw [h]
  exact (isometry_smul (Cp p) g).dist_eq _ _

lemma mem_cris_flip (x : BDR p) :
    x ∈ cRing p ↔ ∃ n : ℕ, t p ^ n * x ∈ aRing p := by
  rw [cRing,aRing]
  refine (mem_cris x).trans (exists_congr fun n => ?_)
  rw [mul_comm]
  rfl

lemma t_acris : t p ∈ aRing p :=
  ACris.algebraMap_t p ▸ ACris.mem p _

end Check

open BDR

/-- The standalone criterion is realized on the nose. -/
def fontaine (p : Nat.Primes) : Fontaine p (zeta p) where
  toSource := Check.source p
  D := BDR p
  plus := Check.plusRing p
  ι := algebraMap _ _
  ι_plus x := (plus p).algebraMap_mem x
  f := algebraMap (AInf p) _
  injective := ainf_injective p
  ι_int := Check.ι_int p
  f_plus := ainf_mem_plus p
  u := Check.u p
  leg_u := Check.leg_u p
  ξ := AInf.xi p 0
  ξ_eq := Check.xi_eq p
  ξ_ne := Check.xi_ne p
  ker_leg := Check.ker_leg p
  θ := Check.θ p
  θ_ι x := Check.θ_ι p x
  θ_f x := Check.θ_f p x
  ker_θ := Check.ker_θ p
  plus_adic := Check.complete_plus p
  approx := Check.approx p
  invert := Check.invert p
  t := t p
  t_ne := t_ne_zero p
  log := Check.log p
  gal := MulSemiringAction.toRingHom _ _
  gal_plus g _ hx := smul_mem_plus g hx
  gal_ι := smul_algebraMap
  gal_f g a := ⟨_, smul_ainf g a, Check.leg_gal p g a⟩
  dp := Check.dpRing p
  acris := Check.aRing p
  envelope := Check.envelope p
  cris := Check.cRing p
  mem_cris := Check.mem_cris_flip p
  φ := phi
  φ_cris := ⟨Check.frob p, fun _ => rfl⟩
  φ_acris _ := phi_mem_acris
  φ_f := Check.phi_f p
  φ_t := ⟨Check.t_acris p, phi_t p⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
