module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Rotor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree

/-! # The affine action of a cocycle and local lemmas for tour cocycles -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Topology Filter Common

open IsLocalRing

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

section
variable {H : Type} [Group H] {ρ : RepMat H ι R} {z : H → ι → M}

namespace Law

variable (h : Law ρ z)

/-- Affine action with convention so fixed points witness `z = post`. -/
def affine (h : Law ρ z) : H →* Equiv.Perm (ι → M) :=
  let f : H →* Function.End (ι → M) :=
    { toFun g x := act (ρ g) x - z g
      map_one' := funext fun x => by rw [map_one, one_act, h.one, sub_zero]; rfl
      map_mul' a b := funext fun x => by
        change act (ρ (a*b)) x - z (a*b) = act (ρ a) (act (ρ b) x - z b) - z a
        rw [h, map_mul, mul_act, act_sub]
        abel }
  Equiv.Perm.equivUnitsEnd.symm.toMonoidHom.comp f.toHomUnits

theorem affine_apply (g : H) (x : ι → M) :
    h.affine g x = act (ρ g) x - z g := rfl

theorem affine_fix (g : H) (x : ι → M) :
    h.affine g x = x ↔ z g = Patch.post ρ x g := by
  rw [affine_apply, Patch.post, sub_eq_iff_eq_add, add_comm, eq_sub_iff_add_eq, eq_comm]

theorem affine_fix_zero (g : H) :
    h.affine g 0 = 0 ↔ z g = 0 := by
  simp [affine_fix, Patch.post]

theorem eq_of_affine_eq {a b : H} (he : h.affine a = h.affine b) : z a = z b := by
  simpa [affine_apply] using DFunLike.congr_fun he 0

private theorem displacement (g : H) (x : ι → M) (n : ℕ) :
    h.affine (g ^ n) x - x =
      act (∑ i ∈ Finset.range n, ρ (g ^ i)) (h.affine g x - x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,map_mul,Equiv.Perm.mul_apply,Finset.sum_range_succ,add_act, ← ih,
      affine_apply h (g^n), affine_apply h (g^n), act_sub]
    abel


private theorem geom_unit [IsLocalRing R] (g : H)
    (hg : pushM (residue R) ρ g = 1) (n : ℕ) (hn : IsUnit (n : R)) :
    IsUnit (∑ i ∈ Finset.range n, ρ (g ^ i)) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  apply isUnit_of_map_unit (residue R)
  rw [RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det, map_sum]
  change IsUnit (∑ i ∈ Finset.range n, pushM (residue R) ρ (g ^ i))
  simp only [map_pow, hg, one_pow, Finset.sum_const, Finset.card_range]
  simpa using hn.map ((algebraMap (ResidueField R)
    (Matrix ι ι (ResidueField R))).comp (residue R))

/-- Elements acting trivially on residual coefficients have p-power order
on the finite affine target. -/
theorem affine_p_power [Finite M] [IsLocalRing R] (p : Primes) [Algebra ℤ_[p.val] R] :
    ∃ a : ℕ, ∀ g, pushM (residue R) ρ g = 1 → (h.affine g) ^ (p.val ^ a) = 1 := by
  obtain ⟨a,b,hb,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := Equiv.Perm (ι → M))).ne' p.val p.prop.ne_one
  have hu : IsUnit (b : ℤ_[p.val]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
      (p.prop.coprime_iff_not_dvd.mpr hb))
  refine ⟨a, fun g hg => ?_⟩
  rw [← map_pow]
  let t := g ^ (p.val ^ a)
  have htb : h.affine (t ^ b) = 1 := by
    rw [show t ^ b = g ^ Nat.card (Equiv.Perm (ι → M)) by rw [e,pow_mul], map_pow]
    exact pow_card_eq_one'
  have ht : pushM (residue R) ρ t = 1 := by unfold t; rw [map_pow,hg,one_pow]
  obtain ⟨u,eu⟩ := geom_unit t ht b (by simpa using hu.map (algebraMap _ R))
  refine Equiv.ext fun x => ?_
  change h.affine t x = x
  have hd := congrArg (act ((u⁻¹).val)) (h.displacement t x b)
  rwa [htb, Equiv.Perm.one_apply, sub_self, act_zero, ← eu, ← mul_act,
    u.inv_mul, one_act, eq_comm, sub_eq_zero] at hd

end Law
end

theorem Trail.smallThin_affine {ρ : RepMat G ι R} {z : G → ι → M}
    [Finite M] (ht : ∀ i j, Thin R (fun g => ρ g i j))
    (h : Trail ρ z) : SmallThin h.law.affine := by
  refine SmallThin.of_comp DFunLike.coe_injective ?_
  change SmallThin (fun g x => h.law.affine g x)
  refine SmallThin.pi fun x => ?_
  have hs := (Trail.post ht x).smallThin.comp₂ h.smallThin (fun v w => v + x - w)
  simpa [Patch.post, Law.affine_apply] using hs

section
variable {H : Type*} [Group H]

theorem decomp_mem {r : Γ →* H} (hr : IsLocallyConstant r) (K : Subgroup H) (q : Primes)
    (hi : ∀ t ∈ (ratPlace q).inertia, r t ∈ K)
    (hf : r (ratPlace q).arithFrob ∈ K) :
    ∀ g ∈ (ratPlace q).decomp, r g ∈ K := by
  rintro _ ⟨g,rfl⟩
  refine GalAbs.local_induction (P := fun t => r ((ratPlace q).loc t) ∈ K) g ?_ ?_ ?_ ?_
  · exact fun t ht => hi _ ⟨_,ht,rfl⟩
  · exact hf
  · intro _ _ hx hy
    rw [map_mul,map_mul]
    exact K.mul_mem hx hy
  · exact isOpen_compl_iff.mp ((hr.comp_continuous (ratPlace q).loc.continuous) (K : Set H)ᶜ)

theorem SmallThin.decAt_mem {r : G →* H} (hr : SmallThin r) (K : Subgroup H)
    {q : Tape} {f : G} (hf : Frob q f)
    (hi : ∀ t, Inertia q t → r t ∈ K) (he : r f ∈ K) :
    ∀ g, DecAt q g → r g ∈ K := by
  have h0 : r (frob q) ∈ K := by
    have h := hi _ hf
    rw [map_mul,map_inv] at h
    exact K.inv_mem_iff.mp ((K.mul_mem_cancel_left he).mp h)
  obtain ⟨σ,ht,hc⟩ := hr.exists_hom
  apply (ht.decAt_iff q (· ∈ K)).mpr
  filter_upwards [(ht.inertia_iff q (· ∈ K)).mp hi, (ht.test _ (· ∈ K)).mp h0]
    with n hn hf using decomp_mem (hc n) K (q n) hn hf

end

theorem Trail.of_inertia_frob_finite {ρ : RepMat G ι R} {z : G → ι → M} [Finite M]
    (ht : ∀ i j, Thin R (fun g => ρ g i j)) (h : Trail ρ z)
    {q : Tape} {f : G} (hf : Frob q f)
    (hi : ∀ t, Inertia q t → z t = 0) (he : z f = 0) :
    ∀ g, DecAt q g → z g = 0 := by
  intro g hg
  apply (h.law.affine_fix_zero g).mp
  exact (h.smallThin_affine ht).decAt_mem (MulAction.stabilizer _ 0) hf
    (fun t it => (h.law.affine_fix_zero _).mpr (hi t it)) ((h.law.affine_fix_zero _).mpr he) g hg



/-! ### Tau and tame relations -/

def tau (p : Primes) (q : Tape) : G := fun n => Brand.rotor p (q n)

theorem tau_apply (p : Primes) (q : Tape) (n : ℕ) :
    tau p q n = Brand.rotor p (q n) := rfl

theorem tau_inertia (p : Primes) (q : Tape) : Inertia q (tau p q) :=
  Eventually.of_forall fun _ => Brand.rotor_mem ..

variable {p : Primes} {q : Tape}

theorem Frob.inertia_left {f : G} (h : Frob q f) : Inertia q ((Patch.frob q)⁻¹ * f) := by
  apply Eventually.mono h
  intro n hn
  let σ := (ratPlace (q n)).arithFrob
  have hn' := (Subgroup.mem_normalizer_iff''.mp
    (ratPlace (q n)).arithFrob_mem_normalizer _).mp hn
  change σ⁻¹ * (f n * σ⁻¹) * σ ∈ _ at hn'
  change σ⁻¹ * f n ∈ (ratPlace (q n)).inertia
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using hn'

theorem Returning.modEq_one (h : Returning p q) (a : ℕ) :
    ∀ᶠ n in haze, (q n).val ≡ 1 [MOD p.val ^ a] := by
  have hc := Tight.continuous_finite (PadicInt.toZModPow (p := p.val) a)
  have he := (hc.continuousAt.tendsto.comp h).eventually
    (show ∀ᶠ y in 𝓝 (PadicInt.toZModPow a (1 : ℤ_[p.val])), y = 1 from by simp)
  refine he.mono fun n hn => (ZMod.natCast_eq_natCast_iff ..).mp ?_
  simpa using hn

section
variable {H : Type*} [Group H] {r : G →* H} (hr : SmallThin r)
  (hp : ∀ t, Inertia q t → ∃ a : ℕ, r t ^ (p.val ^ a) = 1)
include hr hp

theorem SmallThin.tau_pow (hq : Apart q (tape p)) {t : G} (ht : Inertia q t) :
    ∃ n : ℕ, r t = r (tau p q) ^ n := by
  obtain ⟨σ,hs,hc⟩ := hr.exists_hom
  have h0 := (hs.inertia_iff q (fun x => ∃ a : ℕ, x ^ (p.val ^ a) = 1)).mp hp
  obtain ⟨n, hn,hpn,htn,het,het'⟩ :=
    (hq.and (h0.and (ht.and ((hs t).and (hs (tau p q)))))).exists
  rw [← het, ← het']
  exact Brand.rotor_pow p (q n) hn (σ n) (hc n) hpn htn

theorem SmallThin.frob_mul (hq : Returning p q) {f t : G} (hf : Frob q f) (ht : Inertia q t) :
    r (f * t) = r (t * f) := by
  obtain ⟨σ,hs,hc⟩ := hr.exists_hom
  have h0 := (hs.inertia_iff q (fun x => ∃ a : ℕ, x ^ (p.val ^ a) = 1)).mp hp
  obtain ⟨a,ha⟩ := hp t ht
  suffices ∀ᶠ _ in haze, r (f * t) = r (t * f) from eventually_const.mp this
  filter_upwards [hq.moving.apart p, h0, hf.inertia_left, ht, hq.modEq_one a, hs f, hs t]
    with n hn hpn hfn htn he hef het
  have heq : r t ^ (q n).val = r t ^ 1 :=
    pow_eq_pow_iff_modEq.mpr (he.of_dvd (orderOf_dvd_of_pow_eq_one ha))
  rw [map_mul,map_mul]
  have hb := Brand.rotor_frob p (q n) hn (σ n) (hc n) hpn (f := f n) hfn htn
  rwa [map_mul,map_mul,map_pow,hef,het,heq,pow_one] at hb

end

/-! ### Trail local facts -/

section
variable [TopologicalSpace R] [Tight R]
variable {ρ : RepMat G ι R} {z : G → ι → M} {v : ι → M}

theorem Trail.eq_of_test (h : Trail ρ z) (u v : G)
    (ht : ∀ {N : Type} [AddCommGroup N] [Module R N] [Finite N]
      (x : G → ι → N), Trail ρ x → (∀ g, z g = 0 → x g = 0) → x u = x v) :
    z u = z v := by
  obtain ⟨D,hD,_,x,hx,rfl⟩ := h.stage Set.finite_empty
  have : Module.Finite R D := Module.Finite.iff_fg.mpr hD
  suffices x u = x v from congrArg (D.subtype ∘ ·) this
  funext i
  apply Tight.ext_finite R
  intro N _ _ _ f
  exact congrFun (ht _ (hx.map f) (fun g hg => by
    have e : x g = 0 := funext fun i => D.subtype_injective (congrFun hg i)
    rw [e]; exact funext fun _ => map_zero _)) i

theorem Trail.zero_of_test (h : Trail ρ z) (u : G)
    (ht : ∀ {N : Type} [AddCommGroup N] [Module R N] [Finite N]
      (x : G → ι → N), Trail ρ x → (∀ g, z g = 0 → x g = 0) → x u = 0) :
    z u = 0 := by
  rw [← h.law.one]
  exact h.eq_of_test _ _ fun x hx he => (ht x hx he).trans hx.law.one.symm

theorem Trail.of_inertia_frob (h : Trail ρ z) (hr : Light ρ)
    {f : G} (hf : Frob q f)
    (hi : ∀ t, Inertia q t → z t = 0) (he : z f = 0) :
    ∀ g, DecAt q g → z g = 0 :=
  fun g hg => h.zero_of_test g fun _ hx h0 =>
    hx.of_inertia_frob_finite hr.thin hf (fun _ ht => h0 _ (hi _ ht)) (h0 _ he) g hg

theorem Trail.spur_iff (h : Trail ρ z) (hr : Light ρ)
    {f : G} (hf : Frob q f) :
    Spur ρ z q v ↔
      (∀ t, Inertia q t → z t = Patch.post ρ v t) ∧ z f = Patch.post ρ v f := by
  refine ⟨fun hs => ⟨fun _ ht => hs _ ht.decAt, hs _ hf.decAt⟩, ?_⟩
  rintro ⟨hi,he⟩ g hg
  exact sub_eq_zero.mp ((h.sub (hr.post v)).of_inertia_frob hr hf
    (fun t ht => sub_eq_zero.mpr (hi t ht)) (sub_eq_zero.mpr he) g hg)

theorem Trail.spur_iff_inv (h : Trail ρ z) (hr : Light ρ)
    {f : G} (hf : Frob q f) :
    Spur ρ z q v ↔
      (∀ t, Inertia q t → z t = Patch.post ρ v t) ∧ z f⁻¹ = Patch.post ρ v f⁻¹ := by
  refine ⟨fun hs => ⟨fun _ ht => hs _ ht.decAt, hs _ hf.decAt.inv⟩, ?_⟩
  rintro ⟨hi,he⟩
  refine (h.spur_iff hr hf).mpr ⟨hi, ?_⟩
  have ez := h.law.mul_inv f
  rw [he] at ez
  exact add_right_cancel (ez.trans ((Law.post ρ v).mul_inv f).symm)

theorem Trail.spur_iff_quiet (h : Trail ρ z) (hr : Light ρ)
    {f : G} (hf : Frob q f) (hi : ∀ t, Inertia q t → ρ t = 1) :
    Spur ρ z q v ↔
      (∀ t, Inertia q t → z t = 0) ∧ z f = Patch.post ρ v f := by
  rw [h.spur_iff hr hf]
  exact and_congr_left' (forall_congr' fun t => imp_congr_right fun ht => by
    rw [Patch.post, hi t ht, one_act, sub_self])

theorem Trail.spur_iff_inv_quiet (h : Trail ρ z) (hr : Light ρ)
    {f : G} (hf : Frob q f) (hi : ∀ t, Inertia q t → ρ t = 1) :
    Spur ρ z q v ↔
      (∀ t, Inertia q t → z t = 0) ∧ z f⁻¹ = Patch.post ρ v f⁻¹ := by
  rw [h.spur_iff_inv hr hf]
  exact and_congr_left' (forall_congr' fun t => imp_congr_right fun ht => by
    rw [Patch.post, hi t ht, one_act, sub_self])

private theorem Trail.inertia_p_power [Finite M] (h : Trail ρ z) (hr : Light ρ)
    (p : Primes) [Algebra ℤ_[p.val] R] (hq : Moving q)
    (t : G) (ht : Inertia q t) : ∃ a : ℕ, (h.law.affine t) ^ (p.val ^ a) = 1 := by
  obtain ⟨a,ha⟩ := h.law.affine_p_power p
  exact ⟨a,ha t (hr.residue_eq_one (ht.blur_eq_one hq))⟩

variable [Algebra ℤ_[p.val] R]

theorem Trail.zero_of_tau (h : Trail ρ z) (hr : Light ρ) (hq : Moving q)
    (he : z (tau p q) = 0) {t : G} (ht : Inertia q t) : z t = 0 := by
  apply h.zero_of_test
  intro N _ _ _ x hx h0
  obtain ⟨n,hn⟩ := (hx.smallThin_affine hr.thin).tau_pow
    (hx.inertia_p_power hr p hq) (hq.apart p) ht
  rw [← hx.law.affine_fix_zero, hn]
  exact (MulAction.stabilizer (Equiv.Perm (ι → N)) (0 : ι → N)).pow_mem
    ((hx.law.affine_fix_zero _).mpr (h0 _ he)) n

theorem Trail.frob_mul (h : Trail ρ z) (hr : Light ρ) (hq : Returning p q)
    {f t : G} (hf : Frob q f) (ht : Inertia q t) : z (f * t) = z (t * f) :=
  h.eq_of_test _ _ fun _ hx _ => hx.law.eq_of_affine_eq
    ((hx.smallThin_affine hr.thin).frob_mul (hx.inertia_p_power hr p hq.moving) hq hf ht)

theorem Trail.ft (h : Trail ρ z) (hr : Light ρ) (hq : Returning p q)
    {f t : G} (hf : Frob q f) (ht : Inertia q t) :
    act (ρ f - 1) (z t) = act (ρ t - 1) (z f) := by
  have e := h.frob_mul hr hq hf ht
  rw [h.law,h.law] at e
  rw [sub_act,sub_act,one_act,one_act,sub_eq_sub_iff_add_eq_add]
  simpa only [add_comm] using e

end

/-! ### Ordinary tame relation -/

variable [TopologicalSpace R] [Tight R]

theorem Law.affine_lc {σ : RepMat Γ ι R} {z : Γ → ι → M}
    [Finite M] (h : Law σ z) (hc : Continuous σ) (hz : IsLocallyConstant z) :
    IsLocallyConstant h.affine := by
  let : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have := Tight.continuousSMul_finite R M
  have hx (x : ι → M) : IsLocallyConstant (fun g => h.affine g x) := by
    apply (IsLocallyConstant.iff_continuous _).mpr
    simp_rw [affine_apply]
    refine Continuous.sub (continuous_pi fun i => ?_) hz.continuous
    exact continuous_finsetSum _ (fun j _ => (hc.matrix_elem i j).smul continuous_const)
  exact (IsLocallyConstant.iff_eventually_eq _).mpr fun g =>
    (eventually_all.mpr fun x => (hx x).eventually_eq g).mono fun _ => Equiv.ext

theorem Law.frob_mul [Algebra ℤ_[p.val] R] {σ : RepMat Γ ι R} {z : Γ → ι → R}
    (h : Law σ z) (hc : Continuous σ) (hz : Continuous z)
    {q : Primes} (hq : q ≠ p)
    (hp : ∀ g ∈ (ratPlace q).inertia, ∃ n : ℕ, σ g ^ (p.val ^ n) = 1)
    {f t : Γ} (hf : (ratPlace q).arithFrob⁻¹ * f ∈ (ratPlace q).inertia)
    (ht : t ∈ (ratPlace q).inertia) :
    z (f * t) = z (t ^ q.val * f) := by
  funext i
  apply Tight.ext_finite R
  intro N _ _ _ k
  let : TopologicalSpace N := ⊥
  have : DiscreteTopology N := ⟨rfl⟩
  have := Tight.continuousSMul_finite R N
  have hl : IsLocallyConstant (fun g => k ∘ z g) :=
    (IsLocallyConstant.iff_continuous _).mpr (continuous_pi fun j =>
      (IsModuleTopology.continuous_of_linearMap k).comp ((continuous_apply j).comp hz))
  refine congrFun ((h.map k).eq_of_affine_eq
    (Brand.rotor_frob p q hq _ ((h.map k).affine_lc hc hl) ?_ hf ht)) i
  intro g hg
  obtain ⟨a,ha⟩ := (h.map k).affine_p_power p
  obtain ⟨b,hb⟩ := hp g hg
  refine ⟨b+a, ?_⟩
  rw [pow_add, pow_mul, ← map_pow]
  exact ha _ (by rw [pushM_apply, map_pow, hb]; exact (residue R).mapMatrix.map_one)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
