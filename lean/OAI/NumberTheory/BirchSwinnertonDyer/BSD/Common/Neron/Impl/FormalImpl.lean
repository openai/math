module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Congruence.Congruence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Log
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FormalBase

/-!
# Contact at zero and the formal exponential

Calculus for the contact maps. Via the square-zero logarithm we identify
the layer between depths n and m ≤ 2n with Lie mod p^(m−n) on smooth groups. Over complete local rings we construct the formal logarithm
and show bijectivity by successive approximation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Neron.Impl

open GS hiding mk
open Congruence CategoryTheory
open scoped TensorProduct
variable {R S : Type} [CommRing R] [CommRing S] (G : GS R) (p : Nat.Primes)
    {k m n : ℕ}

lemma eval_apply (h : m ≤ 2*n) (x : DualNumber R) :
    evalPow p n m h x = mk (p.val : R) m (x.fst + x.snd * (p.val : R)^n) := by
  simp [evalPow, DualNumber.lift_apply_apply, mk]

lemma contact_def (h : m ≤ 2*n) (z : G.Lie) :
    G.contact p n m h z = G.map _ (evalPow p n m h).comp_algebraMap z.val := rfl

lemma contact_nsmul (h : m ≤ 2*n) (z : G.Lie) :
    G.contact p n m h (p.val • z) = G.contact p (n+1) m (by omega) z := by
  rw [contact_def, contact_def, ← Nat.cast_smul_eq_nsmul R, Lie.smul_val, map_map]
  apply G.map_congr
  apply RingHom.ext; intro x
  simp [eval_apply, pow_succ]
  ring

lemma contact_proj (h : m ≤ 2*n) (hk : k ≤ m) (z : G.Lie) :
    proj G (p.val : R) hk (G.contact p n m h z) = G.contact p n k (hk.trans h) z := by
  rw [contact_def, contact_def, proj, map_map]
  apply G.map_congr
  exact RingHom.ext fun x => by
    change pi (p.val : R) hk (evalPow p n m h x) = evalPow p n k (hk.trans h) x
    rw [eval_apply, eval_apply]; rfl

lemma contact_zero (h : m ≤ 2*n) (hm : m ≤ n) (z : G.Lie) :
    G.contact p n m h z = 0 := by
  rw [contact_def]
  have a : (evalPow p n m h).toRingHom = (mk (p.val : R) m).comp (DualNum.proj R) :=
    RingHom.ext fun x => by
      rw [RingHom.comp_apply, DualNum.proj_apply]
      change evalPow _ _ _ _ _ = _
      rw [eval_apply, map_add, map_mul, (mk_eq_zero _ _ _).mpr (pow_dvd_pow _ hm)]
      ring
  calc
    _ = red G (p.val : R) m (G.map (DualNum.proj R) rfl z.val) :=
      (G.map_map_eq a.symm z.val).symm
    _ = _ := by erw [z.reduce_eq_zero, map_zero]

variable {G p} in
lemma isFormalLog_app {x} {z} (hx : G.IsFormalLog p n x z) {H : GS R} (u : G ⟶ H) :
    H.IsFormalLog p n (u.app _ x) (u.lie z) := by
  intro k
  have h := congrArg (u.app _) (hx k)
  simp only [contact_def, reducePow, u.naturality, map_nsmul] at h
  rw [map_nsmul]
  exact h

def modmap (f : R →+* S) (m : ℕ) : TruncRing p m R →+* TruncRing p m S :=
  Ideal.quotientMap _ f (by rw [Ideal.span_singleton_le_iff_mem]; simp)

lemma contact_bc (h : m ≤ 2*n) (f : R →+* S) (z : G.Lie) :
    (G.bc f).contact p n m h (G.lieBaseChange f z) =
      G.map (modmap p f m) rfl (G.contact p n m h z) := by
  rw [contact_def, contact_def]
  change G.map _ _ (G.map _ _ _) = _
  rw [map_map, map_map]
  apply G.map_congr
  exact RingHom.ext fun x => by
    change evalPow _ _ _ h _ = modmap p f m (evalPow _ _ _ h _)
    rw [eval_apply, eval_apply]
    change mk (p.val : S) m (f x.fst + f x.snd * _) = mk (p.val : S) m (f _)
    simp

variable {G p} in
lemma isFormalLog_bc {x} {z} (hx : G.IsFormalLog p n x z) (f : R →+* S) :
    (G.bc f).IsFormalLog p n (G.map f rfl x) (G.lieBaseChange f z) := by
  intro k
  rw [contact_bc, ← hx k]
  erw [← map_nsmul]
  rw [reducePow, reducePow, map_map]
  exact G.map_map _ _ _ _ _

private lemma e_apply (e : DualNumber R →ₐ[R] R) (x : DualNumber R) :
    e x = x.fst + x.snd * e DualNumber.eps := by
  let a := algebraMap R (DualNumber R)
  have h : a x.fst + a x.snd * DualNumber.eps = x := by ext <;> simp [a]
  simpa [a] using congrArg e h.symm

lemma isFormalLog_tangent (n : ℕ) (e : DualNumber R →ₐ[R] R) (z : G.Lie) :
    G.IsFormalLog p n (p.val ^ n • G.map e.toRingHom e.comp_algebraMap z.val)
      (e DualNumber.eps • z) := by
  intro k
  have h : p.val^(n+k) • z.val = ((p.val : R)^(n+k) • z).val := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact (map_nsmul (Lie.valHom G) _ _).symm
  rw [← mul_smul, mul_comm (p.val ^ k), ← pow_add, ← map_nsmul, h, Lie.smul_val, contact_def, Lie.smul_val]
  rw [reducePow, map_map, map_map, map_map]
  apply G.map_congr
  exact RingHom.ext fun x => by
    change mk (p.val : R) _ (e _) = evalPow _ _ _ (Nat.sub_le _ 1) _
    rw [e_apply, eval_apply]
    congr 1
    simp only [DualNum.scale_fst, DualNum.scale_snd]
    ring

section Layer
variable (t : R)

def gen (h : n ≤ m) : I t h := ⟨mk t m (t^n), (mk_eq_zero t (t^n) n).mpr dvd_rfl⟩

def genMap (h : n ≤ m) : R →ₗ[R] I t h := LinearMap.toSpanSingleton _ _ (gen t h)

lemma genMap_val (h : n ≤ m) (x : R) : (genMap t h x).val = mk t m (t^n*x) := by
  rw [mul_comm, map_mul]
  exact Algebra.smul_def x _

lemma genMap_surjective (h : n ≤ m) : Function.Surjective (genMap t h) := by
  rintro ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := mk_surjective t m x
  obtain ⟨z,rfl⟩ := (mk_eq_zero t y n).mp hx
  exact ⟨z,Subtype.ext (genMap_val ..)⟩

variable (ht : IsRegular t)

include ht in
lemma genMap_ker (h : n ≤ m) :
    LinearMap.ker (genMap t h) = modulus t (m-n) := by
  ext x
  rw [LinearMap.mem_ker, ← Subtype.coe_inj, genMap_val]
  change mk t m _ = 0 ↔ _
  rw [mk_eq_zero, Ideal.mem_span_singleton, show t^m = t^n * t^(m-n) by rw [← pow_add]; congr; omega]
  exact (ht.pow n).left.dvd_cancel_left

def genEquiv (ht : IsRegular t) (h : n ≤ m) : O t (m-n) ≃ₗ[R] I t h :=
  Submodule.quotEquivOfEq _ _ (genMap_ker t ht h).symm ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective _ (genMap_surjective t h)

lemma genEquiv_mk_one (h : n ≤ m) :
    genEquiv t ht h (mk _ _ 1) = gen t h :=
  one_smul R _

abbrev lattice (n : ℕ) : Submodule R G.Lie := modulus t n • ⊤

def tensorEquiv (ht : IsRegular t) (h : n ≤ m) :
    (G.Lie ⧸ lattice G t (m-n)) ≃ₗ[R] (I t h ⊗[R] G.Lie) :=
  (TensorProduct.quotTensorEquivQuotSMul _ _).symm ≪≫ₗ
    TensorProduct.congr (genEquiv t ht h) (LinearEquiv.refl _ _)

lemma tensorEquiv_mk (h : n ≤ m) (z) :
    tensorEquiv G t ht h (Submodule.Quotient.mk z) = gen t h ⊗ₜ z := by
  rw [tensorEquiv, LinearEquiv.trans_apply, ← genEquiv_mk_one t ht h]
  rw [TensorProduct.quotTensorEquivQuotSMul_symm_mk, TensorProduct.congr_tmul]
  rfl

variable [G.IsSmooth]

/-- Canonical identification of the layer from n to m with a Lie quotient. -/
def chart (ht : IsRegular t) (h : n ≤ m) (hm : m ≤ 2*n) :
    (G.Lie ⧸ lattice G t (m-n)) ≃+ (proj G t h).ker :=
  (tensorEquiv G t ht h).toAddEquiv.trans (layer G t h hm).symm

end Layer

variable [G.IsSmooth] (hp : IsRegular (p.val : R))

lemma chart_mk (h : n ≤ m) (hm : m ≤ 2*n) (z) :
    (chart G _ hp h hm (Submodule.Quotient.mk z)).val = G.contact p n m hm z := by
  rw [chart, layer, AddEquiv.trans_apply, AddEquiv.symm_trans_apply]
  rw [AddEquiv.addSubgroupCongr_symm_apply]
  change ((G.sqLog _ (I_sq (p.val : R) h hm)).symm
    (tensorEquiv G _ hp h (Submodule.Quotient.mk z))).val = _
  rw [tensorEquiv_mk, sqLog_symm_tmul, contact_def]
  apply G.map_congr
  exact RingHom.ext fun x => by
    rw [DualNum.evalSq_apply]
    change _ = evalPow _ _ _ hm x
    rw [eval_apply, map_add, map_mul]
    rfl

include hp

lemma contact_eq_iff (h : n ≤ m) (hm : m ≤ 2*n) (z w) :
    G.contact p n m hm z = G.contact p n m hm w ↔
    z - w ∈ lattice G (p.val : R) (m-n) := by
  rw [← chart_mk G p hp h hm, ← chart_mk G p hp h hm, Subtype.coe_inj,
    (chart G _ hp h hm).injective.eq_iff, Submodule.Quotient.eq]

lemma exists_contact (h : n ≤ m) (hm : m ≤ 2*n) (x)
    (hx : proj G (p.val : R) h x = 0) : ∃ z, x = G.contact p n m hm z := by
  obtain ⟨v,hv⟩ := (chart G _ hp h hm).surjective ⟨x,hx⟩
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact ⟨z,(congrArg Subtype.val hv.symm).trans (chart_mk ..)⟩

end BSD.Common.Neron.Impl

namespace BSD.Common.Neron.Impl

open GS hiding mk
open Congruence

variable {R : Type} [CommRing R] (G : GS R) (p : Nat.Primes) {k m n : ℕ}

local notation "t" => (p.val : R)
local notation "L" => lattice G (p.val : R)

lemma mem_lattice (z : G.Lie) : z ∈ L n ↔ ∃ w, p.val^n • w = z := by
  rw [lattice, modulus, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists,
      ← Nat.cast_pow]
  simp only [Submodule.mem_top, true_and, Nat.cast_smul_eq_nsmul]

lemma lattice_anti : Antitone L := fun _ _ h => Submodule.smul_mono (modulus_anti t h) le_rfl

variable [G.IsSmooth] [FormalBase p R]

attribute [local instance] FormalBase.complete

private lemma coord_lim (n : ℕ) (x : ℕ → R)
    (h : ∀ k, mk t (n+k) (x (k+1)) = mk t (n+k) (x k)) :
    ∃ y, ∀ k, mk t (n+k) y = mk t (n+k) (x k) := by
  let i k := Polynomial.eval₂RingHom (mk t (n+k)) (mk t (n+k) (x k))
  obtain ⟨j,hj⟩ := hom_lim t n i (fun k => Polynomial.ringHom_ext
    (fun a => by simp [i]; rfl) (by simp [i]; exact h k))
  exact ⟨j Polynomial.X, fun k => by simpa [i] using DFunLike.congr_fun (hj k) Polynomial.X⟩

private lemma coord_zero (x : R) (h : ∀ k, t^k ∣ x) : x = 0 := by
  refine IsHausdorff.haus (I:=Ideal.span {t}) inferInstance x (fun k => ?_)
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact h k

omit [G.IsSmooth] [FormalBase p R] in
private lemma mem_lattice_coord {ι : Type} (e : G.Lie ≃ₗ[R] (ι → R)) (z : G.Lie) :
    z ∈ L n ↔ ∀ i, t^n ∣ e z i := by
  rw [mem_lattice]
  simp_rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow]
  constructor
  · rintro ⟨w,rfl⟩ i
    rw [map_smul]
    exact ⟨_,rfl⟩
  · intro h
    choose y hy using h
    refine ⟨e.symm y, e.injective ?_⟩
    rw [map_smul, LinearEquiv.apply_symm_apply]
    exact (funext hy).symm

lemma lattice_zero {z : G.Lie} (h : ∀ k, z ∈ L k) : z = 0 := by
  have := FormalBase.isLocal p (R:=R)
  have : Module.Free R G.Lie := Module.free_of_flat_of_isLocalRing
  let e := (Module.finBasis R G.Lie).equivFun
  apply e.injective
  rw [map_zero]
  exact funext fun i => coord_zero p _ fun k => (mem_lattice_coord G p e z).mp (h k) i

lemma lattice_lim (n : ℕ) (z : ℕ → G.Lie)
    (h : ∀ k, z (k+1) - z k ∈ L (n+k)) :
    ∃ w, ∀ k, w - z k ∈ L (n+k) := by
  have := FormalBase.isLocal p (R:=R)
  have : Module.Free R G.Lie := Module.free_of_flat_of_isLocalRing
  let e := (Module.finBasis R G.Lie).equivFun
  simp only [mem_lattice_coord G p e, map_sub, Pi.sub_apply, ← mk_eq_zero, map_sub,
    sub_eq_zero] at h ⊢
  choose y hy using fun i => coord_lim p n (fun k => e (z k) i) (fun k => h k i)
  exact ⟨e.symm y, fun k i => by rw [LinearEquiv.apply_symm_apply]; exact hy i k⟩

lemma lattice_succ (z : G.Lie) : p.val • z ∈ L (n+1) ↔ z ∈ L n := by
  have := FormalBase.isLocal p (R:=R)
  have : Module.Free R G.Lie := Module.free_of_flat_of_isLocalRing
  let e := (Module.finBasis R G.Lie).equivFun
  rw [mem_lattice_coord G p e, mem_lattice_coord G p e, ← Nat.cast_smul_eq_nsmul R,
    map_smul, pow_succ']
  exact forall_congr' fun _ => FormalBase.regular.left.dvd_cancel_left

section

def Approx (x : G.pts R) (z : G.Lie) (n m : ℕ) : Prop :=
  ∃ h, red G t m x = G.contact p n m h z

variable {G p} {x : G.pts R} {z w : G.Lie}

omit [G.IsSmooth] [FormalBase p R] in
lemma Approx.mono (h : Approx G p x z n m) (hk : k ≤ m) : Approx G p x z n k := by
  obtain ⟨a,h⟩ := h
  exact ⟨hk.trans a, by rw [← proj_red G t hk, h, contact_proj]⟩

omit [G.IsSmooth] [FormalBase p R] in
lemma Approx.red_zero (h : Approx G p x z n m) (hn : n ≤ m) :
    red G t n x = 0 := by
  obtain ⟨a,h⟩ := h.mono hn
  rw [h, contact_zero G p a le_rfl]

omit [G.IsSmooth] [FormalBase p R] in
lemma Approx.nsmul (h : Approx G p x z n m) : Approx G p (p.val • x) z (n+1) m := by
  obtain ⟨a,h⟩ := h
  exact ⟨by omega, by rw [map_nsmul, h, ← map_nsmul, contact_nsmul]⟩

lemma Approx.iff (h : Approx G p x z n m) (hn : n ≤ m) :
    Approx G p x w n m ↔ w-z ∈ L (m-n) := by
  obtain ⟨a,h⟩ := h
  rw [← contact_eq_iff G p FormalBase.regular hn a, ← h]
  exact ⟨fun ⟨_,e⟩ => e.symm, fun e => ⟨a,e.symm⟩⟩

lemma exists_approx (hx : red G t n x = 0) : ∃ z, Approx G p x z n (2*n) := by
  obtain ⟨z,e⟩ := exists_contact G p FormalBase.regular (show n ≤ 2*n by omega) le_rfl
    (red G t _ x) (by rw [proj_red,hx])
  exact ⟨z,le_rfl,e⟩

omit [G.IsSmooth] [FormalBase p R] in
lemma approx_of_log (h : G.IsFormalLog p n x z) (k : ℕ) :
    Approx G p (p.val ^ k • x) z (n+k) (2*(n+k)-1) := ⟨Nat.sub_le .., h k⟩

omit [G.IsSmooth] [FormalBase p R] in
lemma approx_of_log₀ (h : G.IsFormalLog p n x z) (hm : m ≤ 2*n-1) : Approx G p x z n m := by
  simpa using (approx_of_log h 0).mono hm

lemma exists_log (hn : 2 ≤ n) (hx : red G t n x = 0) : ∃ z, G.IsFormalLog p n x z := by
  have h (k : ℕ) : red G t (n+k) (p.val ^ k • x) = 0 := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ', mul_smul]
      obtain ⟨_,ha⟩ := exists_approx ih
      exact ha.nsmul.red_zero (by omega)
  choose z hz using fun k => exists_approx (h k)
  have a (k) : z (k+1) - z k ∈ L ((n-1)+k) := by
    rw [show _+k = 2*(n+k)-(n+k+1) by omega, ← (hz k).nsmul.iff (by omega),
      ← mul_smul, ← pow_succ']
    exact (hz (k+1)).mono (by omega)
  obtain ⟨w,hw⟩ := lattice_lim G p (n-1) z a
  refine ⟨w, fun k => ?_⟩
  have : Approx G p (p.val ^ k • x) w (n+k) (2*(n+k)-1) := by
    rw [((hz k).mono (Nat.sub_le _ 1)).iff (by omega), show _-(n+k) = n-1+k by omega]
    exact hw k
  exact this.choose_spec

lemma log_unique (hn : 2 ≤ n) (h : G.IsFormalLog p n x z) (g : G.IsFormalLog p n x w) : z = w :=
  sub_eq_zero.mp <| lattice_zero G p fun k =>
    lattice_anti G p (show k ≤ (2*(n+k)-1)-(n+k) by omega)
      (((approx_of_log g k).iff (by omega)).mp (approx_of_log h k))

omit [G.IsSmooth] [FormalBase p R] in
lemma log_lower (h : G.IsFormalLog p (n+1) x z) : G.IsFormalLog p n x (p.val • z) := by
  intro k
  have a := (approx_of_log h k).mono (show 2*(n+k)-1 ≤ _ by omega)
  rw [show n+1+k = n+k+1 by omega] at a
  rw [contact_nsmul]
  exact a.choose_spec

lemma log_mod_one (hn : 2 ≤ n) (h : G.IsFormalLog p n x z) :
    z ∈ L 1 ↔ red G t (n+1) x = 0 := by
  obtain ⟨_,e⟩ := approx_of_log₀ h (show n+1 ≤ _ by omega)
  rw [e, ← map_zero (G.contact p n (n+1) (by omega)), contact_eq_iff G p FormalBase.regular n.le_succ]
  simp

lemma log_mod (hn : 2 ≤ n) (h : G.IsFormalLog p n x z) (k : ℕ) :
    z ∈ L k ↔ red G t (n+k) x = 0 := by
  induction k generalizing n z with
  | zero =>
    exact iff_of_true (by simp [mem_lattice])
      ((approx_of_log₀ h (show n ≤ _ by omega)).red_zero le_rfl)
  | succ k ih =>
    by_cases hx : red G t (n+1) x = 0
    · obtain ⟨w,hw⟩ := exists_log (by omega) hx
      rw [log_unique hn h (log_lower hw), lattice_succ, ih (by omega) hw,
        show n+1+k = n+(k+1) by omega]
    exact iff_of_false
      (fun hz => hx ((log_mod_one hn h).mp (lattice_anti G p (by omega : 1 ≤ k+1) hz)))
      (fun e => hx (red_zero_mono (by omega : n+1 ≤ n+(k+1)) e))

end

def normLog (hn : 2 ≤ n) : (red G t n).ker →+ G.Lie where
  toFun x := (exists_log hn x.prop).choose
  map_zero' := by
    refine log_unique hn (exists_log hn (0 : (red G t n).ker).prop).choose_spec ?_
    intro k
    simp
  map_add' x y := by
    refine log_unique hn (exists_log hn (x+y).prop).choose_spec ?_
    intro k
    rw [AddSubgroup.coe_add, smul_add, map_add, (exists_log hn x.prop).choose_spec k,
      (exists_log hn y.prop).choose_spec k, ← map_add]

lemma normLog_spec (hn : 2 ≤ n) (x) : G.IsFormalLog p n x.val (normLog G p hn x) :=
  (exists_log hn x.prop).choose_spec

variable (hn : 2 ≤ n)
local notation "f" => normLog G p hn

lemma normLog_congr (x y) (k) :
    f x - f y ∈ L k ↔ red G t (n+k) x.val = red G t (n+k) y.val := by
  rw [← map_sub, log_mod hn (normLog_spec G p hn (x-y)), AddSubgroup.coe_sub, map_sub, sub_eq_zero]

lemma normLog_injective : Function.Injective f := by
  have := FormalBase.isLocal p (R:=R)
  intro x y h
  exact Subtype.ext (red_ext G t (by omega : 0 < n) fun k =>
    (normLog_congr G p hn x y k).mp (by rw [h, sub_self]; exact zero_mem _))

lemma normLog_map_one (z : G.Lie) : ∃ x, z - f x ∈ L 1 := by
  have := FormalBase.isLocal p (R:=R)
  obtain ⟨x,hx⟩ := red_surjective G t (by omega : 0 < n+1)
    (G.contact p n (n+1) (by omega) z)
  have a : Approx G p x z n (n+1) := ⟨by omega,hx⟩
  let y : (red G t n).ker := ⟨x,a.red_zero n.le_succ⟩
  have b := approx_of_log₀ (normLog_spec G p hn y) (show n+1 ≤ _ by omega)
  exact ⟨y, by simpa using (b.iff n.le_succ).mp a⟩

lemma normLog_map (z : G.Lie) (k) : ∃ x, z - f x ∈ L k := by
  induction k generalizing z with
  | zero => exact ⟨0,by simp [mem_lattice]⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := normLog_map_one G p hn z
    obtain ⟨w,hw⟩ := (mem_lattice G p _).mp hx
    rw [pow_one] at hw
    obtain ⟨y,hy⟩ := ih w
    refine ⟨x + p.val • y, ?_⟩
    rwa [map_add, map_nsmul, ← sub_sub, ← hw, ← smul_sub, lattice_succ]

lemma normLog_surjective : Function.Surjective f := by
  have := FormalBase.isLocal p (R:=R)
  intro z
  choose x hx using normLog_map G p hn z
  obtain ⟨y,hy⟩ := red_lim G t (by omega : 0 < n)
    (fun k => red G t _ (x k).val) (fun k => by
      rw [proj_red, ← normLog_congr G p hn]
      rw [← sub_sub_sub_cancel_left _ _ z]
      exact sub_mem (hx k) (lattice_anti G p k.le_succ (hx _)))
  let w : (red G t n).ker := ⟨y,(hy 0).trans (x 0).prop⟩
  refine ⟨w, Eq.symm (sub_eq_zero.mp (lattice_zero G p fun k => ?_))⟩
  rw [← sub_sub_sub_cancel_right _ _ (f (x k))]
  exact sub_mem (hx k) ((normLog_congr G p hn w (x k) k).mpr (hy k))

include hn

theorem exists_formalExp :
    ∃ e : G.Lie ≃+ (G.reducePow p n).ker, ∀ x z, (e z).val = x ↔ G.IsFormalLog p n x z := by
  let e := AddEquiv.ofBijective f ⟨normLog_injective G p hn, normLog_surjective G p hn⟩
  refine ⟨e.symm, fun x z => ?_⟩
  constructor
  · rintro rfl
    have : G.IsFormalLog p n _ (e (e.symm z)) := normLog_spec G p hn _
    rwa [e.apply_symm_apply] at this
  · intro h
    let y : (red G t n).ker := ⟨x,(approx_of_log₀ h (show n ≤ _ by omega)).red_zero le_rfl⟩
    rw [log_unique hn h (show G.IsFormalLog p n x (e y) from normLog_spec G p hn y)]
    exact congrArg Subtype.val (e.symm_apply_apply y)

end BSD.Common.Neron.Impl

end OAI.NumberTheory.BirchSwinnertonDyer
