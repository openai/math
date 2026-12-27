module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.StartPacket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.H.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Cyclo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Expr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Mini
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Manin

/-!
# Integral trace operators

The Galois pseudotrace acts through commuting, locally residually nilpotent
scalars in the sense of Hecke modules. In particular it is central for
both the adelic action and the Galois action. This uses the geometric
ES relation and density; it does not yet need char-0 semisimplicity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace Start

open Auto Common B Filter Topology

variable {p q : Nat.Primes} (X : Start p)

theorem primary (x : X.H) : ∃ n : ℕ, p.val ^ n • x = 0 := by
  exact Auto.H.primary x

theorem smul_mem (S : AddSubgroup X.H) (a : ℤ_[p]) {x : X.H} (hx : x ∈ S) : a • x ∈ S := by
  obtain ⟨n,hn⟩ := X.primary x
  obtain ⟨k,hk⟩ := Mini.exists_natCast (algebraMap ℤ_[p] (Mini p n) a)
  rw [← Mini.Act.of_map hn a k ((map_natCast _ k).trans hk), Nat.cast_smul_eq_nsmul]
  exact S.nsmul_mem hx k

def t (g : Gℚ) : AddMonoid.End X.H where
  toFun x := g • x + (cyc ℚ p g).val • g⁻¹ • x
  map_zero' := by simp
  map_add' _ _ := by rw [smul_add, smul_add, smul_add, add_add_add_comm]

theorem t_apply (g : Gℚ) (x : X.H) :
    X.t g x = g • x + (cyc ℚ p g).val • g⁻¹ • x := rfl

theorem t_lc (x : X.H) : IsLocallyConstant (fun g => X.t g x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  obtain ⟨n,hn⟩ := X.primary (g⁻¹ • x)
  let f (g : Gℚ) := algebraMap ℤ_[p] (Mini p n) (cyc ℚ p g)
  have fc : Continuous f := (continuous_algebraMap ..).comp
    (Units.continuous_val.comp (cyc_continuous ..))
  have fe : ∀ᶠ h in 𝓝 g, f g = f h := (fc.tendsto g).eventually (mem_nhds_discrete.mpr rfl)
  have he : ∀ᶠ h in 𝓝 g, h⁻¹ • x = g⁻¹ • x :=
    (continuous_inv.tendsto g).eventually ((H.gal_lc x).eventually_eq _)
  filter_upwards [fe, he, (H.gal_lc x).eventually_eq g] with h hf h₁ h₂
  rw [t_apply, t_apply, h₁, h₂, Mini.Act.of_map hn _ _ hf.symm]

theorem t_frob (h : q ≠ p) {x : X.H} (hx : FixedAt q ⊤ x) :
    X.t (Frob q) x = hecke q x := by
  rw [t_apply, cyc_Frob h, Nat.cast_smul_eq_nsmul]
  exact H.es h hx

theorem t_smul (g : Gℚ) (a : ℤ_[p]) (x : X.H) :
    X.t g (a • x) = a • X.t g x := by
  simp [t_apply, smul_comm _ a, smul_add]

theorem t_translate (g : Gℚ) (a : G) (x : X.H) :
    X.t g (a • x) = a • X.t g x := by
  rw [t_apply, H.gal_translate, H.gal_translate, t_apply, smul_add, smul_comm a (Units.val _)]

theorem t_hecke (g : Gℚ) (q : Nat.Primes) (x : X.H) :
    X.t g (hecke q x) = hecke q (X.t g x) := by
  rw [t_apply, t_apply, map_add, hecke_smul, hecke_smul, hecke_smul]

private theorem cov (u g : Gℚ) (x : X.H) :
    X.t (u*g*u⁻¹) x = u • X.t g (u⁻¹ • x) := by
  rw [t_apply, t_apply, map_mul, map_inv, map_mul,
    mul_comm (cyc ℚ p u) (cyc ℚ p g), mul_inv_cancel_right, smul_add, smul_comm u (Units.val _)]
  simp only [mul_smul, mul_inv_rev, inv_inv]

private theorem cov_frob (u : Gℚ) (h : q ≠ p) {x : X.H} (hx : FixedAt q ⊤ x) :
    X.t (u * Frob q * u⁻¹) x = hecke q x := by
  rw [cov, t_frob _ h (hx.smul _), hecke_smul, smul_inv_smul]

theorem t_gal (g h : Gℚ) (x : X.H) :
    X.t g (h • x) = h • X.t g x := by
  have P := frequent_frob (((X.t_lc (h • x)).eventually_eq g).and ((X.t_lc x).eventually_eq g))
  obtain ⟨q,⟨⟨u,h₁,h₂⟩,hq⟩,hx⟩ :=
    ((P.and_eventually (eventually_cofinite_ne p)).and_eventually x.smooth.eventually).exists
  rw [← h₁, ← h₂, cov_frob _ u hq (hx.smul _), cov_frob _ u hq hx, hecke_smul]

theorem t_conj (u g : Gℚ) : X.t (u*g*u⁻¹) = X.t g :=
  DFunLike.ext _ _ fun x => by rw [cov, t_gal, smul_inv_smul]

theorem t_comm (g h : Gℚ) : Commute (X.t g) (X.t h) := by
  refine DFunLike.ext _ _ fun x => ?_
  rw [end_mul_apply, end_mul_apply, X.t_apply h, X.t_apply h, map_add, t_gal, t_smul, t_gal]

private theorem nil_of_match (g : Gℚ) (x : X.H) (q : Nat.Primes)
    (he : X.t g x = hecke q x) (hr : X.r.tr g = X.r.tr (Frob q)) (n : ℕ) :
    ((X.t g - ((X.r.tr g).val : AddMonoid.End X.H)) ^ n) x =
    (X.packet.diff q ^ n) x := by
  let a := X.t g - ((X.r.tr g).val : AddMonoid.End X.H)
  let b := X.packet.diff q (V := X.H)
  change (a ^ n) x = (b ^ n) x
  have e : a x = b x := by
    unfold a b
    rw [hr, ← nsmul_one, Packet.diff_apply, packet_apply, eigen, natCast_zsmul]
    change X.t g x - (X.r.tr (Frob q)).val • x = _
    rw [he]
  have h : Commute (X.t g) (hecke q) := DFunLike.ext _ _ (X.t_hecke g q)
  have c : Commute a b :=
    (h.sub_right ((Commute.one_right _).smul_right _)).sub_left (Nat.cast_commute ..)
  induction n with
  | zero => rw [pow_zero, pow_zero]
  | succ n ih =>
    rw [pow_succ', end_mul_apply, ih, ← end_mul_apply, (c.pow_right n).eq, end_mul_apply, e,
      ← end_mul_apply, pow_succ]

/-- Generalized localized eigen-condition, for every Galois element. -/
theorem t_nil (g : Gℚ) (x : X.H) :
    ∃ n : ℕ, ((X.t g - ((X.r.tr g).val : AddMonoid.End X.H)) ^ n) x = 0 := by
  have he : ∀ᶠ h in 𝓝 g, X.r.tr g = X.r.tr h :=
    (X.r.continuous_tr.tendsto g).eventually (mem_nhds_discrete.mpr rfl)
  have P := frequent_frob (he.and ((X.t_lc x).eventually_eq g))
  obtain ⟨q,⟨⟨⟨u,hr,he⟩,hq⟩,hx⟩,n,hn⟩ :=
    (((P.and_eventually (eventually_cofinite_ne p)).and_eventually
      x.smooth.eventually).and_eventually x.localized).exists
  rw [X.r.tr_conj] at hr
  rw [t_conj, X.t_frob hq hx] at he
  exact ⟨n, (X.nil_of_match g x q he.symm hr n).trans hn⟩

theorem hmap_smul (f : AddMonoid.End X.H) (a : ℤ_[p]) (x : X.H) :
    f (a • x) = a • f x := by
  obtain ⟨n,hn⟩ := X.primary x
  exact Mini.Act.map_smul hn f a

/-- Actual eigenvalues have the target reduction. -/
theorem red_of_t (g : Gℚ) (a : ℤ_[p]) {x : X.H} (hx : x ≠ 0)
    (h : X.t g x = a • x) :
    algebraMap ℤ_[p] (ZMod p) a = X.r.tr g := by
  obtain ⟨n,hn⟩ := X.t_nil g x
  let k := (X.r.tr g).val
  let D := X.t g - (k : AddMonoid.End X.H)
  have e : D x = (a-k) • x := by
    rw [sub_smul, ← h, Nat.cast_smul_eq_nsmul]
    unfold D
    rw [← nsmul_one]
    rfl
  by_contra he
  have hu : IsUnit (a-k) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
    rw [← red_eq_zero, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
    exact he
  change (D ^ n) x = 0 at hn
  induction n with
  | zero => rw [pow_zero] at hn; exact hx hn
  | succ n ih =>
    rw [pow_succ, end_mul_apply, e, X.hmap_smul] at hn
    apply ih ((hu.smul_eq_zero).mp hn)

/-! ## Polynomial traces and equivariance -/

theorem t_map (g : Gℚ) (f : AddMonoid.End X.H)
    (hf : ∀ (g : Gℚ) x, f (g • x) = g • f x) (x : X.H) :
    X.t g (f x) = f (X.t g x) := by
  rw [t_apply, t_apply, map_add, X.hmap_smul, hf, hf]

variable (P : Expr p Gℚ)

theorem op_map' (f : AddMonoid.End X.H)
    (hf : ∀ g x, X.t g (f x) = f (X.t g x)) (x : X.H) :
    P.op X.t (f x) = f (P.op X.t x) :=
  (P.map_op X.t X.t f (X.hmap_smul f) (fun g x => (hf g x).symm) x).symm

theorem op_map (f : AddMonoid.End X.H)
    (hf : ∀ (g : Gℚ) x, f (g • x) = g • f x) :
    ∀ x : X.H, P.op X.t (f x) = f (P.op X.t x) :=
  X.op_map' P f (fun g => X.t_map g f hf)

theorem op_gal (h : Gℚ) (x : X.H) : P.op X.t (h • x) = h • P.op X.t x :=
  X.op_map' P (DistribSMul.toAddMonoidHom _ h) (fun g => X.t_gal g h) x

theorem op_translate (h : G) (x : X.H) : P.op X.t (h • x) = h • P.op X.t x :=
  X.op_map' P (DistribSMul.toAddMonoidHom _ h) (fun g => X.t_translate g h) x

theorem op_comm (Q : Expr p Gℚ) : Commute (P.op X.t) (Q.op X.t) :=
  DFunLike.ext _ _ (X.op_map P _ (X.op_gal Q))

theorem t_mem (S : AddSubgroup X.H) (hS : ∀ g : Gℚ, ∀ x ∈ S, g • x ∈ S)
    (g) (x) (hx : x ∈ S) : X.t g x ∈ S := by
  rw [t_apply]
  exact S.add_mem (hS g x hx) (X.smul_mem S _ (hS _ x hx))

theorem op_mem (S : AddSubgroup X.H) (hS : ∀ g : Gℚ, ∀ x ∈ S, g • x ∈ S) :
    ∀ x ∈ S, P.op X.t x ∈ S :=
  P.op_mem _ _ (fun c _ => X.smul_mem S c) (X.t_mem S hS)

theorem fixed_t {K : Level} {x : X.H} (hx : Fixed K x) (g) : Fixed K (X.t g x) :=
  fun a ha => by rw [← t_translate, hx a ha]

theorem fixedAt_t {K : LocalLevel q} {x : X.H} (hx : FixedAt q K x) (g) :
    FixedAt q K (X.t g x) :=
  fun a ha => by rw [← t_translate, hx a ha]

theorem fixed_op {K : Level} {x : X.H} (hx : Fixed K x) : Fixed K (P.op X.t x) :=
  fun a ha => by rw [← op_translate, hx a ha]

theorem fixedAt_op {K : LocalLevel q} {x : X.H} (hx : FixedAt q K x) :
    FixedAt q K (P.op X.t x) :=
  fun a ha => by rw [← op_translate, hx a ha]

end Start

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
