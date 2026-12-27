module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.B.PerfAPI

/-!
# Perfect cyclotomic annuli
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace CY
open Common.Hodge

variable {p : Nat.Primes} {I J K : Band}

/-- Cyclotomic perfect Laurent annulus. -/
def S (p : Nat.Primes) (J : Band) : Subalgebra ℚ_[p] (B p J) where
  carrier := {x | ∀ g, chiQp p g = 1 → g • x = x}
  mul_mem' hx hy g h := by rw [smul_mul',hx g h,hy g h]
  add_mem' hx hy g h := by rw [smul_add,hx g h,hy g h]
  algebraMap_mem' x g _ := by rw [Algebra.algebraMap_eq_smul_one,smul_comm g,smul_one]

namespace S

instance : CompleteSpace (S p J) := by
  refine IsClosed.completeSpace_coe (hs := ?_)
  unfold S
  change IsClosed {x : B p J | ∀ g, chiQp p g = 1 → g • x = x}
  simp only [_root_.Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)

def res (h : J ≤ I) : S p I →ₐ[ℚ_[p]] S p J :=
  AlgHom.codRestrict ((B.res h).comp (S p I).val) _ fun x g hg => by
    rw [AlgHom.comp_apply, Subalgebra.coe_val, ← B.res_gal, x.property g hg]

def phi (h : J.shift p ≤ I) : S p I →ₐ[ℚ_[p]] S p J :=
  AlgHom.codRestrict ((B.phi h).comp (S p I).val) _ fun x g hg => by
    rw [AlgHom.comp_apply, Subalgebra.coe_val, ← B.phi_gal, x.property g hg]

def gal (g : Gp p) : S p J →ₐ[ℚ_[p]] S p J :=
  ((MulSemiringAction.toAlgHom ℚ_[p] _ g).comp (S p J).val).codRestrict _ fun x h hh => by
    have t := x.2 (g⁻¹*h*g) (by rw [map_mul,map_mul,hh,mul_one,← map_mul, inv_mul_cancel,map_one])
    change h • g • x.val = _
    rw [← mul_smul, show h*g=g*(g⁻¹*h*g) by group, mul_smul, t]
    rfl

@[simp]
lemma coe_res (h : J ≤ I) (x : S p I) : (res h x).val = B.res h x := rfl

@[simp]
lemma coe_phi (h : J.shift p ≤ I) (x : S p I) : (phi h x).val = B.phi h x := rfl

@[simp]
lemma coe_gal (g : Gp p) (x : S p J) : (gal g x).val = g • x.val := rfl

@[fun_prop]
lemma continuous_res (h : J ≤ I) : Continuous (res (p := p) h) :=
  Continuous.subtype_mk ((B.continuous_res h).comp continuous_subtype_val) _

@[fun_prop]
lemma continuous_phi (h : J.shift p ≤ I) : Continuous (phi h) :=
  Continuous.subtype_mk ((B.continuous_phi h).comp continuous_subtype_val) _

@[fun_prop]
lemma continuous_gal : Continuous (fun t : Gp p × S p J => gal t.1 t.2) :=
  Continuous.subtype_mk (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)) _

@[fun_prop] lemma continuous_gal_right (g : Gp p) : Continuous (gal (J:=J) g) :=
  continuous_gal.comp (continuous_const.prodMk continuous_id)

lemma gal_mul (g h : Gp p) (x : S p J) : gal (g*h) x = gal g (gal h x) :=
  Subtype.ext (mul_smul ..)

lemma gal_eq (g h : Gp p) (e : chiQp p g = chiQp p h) (x : S p J) :
    gal g x = gal h x := by
  apply Subtype.ext
  rw [coe_gal,coe_gal]
  rw [show g=h*(h⁻¹*g) by group,mul_smul,x.property (h⁻¹*g) (by rw [map_mul,e,← map_mul,inv_mul_cancel,map_one])]

lemma norm_res (h : J ≤ I) (x : S p I) : ‖res h x‖ ≤ ‖x‖ :=
  B.norm_res ..

lemma norm_phi (h : J.shift p ≤ I) (x : S p I) : ‖phi h x‖ = ‖res h x‖ :=
  B.norm_phi ..

lemma norm_gal (g : Gp p) (x : S p J) : ‖gal g x‖ = ‖x‖ := by
  change ‖g • x.val‖ = ‖x.val‖
  simpa using dist_smul g x.val 0

lemma norm_boundary (x : S p J) : ‖x‖ = max ‖res J.pt_lo x‖ ‖res J.pt_hi x‖ :=
  B.norm_boundary _


instance {s : Rad} : NormMulClass (S p (Band.pt s)) where
  norm_mul x y := norm_mul x.val y.val

lemma res_gal (h : J ≤ I) (g : Gp p) (x : S p I) : res h (gal g x) = gal g (res h x) :=
  Subtype.ext (B.res_gal ..)

lemma phi_gal (h : J.shift p ≤ I) (g : Gp p) (x : S p I) : phi h (gal g x) = gal g (phi h x) :=
  Subtype.ext (B.phi_gal ..)

@[simp] lemma res_refl (x : S p I) : res le_rfl x = x := Subtype.ext (B.res_refl ..)

lemma res_res (h : J ≤ I) (k : K ≤ J) (x : S p I) :
    res k (res h x) = res (k.trans h) x :=
  Subtype.ext (B.res_res ..)

lemma res_phi (h : J.shift p ≤ I) (k : K ≤ J) (x : S p I) :
    res k (phi h x) = phi ((Band.shift_mono p k).trans h) x :=
  Subtype.ext (B.res_phi ..)

lemma phi_res (h : J ≤ I) (k : K.shift p ≤ J) (x : S p I) :
    phi k (res h x) = phi (k.trans h) x :=
  Subtype.ext (B.phi_res ..)

lemma res_injective (h : J ≤ I) : Function.Injective (res (p:=p) h) :=
  fun _ _ e => Subtype.ext (B.res_injective h (congrArg Subtype.val e))



def X (p : Nat.Primes) (J : Band) (n : ℕ) : S p J :=
  ⟨B.X p J n, fun g hg => by
    have t := B.X_gal g 1 (by simpa using hg) J n
    rw [smul_add,smul_one,pow_one] at t
    exact add_left_cancel t⟩

lemma res_X (h : J ≤ I) (n : ℕ) : res h (X p I n) = X p J n :=
  Subtype.ext (B.res_X ..)

lemma phi_X (h : J.shift p ≤ I) (n : ℕ) : phi h (X p I (n+1)) = X p J n :=
  Subtype.ext (B.phi_X ..)

lemma gal_X (g : Gp p) (k : ℕ) (h : chiQp p g = k) (n : ℕ) :
    gal g (1 + X p J n) = (1 + X p J n)^k := by
  ext
  simpa [X] using (B.X_gal g k h J n)

lemma X_step (n : ℕ) : (1+X p J (n+1))^p.val = 1+X p J n := by
  ext
  simpa [X] using (B.X_step (p:=p) J n)

end S

/-- Working above a level threshold. -/
def Ready (p : Nat.Primes) (J : Band) (n : ℕ) : Prop :=
  B.valX p J.hi n < (p.val : ℝ)⁻¹

namespace Ready

lemma p1 (p : Nat.Primes) : 1 < (p.val : ℝ) := by exact_mod_cast p.2.one_lt

variable {m n : ℕ}

lemma lt (h : Ready p J n) : B.valX p J.hi n < 1 :=
  lt_trans h (inv_lt_one_of_one_lt₀ (p1 p))

lemma depth (p : Nat.Primes) : 0 < B.depth p :=
  div_pos (by have := lt_trans zero_lt_one (p1 p); positivity) (sub_pos.mpr (p1 p))

lemma mono (h : Ready p J n) (hn : n ≤ m) : Ready p J m :=
  lt_of_le_of_lt (div_le_div_of_nonneg_left
    (mul_nonneg J.hi.property.le (depth p).le)
    (by have := lt_trans zero_lt_one (p1 p); positivity) (pow_le_pow_right₀ (p1 p).le hn)) h

lemma sub (h : Ready p J n) (hi : I ≤ J) : Ready p I n :=
  lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show I.hi.val ≤ J.hi.val from hi.2) (depth p).le)
    (by have := lt_trans zero_lt_one (p1 p); positivity)) h

open Filter Topology

lemma eventually_ready (p : Nat.Primes) (J : Band) : ∀ᶠ n in atTop, Ready p J n :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (p1 p))).eventually
    (gt_mem_nhds (by have := lt_trans zero_lt_one (p1 p); positivity))

lemma rad_pos (p : Nat.Primes) (s : Rad) (n : ℕ) : 0 < B.radX p s n := by
  dsimp [B.radX]; have := lt_trans zero_lt_one (p1 p); positivity

lemma rad_lt_one (p : Nat.Primes) (s : Rad) (n : ℕ) : B.radX p s n < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (p1 p) (neg_neg_of_pos <|
    div_pos (mul_pos s.property (depth p)) (by have := lt_trans zero_lt_one (p1 p); positivity))

lemma unit (h : Ready p J n) : IsUnit (S.X p J n) := by
  obtain ⟨u,hu⟩ := B.isUnit_X n h.lt
  have i : (u⁻¹).val ∈ S p J := by
    intro g hg
    apply Units.mul_right_inj u |>.mp
    have : g • u.val = u.val := by rw [hu]; exact (S.X p J n).property g hg
    calc u.val * _ = (g • u.val) * (g • (u⁻¹).val) := by rw [this]
         _ = _ := by rw [← smul_mul']; simp
  refine ⟨.mkOfMulEqOne (S.X ..) (⟨_,i⟩ : S p J) (Subtype.ext ?_), rfl⟩
  change B.X p J n * _ = 1
  rw [← hu]
  simp

end Ready

namespace S

open Classical in
def U (p : Nat.Primes) (J : Band) (n : ℕ) : (S p J)ˣ :=
  if h : Ready p J n then h.unit.unit else 1

def mon (p : Nat.Primes) (J : Band) (n : ℕ) (i : ℤ) : S p J :=
  ((U p J n)^i).val

lemma U_eq {n : ℕ} (h : Ready p J n) : (U p J n).val = X p J n := by simp [U,h]

@[simp] lemma mon_zero (n : ℕ) : mon p J n 0 = 1 := by simp [mon]

lemma mon_add (n : ℕ) (i j : ℤ) : mon p J n (i+j) = mon p J n i * mon p J n j := by
  simp [mon,zpow_add]

variable {n : ℕ}

lemma mon_one (h : Ready p J n) : mon p J n 1 = X p J n := by simp [mon,U_eq h]

lemma mon_nat (h : Ready p J n) (k : ℕ) : mon p J n k = (X p J n)^k := by simp [mon,U_eq h]

lemma map_unit_pow {A C : Type*} [Monoid A] [Monoid C] (f : A →* C)
    (u : Aˣ) (v : Cˣ) (e : f u = v) (i : ℤ) :
    f (u^i).val = (v^i).val := by
  rw [← Units.coe_map, map_zpow, show (Units.map f) u = v from Units.ext e]

lemma res_mon (h : Ready p I n) (hj : J ≤ I) (i : ℤ) :
    res hj (mon p I n i) = mon p J n i :=
  map_unit_pow (res hj).toMonoidHom _ _ (by rw [U_eq h,U_eq (h.sub hj)]; exact res_X ..) _

variable {s : Rad}

lemma gauss_pt (h : Ready p (Band.pt s) n)
    (F : Finset ℤ) (a : ℤ → ℚ_[p]) (r : ℝ) :
    ‖∑ i ∈ F, a i • mon p (Band.pt s) n i‖ ≤ r ↔
      0 ≤ r ∧ ∀ i ∈ F, ‖a i‖ * B.radX p s n ^ i ≤ r := by
  let R := (S p (Band.pt s)).val.toMonoidHom
  rw [← B.gauss_X s n h.lt (Units.map R (U ..)) (by rw [Units.coe_map, U_eq h]; rfl)]
  change ‖(S p (Band.pt s)).val _‖ ≤ _ ↔ _
  rw [map_sum]
  simp_rw [map_smul, ← map_zpow, Units.coe_map]
  rfl

lemma norm_mon_pt (h : Ready p (Band.pt s) n) (i : ℤ) :
    ‖mon p (Band.pt s) n i‖ = B.radX p s n ^ i := by
  have pos := zpow_pos (Ready.rad_pos p s n) i
  have H (r) : ‖mon p (Band.pt s) n i‖ ≤ r ↔ 0 ≤ r ∧ B.radX p s n ^ i ≤ r := by
    simpa using gauss_pt h {i} (fun _ => 1) r
  exact le_antisymm ((H _).mpr ⟨pos.le,le_rfl⟩) (((H _).mp le_rfl).2)

lemma norm_mon (h : Ready p J n) (i : ℤ) : ‖mon p J n i‖ =
    max (B.radX p J.lo n ^ i) (B.radX p J.hi n ^ i) := by
  rw [norm_boundary, res_mon h,res_mon h,norm_mon_pt (h.sub J.pt_lo), norm_mon_pt (h.sub J.pt_hi)]

lemma gauss (h : Ready p J n)
    (F : Finset ℤ) (a : ℤ → ℚ_[p]) (r : ℝ) :
    ‖∑ i ∈ F, a i • mon p J n i‖ ≤ r ↔
      0 ≤ r ∧ ∀ i ∈ F, ‖a i‖ * ‖mon p J n i‖ ≤ r := by
  rw [norm_boundary]
  simp only [map_sum, map_smul, res_mon h, max_le_iff,
    gauss_pt (h.sub J.pt_lo),gauss_pt (h.sub J.pt_hi),norm_mon h,
    mul_max_of_nonneg _ _ (norm_nonneg _), forall_and]
  tauto

open Filter

lemma dense_test (N : Submodule ℚ_[p] (S p J))
    (hN : IsClosed (N : Set (S p J)))
    (hm : ∀ᶠ n in atTop, ∀ i, mon p J n i ∈ N)
    (x : S p J) : x ∈ N := by
  let f := (S p J).val
  have E : Topology.IsClosedEmbedding ⇑f :=
    (show Isometry f from fun _ _ => rfl).isClosedEmbedding
  have : x.val ∈ N.map f.toLinearMap := by
    apply B.invariant_dense _ x.property
    · exact E.isClosedMap _ hN
    · filter_upwards [hm, Ready.eventually_ready p J] with n hn h
      intro u hu i
      exact ⟨_,hn i, map_unit_pow f.toMonoidHom _ _ (by rw [U_eq h, hu]; rfl) _⟩
  obtain ⟨y,hy,e⟩ := this
  exact (Subtype.ext e : y=x) ▸ hy

end S

end CY
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
