module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Targets

/-!
# Action setup for the full-level analysis


For the resulting tame inertia relations on full-level Kummer classes,
see [`Bad.singer_geoF`](../Results.lean).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

/-- Outer coordinate and symmetries of interest. -/
structure Pilot (q : Nat.Primes) (L : Type) [CommRing L] [Algebra ℂ L] where
  t : L
  D : HQ q →* (L ≃ₐ[ℂ] L)
  τ : Gq q
  tame : IsTameGen τ
  T : L ≃+* L
  above : Above τ T
  commute : ∀ h x, T (D h x) = D h (T x)
  Dt : ∀ h, D h t = t
  Tt : T t = t

namespace Pilot

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L] (p : Pilot q L)

def op (n : ℕ) (h : HQ q) : L ≃+* L :=
  p.T ^ n * (p.D h).toRingEquiv

def Frames (f : L →+* L) (h : HQ q) : Prop :=
  ∃ n, f = (p.op n h).toRingHom

omit [Algebra ℂ L] in
lemma mul_app (f g : L ≃+* L) (x : L) : (f*g) x = f (g x) := rfl

lemma op_mul (n m : ℕ) (h g : HQ q) :
    p.op n h * p.op m g = p.op (n+m) (h*g) := by
  have hc : Commute p.T (p.D h).toRingEquiv :=
    RingEquiv.ext (p.commute h)
  rw [op,op,op,pow_add,map_mul,mul_assoc,←mul_assoc _ (p.T^m),
      ← hc.pow_left m, mul_assoc (p.T^m), ← mul_assoc]
  rfl

lemma op_zero (h : HQ q) : p.op 0 h = (p.D h).toRingEquiv := by simp [op]

lemma op_one (n : ℕ) : p.op n 1 = p.T ^ n := by simp [op]; rfl

lemma op_pow (n : ℕ) (h : HQ q) (i : ℕ) :
    p.op n h ^ i = p.op (n*i) (h^i) := by
  induction i with
  | zero => simp [op_one]
  | succ i ih => rw [pow_succ,pow_succ,ih,op_mul,Nat.mul_succ]

lemma op_t (n : ℕ) (h : HQ q) : p.op n h p.t = p.t := by
  rw [op,mul_app, AlgEquiv.coe_ringEquiv, p.Dt]
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ,mul_app,p.Tt,ih]

lemma op_above (n : ℕ) (h : HQ q) : Above (p.τ ^ n) (p.op n h) := by
  induction n with
  | zero =>
    rw [pow_zero,op_zero,above_one]
    exact (p.D h).commutes
  | succ n ih =>
    have he : p.op (n+1) h = p.T * p.op n h := by rw [op,op,pow_succ',mul_assoc]
    rw [he,pow_succ']
    exact p.above.comp ih

lemma op_inertia (n : ℕ) : p.τ ^ n ∈ Iq q := (Iq q).pow_mem p.tame.mem _

variable {m : ℕ}

abbrev act (n : ℕ) (h : HQ q) : Kum m L →+ Kum m L := Kum.map (p.op n h)

lemma act_act (n n' : ℕ) (h g : HQ q) (x : Kum m L) :
    p.act n h (p.act n' g x) = p.act (n+n') (h*g) x :=
  Kum.map_map _ _ _ (DFunLike.congr_fun (p.op_mul ..)) x

lemma act_id (x : Kum m L) : p.act 0 1 x = x :=
  Kum.map_id _ (by rw [op_one,pow_zero]; exact fun _ => rfl) _

lemma act_d (h : HQ q) (x : Kum m L) : p.act 0 h x = Kum.map (p.D h) x := by
  rw [act,op_zero]
  rfl

lemma act_t (x : Kum m L) : p.act 1 1 x = Kum.map p.T x := by rw [act,op_one,pow_one]

lemma clean {x : Kum m L} (hx : x.Clean ℂ) (n : ℕ) (h : HQ q) :
    (p.act n h x).Clean ℂ :=
  hx.semilinear (p.op n h) (atGal q _) (p.op_above _ _)

def loop (d n : ℕ) (h : HQ q) (x : Kum m L) : Kum m L :=
  ∑ i ∈ Finset.range d, p.act (n*i) (h^i) x

lemma loop_op (d n : ℕ) (h : HQ q) (x : Kum m L) :
    p.loop d n h x = ∑ i ∈ Finset.range d, Kum.map (p.op n h ^ i) x := by
  simp only [loop,act,op_pow]

end Pilot

structure Hidden (q : Nat.Primes) {L : Type} [CommRing L] [Algebra ℂ L] (s : L)
    {m : ℕ} (x : Kum m L) : Prop where
  clean : x.Clean ℂ
  silent : ∀ v : Widget q L, v.Gauss s → v.Silent x

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L] {m : ℕ}

namespace Hidden

variable {s : L} {x : Kum m L}

lemma neg (hx : Hidden q s x) : Hidden q s (-x) :=
  ⟨hx.clean.neg,fun v hv => (hx.silent v hv).neg⟩

lemma map [IsArtinianRing L] (hx : Hidden q s x) (f : L ≃+* L)
    {σ : Gq q} (hf : Above σ f) (he : f s = s) : Hidden q s (Kum.map f x) :=
  ⟨hx.clean.semilinear _ _ hf,fun v hv =>
    (Widget.silent_twist_iff f hf).mpr (hx.silent _ (by rw [Widget.gauss_twist,he]; exact hv))⟩

end Hidden

namespace Pilot

variable (p : Pilot q L)

open Auto.GL2 (upper diag)

/-- The two things ultimately needed of inner and graph analysis:
averaging vanishings on each inner residue curve; row cancellation on
entirely hidden classes using outer vertices. -/
structure Scene (s : L) (N : HQ q) : Prop where
  fix : ∀ n h, p.op n h s = s
  level : ∀ v : Widget q L, v.Gauss p.t → v.Level
  tails : ∀ {m}, ¬ q.val ∣ m → ∀ x : Kum m L, Hidden q p.t x →
    ∀ v : Widget q L, v.Gauss s → ¬ v.Gauss p.t →
    v.Silent (p.loop q.val 0 (upper 1) x) ∧
    v.Silent (p.loop (q.val+1) (q.val-1) 1 x) ∧
    v.Silent (p.loop (q.val^2-1) 1 N x)
  row : ∀ {m}, ¬ q.val ∣ m →
    ∀ {ι : Type} [Fintype ι] (n : ι → ℕ) (h : ι → HQ q) (x : ι → Kum m L),
    (∀ i, Hidden q s (x i)) →
    (∀ v : Widget q L, v.Gauss p.t → v.Row (fun i => p.op (n i) (h i)) x) →
    ∑ i, p.act (n i) (h i) (x i) = 0

omit [Algebra ℂ L] in
lemma cancel (hm : ¬ q.val ∣ m) {x : Kum m L} (h : q.val • x = 0) : x = 0 := by
  have hcop := q.2.coprime_iff_not_dvd.mpr hm
  have : addOrderOf x ∣ Nat.gcd q.val m :=
    Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (Kum.kill x))
  simpa [hcop.gcd_eq_one] using addOrderOf_dvd_iff_nsmul_eq_zero.mp this

variable {x : Kum m L}

lemma u_iff :
    UFixed p.D x ↔ ∀ u, p.act 0 (upper u) x = x := by
  simp [UFixed,act_d]

lemma super_iff :
    Super p.D x ↔ ∀ h, ∑ u, p.act 0 (upper u * h) x = 0 := by
  simp [Super,act_d]

lemma normalize (b c : (ZMod q)ˣ) (u : ZMod q) :
    ∃ w, upper u * diag b c = diag b c * upper w := by
  obtain ⟨w,hw⟩ := b.isUnit.dvd (a := u*c)
  refine ⟨w, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Auto.GL2.mul_apply, hw]

lemma diamond_eq (a) (x : Kum m L) :
    diamond p.D p.T a x = p.act 2 1 x - p.act 1 (diag 1 a) x -
      (p.act 1 (diag a 1) x - p.act 0 (diag a 1 * diag 1 a) x) := by
  simp only [diamond_apply, ← p.act_t, ← p.act_d,map_sub,act_act,
    mul_one,one_mul,add_zero,zero_add]

lemma diamond_u (hx : UFixed p.D x) (a) : UFixed p.D (diamond p.D p.T a x) := by
  rw [p.u_iff,p.diamond_eq,Auto.GL2.diag_mul]
  intro u
  have hu (n) (b c : (ZMod q)ˣ) :
      p.act 0 (upper u) (p.act n (diag b c) x) = p.act n (diag b c) x := by
    obtain ⟨w,he⟩ := normalize b c u
    rw [act_act,he,add_comm 0, ← act_act,(p.u_iff.mp hx)]
  have hu' := hu 2 1 1
  rw [Auto.GL2.diag_one_one] at hu'
  rw [map_sub,map_sub,map_sub,hu',hu,hu,hu]

lemma diamond_clean (hx : x.Clean ℂ) (a) : (diamond p.D p.T a x).Clean ℂ := by
  rw [p.diamond_eq]
  exact ((p.clean hx _ _).sub (p.clean hx _ _)).sub ((p.clean hx _ _).sub (p.clean hx _ _))

lemma super_act (hx : Super p.D x) (n : ℕ) (h : HQ q) :
    Super p.D (p.act n h x) := by
  rw [p.super_iff] at *
  intro g
  simpa only [map_sum,map_zero,act_act,mul_assoc,one_mul,zero_add,add_zero]
    using congrArg (p.act n 1) (hx (g*h))

lemma super_loop (hx : Super p.D x) (d n : ℕ) (h : HQ q) :
    Super p.D (p.loop d n h x) := by
  intro g
  simp only [loop,map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun _ _ => p.super_act hx _ _ _

lemma loop_clean (hx : x.Clean ℂ) (d n : ℕ) (h : HQ q) :
    (p.loop d n h x).Clean ℂ :=
  Kum.Clean.sum _ _ (fun _ _ => p.clean hx _ _)

lemma loop_scalar (x : Kum m L) :
    p.loop (q.val+1) (q.val-1) 1 x =
      ∑ i ∈ Finset.range (q.val+1), Kum.map (p.T^((q.val-1)*i)) x := by
  simp only [loop,one_pow,act,op_one]

lemma loop_torus (N : HQ q) (x : Kum m L) :
    p.loop (q.val^2-1) 1 N x =
      ∑ i ∈ Finset.range (q.val^2-1), Kum.map (p.T^i) (Kum.map (p.D (N^i)) x) := by
  simp only [loop,one_mul]
  exact Finset.sum_congr rfl fun _ _ => (Kum.map_map _ _ _ (fun _ => rfl) _).symm

lemma loop_u (hx : UFixed p.D x) :
    p.loop q.val 0 (upper 1) x = q.val • x := by
  simp [loop, ← Auto.GL2.upper_nsmul,p.u_iff.mp hx]

lemma super_pair (hx : Super p.D x) (g h : HQ q) :
    ∑ u, p.act 0 (g * upper u * h) x = 0 := by
  simpa only [map_sum,act_act,mul_assoc,zero_add,map_zero] using
    congrArg (p.act 0 g) (p.super_iff.mp hx h)

/-- At an outer vertex, the specialization maps respect proximity. -/
lemma prox_eq (hm : ¬ q.val ∣ m) {v : Widget q L} (hv : v.Level)
    {n m' : ℕ} {g h : HQ q} (he : v.Prox (p.op n g) (p.op m' h)) (x : Kum m L) :
    Kum.map v.pt (p.act n g x) = Kum.map v.pt (p.act m' h x) :=
  he.kum_eq hm hv (p.op_above _ _) x

lemma prox_right {v : Widget q L} {n n' : ℕ} {g g' : HQ q}
    (he : v.Prox (p.op n g) (p.op n' g')) (i : ℕ) (h : HQ q) :
    v.Prox (p.op (n+i) (g*h)) (p.op (n'+i) (g'*h)) := by
  rw [← op_mul, ← op_mul]
  exact he.comp _

lemma outer {a} (ho : ProxOuter p.D p.t p.T a) (v : Widget q L) (hv : v.Gauss p.t) :
    ∃ h, v.Prox (p.op 1 1) (p.op 0 (h⁻¹ * diag 1 a * h)) ∧
      ∀ u, v.Prox (p.op 0 (h⁻¹ * upper u * h)) (p.op 0 1) := by
  obtain ⟨h,h₁,h₂⟩ := ho v hv
  refine ⟨h, ?_, fun u => ?_⟩
  · rw [op_one,op_zero,pow_one]; exact h₁
  · rw [op_one,op_zero,pow_zero]; exact h₂ u

end Pilot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
