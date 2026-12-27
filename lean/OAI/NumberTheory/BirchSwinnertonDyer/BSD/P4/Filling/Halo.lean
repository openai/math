module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filling.Trace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Thick
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Finite

/-!
# Simultaneous approximation with weights and jets

A scalar lemma for building a Trace. The disk input for the tail
expansion is generation by constants modulo z^k/p.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filling
open Filter
open scoped Matrix

variable {A D : Type} [CommRing A] [CommRing D]
variable {p : Nat.Primes} {z X : A} {k : ℕ} {f : A →+* D}
variable {K : Type} [CommRing K]
variable {J : Type} {leg : J → D →+* K}

/-- Integral-disk input for the series expansion. -/
structure Reserve (p : Nat.Primes) (z : A) (k : ℕ) (f : A →+* D) (S : Subring D) : Prop where
  clears (x : D) : ∃ c : ℕ, (p : D)^c * x ∈ S
  change (x : S) : ∃ (a : A) (b : S),
    p.val • (x : D) = p.val • f a + (f z)^k * (b : D)

/-- Scalar disk and leg input. X in the application is the product
of the intervening leg factors. -/
structure Halo (p : Nat.Primes) (z : A) (k : ℕ) (X : A)
    (f : A →+* D) (leg : J → D →+* K) : Prop where
  pos : 0 < k
  reserve : ∃ S, Reserve p z k f S
  thick : Disk.Thick p X f
  thick_z (h : ℕ) : Disk.Thick p (z^h) f
  unit (j : J) : IsUnit (leg j (f z))
  kernel (a : D) : (∀ j, leg j a = 0) → f X ∣ a
  null (j : J) : leg j (f X) = 0
  interpolate (u : J → K) : ∃ a : D, ∀ j, leg j a = u j

variable {ι : Type}

/-- Change ring on columns. -/
def vmap (f : A →+* D) : (ι → A) →+ (ι → D) :=
  AddMonoidHom.mk' (fun x => f ∘ x) fun _ _ => funext fun _ => map_add f _ _

lemma vmap_apply (v : ι → A) (i : ι) : vmap f v i = f (v i) := rfl

lemma vmap_comp (g : D →+* K) (v : ι → A) :
    vmap g (vmap f v) = vmap (g.comp f) v := rfl

lemma vmap_smul (s : A) (v : ι → A) : vmap f (s • v) = f s • vmap f v :=
  funext fun _ => map_mul f _ _

variable [Fintype ι]

lemma vmap_mulVec {ι' : Type} (M : Matrix ι' ι A) (v : ι → A) :
    vmap f (M *ᵥ v) = M.map f *ᵥ vmap f v :=
  funext (f.map_mulVec M v)

/-- powers acting on columns -/
def columnSpend (z : A) {ι : Type} (n : ℕ) : (ι → A) →+ (ι → A) :=
  DistribSMul.toAddMonoidHom _ (z^n)

namespace Reserve

variable {S : Subring D} (r : Reserve p z k f S)
include r

omit [Fintype ι] in
/-- Expand an integral tail in powers of `z^k/p`. -/
lemma expand (t : ι → D) (ht : ∀ i, t i ∈ S) :
    ∃ w : ℕ → ι → A, w 0 = 0 ∧
      (∀ m, ∃ a, w (m+1) = p.val • (w m + z^(k*m) • a)) ∧
      ∀ m, ∃ b, p.val^m • t = vmap f (w m) + (f z)^(k*m) • b := by
  choose a b he using r.change
  let t' : ℕ → ι → S := Nat.rec (fun i => ⟨_, ht i⟩) (fun _ x => b ∘ x)
  let w : ℕ → ι → A := Nat.rec 0 fun m x => p.val • (x + z^(k*m) • (a ∘ t' m))
  let dh (m) (i) : D := (t' m i).val
  have step m : p.val • dh m = p.val • vmap f (a ∘ t' m) + (f z)^k • dh (m+1) :=
    funext fun i => he _
  have hw m : w (m+1) = p.val • (w m + z^(k*m) • (a ∘ t' m)) := rfl
  refine ⟨w, rfl, fun m => ⟨_, hw m⟩, fun m => ⟨dh m, ?_⟩⟩
  induction m with
  | zero => simp [dh, w, t']
  | succ m ih =>
    rw [pow_succ', mul_smul, ih, smul_add,
      smul_comm _ (f z ^ _), step, smul_add, smul_comm _ p.val,
      ← add_assoc, ← smul_add, smul_smul, ← pow_add, Nat.mul_succ, hw,
      map_nsmul, map_add, vmap_smul, map_pow]

lemma cleared (x : D) : ∀ᶠ c : ℕ in atTop, (p : D)^c * x ∈ S := by
  obtain ⟨a, ha⟩ := r.clears x
  filter_upwards [eventually_ge_atTop a] with n hn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, pow_add, mul_assoc]
  exact S.mul_mem (S.pow_mem (natCast_mem S _) _) ha

end Reserve

lemma truncate (h : Disk.Thick p X f) (v : ι → D) :
    ∃ (n : ℕ) (a : ι → A) (t : ι → D), vmap f a = p.val^n • v + f X • t := by
  obtain ⟨n, a, e⟩ := h.clears_many v
  choose t ht using e
  refine ⟨n, a, -t, ?_⟩
  rw [smul_neg, ← sub_eq_add_neg]
  ext i
  rw [vmap_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
     smul_eq_mul, nsmul_eq_mul, Nat.cast_pow, ← ht, sub_sub_cancel]

namespace Reserve

lemma truncate_integral {S : Subring D} (r : Reserve p z k f S)
    (h : Disk.Thick p X f) (v : ι → D) :
    ∃ (n : ℕ) (a : ι → A) (t : ι → D),
      vmap f a = p.val^n • v + f X • t ∧ (∀ i, t i ∈ S) := by
  obtain ⟨n, a, t, e⟩ := truncate h v
  obtain ⟨m, hm⟩ := (eventually_all.mpr fun i => r.cleared (t i)).exists
  refine ⟨m+n, p.val^m • a, p.val^m • t, ?_, fun i => ?_⟩
  · rw [map_nsmul, e, smul_add, smul_comm _ (f X), pow_add, mul_smul]
  · rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
    exact hm i

end Reserve

namespace Halo

/-- Jet targets. -/
def Jet (p : Nat.Primes) (f : A →+* D) (leg : J → D →+* K)
    (value : J → ι → K) (P : ℕ) (x : ι → A) : Prop :=
  ∀ j, vmap ((leg j).comp f) x = (p : ℕ)^P • value j

/-- Match analytic target to order N. -/
def Hit (p : Nat.Primes) (z : A) (f : A →+* D)
    (goal : ι → D) (N P : ℕ) (x : ι → A) : Prop :=
  ∃ t : ι → D, vmap f x = (p : ℕ)^P • goal + (f z)^N • t

variable (o : Halo p z k X f leg)
variable (C : Matrix ι ι A)
variable (goal : ι → D) (value : J → ι → K)
variable (lift : ∀ j, ∃ w : ι → K,
  C.map ((leg j).comp f) *ᵥ w - vmap (leg j) goal = value j)

include o lift in
lemma low_start :
    ∃ w : ι → D, ∀ j, vmap (leg j) (C.map f *ᵥ w - goal) = value j := by
  choose v hv using lift
  choose w hw using fun i => o.interpolate fun j => v j i
  refine ⟨w, fun j => ?_⟩
  have e : vmap (leg j) w = v j := funext fun i => hw i j
  rw [map_sub, vmap_mulVec, e]
  exact hv j

variable (back : ∀ v : ι → D, ∃ u, C.map f *ᵥ u = f X • v)


include o in
/-- Represent prescribed jet values by a bounded column with arbitrarily
high order of vanishing at zero. -/
lemma choose_jet (h : ℕ) :
    ∃ (n : ℕ) (b : ι → A), Jet p f leg value n (z^h • b) := by
  have d j i : leg j (f z)^h ∣ value j i := ((o.unit j).pow _).dvd
  choose u hu using d
  choose w hw using fun i => o.interpolate (fun j => u j i)
  obtain ⟨n, b, t, e⟩ := truncate o.thick w
  refine ⟨n, b, fun j => ?_⟩
  rw [← vmap_comp, vmap_smul, e, vmap_smul, map_pow, map_pow, map_add, map_nsmul,
    vmap_smul, o.null, zero_smul, add_zero, smul_comm]
  have r : leg j (f z)^h • vmap (leg j) w = value j :=
    funext fun i => by rw [Pi.smul_apply, vmap_apply, hw, hu j i, smul_eq_mul]
  rw [r]

include o back lift

/-- After jet correction the disk column lifts through the change C. -/
lemma lower {n b} (hb : Jet p f leg value n b) :
    ∃ u, C.map f *ᵥ u = p.val^n • goal + vmap f b := by
  obtain ⟨w, hw⟩ := o.low_start C goal value lift
  let err := vmap f b - p.val^n • (C.map f *ᵥ w - goal)
  have he j : vmap (leg j) err = 0 := by
    rw [map_sub, vmap_comp, hb, map_nsmul, hw, sub_self]
  choose v hv using fun i => o.kernel (err i) (fun j => congrFun (he j) i)
  obtain ⟨u, hu⟩ := back v
  have e : _ = vmap f b - p.val^n • _ := hu.trans (show err = _ from funext hv).symm
  refine ⟨p.val^n • w + u, ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, e, smul_sub]
  abel

/-- In upper coordinates: bounded low lift minus horizontal goal
splits as jet correction plus deep low tail, after scaling. -/
lemma decompose {S : Subring D} (r : Reserve p z k f S) (h : ℕ) :
    ∃ (d : ℕ) (y b : ι → A) (t : ι → D),
      Jet p f leg value d (z^h • b) ∧ (∀ i, t i ∈ S) ∧
      vmap f (C *ᵥ y) =
        p.val^d • goal + vmap f (z^h • b) + (f z)^h • (C.map f *ᵥ t) := by
  obtain ⟨n, b, hb⟩ := o.choose_jet value h
  obtain ⟨u, hu⟩ := o.lower C goal value lift back hb
  obtain ⟨m, y, t, hy, ht⟩ := r.truncate_integral (o.thick_z h) u
  refine ⟨m+n, y, p.val^m • b, t, fun j => ?_, ht, ?_⟩
  · rw [smul_comm, map_nsmul, hb, pow_add, mul_smul]
  · rw [vmap_mulVec, hy, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hu, smul_add, smul_comm (z^h), map_nsmul, pow_add, mul_smul, map_pow]

lemma trace :
    Trace p (columnSpend z) k (C.mulVec)
      (Hit p z f goal) (Jet p f leg value) := by
  obtain ⟨S, r⟩ := o.reserve
  intro h
  obtain ⟨d, y, b, t, hb, ht, e⟩ := o.decompose C goal value lift back r h
  obtain ⟨w, hw, step, mod⟩ := r.expand t ht
  refine ⟨d, y, b, fun m => C *ᵥ w m, hb,
    by simp only [hw, Matrix.mulVec_zero], fun m => ?_, fun N m hN => ?_⟩
  · obtain ⟨a, ha⟩ := step m
    exact ⟨a, by dsimp only; rw [ha, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul]; rfl⟩
  · obtain ⟨v, hv⟩ := mod m
    have ge : N ≤ k*m := hN.trans (Nat.le_mul_of_pos_left m o.pos)
    refine ⟨f z^h • f z^(k*m-N) • (C.map f *ᵥ v), ?_⟩
    change vmap f (_ - (_ + z^h • (C *ᵥ w m))) = _
    rw [map_sub, map_nsmul, map_add, map_nsmul, e,
      vmap_smul _ (C *ᵥ w m), map_pow, vmap_mulVec, smul_add, smul_add, smul_comm _ (f z^h),
      ← Matrix.mulVec_smul (v := t), hv, Matrix.mulVec_add,
      Matrix.mulVec_smul, smul_add,
      add_comm d, pow_add, mul_smul, smul_comm (f z^N), smul_smul (f z^N),
      ← pow_add, Nat.add_sub_of_le ge]
    change _ - (p.val^m • vmap f (z^h • b) + _) = _
    abel

end Halo

lemma Trace.mono {T : Type*} [AddCommGroup T]
    {g : ℕ → T →+ T} {tau : T → T}
    {hit hit' : ℕ → ℕ → T → Prop} {jet jet' : ℕ → T → Prop}
    (tr : Trace p g k tau hit jet)
    (h : ∀ N P x, hit N P x → hit' N P x)
    (j : ∀ P x, jet P x → jet' P x) :
    Trace p g k tau hit' jet' := by
  intro n
  obtain ⟨d, y, b, v, hb, h0, step, hh⟩ := tr n
  exact ⟨d, y, b, v, j _ _ hb, h0, step, fun N m e => h _ _ _ (hh N m e)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filling
