module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Disc
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Auxiliary group rings

We restrict to a finite set of auxiliary primes, so all group
rings are finite over the base weight ring; their projections are
given by augmentation in each dropped factor.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand

open Function MonoidAlgebra

variable (p : Nat.Primes) (m : Finset Nat.Primes)

@[expose] public section

abbrev A := MonoidAlgebra (Λ p) (Blades p m)

-- Short route through the commutative instance to ease synthesis
-- around unit groups (in particular, pointwise multiplication of
-- monoid homs into Aˣ).
instance : Monoid (A p m) := (inferInstance : CommMonoid (A p m)).toMonoid

def scalar : Λ p →+* A p m := algebraMap _ _

def blade : Blades p m →* (A p m)ˣ := (of _ _).toHomUnits

def gen (q : Nat.Primes) := blade p m (leaf p m q)

@[simp] lemma gen_off {q} (h : q ∉ m) : gen p m q = 1 := by
  rw [gen, leaf_off p m q h, map_one]

lemma gen_pow (q) : gen p m q ^ gain p q = 1 := by
  rw [gen, ← map_pow, leaf_pow, map_one]

lemma scalar_C (a) :
    scalar p m (PowerSeries.C a) = algebraMap ℤ_[p.val] (A p m) a := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p.val] (Λ p) (A p m)]
  rfl

lemma blade_single (x) :
    (blade p m x).val = single x 1 := rfl

lemma scalar_single (a) :
    scalar p m a = single 1 a := rfl

lemma scalar_blade (a x) :
    scalar p m a * (blade p m x).val = single x a := by
  rw [scalar_single, blade_single, single_mul_single, one_mul, mul_one]

lemma coeff_scalar_mul (a) (t : A p m) (x) :
    (scalar p m a * t).coeff x = a * t.coeff x := by
  rw [scalar, ← Algebra.smul_def]
  rfl

lemma scalar_dvd_iff (a) (t : A p m) :
    scalar p m a ∣ t ↔ ∀ x, a ∣ t.coeff x := by
  constructor
  · rintro ⟨s,rfl⟩ x
    exact ⟨_, coeff_scalar_mul p m _ s x⟩
  · intro h
    choose f hf using h
    refine ⟨⟨Finsupp.equivFunOnFinite.symm f⟩, ?_⟩
    ext x
    rw [coeff_scalar_mul,hf]
    simp

lemma span (t : A p m) :
    ∑ x, scalar p m (t.coeff x) * (blade p m x).val = t := by
  ext x
  simp [scalar_blade]

end

public section

section
variable {R : Type*} [CommRing R]

lemma blade_ext {f g : A p m →+* R}
    (hs : ∀ a, f (scalar p m a) = g (scalar p m a))
    (hb : ∀ x, f (blade p m x).val = g (blade p m x).val) :
    f = g := by
  apply RingHom.ext
  intro t
  rw [← span p m t]
  simp only [map_sum,map_mul,hs,hb]

lemma gen_ext {f g : A p m →+* R}
    (hs : ∀ a, f (scalar p m a) = g (scalar p m a))
    (hb : ∀ q ∈ m, f (gen p m q).val = g (gen p m q).val) :
    f = g := by
  apply blade_ext p m hs
  let F (h : A p m →+* R) := h.toMonoidHom.comp ((Units.coeHom _).comp (blade p m))
  have H : F f = F g := leaf_ext p hb
  exact DFunLike.congr_fun H

variable (f : Λ p →+* R) (B : Blades p m →* Rˣ)

def graft : A p m →+* R :=
  liftNCRingHom f ((Units.coeHom _).comp B) (fun _ _ => Commute.all _ _)

@[simp] lemma graft_scalar (a) :
    graft p m f B (scalar p m a) = f a := by
  rw [scalar_single,graft,liftNCRingHom_single,map_one,mul_one]

@[simp] lemma graft_blade (x) :
    graft p m f B (blade p m x).val = (B x).val := by
  rw [blade_single,graft,liftNCRingHom_single,map_one,one_mul]; rfl

variable (v : m → Rˣ) (hv : ∀ s, v s ^ gain p s.val = 1)
def extend : A p m →+* R :=
  graft p m f (bladesHom p v hv)

@[simp] lemma extend_scalar (a) :
    extend p m f v hv (scalar p m a) = f a :=
  graft_scalar p m f _ a

lemma extend_gen (q) (h : q ∈ m) :
    extend p m f v hv (gen p m q).val = (v ⟨q,h⟩).val := by
  rw [gen,extend,graft_blade,bladesHom_leaf p q v hv h]

end

def trim : A p m →+* Λ p :=
  graft p m (RingHom.id _) 1

@[simp] lemma trim_scalar (a) : trim p m (scalar p m a) = a :=
  graft_scalar p m _ _ a

@[simp] lemma trim_blade (x) : trim p m (blade p m x).val = 1 :=
  graft_blade p m _ _ x

@[simp] lemma trim_gen (q) : trim p m (gen p m q).val = 1 :=
  trim_blade p m _

@[simp] lemma trim_algebraMap (a : ℤ_[p.val]) :
    trim p m (algebraMap _ _ a) = PowerSeries.C a := by
  rw [← scalar_C,trim_scalar]

lemma trim_sum (t : A p m) : trim p m t = ∑ x, t.coeff x := by
  conv_lhs => rw [← span p m t]
  simp only [map_sum,map_mul,trim_scalar,trim_blade,mul_one]

lemma scalar_injective : Injective (scalar p m) :=
  LeftInverse.injective (trim_scalar p m)

lemma trim_surjective : Surjective (trim p m) :=
  RightInverse.surjective (trim_scalar p m)

@[simp] lemma scalar_trim_empty (t : A p ∅) :
    scalar p ∅ (trim p ∅ t) = t := by
  have : (scalar p ∅).comp (trim p ∅) = RingHom.id _ := by
    apply gen_ext <;> simp
  exact DFunLike.congr_fun this t

lemma trim_empty_injective : Injective (trim p ∅) :=
  LeftInverse.injective (scalar_trim_empty p)

@[expose] def eEmpty : A p ∅ ≃+* Λ p where
  toFun := trim p ∅
  invFun := scalar p ∅
  left_inv := scalar_trim_empty p
  right_inv := trim_scalar p ∅
  map_mul' := map_mul _
  map_add' := map_add _

@[simp] lemma eEmpty_apply (t) : eEmpty p t = trim p ∅ t := rfl

@[simp] lemma eEmpty_symm_apply (a) : (eEmpty p).symm a = scalar p ∅ a := rfl

variable {m} {n k : Finset Nat.Primes}

def aug (h : n ⊆ m) : A p m →+* A p n :=
  graft p m (scalar p n) ((blade p n).comp (proj p h))

@[simp] lemma aug_scalar (h : n ⊆ m) (a) :
    aug p h (scalar p m a) = scalar p n a :=
  graft_scalar p m _ _ a

@[simp] lemma aug_blade (h : n ⊆ m) (x) :
    aug p h (blade p m x).val = (blade p n (proj p h x)).val :=
  graft_blade p m _ _ x

@[simp] lemma aug_gen (h : n ⊆ m) (q) :
    aug p h (gen p m q).val = (gen p n q).val := by
  simp [gen]

@[simp] lemma aug_algebraMap (h : n ⊆ m) (a : ℤ_[p.val]) :
    aug p h (algebraMap _ _ a) = algebraMap _ _ a := by
  rw [← scalar_C,aug_scalar,scalar_C]

@[simp] lemma aug_refl (h : m ⊆ m) (t) :
    aug p h t = t := by
  have : aug p h = RingHom.id _ := by apply gen_ext <;> simp
  exact DFunLike.congr_fun this t

@[simp] lemma aug_aug (h : n ⊆ m) (h' : k ⊆ n) (t) :
    aug p h' (aug p h t) = aug p (h'.trans h) t := by
  have : (aug p h').comp (aug p h) = aug p (h'.trans h) := by
    apply gen_ext <;> simp
  exact DFunLike.congr_fun this t

@[simp] lemma trim_aug (h : n ⊆ m) (t) :
    trim p n (aug p h t) = trim p m t := by
  have : (trim p n).comp (aug p h) = trim p m := by
    apply gen_ext <;> simp
  exact DFunLike.congr_fun this t

lemma aug_surjective (h : n ⊆ m) : Surjective (aug p h) := by
  let F := extend p n (scalar p m) (fun s => gen p m s.val) (fun s => gen_pow p m s.val)
  have : (aug p h).comp F = RingHom.id _ := by
    apply gen_ext
    · simp [F]
    · intro q hq
      rw [RingHom.comp_apply,extend_gen (h:=hq),aug_gen,RingHom.id_apply]
  intro t
  exact ⟨F t,DFunLike.congr_fun this t⟩

end

public section
variable (q : Nat.Primes)

lemma single_span (x : Blades p {q}) :
    ∃ n : ℕ, x = leaf p {q} q ^ n := by
  refine ⟨(x ⟨q,by simp⟩).toAdd.val,?_⟩
  funext s
  rcases s with ⟨s,h⟩
  obtain rfl := Finset.mem_singleton.mp h
  simp [leaf,cog_pow]

lemma gen_sub_dvd {t : A p {q}} (h : trim p {q} t = 0) :
    ((gen p {q} q).val - 1) ∣ t := by
  have ht : t = ∑ x, scalar p {q} (t.coeff x) * ((blade p {q} x).val - 1) := by
    rw [trim_sum] at h
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,span,← map_sum,h,map_zero,sub_zero]
  rw [ht]
  apply Finset.dvd_sum
  intro x _
  apply dvd_mul_of_dvd_right
  obtain ⟨n,rfl⟩ := single_span p q x
  rw [map_pow,Units.val_pow_eq_pow_val]
  exact sub_one_dvd_pow_sub_one _ n

lemma blades_card :
    Fintype.card (Blades p m) = ∏ q ∈ m, gain p q := by
  rw [Fintype.card_pi]
  simp only [← Nat.card_eq_fintype_card,disc_card]
  exact Finset.prod_attach m _

lemma trim_ann {d : A p {q}} (h : ((gen p {q} q).val - 1) * d = 0) :
    (p.val : Λ p) ^ power p q ∣ trim p {q} d := by
  rw [sub_mul,one_mul,sub_eq_zero] at h
  have B (x) : (blade p {q} x).val * d = d := by
    obtain ⟨n,rfl⟩ := single_span p q x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',map_mul,Units.val_mul,mul_assoc,ih]
      exact h
  have H (x) : d.coeff x = d.coeff 1 := by
    conv_lhs => rw [← B x,blade_single,coeff_single_mul_apply,inv_mul_cancel,one_mul]
  refine ⟨d.coeff 1, ?_⟩
  rw [trim_sum, Finset.sum_congr rfl (fun x _ => H x)]
  rw [Finset.sum_const,Finset.card_univ,blades_card,Finset.prod_singleton,nsmul_eq_mul]
  simp only [gain,Nat.cast_pow]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand
