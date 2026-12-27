module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Tame

/-!
# Even discs

For an auxiliary prime q choose an even p-primary quotient of
`(ℤ/q)ˣ`, the full such quotient; our choice of discrete log is
nonconstructive.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand
open Function Multiplicative

variable (p q : Nat.Primes)

public section

-- Hide factorization from kernel reduction on ZMod indices.
private opaque computed : { n : ℕ // n = ((q.val - 1)/2).factorization p.val } :=
  ⟨_,rfl⟩

def power : ℕ := (computed p q).val

lemma power_eq : power p q = ((q.val - 1)/2).factorization p.val :=
  (computed p q).property

end

@[expose] public section
abbrev gain := p.val ^ power p q

abbrev Disc := Multiplicative (ZMod (gain p q))

lemma gain_dvd_half : gain p q ∣ (q.val-1)/2 := by rw [gain,power_eq]; exact Nat.ordProj_dvd ..

lemma gain_two (h : q.val = 2) : gain p q = 1 := by
  simp [gain,power_eq,h]

lemma less_yield : 0 < q.val - 1 :=
  Nat.sub_pos_of_lt q.prop.one_lt

lemma even_yield (h : q.val ≠ 2) : 2 ∣ q.val - 1 := by
  have := q.prop.even_sub_one h
  exact even_iff_two_dvd.mp this

lemma gain_dvd : gain p q ∣ q.val - 1 := by
  by_cases h : q.val = 2
  · simp [gain_two p q h]
  exact (gain_dvd_half p q).trans (Nat.div_dvd_of_dvd (even_yield q h))

lemma depth_dvd {j} (h : j ≤ power p q) :
    p.val ^ j ∣ q.val - 1 :=
  (pow_dvd_pow _ h).trans (gain_dvd p q)

lemma gain_self : gain p p = 1 := by
  by_contra h
  have k : p.val ∣ gain p p := by
    exact dvd_pow_self _ (fun e => h (by simp [gain,e]))
  exact (Nat.not_dvd_of_pos_of_lt (less_yield p)
    (Nat.sub_lt p.prop.pos (by decide))) (k.trans (gain_dvd ..))

instance : Subsingleton (Disc p p) := by
  unfold Disc
  rw [gain_self]
  infer_instance

lemma le_power {i} (h : p.val ^ (i+1) ∣ q.val - 1) : i ≤ power p q := by
  rw [power_eq]
  have pdvd : p.val ∣ q.val - 1 := (dvd_pow_self _ i.succ_ne_zero).trans h
  have le := p.prop.two_le.trans (Nat.le_of_dvd (less_yield q) pdvd)
  refine (p.prop.pow_dvd_iff_le_factorization (by omega)).mp
    (Nat.dvd_div_of_mul_dvd ?_)
  by_cases hp : p.val = 2
  · simpa [pow_succ',hp] using h
  exact ((Nat.coprime_two_left.mpr (p.prop.odd_of_ne_two hp)).pow_right i).mul_dvd_of_dvd_of_dvd
    (even_yield q (by omega)) ((pow_dvd_pow _ (Nat.le_succ i)).trans h)

open Filter in
lemma power_tendsto {ι : Type*} {l : Filter ι} {r : ι → Nat.Primes}
    (h : Tendsto (fun i => ((r i).val : ℤ_[p.val])) l (nhds 1)) :
    Tendsto (fun i => power p (r i)) l atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [(red_basis p _).tendsto_right_iff.mp h (j+1) trivial] with i hi
  exact le_power p _ ((ZMod.natCast_eq_zero_iff ..).mp (by
    rw [Nat.cast_sub (r i).prop.pos,sub_eq_zero]
    change red p _ _ = red p _ _ at hi
    simpa using hi))

abbrev cog : Disc p q := ofAdd 1

lemma cog_pow (x : Disc p q) : cog p q ^ x.toAdd.val = x := by
  apply toAdd.injective
  simp [cog,nsmul_eq_mul]

lemma cog_order : orderOf (cog p q) = gain p q := by
  exact ZMod.addOrderOf_one _

lemma disc_card : Nat.card (Disc p q) = gain p q := by
  simp [Disc]

lemma disc_pow (x : Disc p q) : x ^ gain p q = 1 := by
  have h : x ^ Nat.card (Disc p q) = 1 := pow_card_eq_one'
  simpa only [disc_card] using h

end

local instance (q : Nat.Primes) : NeZero (q.val-1) := ⟨(less_yield q).ne'⟩

def osc : (ZMod q.val)ˣ ≃* Multiplicative (ZMod (q.val-1)) :=
  mulEquivOfCyclicCardEq (by
    simp [Nat.totient_prime q.prop])

public section

def discLog : (ZMod q.val)ˣ →* Disc p q :=
  (AddMonoidHom.toMultiplicative
    (ZMod.castHom (gain_dvd p q) _).toAddMonoidHom).comp (osc q).toMonoidHom

lemma discLog_surjective : Surjective (discLog p q) := by
  intro y
  obtain ⟨a,h⟩ := ZMod.castHom_surjective (gain_dvd p q) y.toAdd
  obtain ⟨b,hb⟩ := (osc q).surjective (ofAdd a)
  refine ⟨b,toAdd.injective ?_⟩
  change ZMod.castHom (gain_dvd p q) _ (osc q b).toAdd = _
  rw [hb]
  exact h

lemma discLog_power {j} (h : j ≤ power p q) (a) :
    ZMod.castHom (pow_dvd_pow p.val h) (ZMod (p.val ^ j)) (discLog p q a).toAdd = 0 ↔
      a ^ ((q.val - 1) / (p.val ^ j)) = 1 := by
  have e := depth_dvd p q h
  rw [← (osc q).injective.eq_iff (a := a ^ _) (b := 1),map_pow,map_one]
  change ZMod.castHom (pow_dvd_pow p.val h) (ZMod (p.val ^ j))
    (ZMod.castHom (gain_dvd p q) _ (osc q a).toAdd) = 0 ↔ _
  rw [← toAdd.injective.eq_iff (b := 1),toAdd_pow,toAdd_one]
  let d := (q.val - 1) / (p.val ^ j)
  generalize (osc q a).toAdd = b
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, b = n := ⟨_,(ZMod.natCast_zmod_val b).symm⟩
  rw [map_natCast,map_natCast,nsmul_eq_mul,← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff,ZMod.natCast_eq_zero_iff]
  have eq : d * (p.val ^ j) = q.val - 1 := Nat.div_mul_cancel e
  have pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (less_yield q) e) (NeZero.pos _)
  exact (Nat.mul_dvd_mul_iff_left pos).symm.trans (by rw [eq])

lemma discLog_one_iff (a) :
    discLog p q a = 1 ↔ a ^ ((q.val - 1) / gain p q) = 1 := by
  rw [← toAdd.injective.eq_iff,toAdd_one]
  simpa [gain] using discLog_power p q le_rfl a

@[simp] lemma discLog_neg : discLog p q (-1) = 1 := by
  by_cases h : q.val = 2
  · have : Subsingleton (Disc p q) := by
      unfold Disc
      rw [gain_two p q h]
      infer_instance
    exact Subsingleton.elim ..
  rw [discLog_one_iff]
  refine Even.neg_one_pow (even_iff_two_dvd.mpr (Nat.dvd_div_of_mul_dvd ?_))
  rw [mul_comm,← Nat.dvd_div_iff_mul_dvd (even_yield q h)]
  exact gain_dvd_half p q

end

@[expose] public section

variable {G : Type*} [Group G] (u : G) (hu : u ^ gain p q = 1)

include hu

lemma cog_action_mod (n : ℕ) :
    u ^ (n % gain p q) = u ^ n :=
  pow_eq_pow_iff_modEq.mpr ((Nat.mod_modEq _ _).of_dvd (orderOf_dvd_iff_pow_eq_one.mpr hu))

def discHom : Disc p q →* G where
  toFun x := u ^ x.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    rw [toAdd_mul,ZMod.val_add,cog_action_mod p q u hu,pow_add]

@[simp] lemma discHom_cog : discHom p q u hu (cog p q) = u := by
  change u ^ (1 : ZMod (gain p q)).val = _
  rw [← Nat.cast_one,ZMod.val_natCast,cog_action_mod p q u hu,pow_one]

end

@[expose] public section

abbrev Blades (m : Finset Nat.Primes) := ∀ r : m, Disc p r.val

variable (m : Finset Nat.Primes)

-- Explicit order p m q reintroduce q
variable (r : Nat.Primes)

def leaf : Blades p m :=
  fun s => if s.val = r then cog p s.val else 1

lemma leaf_on (h : r ∈ m) :
    leaf p m r = Pi.mulSingle (⟨r,h⟩ : m) (cog p r) := by
  funext s
  by_cases e : s = ⟨r,h⟩
  · subst s; simp [leaf]
  simp [leaf,show s.val ≠ r from fun eq => e (Subtype.ext eq),
    Pi.mulSingle_eq_of_ne e]

lemma leaf_off (h : r ∉ m) : leaf p m r = 1 :=
  funext fun s => _root_.ite_eq_right (fun (e : s.val = r) => h (e ▸ s.property))

lemma leaf_pow : leaf p m r ^ gain p r = 1 := by
  funext s
  rw [Pi.pow_apply,leaf]
  split
  · rename_i h
    subst r
    exact disc_pow ..
  · exact one_pow _

variable {m} {n : Finset Nat.Primes}

def proj (h : n ⊆ m) : Blades p m →* Blades p n where
  toFun x s := x ⟨s.val,h s.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma proj_leaf (h : n ⊆ m) :
    proj p h (leaf p m r) = leaf p n r :=
  rfl

lemma leaf_span (x : Blades p m) :
    ∏ s : m, leaf p m s.val ^ (x s).toAdd.val = x := by
  funext r
  rw [Finset.prod_apply,Fintype.prod_eq_single r]
  · simpa [leaf] using cog_pow p r.val (x r)
  · intro s h
    simp [leaf,show r.val ≠ s.val from fun e => h (Subtype.ext e.symm)]

lemma leaf_ext {G : Type*} [Monoid G] {f g : Blades p m →* G}
    (h : ∀ s ∈ m, f (leaf p m s) = g (leaf p m s)) : f = g := by
  refine MonoidHom.pi_ext (fun s x => ?_)
  have k := h s.val s.property
  rw [leaf_on _ _ _ s.property] at k
  rw [← cog_pow p s.val x, Pi.mulSingle_pow, map_pow,map_pow,k]

variable {G : Type*} [CommGroup G] (v : m → G) (hv : ∀ s, v s ^ gain p s.val = 1)

def bladesHom : Blades p m →* G where
  toFun x := ∏ s, discHom p s.val (v s) (hv s) (x s)
  map_one' := by simp
  map_mul' := by intros; simp [Finset.prod_mul_distrib]

lemma bladesHom_leaf (h : r ∈ m) :
    bladesHom p v hv (leaf p m r) = v ⟨r,h⟩ := by
  simp only [bladesHom,MonoidHom.coe_mk,OneHom.coe_mk]
  rw [Fintype.prod_eq_single (⟨r,h⟩ : m)]
  · simp [leaf]
  · intro s e
    simp [leaf,show s.val ≠ r from fun k => e (Subtype.ext k)]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand
