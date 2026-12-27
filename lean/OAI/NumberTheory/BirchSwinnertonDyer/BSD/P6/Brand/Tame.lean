module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# p-adic unit coordinates

At 2 use mod 4 as tame level.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand

open Function Multiplicative
open scoped PowerSeries.WithPiTopology

variable (p : Nat.Primes)

@[expose] public section

def rad : ℕ := if p.val = 2 then 2 else 1

lemma rad_pos : 0 < rad p := by unfold rad; split <;> decide

abbrev Δ := (ZMod (p.val ^ rad p))ˣ

abbrev reduce := ρ p (rad p)

lemma order_rad : 2 < p.val ^ rad p := by
  have := p.prop.two_le
  by_cases h : p.val = 2
  · simp [rad,h]
  simp [rad,h]
  omega

lemma cast_ρ {i j} (h : i ≤ j) (x) :
    ZMod.unitsMap (pow_dvd_pow p.val h) (ρ p j x) = ρ p i x :=
  Units.ext (cast_red p h _)

lemma shift_red :
    red p 1 ((p.val : ℤ_[p.val]) ^ rad p) = 0 := by
  rw [map_pow,map_natCast]
  have e : (p.val : ZMod (p.val ^ 1)) = 0 :=
    (ZMod.natCast_eq_zero_iff ..).mpr (by simp)
  rw [e,zero_pow (rad_pos p).ne']

end

public section

open PowerSeries

/-- Unit principal powers, sending one to 1 + p^rad. -/
def principal : Multiplicative ℤ_[p.val] →* ℤ_[p.val]ˣ :=
  (Units.map (near p (shift_red p)).toMonoidHom).comp (groupLike p)

def γ := principal p (ofAdd 1)
lemma principal_one : principal p (ofAdd 1) = γ p := by rfl

@[simp] lemma val_γ :
    (γ p).val = 1 + (p.val : ℤ_[p.val]) ^ rad p := by
  change near p _ (groupLike p (ofAdd 1)).val = _
  rw [groupLike_one,map_add,map_one,near_X]

lemma continuous_principal : Continuous (principal p) :=
  (Units.continuous_map (f := (near p (shift_red p)).toMonoidHom)
    (continuous_near p _)).comp (continuous_groupLike p)

lemma order_γ (i : ℕ) :
    orderOf (ρ p (rad p + i) (γ p)) = p.val ^ i := by
  rw [Nat.add_comm,← orderOf_units,val_ρ,val_γ,map_add,map_pow,map_one,map_natCast]
  have e := ZMod.orderOf_one_add_mul_prime_pow p.prop (rad p)
    (rad_pos p).ne' (by unfold rad; have := p.prop.two_le; split <;> omega) 1
    (by exact_mod_cast p.prop.not_dvd_one) i
  simpa using e

lemma ρ_principal (i : ℕ) (x : ℤ_[p.val]) :
    ρ p (rad p + i) (principal p (ofAdd x)) =
      ρ p (rad p + i) (γ p) ^ (red p i x).val := by
  let f := (red p (rad p+i)).comp (near p (shift_red p))
  have e : (ρ p (rad p+i) (γ p)).val = f (1+X) := by
    rw [← groupLike_one];rfl
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,e]
  refine groupLike_eval p (j:=i) f ?_ x
  rw [← e,← order_γ p i,← Units.val_pow_eq_pow_val,pow_orderOf_eq_one]
  rfl

lemma ρ_principal_iff (i : ℕ) (x y : ℤ_[p.val]) :
    ρ p (rad p + i) (principal p (ofAdd x)) =
      ρ p (rad p + i) (principal p (ofAdd y)) ↔ red p i x = red p i y := by
  rw [ρ_principal,ρ_principal,pow_eq_pow_iff_modEq,order_γ]
  exact ⟨fun e => ZMod.val_injective _ (e.eq_of_lt_of_lt (ZMod.val_lt _) (ZMod.val_lt _)),
    fun e => by rw [e]⟩

lemma principal_inj : Injective (principal p) := fun x y h =>
  show x.toAdd = y.toAdd from
  PadicInt.ext_of_toZModPow.mp (fun i => (ρ_principal_iff p i _ _).mp (congrArg _ h))

@[simp] lemma reduce_principal (x) : reduce p (principal p x) = 1 := by
  have : Subsingleton (ZMod (p.val ^ 0)) := by rw [pow_zero]; infer_instance
  have h := (ρ_principal_iff p 0 x.toAdd 0).mpr (Subsingleton.elim ..)
  exact h.trans (map_one ((reduce p).comp (principal p)))

lemma card_ρ (i) : Nat.card (ZMod (p.val ^ (rad p+i)))ˣ =
    Nat.card (Δ p) * p.val ^ i := by
  have hp := rad_pos p
  simp only [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Δ]
  rw [Nat.totient_prime_pow p.prop (by omega),Nat.totient_prime_pow p.prop hp,
    show rad p + i - 1 = rad p - 1 + i by omega,pow_add]
  ac_rfl

lemma ρ_mono {i j} (le : i ≤ j) {x y}
    (h : ρ p j x = ρ p j y) : ρ p i x = ρ p i y := by
  rw [← cast_ρ p le, ← cast_ρ p le,h]

variable (s : Δ p → ℤ_[p.val]ˣ) (hs : ∀ t, reduce p (s t) = t)

include hs in
lemma split_iff (i) (a b) (x y) :
    ρ p (rad p + i) (s a * principal p (ofAdd x)) =
      ρ p (rad p + i) (s b * principal p (ofAdd y)) ↔
        a = b ∧ red p i x = red p i y := by
  constructor
  · intro e
    have k : reduce p _ = reduce p _ := ρ_mono p (Nat.le_add_right ..) e
    simp only [map_mul,reduce_principal,mul_one,hs] at k
    cases k
    rw [map_mul,map_mul,mul_right_inj,ρ_principal_iff] at e
    exact ⟨rfl,e⟩
  rintro ⟨rfl,h⟩
  rw [map_mul,map_mul,mul_right_inj,ρ_principal_iff]
  exact h

include hs in
lemma split_mod (i) (u) :
    ∃ x, ρ p (rad p + i) (s (reduce p u) * principal p x) =
      ρ p (rad p + i) u := by
  choose t ht using red_surjective p i
  let f (z : Δ p × ZMod (p.val ^ i)) :=
    ρ p (rad p+i) (s z.1 * principal p (ofAdd (t z.2)))
  have bij : Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro a b e
      obtain ⟨h,k⟩ := (split_iff p s hs ..).mp e
      exact Prod.ext h (by simpa [ht] using k)
    · rw [Fintype.card_prod,ZMod.card]
      simpa only [Nat.card_eq_fintype_card] using (card_ρ p i).symm
  obtain ⟨z,h⟩ := bij.2 (ρ p (rad p+i) u)
  have k : reduce p _ = reduce p _ := ρ_mono p (Nat.le_add_right ..) h
  simp only [map_mul,reduce_principal,mul_one,hs] at k
  rw [← k]
  exact ⟨_,h⟩

include hs in
lemma split_power (u) :
    ∃ x, s (reduce p u) * principal p x = u := by
  let g (x) := (s (reduce p u) * principal p x).val
  have h : Continuous g := (Units.continuous_iff.mp
    (continuous_const.mul (continuous_principal p))).1
  have hu : u.val ∈ closure (Set.range g) := by
    refine mem_closure_iff_nhds.mpr (fun _ k => ?_)
    obtain ⟨i,_,v⟩ := (red_basis p _).mem_iff.mp k
    obtain ⟨x,e⟩ := split_mod p s hs i u
    exact ⟨g x,v (congrArg Units.val (ρ_mono p (Nat.le_add_left ..) e)),x,rfl⟩
  rw [(isCompact_range h).isClosed.closure_eq] at hu
  obtain ⟨x,hx⟩ := hu
  exact ⟨x,Units.ext hx⟩

lemma of_reduce {x} (e : reduce p x = 1) : ∃ a, principal p a = x := by
  choose t ht using surj_ρ p (rad p)
  obtain ⟨a,h⟩ := split_power p t ht x
  obtain ⟨b,k⟩ := split_power p t ht 1
  rw [e] at h
  rw [map_one] at k
  exact ⟨a/b,by rw [map_div,← mul_div_mul_left_eq_div _ _ (t 1),h,k,div_one]⟩

end

@[expose] public section

def period := if p.val = 2 then 2 else p.val - 1

lemma period_totient : period p = Nat.totient (p.val ^ rad p) := by
  rw [period,rad]
  by_cases h : p.val = 2
  · rw [h]; decide
  simp [h,Nat.totient_prime p.prop]

lemma card_Δ : Nat.card (Δ p) = period p := by
  rw [Nat.card_eq_fintype_card,period_totient]
  exact ZMod.card_units_eq_totient _

lemma order_dvd (x : Δ p) : x ^ period p = 1 := by
  rw [← card_Δ]
  exact pow_card_eq_one'

lemma period_pos : 0 < period p := card_Δ p ▸ Nat.card_pos

instance : NeZero (period p) := ⟨(period_pos p).ne'⟩

lemma period_two (h : p.val = 2) : period p = 2 := by
  simp [period,h]

lemma period_odd (h : p.val ≠ 2) : period p = p.val - 1 := by
  simp [period,h]

lemma period_even : Even (period p) :=
  by rw [period_totient]; exact Nat.totient_even (order_rad p)

instance : IsCyclic (Δ p) := by
  unfold Δ rad
  by_cases h : p.val = 2
  · rw [h,_root_.ite_eq_left rfl]; exact ZMod.isCyclic_units_four
  rw [_root_.ite_eq_right h,pow_one]
  infer_instance

lemma Δ_neg_ne : (-1 : Δ p) ≠ 1 := by
  intro h
  let : Fact (2 < p.val ^ rad p) := ⟨order_rad p⟩
  exact ZMod.neg_one_ne_one (congrArg Units.val h)

lemma Δ_two (h : p.val = 2) : ∀ x : Δ p, x = 1 ∨ x = -1 := by
  unfold Δ rad
  rw [h]
  decide

end

public section

lemma tors_unique {n : ℕ} {u v} (hn : n ≠ 0) (e : reduce p u = reduce p v)
    (d : u^n = v^n) : u = v := by
  obtain ⟨x,h⟩ := of_reduce p (x:=u/v) (by rw [map_div,e,div_self'])
  have c : x^n = 1 := principal_inj p (by rw [map_pow,h,div_pow,d,map_one,div_self'])
  have xv : x = 1 := by simpa [nsmul_eq_mul,hn] using congrArg toAdd c
  rwa [xv,map_one,eq_comm,div_eq_one] at h

lemma unit_period (h : p.val ≠ 2) : IsUnit (period p : ℤ_[p.val]) := by
  rw [← unit_red p one_ne_zero,map_natCast,ZMod.isUnit_iff_coprime,pow_one,
    period_odd p h,Nat.coprime_comm,Nat.coprime_self_sub_right p.prop.pos]
  simp

lemma tors (x : Δ p) : ∃ u, reduce p u = x ∧ u^period p = 1 := by
  by_cases h : p.val = 2
  · rcases Δ_two p h x with rfl|rfl
    · exact ⟨1,map_one _,one_pow _⟩
    · exact ⟨-1,Units.ext (by simp [reduce]),(period_even p).neg_one_pow⟩
  obtain ⟨u,rfl⟩ := surj_ρ p (rad p) x
  obtain ⟨a,e⟩ := of_reduce p (x:=u^period p) (by rw [map_pow,order_dvd])
  obtain ⟨b,k⟩ : (period p : ℤ_[p.val]) ∣ a.toAdd := (unit_period p h).dvd
  have kb : a = ofAdd b ^ period p := toAdd.injective (by simpa [nsmul_eq_mul])
  rw [kb,map_pow] at e
  exact ⟨u / principal p (ofAdd b),
    by rw [map_div,reduce_principal,div_one],
    by rw [div_pow,e,div_self']⟩

def teich : Δ p →* ℤ_[p.val]ˣ where
  toFun x := (tors p x).choose
  map_one' := tors_unique p (period_pos p).ne'
    ((tors p 1).choose_spec.1.trans (map_one _).symm)
    ((tors p 1).choose_spec.2.trans (one_pow _).symm)
  map_mul' x y := by
    let e z := (tors p z).choose_spec
    exact tors_unique p (period_pos p).ne'
      (by rw [map_mul,(e _).1,(e x).1,(e y).1])
      (by rw [mul_pow,(e _).2,(e x).2,(e y).2,mul_one])

@[simp] lemma reduce_teich (x) : reduce p (teich p x) = x :=
  (tors p x).choose_spec.1
lemma teich_inj : Injective (teich p) := LeftInverse.injective (reduce_teich p)

@[simp] lemma teich_period (x) : teich p x ^ period p = 1 := by
  rw [← map_pow,order_dvd,map_one]

@[simp] lemma teich_neg : teich p (-1) = -1 :=
  tors_unique p (period_pos p).ne'
    (by rw [reduce_teich]; symm; exact Units.ext (by simp [reduce]))
    (by rw [teich_period,(period_even p).neg_one_pow])

lemma teich_minus (x) : teich p (-x) = -teich p x := by
  rw [← neg_one_mul x,map_mul,teich_neg,neg_one_mul]

def zip : Δ p × Multiplicative ℤ_[p.val] ≃ₜ* ℤ_[p.val]ˣ :=
  let f : Δ p × Multiplicative ℤ_[p.val] →* ℤ_[p.val]ˣ := {
    toFun x := teich p x.1 * principal p x.2
    map_one' := by simp
    map_mul' x y := by
      rw [Prod.fst_mul,Prod.snd_mul,map_mul,map_mul]; ac_rfl
  }
  let e := MulEquiv.ofBijective f ⟨by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    change teich p a * principal p x = teich p b * principal p y at h
    have k : a = b := by simpa using congrArg (reduce p) h
    cases k
    exact Prod.ext rfl (principal_inj p (mul_left_cancel h)),
    by
      intro y
      obtain ⟨x,h⟩ := split_power p _ (reduce_teich p) y
      exact ⟨(_,x),h⟩⟩
  have h : Continuous (⇑e.toEquiv) :=
    ((continuous_of_discreteTopology (f:=teich p)).comp continuous_fst).mul
      ((continuous_principal p).comp continuous_snd)
  ⟨e,h,h.homeoOfEquivCompactToT2.continuous_symm⟩

def index : ℤ_[p.val]ˣ →* Multiplicative ℤ_[p.val] :=
  (MonoidHom.snd _ _).comp (zip p).symm.toMulEquiv.toMonoidHom

lemma continuous_index : Continuous (index p) := (zip p).continuous_symm.snd

lemma zip_apply (x) : zip p x = teich p x.1 * principal p x.2 := by rfl

@[simp] lemma reduce_zip (x) : reduce p (zip p x) = x.1 := by simp [zip_apply]

@[simp] lemma index_zip (x) : index p (zip p x) = x.2 :=
  congrArg Prod.snd ((zip p).symm_apply_apply x)

lemma zip_symm (x) : (zip p).symm x = (reduce p x,index p x) := by
  obtain ⟨y,rfl⟩ := (zip p).surjective x
  rw [index_zip,reduce_zip,(zip p).symm_apply_apply]

lemma multiply (x) : teich p (reduce p x) * principal p (index p x) = x := by
  have e := (zip p).apply_symm_apply x
  rw [zip_symm,zip_apply] at e
  exact e

lemma ρ_iff (i) (x y) :
    ρ p (rad p+i) x = ρ p (rad p+i) y ↔
      reduce p x = reduce p y ∧
        red p i (index p x).toAdd = red p i (index p y).toAdd := by
  obtain ⟨a,rfl⟩ := (zip p).surjective x
  obtain ⟨b,rfl⟩ := (zip p).surjective y
  rw [reduce_zip,index_zip,reduce_zip,index_zip,zip_apply,zip_apply]
  exact split_iff p _ (reduce_teich p) ..

@[simp] lemma index_teich (x) : index p (teich p x) = 1 := by
  simpa [zip_apply] using index_zip p (x,1)

@[simp] lemma index_principal (x) : index p (principal p x) = x := by
  simpa [zip_apply] using index_zip p (1,x)

@[simp] lemma index_γ : index p (γ p) = ofAdd 1 :=
  index_principal ..

@[simp] lemma reduce_γ : reduce p (γ p) = 1 :=
  reduce_principal ..

@[simp] lemma index_neg : index p (-1) = 1 := by
  rw [← teich_neg p,index_teich]

lemma index_ne_one {x} (h : x ^ period p ≠ 1) : index p x ≠ 1 :=
  fun e => h (by rw [← multiply p x,e,map_one,mul_one,teich_period])

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand
