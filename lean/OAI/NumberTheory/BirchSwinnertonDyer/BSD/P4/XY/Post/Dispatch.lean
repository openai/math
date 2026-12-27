module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Post.Axis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail.Runway

/-!
# The dispatch from a key

We make a vector of mixtures for each key, given by:

* numeral mixtures and ticks (according to active sector)
* or equivalently full integer labels on global atoms.

It is their **differences** that have Pace and will lift.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.XY.Post

open Y MW Hol P2 Bead P5.Lie _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} (B : Bead C) {L : Loft}


def typewrite (z : Sec ℤ) : B.Blend := z.map Int.cast

lemma typewrite_apply (z : Sec ℤ) (γ) : typewrite B z γ = (z γ : B.steadyRing) := rfl

def atom (a : Card L) (j : L.J) := a.cut B {j}

private lemma total (a : Card L) : ∑ j, atom B a j = 1 := by
  refine (show Function.Injective B.steadyRing.subtype from Subtype.val_injective) ?_
  rw [map_sum, map_one]
  exact C.R.mask_sum_eq_one B.axis _ L.fit a.valid

private lemma mask (a : Card L) (b : L.J → Bool) :
    a.cut B {j | b j} = ∑ j, if b j then atom B a j else 0 := by
  rw [← Finset.sum_filter]
  have e : {j | b j} = ((Finset.univ.filter (fun j => b j = true)) : Set L.J) := by
    ext; simp
  rw [e]
  refine (show Function.Injective B.steadyRing.subtype from Subtype.val_injective) ?_
  rw [map_sum]
  exact (C.R.mask_sum B.axis _ L.fit a.valid _).symm


private lemma bits {k n : ℕ} (h : k < 2^n) :
    ∑ m ∈ Finset.range n, (2^m * if k.testBit m then 1 else 0) = k := by
  induction n generalizing k with
  | zero => simp at h; simp [h]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.testBit_succ, pow_succ', mul_assoc, Nat.testBit_zero]
    rw [← Finset.mul_sum, ih ((Nat.div_lt_iff_lt_mul (by decide)).mpr (pow_succ 2 n ▸ h)),
      pow_zero, one_mul]
    simp only [decide_eq_true_eq]
    split <;> omega

private lemma num_apply (a : Spot L) (n v γ)
    (size : ∀ j, (a γ).k j v < 2 ^ g n) :
    a.num B n v γ = ∑ j, (a γ).k j v • atom B (a γ) j := by
  have e m : a.bit B v m γ =
      ∑ j, (if ((a γ).k j v).testBit m then 1 else 0 : ℕ) • atom B (a γ) j := by
    apply (mask B (a γ) (fun j => ((a γ).k j v).testBit m)).trans
    exact Finset.sum_congr rfl fun _ _ => by split <;> simp
  simp_rw [Spot.num, LC.sum_apply, LocallyConstant.smul_apply, e, Finset.smul_sum,
    ← mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, bits (size j)]

private lemma num_add (a : Spot L) (n v) (z : Sec ℤ) (γ) (b : ℕ)
    (size : ∀ j, (a γ).k j v < 2 ^ g n) :
    (b • a.num B n v + typewrite B z) γ =
      ∑ j, ((b:ℤ) * (a γ).k j v + z γ) • atom B (a γ) j := by
  rewrite [LocallyConstant.add_apply, LocallyConstant.smul_apply, num_apply B a n v γ size,
    typewrite_apply, ← zsmul_one,
    ← total B (a γ), Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [add_smul, mul_smul, natCast_zsmul, natCast_zsmul]

variable (s : Suite) {n : ℕ} (y : Key n)

def dispatch (v : κ) : B.Blend :=
  mesh n • (whole s y).num B n v + typewrite B (ticks y v)

/-- A key's singleton mask is an actual steady motion. -/
def singleton (j : CellIndex n) : B.steadyRing :=
  ⟨C.R.mask B.axis _ (table s y) {j},
    B.steady_mask (loft s n).slot (loft s n).fit (valid s y) _⟩

lemma whole_index (γ j v) : (whole s y γ).k j v = (cells y γ j v).val := rfl

lemma singleton_eq (γ) (j : CellIndex n) :
    atom B (whole s y γ) j = singleton B s y j := rfl

lemma dispatch_eq (v) :
    dispatch B s y v = ∑ j, daub (label y j v) (singleton B s y j) := by
  ext γ : 1
  have h (j) : (whole s y γ).k j v < 2 ^ g n := (cells y γ j v).isLt
  rewrite [dispatch, num_add B _ n v _ γ (mesh n) h, LC.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by
    rw [whole_index, singleton_eq, daub_apply, label_apply]

section
variable {K : Type} (y : K)
def selector (x : Sec K) : Sec ℤ :=
  LC.indicator (LC.fiber x y) 1

lemma selector_bound (x : Sec K) (γ) : |(selector y x γ : ℝ)| ≤ 1 := by
  classical
  rw [selector, LC.indicator_apply]
  split <;> simp

private lemma single [Fintype K] (x : Sec K) (f : K → B.Blend) (γ) :
    (∑ k, f k * typewrite B (selector k x)) γ = f (x γ) γ := by
  classical
  rewrite [LC.sum_apply, Finset.sum_eq_single_of_mem (x γ) (Finset.mem_univ _)]
  · have e : selector (x γ) x γ = 1 := by simp [selector, LC.indicator_apply]
    rw [LocallyConstant.mul_apply, typewrite_apply, e, Int.cast_one, mul_one]
  · intro k _ ne
    have e : selector k x γ = 0 := by simp [selector, LC.indicator_apply, ne.symm]
    rw [LocallyConstant.mul_apply, typewrite_apply, e, Int.cast_zero, mul_zero]

end

private lemma num_agree (a b : Spot L) (γ : ArchSector)
    (h : a γ = b γ) (n v) : a.num B n v γ = b.num B n v γ := by
  have he (k) : a.bit B v k γ = b.bit B v k γ :=
    congrArg (fun c : Card L => c.cut B (c.shade v k)) h
  simp only [Spot.num, LC.sum_apply, LocallyConstant.smul_apply, he]

lemma ticks_root (n v γ) : ticks (root n) v γ = 0 := by
  have h := ticks_eq (root n) γ v
  rw [offset_root, Pi.zero_apply, mul_zero] at h
  exact_mod_cast h

private lemma patch_apply {α β : Type*} (x : Sec α) (f : α → Sec β) (γ) :
    patch x f γ = f (x γ) γ := rfl

private lemma cast_apply (i : ℤ) (γ) : (i : B.Blend) γ = i := rfl

lemma patch_dispatch (x : Sec (Key n)) (v : κ) (i : ℤ)
    (ticks_eq : ∀ γ, ticks (x γ) v γ = i) :
    ∑ y, (dispatch B s y v - dispatch B s (root n) v) * typewrite B (selector y x) =
      mesh n • ((spot s x).num B n v - (whole s (root n)).num B n v) + (i : B.Blend) := by
  ext γ : 1
  have h : spot s x γ = whole s (x γ) γ := patch_apply x (whole s) γ
  rewrite [single B x (fun y => dispatch B s y v - dispatch B s (root n) v) γ,
    dispatch, dispatch]
  simp only [LocallyConstant.sub_apply, LocallyConstant.add_apply, LocallyConstant.smul_apply,
    typewrite_apply, cast_apply, ticks_root, ticks_eq, Int.cast_zero, add_zero, smul_sub,
    num_agree B _ _ _ h]
  exact add_sub_right_comm ..

variable {B} (r : B.Rail 1) (p : Nat.Primes) {I : Type}

lemma pace_typewrite {u k : I → ℝ} (z : I → Sec ℤ)
    (hk : Moderate u k) (h : ∀ i γ, |(z i γ : ℝ)| ≤ k i) :
    (r.spine p).Pace u 0 (fun i => typewrite B (z i)) := by
  let x (i : I) (_ : Unit) := z i
  refine ((r.unit_cool p I).pace (x := x)
    (fun i _ γ => (h i γ).trans ?_) hk.ell).eqn ?_
  · rw [exp_ell]
    linarith [le_abs_self (k i)]
  intro i
  ext γ : 1
  change (Rail.unitBox B).ink (x i) γ = _
  rewrite [Bin.ink_apply, Fintype.sum_unique, typewrite_apply]
  exact (zsmul_eq_mul ..).trans (mul_one _)

lemma pace_cast {u : I → ℝ} {k : I → ℕ} (hk : Moderate u (fun i => (k i:ℝ))) :
    (r.spine p).Pace u 0 (fun i => (k i : B.Blend)) := by
  refine (pace_typewrite r p (fun i => LocallyConstant.const _ (k i)) hk ?_).eqn ?_
  · intro i γ
    change |(((k i : ℕ) : ℤ) : ℝ)| ≤ _
    rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
  · intro i
    rw [← Int.cast_natCast (R := B.Blend)]
    rfl

lemma pace_dispatch {a : I → ℕ} (h : ∀ i, Light s (a i))
    (y : ∀ i, Key (a i)) (v : κ) :
    (r.spine p).Base (d ∘ a) 1 (fun i =>
      dispatch B s (y i) v - dispatch B s (root (a i)) v) := by
  have hn := (pace_num r p h
    (fun i => LocallyConstant.const _ (y i))
    (fun i => LocallyConstant.const _ (root (a i))) (fun _ => v)).mono (d_poly_pc.comp a)
  have ht (k : ∀ i, Key (a i)) :=
    (pace_typewrite r p (fun i => ticks (k i) v) (moderate_mesh.comp a)
      (fun i γ => ticks_bound (k i) γ v)).up (Nat.zero_le 1)
  have hc := pace_cast r p (k := mesh ∘ a) (moderate_mesh.comp a)
  refine ((hc.mul hn).add ((ht y).sub (ht (fun i => root (a i))))).eqn ?_
  intro i
  rewrite [Function.comp_apply, ← nsmul_eq_mul, smul_sub, spot_const, spot_const,
    dispatch, dispatch]
  exact (add_sub_add_comm ..).symm

end BSD.P4.XY.Post

end

/-!
# Choose keys aiming at the shifts
-/

@[expose] public noncomputable section
namespace BSD.P4.XY.Post

open Y MW Hol P2 Bead P5.Lie Filter

def Aims (n : ℕ) (z : ℂ) (x : Sec (Key n)) : Prop :=
  ∀ γ, offset (x γ) γ = tickBox n z

abbrev zeroKey (n : ℕ) : Sec (Key n) := LocallyConstant.const _ (root n)

open Classical in
def pick (n : ℕ) (z : ℂ) : Sec (Key n) :=
  if z = 0 then zeroKey n
  else if h : ∃ x, Aims n z x then h.choose else zeroKey n

lemma pick_zero (n : ℕ) : pick n 0 = zeroKey n := by
  rw [pick, ite_eq_left rfl]

lemma eventually_aims :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ ((Hol.D n)^4)⁻¹ → Aims n z (pick n z) := by
  filter_upwards [tickBox_bound, pow_le_t 1 30] with n ht hn z hz
  by_cases h : z = 0
  · intro γ
    rewrite [h, pick_zero]
    exact (offset_root γ n).trans (by ext; simp [tickBox, tick_zero])
  rw [one_mul] at hn
  have hm : mesh n ∣ (level n).m :=
    pow_dvd_pow _ ((show (d n)^30 ≤ t n by exact_mod_cast hn).trans (t_le_g n))
  have ha : ∃ x, Aims n z x :=
    seek (ht z hz) (by
      rw [← map_nsmul, roll_eq_zero]
      refine ⟨fun v => tick n v z, ?_⟩
      ext
      simp [tickBox, mul_div_cancel₀, (mesh_pos n).ne']) hm
  rewrite [pick, ite_eq_right h, dite_eq_left ha]
  exact ha.choose_spec

variable {n : ℕ} {z : ℂ}

lemma Aims.tick_eq {x} (h : Aims n z x) (γ v) : ticks (x γ) v γ = tick n v z := by
  have e := ticks_eq (x γ) γ v
  rw [h γ, tickBox, mul_div_cancel₀ _ (by exact_mod_cast (mesh_pos n).ne')] at e
  exact_mod_cast e

variable (s : Suite)

lemma eventually_marks :
    ∀ᶠ n in atTop, Marks (fun z => spot s (pick n z)) n := by
  filter_upwards [eventually_aims, tickBox_precision, tendsto_d.eventually s.tracks]
    with n h hp ht
  exact marked s (ht _) _ (fun z hz γ => (h z hz γ) ▸ hp z)

/-!
# Uniform fees

At the full moving modulus, pay a fixed profile plus
`g / d²` at the dyadic place. The mesh count will be moderate
at scale d.
-/

def flat : Width := s.fare.base.update infinity 1

lemma flat_inf : flat s infinity = 1 := by classical simp [flat, Finsupp.update_apply]

lemma eventual_fee : ∀ᶠ n in atTop,
    bill s n ≤ flat s + Finsupp.single (.finite (ratPlace p2)) (g n / (d n : ℝ)^2) := by
  classical
  filter_upwards [light s, ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop.comp tendsto_d)).eventually
      (eventually_ge_atTop s.fare.slope)] with n hl hn
  change _ ≤ (d n : ℝ)^3 at hn
  have hd : 1 ≤ (d n : ℝ) := by exact_mod_cast d_pos n
  have base : (u n : ℝ) • s.fare.base ≤ flat s := by
    intro v
    simp only [Finsupp.smul_apply, smul_eq_mul]
    by_cases hv : v = infinity
    · rw [hv, flat_inf, ← ash_eq]
      exact hl.le_one
    · rw [flat, Finsupp.update_apply, ite_eq_right hv]
      refine mul_le_of_le_one_left (s.fare.nonneg v) ?_
      rw [u_eq, one_div]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hd)
  rw [bill, Fare.bill, smul_add, Finsupp.smul_single]
  refine add_le_add base (Finsupp.single_le_single.mpr ?_)
  rw [u_eq, smul_eq_mul, one_div,
    inv_mul_le_iff₀ (pow_pos (by linarith) _), mul_div_assoc',
    le_div_iff₀ (pow_pos (by linarith) _)]
  change (s.fare.slope * (g n:ℝ)) * _ ≤ _

  rw [mul_right_comm, show 5 = 3+2 from rfl, pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (sq_nonneg _)) (by positivity)

/-!
# Lift the shifts

The difference between two fixed keys:

* Good digit rank **and**
* unravelled as a flare by global labels
* so Lift, one step.

Once lifting, we can patch freely (within an exponential count
of keys). Right indicators are step-free. Aim for a tiny shift
by choosing a key locally in each sector.

That, digit Pace, and the markers give our shielding criterion.
-/

variable {C : Context} (B : Bead C)

def Paid (n : ℕ) : Prop := Light s n ∧ bill s n ≤ dropFee (flat s) n

lemma flare (h : Paid s n) (y : Key n) :
    ∃ m, Flare letter (g n) (Pole.uniform (dropFee (flat s) n))
      (fun _ => True) (dispatch B s y) m := by
  have pay (j) : (singleton B s y j).val.Admits (Pole.uniform (dropFee (flat s) n)) :=
    (C.R.mask_admits B.axis _ (loft s n).fit (admissible s y) {j}).mono
      (Pole.uniform_le.mpr h.2)
  rewrite [funext (dispatch_eq B s y)]
  refine ⟨_, Flare.sum (m := singleton B s y)
    (f := fun j v => daub (label y j v) (singleton B s y j)) ?_⟩
  intro j
  exact .single _ (pay j) _ trivial (label y j) (coded y j)

variable {s B} (r : B.Rail 1) {I : Type} {a : I → ℕ}

lemma lift_dispatch (h : ∀ i, Paid s (a i)) (y : ∀ i, Key (a i)) :
    Lift r a 1 (fun i v => dispatch B s (y i) v - dispatch B s (root (a i)) v) := by
  refine .start (flat_inf s).le ?_ (pace_dispatch s r dyad (fun i => (h i).1) y)
  intro i
  obtain ⟨_, f⟩ := flare s B (h i) (y i)
  obtain ⟨_, f'⟩ := flare s B (h i) (root (a i))
  exact ⟨_, f.sub f'⟩

lemma moderate_keys :
    Bound.Moderate (fun n => (d n : ℝ)) (fun n => (Fintype.card (Key n) : ℝ)) :=
  (moderate_mesh.pow 2).of_le' fun n => by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast card_key n

lemma lift_patch (h : ∀ i, Paid s (a i)) (x : ∀ i, Sec (Key (a i))) :
    Lift r a 1 (fun i v => ∑ y,
      (dispatch B s y v - dispatch B s (root (a i)) v) *
        typewrite B (selector y (x i))) := by
  refine Lift.sum_sigma (A := fun i => Key (a i))
    (f := fun i y v => (dispatch B s y v - dispatch B s (root (a i)) v) *
      typewrite B (selector y (x i))) (moderate_keys.comp a) ?_
  let E := Σ i, Key (a i)
  exact (lift_dispatch r (fun z : E => h z.1) Sigma.snd).mul
    (pace_typewrite r dyad (fun z : E => selector z.2 (x z.1)) (.const _ 1)
      (fun _ _ => selector_bound ..))

@[instance_reducible]
def shield (s : Suite) (B : Bead C) : Shield B where
  loft := loft s
  spot n z := spot s (pick n z)

variable (s B) in
lemma post_eq (n v z) :
    (shield s B).post n v z =
      mesh n • ((spot s (pick n z)).num B n v -
        (whole s (root n)).num B n v) + (tick n v z : B.Blend) := by
  have e : spot s (pick n 0) = whole s (root n) := by
    rewrite [pick_zero]
    exact spot_const ..
  rewrite [← e]
  rfl

lemma lift (h : ∀ i, Paid s (a i)) (w : I → ℂ)
    (hw : ∀ i, Aims (a i) (w i) (pick (a i) (w i))) :
    Lift r a 1 (fun i v => (shield s B).post (a i) v (w i)) := by
  refine (lift_patch r h (fun i => pick (a i) (w i))).eqn ?_
  intro i v
  rewrite [post_eq]
  exact patch_dispatch B s _ v _ (fun γ => (hw i).tick_eq γ v)

lemma eventually_paid (s : Suite) : ∀ᶠ n in atTop, Paid s n :=
  (light s).and (eventual_fee s)

theorem yields (s : Suite) (B : Bead C) :
    ∃ n₀, ∃ b : Shield B, b.Good n₀ := by
  obtain ⟨k, hk⟩ := eventually_atTop.1
    ((eventually_paid s).and ((eventually_marks s).and eventually_aims))
  refine ⟨k, shield s B,
    fun n hn => (hk n hn).2.1,
    fun n hn z => (hk n hn).1.1.fits (pick n z),
    ?_, ?_⟩
  · intro r I a h v m z c hc
    exact pace_digit r dyad (fun i => (hk _ (h i)).1.1)
      (fun i => pick (a i) (z i)) (fun i => pick (a i) 0) v m hc
  · intro r I a h z hz
    exact lift r (fun i => (hk _ (h i)).1) z
      (fun i => (hk _ (h i)).2.2 _ (hz i))

end BSD.P4.XY.Post

end
end OAI.NumberTheory.BirchSwinnertonDyer
